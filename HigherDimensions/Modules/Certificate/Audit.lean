import Lean

/-!
# The audit of a certificate's result

A result proved from certificate chunks trusts, besides Lean's kernel and its three axioms, one
auxiliary axiom per chunk theorem: `native_decide` evaluates `checkChunk magic step lo hi data` by
compiled code and adds the axiom
`<chunk>._native.native_decide.ax_… : decide (checkChunk magic step lo hi data = true) = true`.
`audit` checks that nothing else is trusted:

- every axiom the result depends on is `propext`, `Classical.choice` or `Quot.sound`, or a
  `native_decide` axiom of a chunk module (its module's name starts with the chunk prefix) whose
  statement is exactly `decide (checkChunk magic step lo hi d = true) = true` (with `Bool`'s
  equality instance) for the expected `magic` and `step`, numerals `lo < hi`, and a `def d` of the
  same module whose value is a string literal (so no `sorry`, no other axiom, no other
  `native_decide`);
- the code those statements run is plain: no constant they reach (through definitions' values),
  defined in a module whose name starts with one of the projects' prefixes, is an axiom or
  `opaque`, has `@[implemented_by]` or `@[extern]`, or is `unsafe` or `partial` (Lean's core and
  its runtime are trusted, as for any compiled Lean program);
- no module outside the chunk modules declares a `native_decide` axiom or any other axiom with a
  project's prefix (whether the result uses it or not);
- every `Code` module (a `Code` component in its name, under a project's prefix) imports only
  Lean's core (`Init`, `Std`, `Lean`) and other `Code` modules, and so does every chunk module
  (so that the compiled code is the library's).

It returns the chunks' ranges (sorted) for the caller's report; `#eval` of it fails with the first
violation. The chunk modules are generated (`code/scripts/cell24/lean/gen_modules.py`); that their
sources are exactly the generator's output is checked by the script that runs the audit.
-/

open Lean

namespace Nieuwland.HigherDimensions.Certificate

/-- What a certificate's result may trust:
* `result`: the result theorem;
* `projects`: the projects' modules (their names start with one of them), e.g. `[`HigherDimensions]`;
* `chunks`: the chunk modules (their names start with it; nothing else's does);
* `checkChunk`, `magic`, `step`: the chunk theorems' function, its magic bytes and its step. -/
structure AuditSpec where
  result : Name
  projects : List Name
  chunks : Name
  checkChunk : Name
  magic : Name
  step : Name

/-- One chunk theorem's axiom: its name, the range `lo ≤ j < hi` and the data's size. -/
structure AuditChunk where
  axiomName : Name
  lo : Nat
  hi : Nat
  bytes : Nat
  deriving Repr

/-- The module a constant was declared in (`none` for the current file's). -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

/-- `Nat` numerals as the elaborator writes them: `@OfNat.ofNat Nat n (instOfNatNat n)`, `n` a
literal. -/
def natNumeral? (e : Expr) : Option Nat :=
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat [])) (.lit (.natVal n)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal m))) => if n = m then some n else none
  | _ => none

/-- The standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `n` a `native_decide` auxiliary axiom's name? -/
def isNativeName (n : Name) : Bool :=
  n.components.contains `_native && n.components.contains `native_decide

/-- The failure of a chunk axiom's statement. -/
def badStatement {α : Type} (a : Name) (ty : Expr) (why : String) : CoreM α :=
  throwError "the axiom {a}'s statement {why}:{indentExpr ty}"

/-- Check a chunk theorem's axiom `a`: its module and its statement. -/
def auditChunkAxiom (s : AuditSpec) (a : Name) : CoreM AuditChunk := do
  let env ← getEnv
  let some mod := moduleOf? env a | throwError "the axiom {a} is not from an imported module"
  unless s.chunks.isPrefixOf mod do
    throwError "the axiom {a} is declared in {mod}, not in a chunk module ({s.chunks}…)"
  unless isNativeName a do throwError "the axiom {a} of {mod} is not a native_decide axiom"
  let some (.axiomInfo v) := env.find? a | throwError "{a} is not an axiom"
  unless v.levelParams.isEmpty do throwError "the axiom {a} has universe parameters"
  let bad := badStatement a v.type
  let some (ty, dec, rhs) := v.type.eq? | badStatement a v.type "is not an equation"
  unless ty == .const ``Bool [] && rhs == .const ``Bool.true [] do bad "is not `… = true`"
  unless dec.isAppOfArity ``Decidable.decide 2 do bad "is not `decide … = true`"
  let some (ty', lhs, rhs') := dec.appFn!.appArg!.eq? | badStatement a v.type "decides no equation"
  unless ty' == .const ``Bool [] && rhs' == .const ``Bool.true [] do bad "decides no `… = true`"
  unless dec.appArg! == mkApp2 (.const ``instDecidableEqBool []) lhs rhs' do
    bad "decides with another instance"
  unless lhs.getAppFn == .const s.checkChunk [] && lhs.getAppNumArgs == 5 do
    bad s!"is not `{s.checkChunk} …` with five arguments"
  let args := lhs.getAppArgs
  unless args[0]! == .const s.magic [] do bad s!"has another magic than {s.magic}"
  unless args[1]! == .const s.step [] do bad s!"has another step than {s.step}"
  let (some lo, some hi) := (natNumeral? args[2]!, natNumeral? args[3]!) |
    badStatement a v.type "has no numerals lo, hi"
  unless lo < hi do bad "has an empty range"
  let .const d [] := args[4]! | badStatement a v.type "has no data constant"
  unless moduleOf? env d == some mod do throwError "the data {d} is not from {mod}"
  let some (.defnInfo dv) := env.find? d | throwError "the data {d} is not a definition"
  let .lit (.strVal str) := dv.value | throwError "the data {d} is not a string literal"
  unless dv.type == .const ``String [] do throwError "the data {d} is not a String"
  return { axiomName := a, lo, hi, bytes := str.utf8ByteSize }

/-- Every constant reachable from `roots` through types, definitions' values and constructors. -/
def reachable (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let used := match env.find? n with
        | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
        | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
        | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
        | some c => c.type.getUsedConstants
        | none => #[]
      todo := used.toList ++ todo
  return seen

/-- The audit (see the module's documentation); the chunks' ranges, sorted. It checks, in turn, the
result's axioms (Lean's three and the chunk axioms); the compiled code the chunk statements reach (no
`implemented_by`, `extern`, axiom, opaque, unsafe or partial constant of the projects); that no other
axioms are declared in the projects' modules; and the imports of `Code` and chunk modules. -/
def audit (s : AuditSpec) : CoreM (Array AuditChunk) := do
  let env ← getEnv
  unless env.contains s.result do throwError "no result {s.result}"
  let mut chunks := #[]
  for a in ← collectAxioms s.result do
    if standardAxioms.contains a then continue
    chunks := chunks.push (← auditChunkAxiom s a)
  let roots := chunks.map (·.axiomName) |>.flatMap fun a =>
    match env.find? a with | some c => c.type.getUsedConstants | none => #[]
  for c in reachable env roots do
    let some mod := moduleOf? env c | continue
    unless s.projects.any (·.isPrefixOf mod) do continue
    if let some i := Compiler.getImplementedBy? env c then
      throwError "{c} (in {mod}) is implemented by {i}"
    if isExtern env c then throwError "{c} (in {mod}) is extern"
    match env.find? c with
    | some (.axiomInfo _) => throwError "the code reaches the axiom {c} (in {mod})"
    | some (.opaqueInfo _) => throwError "the code reaches the opaque {c} (in {mod})"
    | some ci =>
      if ci.isUnsafe || ci.isPartial then throwError "{c} (in {mod}) is unsafe or partial"
    | none => pure ()
  for (n, ci) in env.constants.map₁.toList do
    let some mod := moduleOf? env n | continue
    unless s.projects.any (·.isPrefixOf mod) do continue
    if let .axiomInfo _ := ci then
      unless s.chunks.isPrefixOf mod && isNativeName n do
        throwError "the module {mod} declares the axiom {n}"
  let core := [`Init, `Std, `Lean]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    let isCode := fun (m : Name) => s.projects.any (·.isPrefixOf m) && m.components.contains `Code
    unless isCode mod || s.chunks.isPrefixOf mod do continue
    for imp in env.header.moduleData[i]!.imports do
      let m := imp.module
      unless core.any (·.isPrefixOf m) || isCode m do throwError "the module {mod} imports {m}"
  return chunks.qsort (·.lo < ·.lo)

end Nieuwland.HigherDimensions.Certificate
