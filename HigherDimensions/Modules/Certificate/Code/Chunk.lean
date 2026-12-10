import HigherDimensions.Modules.Certificate.Code.Bits

/-!
# Chunks of a certificate, and their soundness

A certificate for a property `P j` of the roots `j < N` is cut into chunks of consecutive roots
`lo ≤ j < hi`. A chunk's data is one string: a header (the format's magic bytes, `lo` and the count
`hi - lo`, each `nat6`, then the padding to a byte), then one record per root, `lo` first, each
decoded and checked by `step j` and padded to a byte, and nothing after the last.

`checkChunk magic step lo hi data` runs that check. If `step j` returns `true` only where `P j`
holds (`StepSound`), a chunk that checks gives `P j` for its roots (`checkChunk_sound`), whatever
its data. A chunk theorem is `checkChunk magic step lo hi data = true`, proved by `native_decide`
(one auxiliary axiom per chunk, evaluated by compiled code), and `range_extend` chains the chunks'
ranges into `∀ j < N, P j`.

Core Lean only (compiled to native code in the shared library of `CertificateCode`).
-/

namespace Nieuwland.HigherDimensions.Certificate

/-- The header: the magic bytes, the first root `lo` and the count `n` (`nat6` each), padding. -/
def header (magic : List UInt8) (lo n : Nat) : Dec Unit := do
  expectBytes magic
  let first ← nat6
  let count ← nat6
  unless first = lo ∧ count = n do
    throw s!"the data is for {count} roots from {first}, not {n} from {lo}"
  align

/-- The records of the roots `j, …, j + n - 1`, each checked by `step` and padded to a byte. -/
def records (step : Nat → Dec Bool) : Nat → Nat → Dec Unit
  | _, 0 => fun r => .ok () r
  | j, n + 1 => fun r =>
    match step j r with
    | .ok true r₁ =>
      match align r₁ with
      | .ok _ r₂ => records step (j + 1) n r₂
      | .error e s => .error s!"root {j}: {e}" s
    | .ok false r₁ => .error s!"root {j}: the check fails" r₁
    | .error e s => .error s!"root {j}: {e}" s

/-- A whole chunk: the header, the records of the roots `lo … hi - 1`, and nothing after them. -/
def chunk (magic : List UInt8) (step : Nat → Dec Bool) (lo hi : Nat) : Dec Unit := fun r =>
  match header magic lo (hi - lo) r with
  | .error e s => .error e s
  | .ok _ r₁ =>
    match records step lo (hi - lo) r₁ with
    | .error e s => .error e s
    | .ok _ r₂ =>
      if r₂.pos = 7 * r₂.data.size then .ok () r₂
      else .error s!"{r₂.data.size - r₂.pos / 7} bytes after the last root" r₂

/-- The check of a chunk, with the reason of a failure (for diagnosis). -/
def runChunk (magic : List UInt8) (step : Nat → Dec Bool) (lo hi : Nat) (data : String) :
    Except String Unit :=
  match chunk magic step lo hi ⟨data.toUTF8, 0⟩ with
  | .ok _ _ => .ok ()
  | .error e _ => .error e

/-- The check of a chunk (the chunk theorems' statement). Irreducible, so that the elaborator never
evaluates it by unfolding (a chain of chunks with a gap then fails at once with a type mismatch);
`native_decide` and `decide +kernel` evaluate it all the same. -/
@[irreducible] def checkChunk (magic : List UInt8) (step : Nat → Dec Bool) (lo hi : Nat) (data : String) :
    Bool :=
  match chunk magic step lo hi ⟨data.toUTF8, 0⟩ with
  | .ok _ _ => true
  | .error _ _ => false

/-- `step j` accepts (reads a record and returns `true`) only where `P j` holds. -/
def StepSound (P : Nat → Prop) (step : Nat → Dec Bool) : Prop :=
  ∀ j r r', step j r = .ok true r' → P j

theorem records_sound {P : Nat → Prop} {step : Nat → Dec Bool} (hs : StepSound P step) :
    ∀ n j r u r', records step j n r = .ok u r' → ∀ i, j ≤ i → i < j + n → P i := by
  intro n
  induction n with
  | zero => intro j r u r' _ i h₁ h₂; omega
  | succ n ih =>
    intro j r u r' h i h₁ h₂
    simp only [records] at h
    split at h
    · rename_i r₁ hstep
      split at h
      · by_cases hij : i = j
        · subst hij; exact hs _ _ _ hstep
        · exact ih (j + 1) _ _ _ h i (by omega) (by omega)
      · cases h
    · cases h
    · cases h

/-- **A chunk that checks proves its roots**, whatever its data. -/
theorem checkChunk_sound {P : Nat → Prop} {magic : List UInt8} {step : Nat → Dec Bool}
    (hs : StepSound P step) {lo hi : Nat} {data : String}
    (h : checkChunk magic step lo hi data = true) : ∀ j, lo ≤ j → j < hi → P j := by
  intro j h₁ h₂
  simp only [checkChunk, chunk] at h
  split at h
  · rename_i hc
    split at hc
    · cases hc
    · split at hc
      · cases hc
      · rename_i hr
        exact records_sound hs _ _ _ _ _ hr j h₁ (by omega)
  · cases h

/-- Two adjacent ranges of roots, `a ≤ j < b` and `b ≤ j < c`, give `a ≤ j < c`. -/
theorem range_extend {P : Nat → Prop} {a b c : Nat} (h₁ : ∀ j, a ≤ j → j < b → P j)
    (h₂ : ∀ j, b ≤ j → j < c → P j) : ∀ j, a ≤ j → j < c → P j := fun j ha hc =>
  if h : j < b then h₁ j ha h else h₂ j (Nat.le_of_not_lt h) hc

/-- The range from 0 to `n` is every root below `n`. -/
theorem upTo_of_range {P : Nat → Prop} {n : Nat} (h : ∀ j, 0 ≤ j → j < n → P j) :
    ∀ j, j < n → P j := fun j hj => h j (Nat.zero_le j) hj

/-! ## Example: a toy certificate

The property `HasDivisor j`: `j < 2`, or some `1 < d ≤ j` divides `j`. Each root's record is one
7-bit number `d`, and `divisorStep j` checks it. Two chunks prove the property for the roots below
9. -/

/-- `j < 2`, or `j` has a divisor `1 < d ≤ j`. -/
def HasDivisor (j : Nat) : Prop := j < 2 ∨ ∃ d, 1 < d ∧ d ≤ j ∧ j % d = 0

/-- Root `j`'s record: a divisor `d` in 7 bits. -/
def divisorStep (j : Nat) : Dec Bool := fun r =>
  match bits 7 r with
  | .ok d r' => .ok (decide (j < 2 ∨ (1 < d ∧ d ≤ j ∧ j % d = 0))) r'
  | .error e s => .error e s

theorem divisorStep_sound : StepSound HasDivisor divisorStep := by
  intro j r r' h
  simp only [divisorStep] at h
  split at h
  · rename_i d _ _
    simp only [EStateM.Result.ok.injEq, decide_eq_true_eq] at h
    rcases h.1 with h | h
    · exact .inl h
    · exact .inr ⟨d, h⟩
  · cases h

/-- The magic `CRT1`, then `nat6` 0 and `nat6` 5 (the roots 0 to 4), padded; then the records
`0, 0, 2, 3, 2` (the roots 0 and 1 need none, so any number). -/
theorem chunkA : checkChunk [67, 82, 84, 49] divisorStep 0 5
    "CRT1\x00\x0d\x00\x00\x02\x03\x02" = true := by decide +kernel

/-- The roots 5 to 8 with the divisors `5, 2, 7, 2`. -/
theorem chunkB : checkChunk [67, 82, 84, 49] divisorStep 5 9
    "CRT1\x06C\x00\x05\x02\x07\x02" = true := by decide +kernel

/-- `checkChunk_sound` turns a chunk into its roots' property, `range_extend` chains the chunks'
ranges. -/
example : ∀ j, j < 9 → HasDivisor j :=
  upTo_of_range (range_extend (checkChunk_sound divisorStep_sound chunkA)
    (checkChunk_sound divisorStep_sound chunkB))

/-- A wrong record (3 does not divide 8), a missing byte, a byte too many, or data for other roots
make a chunk fail. -/
example : checkChunk [67, 82, 84, 49] divisorStep 5 9 "CRT1\x06C\x00\x05\x02\x07\x03" = false := by
  decide +kernel
example : checkChunk [67, 82, 84, 49] divisorStep 5 9 "CRT1\x06C\x00\x05\x02\x07" = false := by
  decide +kernel
example : checkChunk [67, 82, 84, 49] divisorStep 5 9
    "CRT1\x06C\x00\x05\x02\x07\x02\x00" = false := by decide +kernel
example : checkChunk [67, 82, 84, 49] divisorStep 4 8 "CRT1\x06C\x00\x05\x02\x07\x02" = false := by
  decide +kernel

end Nieuwland.HigherDimensions.Certificate
