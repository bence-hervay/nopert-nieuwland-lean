/-!
# Dense layouts (run-time code, core only)

A dense polynomial in `n` variables with degree bounds `degs = [d₀, …, d_{n-1}]` stores the
coefficient of `z^e` at the index `Σ eᵢ strideᵢ`, where `strideᵢ = Π_{j > i} (d_j + 1)` (the last
variable has stride 1, as Rust's `Dense`). Trailing variables of degree 0 change neither the strides
nor the array, so layouts of different lengths are compared after padding with zeros (`join`).

`build3 A B C f` is the array of `f a b c` in the order of `(a * B + b) * C + c`: every kernel of
the engine is one `build3` with an elementwise formula, whose element lemma
(`HigherDimensions/Modules/Arith/LayoutLemmas.lean`) is proved once.
-/

namespace Nieuwland.HigherDimensions.Arith

namespace Layout

/-- The number of coefficients of a layout. -/
def sizeL : List Nat → Nat
  | [] => 1
  | d :: ds => (d + 1) * sizeL ds

/-- The number of coefficients. -/
@[inline] def size (degs : Array Nat) : Nat := sizeL degs.toList

/-- The degree bound of variable `i` (0 beyond the layout). -/
@[inline] def deg (degs : Array Nat) (i : Nat) : Nat := degs.getD i 0

/-- The number of blocks before variable `i`: the coefficients of the variables before `i`. -/
@[inline] def outer (degs : Array Nat) (i : Nat) : Nat := sizeL (degs.toList.take i)

/-- The stride of variable `i`: the coefficients of the variables after `i`. -/
@[inline] def inner (degs : Array Nat) (i : Nat) : Nat := sizeL (degs.toList.drop (i + 1))

/-- The layout padded with zeros to length `n` (unchanged if longer). -/
def pad (degs : Array Nat) (n : Nat) : Array Nat :=
  if degs.size < n then degs ++ Array.replicate (n - degs.size) 0 else degs

/-- The degree bounds of both (the larger per variable; zeros beyond a layout's length). -/
def join (a b : Array Nat) : Array Nat :=
  let n := max a.size b.size
  Array.ofFn (n := n) fun i => max (a.getD i 0) (b.getD i 0)

/-- The degree bounds of a product (the sums per variable). -/
def add (a b : Array Nat) : Array Nat :=
  let n := max a.size b.size
  Array.ofFn (n := n) fun i => a.getD i 0 + b.getD i 0

/-- The layout with variable `i`'s degree bound replaced by `d` (padded to reach `i`). -/
def setDeg (degs : Array Nat) (i d : Nat) : Array Nat :=
  (pad degs (i + 1)).set! i d

/-- The index, in layout `to`, of the coefficient with index `k` in layout `fr` (the same exponents;
`fr`'s degree bounds at most `to`'s). -/
def remapL : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: ds, [], k => remapL ds [] (k % sizeL ds)
  | _ :: ds, _ :: es, k => (k / sizeL ds) * sizeL es + remapL ds es (k % sizeL ds)

/-- `remapL fl tl k` at every index `k < sizeL fl`, built block by block in the first variable:
the blocks of the remaining variables, shifted by the target's stride (linear time). -/
def remapA : List Nat → List Nat → Array Nat
  | [], _ => #[0]
  | d :: ds, tl =>
    let sub := remapA ds tl.tail
    let se := match tl with
      | [] => 0
      | _ :: es => sizeL es
    Nat.fold (d + 1) (fun j _ acc => acc ++ sub.map (· + j * se)) #[]

/-- The indices of all coefficients of layout `fr` in layout `to`. -/
def remap (fr to : Array Nat) : Array Nat := remapA fr.toList to.toList

/-- The array of `f a b c` for `a < A`, `b < B`, `c < C`, at index `(a * B + b) * C + c`. -/
@[inline] def build3 {α : Type} (A B C : Nat) (f : Nat → Nat → Nat → α) : Array α :=
  Nat.fold A (fun a _ acc =>
    Nat.fold B (fun b _ acc =>
      Nat.fold C (fun c _ acc => acc.push (f a b c)) acc) acc) (Array.emptyWithCapacity (A * B * C))

/-! Examples (kernel-checked). In the layout `[2, 1]` (`z₀` of degree ≤ 2, `z₁` of degree ≤ 1) there
are `3 * 2 = 6` coefficients; `z₀^a z₁^b` sits at index `a * 2 + b` (stride of `z₀` is 2). -/

example : size #[2, 1] = 6 ∧ inner #[2, 1] 0 = 2 ∧ outer #[2, 1] 1 = 3 := by decide

/-- Widening `[1, 1]` to `[2, 1]`: `z₀^a z₁^b` stays at `a * 2 + b` (same strides). -/
example : remap #[1, 1] #[2, 1] = #[0, 1, 2, 3] := by decide +kernel

/-- Widening `[1, 1]` to `[1, 2]`: `z₀^a z₁^b` moves from `a * 2 + b` to `a * 3 + b`. -/
example : remap #[1, 1] #[1, 2] = #[0, 1, 3, 4] := by decide +kernel

/-- `build3` lists `f a b c` in the order of `(a * B + b) * C + c`. -/
example : build3 2 1 3 (fun a _ c => a * 10 + c) = #[0, 1, 2, 10, 11, 12] := by decide

end Layout

end Nieuwland.HigherDimensions.Arith
