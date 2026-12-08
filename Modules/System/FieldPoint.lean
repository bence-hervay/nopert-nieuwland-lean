import Modules.Check.Number.Theta
import Modules.System.SystemOps
import Modules.System.PolyRootEq

/-!
# An exact root of a system, over a number field or a quadratic extension of it

(Not lean-new's `Modules/System/ExactPoint.lean`, which the truncated icosahedron's polynomial of `ν`
uses and which stays as it is: this module is new, with its own names.)

A point written out exactly over a number field: each coordinate is `x i = aᵢ / dᵢ` for an exact
value `aᵢ` (`Check.Exact κ`) and a denominator `dᵢ` that is either a common `δ` with `δ > 0` or
`1` (coordinates that are exact values themselves, such as a body's vertices and the field's
generator). The value type `κ` is any exact type: `ℤ[α]` (`Check.ZTheta R`,
`Modules/Check/Number/Theta.lean`), or `ℤ[α][√d]` (`QSqrt (ZTheta R) d`, below) for a point in a quadratic
extension of the field. Every check is a computation in `κ` (`pointOk`):

* an equation `p = q`: for the common denominator `L` of its coefficients, `L (p - q)` has
  integer coefficients, and its terms homogenised with `δ` to the largest degree `E` in the
  coordinates over `δ`, `∑ c (∏ aᵢ ^ eᵢ) δ ^ (E - deg)`, are zero in `κ`; that value is
  `δ ^ E L (p - q)(x)` (`hval_re`), so `p(x) = q(x)`. Coordinates over `1` raise no power of
  `δ`: the generator's own equation, of high degree, costs no power of `δ`;
* an interval `[a / b, a' / b']` of `x i`: `b aᵢ - a dᵢ ≥ 0` and `a' dᵢ - b' aᵢ ≥ 0`
  (`Exact.nonneg`);
* a polynomial `f` of `x 0` with integer coefficients: Horner's scheme homogenised with `d₀`
  (`hornerQ`) gives `0`.

Then `x` is a root of the system (`solves_of_pointOk`). If the system has exactly one root and its
scale is `N` (`IsRootEq`), the point's first coordinate is `N` (`scale_eq_of_pointOk`), and a
polynomial `f` in one variable with `f(x 0) = 0` (`uniOk`) has `N` as a root
(`polyEval_eq_zero_of_uniOk`).

`QSqrt κ d` is `a + b √d` over `κ` (the positive square root): sums and products by coordinates,
signs by the enclosure first and else exactly from the signs of `a`, `b` and `a² - d b²` in `κ`.
Nothing about the field is assumed: every value is a definite real number.
-/

namespace Nieuwland.Check

/-- The root `R` with another enclosure `[Xl/D, Xh/D]` of its `α`, checked like `R`'s own
(`fineCheck`): exact signs on `ℤ[α]` start from it (`ZTheta.pos`), so a fine enclosure spares the
bisections of values very close to zero. `α` is `R`'s (`refine_α`). -/
theorem Root.refine_ok (R : Root) {D : ℕ} {Xl Xh : ℤ}
    (h : fineCheck R.N R.E R.A R.B D Xl Xh = true) :
    (coefCheck R.m R.c R.N && coarseCheck R.lo R.hi R.c R.N R.E R.A R.B R.Yh R.fuel &&
      fineCheck R.N R.E R.A R.B D Xl Xh) = true := by
  have h0 := R.ok
  simp only [Bool.and_eq_true] at h0 ⊢
  exact ⟨h0.1, h⟩

def Root.refine (R : Root) (D : ℕ) (Xl Xh : ℤ) (h : fineCheck R.N R.E R.A R.B D Xl Xh = true) :
    Root :=
  { R with D := D, Xl := Xl, Xh := Xh, ok := refine_ok R h }

theorem Root.refine_α (R : Root) (D : ℕ) (Xl Xh : ℤ)
    (h : fineCheck R.N R.E R.A R.B D Xl Xh = true) : (R.refine D Xl Xh h).α = R.α := rfl

/-! ### Quadratic extensions of exact values -/

/-- `a + b √d` with `a`, `b` exact values of `κ`; the value takes the positive square root. -/
structure QSqrt (κ : Type) (d : ℕ) where
  /-- The part in `κ`. -/
  a : κ
  /-- The coefficient of `√d`. -/
  b : κ

namespace QSqrt

open Exact

variable {κ : Type} [Add κ] [Sub κ] [Mul κ] [Exact κ] {d : ℕ}

instance : Add (QSqrt κ d) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub (QSqrt κ d) := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (QSqrt κ d) :=
  ⟨fun x y ↦ ⟨x.a * y.a + ofInt d * (x.b * y.b), x.a * y.b + x.b * y.a⟩⟩

/-- The value `a + b √d`. -/
noncomputable def re (x : QSqrt κ d) : ℝ :=
  Exact.re x.a + Exact.re x.b * √(d : ℝ)

theorem sqrt_mul_self' : √(d : ℝ) * √(d : ℝ) = d :=
  Real.mul_self_sqrt (Nat.cast_nonneg d)

/-- `a² - d b²`. -/
def nrm (x : QSqrt κ d) : κ := x.a * x.a - ofInt d * (x.b * x.b)

/-- `d b² - a²`. -/
def nrm' (x : QSqrt κ d) : κ := ofInt d * (x.b * x.b) - x.a * x.a

theorem re_nrm (x : QSqrt κ d) :
    Exact.re (nrm x) = Exact.re x.a ^ 2 - (Exact.re x.b * √(d : ℝ)) ^ 2 := by
  rw [nrm, Exact.re_sub, Exact.re_mul, Exact.re_mul, Exact.re_mul, Exact.re_ofInt, mul_pow,
    sq (√(d : ℝ)), sqrt_mul_self']
  push_cast
  ring

theorem re_nrm' (x : QSqrt κ d) :
    Exact.re (nrm' x) = (Exact.re x.b * √(d : ℝ)) ^ 2 - Exact.re x.a ^ 2 := by
  rw [nrm', Exact.re_sub, Exact.re_mul, Exact.re_mul, Exact.re_mul, Exact.re_ofInt, mul_pow,
    sq (√(d : ℝ)), sqrt_mul_self']
  push_cast
  ring

/-- The enclosure: `a`'s, plus `b`'s times that of `√d` (`ZSqrt`'s). -/
def ball (x : QSqrt κ d) : Ball :=
  Exact.ball x.a + Exact.ball x.b * Exact.ball (⟨0, 1⟩ : ZSqrt d)

theorem ball_sound (x : QSqrt κ d) : (ball x).Encl (re x) := by
  have h := Ball.encl_add (Exact.ball_sound x.a)
    (Ball.encl_mul (Exact.ball_sound x.b) (Exact.ball_sound (⟨0, 1⟩ : ZSqrt d)))
  rw [ZSqrt.re_mk] at h
  unfold ball re
  simpa using h

/-- `0 < a + b √d`: by the enclosure, else by the signs of `a`, `b` and `a² - d b²`. -/
def pos (x : QSqrt κ d) : Bool :=
  (ball x).isPos || (Exact.pos x.a && Exact.nonneg x.b) || (Exact.pos x.a && Exact.pos (nrm x)) ||
    (Exact.pos x.b && Exact.pos (nrm' x))

/-- `0 ≤ a + b √d`: by the enclosure, else by the signs of `a`, `b` and `a² - d b²`. -/
def nonneg (x : QSqrt κ d) : Bool :=
  (ball x).isNonneg || (Exact.nonneg x.a && Exact.nonneg x.b) ||
    (Exact.nonneg x.a && Exact.nonneg (nrm x)) || (Exact.nonneg x.b && Exact.nonneg (nrm' x))

theorem sqrt_nonneg' : (0 : ℝ) ≤ √(d : ℝ) := Real.sqrt_nonneg _

theorem pos_sound (x : QSqrt κ d) (h : pos x = true) : 0 < re x := by
  simp only [pos, Bool.or_eq_true, Bool.and_eq_true] at h
  have hs := sqrt_nonneg' (d := d)
  rcases h with ((h | ⟨ha, hb⟩) | ⟨ha, hn⟩) | ⟨hb, hn⟩
  · exact Ball.pos_sound (ball_sound x) h
  · have ha := Exact.pos_sound _ ha
    have hb := Exact.nonneg_sound _ hb
    unfold re
    nlinarith [mul_nonneg hb hs]
  · have ha := Exact.pos_sound _ ha
    have hn := Exact.pos_sound _ hn
    rw [re_nrm] at hn
    unfold re
    set y := Exact.re x.b * √(d : ℝ)
    by_contra hc
    nlinarith
  · have hb := Exact.pos_sound _ hb
    have hn := Exact.pos_sound _ hn
    rw [re_nrm'] at hn
    unfold re
    set y := Exact.re x.b * √(d : ℝ)
    have hy : 0 ≤ y := mul_nonneg hb.le hs
    by_contra hc
    nlinarith

theorem nonneg_sound (x : QSqrt κ d) (h : nonneg x = true) : 0 ≤ re x := by
  simp only [nonneg, Bool.or_eq_true, Bool.and_eq_true] at h
  have hs := sqrt_nonneg' (d := d)
  rcases h with ((h | ⟨ha, hb⟩) | ⟨ha, hn⟩) | ⟨hb, hn⟩
  · exact Ball.nonneg_sound (ball_sound x) h
  · have ha := Exact.nonneg_sound _ ha
    have hb := Exact.nonneg_sound _ hb
    unfold re
    nlinarith [mul_nonneg hb hs]
  · have ha := Exact.nonneg_sound _ ha
    have hn := Exact.nonneg_sound _ hn
    rw [re_nrm] at hn
    unfold re
    set y := Exact.re x.b * √(d : ℝ)
    by_contra hc
    nlinarith
  · have hb := Exact.nonneg_sound _ hb
    have hn := Exact.nonneg_sound _ hn
    rw [re_nrm'] at hn
    unfold re
    set y := Exact.re x.b * √(d : ℝ)
    have hy : 0 ≤ y := mul_nonneg hb hs
    by_contra hc
    nlinarith

instance : Exact (QSqrt κ d) where
  ofInt n := ⟨ofInt n, ofInt 0⟩
  reE x := Erased.mk (re x)
  pos := pos
  nonneg := nonneg
  isZero x := Exact.isZero x.a && Exact.isZero x.b
  ball := ball
  reE_add x y := by
    simp only [Erased.out_mk]
    change Exact.re (x.a + y.a) + Exact.re (x.b + y.b) * _ = _
    rw [Exact.re_add, Exact.re_add, re, re]
    ring
  reE_sub x y := by
    simp only [Erased.out_mk]
    change Exact.re (x.a - y.a) + Exact.re (x.b - y.b) * _ = _
    rw [Exact.re_sub, Exact.re_sub, re, re]
    ring
  reE_mul x y := by
    simp only [Erased.out_mk]
    change Exact.re (x.a * y.a + ofInt d * (x.b * y.b)) + Exact.re (x.a * y.b + x.b * y.a) * _ = _
    rw [Exact.re_add, Exact.re_add, Exact.re_mul, Exact.re_mul, Exact.re_mul, Exact.re_mul,
      Exact.re_mul, Exact.re_ofInt, re, re]
    push_cast
    linear_combination (-(Exact.re x.b * Exact.re y.b)) * sqrt_mul_self' (d := d)
  reE_ofInt n := by
    simp only [Erased.out_mk]
    change Exact.re (ofInt n : κ) + Exact.re (ofInt 0 : κ) * _ = _
    rw [Exact.re_ofInt, Exact.re_ofInt]
    simp
  pos_sound' x h := by rw [Erased.out_mk]; exact pos_sound x h
  nonneg_sound' x h := by rw [Erased.out_mk]; exact nonneg_sound x h
  isZero_sound' x h := by
    simp only [Bool.and_eq_true] at h
    rw [Erased.out_mk, re, Exact.isZero_sound _ h.1, Exact.isZero_sound _ h.2]
    ring
  ball_sound' x := by rw [Erased.out_mk]; exact ball_sound x

theorem re_eq (x : QSqrt κ d) : Exact.re x = re x :=
  Erased.out_mk _

end QSqrt

namespace FieldPoint

open Exact RationalPolynomial

variable {κ : Type} [Add κ] [Sub κ] [Mul κ] [Exact κ]

/-! ### Values -/

/-- `a ^ e`. -/
def pow (a : κ) : ℕ → κ
  | 0 => ofInt 1
  | e + 1 => pow a e * a

theorem re_pow (a : κ) : ∀ e, re (pow a e) = re a ^ e
  | 0 => by simp [pow, re_ofInt]
  | e + 1 => by rw [pow, re_mul, re_pow a e, pow_succ]

/-- Coordinate `i`: its numerator and whether it is over `δ` (`0` beyond the list). -/
def coord (A : List (κ × Bool)) (i : ℕ) : κ × Bool := A.getD i (ofInt 0, false)

/-- The degree of the powers `m` in the coordinates over `δ`. -/
def ddeg (A : List (κ × Bool)) (m : List (ℕ × ℕ)) : ℕ :=
  (m.map fun v ↦ if (coord A v.1).2 then v.2 else 0).sum

/-- `∏ aᵢ ^ eᵢ` over the powers `m`. -/
def mval (A : List (κ × Bool)) : List (ℕ × ℕ) → κ
  | [] => ofInt 1
  | v :: m => pow (coord A v.1).1 v.2 * mval A m

/-- The denominator of a coordinate: `δ`, or `1`. -/
def dval (δ : κ) (c : κ × Bool) : κ := if c.2 then δ else ofInt 1

/-- The point: `x i = aᵢ / dᵢ`. -/
noncomputable def pt (δ : κ) (A : List (κ × Bool)) (i : ℕ) : ℝ :=
  re (coord A i).1 / re (dval δ (coord A i))

theorem re_dval_pow (δ : κ) (c : κ × Bool) (e : ℕ) :
    re (dval δ c) ^ e = re δ ^ (if c.2 then e else 0) := by
  unfold dval
  split <;> simp [re_ofInt]

theorem re_dval_ne_zero {δ : κ} (hδ : re δ ≠ 0) (c : κ × Bool) : re (dval δ c) ≠ 0 := by
  unfold dval
  split <;> simp [re_ofInt, hδ]

theorem mval_re {δ : κ} (A : List (κ × Bool)) (hδ : re δ ≠ 0) :
    ∀ m, re (mval A m) = monomial (pt δ A) m * re δ ^ ddeg A m
  | [] => by simp [mval, re_ofInt, monomial_nil, ddeg]
  | v :: m => by
    have ih := mval_re A hδ m
    have hc : re (coord A v.1).1 ^ v.2 =
        pt δ A v.1 ^ v.2 * re δ ^ (if (coord A v.1).2 then v.2 else 0) := by
      rw [pt, div_pow, ← re_dval_pow δ, div_mul_cancel₀ _ (pow_ne_zero _ (re_dval_ne_zero hδ _))]
    simp only [ddeg] at ih ⊢
    rw [mval, re_mul, re_pow, ih, monomial_cons, List.map_cons, List.sum_cons, pow_add, hc]
    ring

/-! ### Integer polynomials, homogenised -/

/-- Integer terms `(c, m)`, each standing for `c ∏ x i ^ e`. -/
abbrev IntTerms := List (ℤ × List (ℕ × ℕ))

/-- The value of integer terms. -/
noncomputable def ieval (P : IntTerms) (x : ℕ → ℝ) : ℝ :=
  (P.map fun t ↦ (t.1 : ℝ) * monomial x t.2).sum

/-- The largest degree of the terms in the coordinates over `δ`. -/
def maxDeg (A : List (κ × Bool)) (P : IntTerms) : ℕ := P.foldr (fun t d ↦ max (ddeg A t.2) d) 0

theorem le_maxDeg (A : List (κ × Bool)) : ∀ (P : IntTerms), ∀ t ∈ P, ddeg A t.2 ≤ maxDeg A P
  | [], _, h => absurd h List.not_mem_nil
  | s :: P, t, h => by
    simp only [maxDeg, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxDeg A P t h).trans (le_max_right _ _)

/-- The powers `δ ^ 0, …, δ ^ E`, computed once per equation. -/
def dpows (δ : κ) (E : ℕ) : List κ := (List.range (E + 1)).map (pow δ)

theorem re_dpows (δ : κ) {E k : ℕ} (hk : k ≤ E) : re ((dpows δ E).getD k (ofInt 1)) = re δ ^ k := by
  rw [dpows, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    re_pow]

/-- `∑ c (∏ aᵢ ^ eᵢ) δ ^ (E - deg)` with `δ`'s powers `ds`: `δ ^ E` times the terms at the point
(`hval_re`). -/
def hval (ds : List κ) (A : List (κ × Bool)) (E : ℕ) : IntTerms → κ
  | [] => ofInt 0
  | t :: P => ofInt t.1 * mval A t.2 * ds.getD (E - ddeg A t.2) (ofInt 1) + hval ds A E P

theorem hval_re {δ : κ} (A : List (κ × Bool)) (hδ : re δ ≠ 0) (E : ℕ) :
    ∀ P : IntTerms, (∀ t ∈ P, ddeg A t.2 ≤ E) →
      re (hval (dpows δ E) A E P) = re δ ^ E * ieval P (pt δ A)
  | [], _ => by simp [hval, ieval, re_ofInt]
  | t :: P, h => by
    have ht := h t List.mem_cons_self
    have ih := hval_re A hδ E P fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    have hE : re δ ^ E = re δ ^ ddeg A t.2 * re δ ^ (E - ddeg A t.2) := by
      rw [← pow_add]; congr 1; omega
    rw [hval, re_add, re_mul, re_mul, re_ofInt, mval_re A hδ, re_dpows δ (Nat.sub_le _ _), ih]
    simp only [ieval, List.map_cons, List.sum_cons]
    rw [hE]
    ring

/-! ### From rational coefficients -/

/-- The common denominator of the coefficients. -/
def denL (p : RationalPolynomial) : ℕ := p.foldr (fun t d ↦ Nat.lcm t.1.den d) 1

/-- Each coefficient times `L` is an integer. -/
def intOk (L : ℤ) (p : RationalPolynomial) : Bool :=
  p.all fun t : ℚ × List (ℕ × ℕ) ↦ (t.1 * (L : ℚ)).den == 1

/-- `L p` as integer terms. -/
def toInt (L : ℤ) (p : RationalPolynomial) : IntTerms :=
  p.map fun t : ℚ × List (ℕ × ℕ) ↦ ((t.1 * (L : ℚ)).num, t.2)

theorem ieval_toInt {L : ℤ} (x : ℕ → ℝ) :
    ∀ p : RationalPolynomial, intOk L p = true → ieval (toInt L p) x = L * p.eval x
  | [], _ => by simp [ieval, toInt]
  | t :: p, h => by
    simp only [intOk, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := ieval_toInt x p (by simpa [intOk] using h.2)
    have hc : (((t.1 * (L : ℚ)).num : ℤ) : ℝ) = (t.1 : ℝ) * L := by
      have := Rat.coe_int_num_of_den_eq_one h.1
      have h' : (((t.1 * (L : ℚ)).num : ℚ) : ℝ) = ((t.1 * (L : ℚ) : ℚ) : ℝ) := by rw [this]
      push_cast at h'
      exact h'
    simp only [toInt, List.map_cons, ieval, List.sum_cons] at ih ⊢
    rw [ih, hc, eval_cons]
    ring

theorem eval_append (p q : RationalPolynomial) (x : ℕ → ℝ) :
    (p ++ q).eval x = p.eval x + q.eval x := by
  simp [RationalPolynomial.eval, List.map_append, List.sum_append]

/-! ### Equations and intervals -/

/-- The equation `e.1 = e.2` holds at the point (`eqOk_sound`). -/
def eqOk (δ : κ) (A : List (κ × Bool)) (e : RationalPolynomial × RationalPolynomial) : Bool :=
  let d := e.1 ++ neg e.2
  let L : ℤ := denL d
  let P := toInt L d
  let E := maxDeg A P
  L != 0 && intOk L d && isZero (hval (dpows δ E) A E P)

theorem eqOk_sound {δ : κ} {A : List (κ × Bool)} (hδ : re δ ≠ 0)
    {e : RationalPolynomial × RationalPolynomial} (h : eqOk δ A e = true) :
    e.1.eval (pt δ A) = e.2.eval (pt δ A) := by
  simp only [eqOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hL, hi⟩, hz⟩ := h
  have h0 := isZero_sound _ hz
  rw [hval_re A hδ _ _ (le_maxDeg _ _), ieval_toInt _ _ hi, eval_append, eval_neg] at h0
  have hL' : ((denL (e.1 ++ neg e.2) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hL
  have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hδ)
  have := (mul_eq_zero.mp this).resolve_left hL'
  linarith

/-- `lo ≤ a / d ≤ hi` for `d > 0` (`ivOk_sound`). -/
def ivOk (d a : κ) (I : ℚ × ℚ) : Bool :=
  nonneg (ofInt I.1.den * a - ofInt I.1.num * d) && nonneg (ofInt I.2.num * d - ofInt I.2.den * a)

theorem ivOk_sound {d a : κ} (hd : 0 < re d) {I : ℚ × ℚ} (h : ivOk d a I = true) :
    (I.1 : ℝ) ≤ re a / re d ∧ re a / re d ≤ (I.2 : ℝ) := by
  simp only [ivOk, Bool.and_eq_true] at h
  have h1 := nonneg_sound _ h.1
  have h2 := nonneg_sound _ h.2
  simp only [re_sub, re_mul, re_ofInt] at h1 h2
  have hd1 : (0 : ℝ) < I.1.den := by exact_mod_cast I.1.pos
  have hd2 : (0 : ℝ) < I.2.den := by exact_mod_cast I.2.pos
  have e1 : (I.1 : ℝ) = I.1.num / I.1.den := Rat.cast_def I.1
  have e2 : (I.2 : ℝ) = I.2.num / I.2.den := Rat.cast_def I.2
  push_cast at h1 h2
  constructor
  · rw [e1, div_le_div_iff₀ hd1 hd]
    linarith
  · rw [e2, div_le_div_iff₀ hd hd2]
    linarith

theorem re_dval_pos {δ : κ} (hδ : 0 < re δ) (c : κ × Bool) : 0 < re (dval δ c) := by
  unfold dval
  split <;> simp [re_ofInt, hδ]

/-! ### Shared dense parts

An equation's terms mostly differ in their factors that are values of the field (vertices: integers
and multiples of `α`, cheap to multiply), while their factors over `δ` (the unknowns, dense) repeat.
So the check computes each distinct part over `δ`, with its power of `δ`, once (`table`) and each term
as an integer times that value times its cheap factors (`hvalT`). -/

/-- The factors of a monomial over `δ`. -/
def dpart (A : List (κ × Bool)) (m : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  m.filter fun v ↦ (coord A v.1).2

/-- The factors of a monomial that are values. -/
def spart (A : List (κ × Bool)) (m : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  m.filter fun v ↦ !(coord A v.1).2

theorem monomial_split (A : List (κ × Bool)) (x : ℕ → ℝ) :
    ∀ m, monomial x (dpart A m) * monomial x (spart A m) = monomial x m
  | [] => by simp [dpart, spart, monomial_nil]
  | v :: m => by
    have ih := monomial_split A x m
    simp only [dpart, spart] at ih ⊢
    cases h : (coord A v.1).2 <;>
      simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, ite_true, ite_false, monomial_cons,
        Bool.false_eq_true] <;> rw [← ih] <;> ring

theorem ddeg_dpart (A : List (κ × Bool)) : ∀ m, ddeg A (dpart A m) = ddeg A m
  | [] => rfl
  | v :: m => by
    have ih := ddeg_dpart A m
    simp only [dpart, ddeg] at ih ⊢
    cases h : (coord A v.1).2 <;> simp [h, ih]

theorem ddeg_spart (A : List (κ × Bool)) : ∀ m, ddeg A (spart A m) = 0
  | [] => rfl
  | v :: m => by
    have ih := ddeg_spart A m
    simp only [spart, ddeg] at ih ⊢
    cases h : (coord A v.1).2 <;> simp [h, ih]

/-- The value of a part over `δ` times `δ ^ j`, from the powers `ds`. -/
def dval' (ds : List κ) (A : List (κ × Bool)) (k : List (ℕ × ℕ) × ℕ) : κ :=
  mval A k.1 * ds.getD k.2 (ofInt 1)

/-- The table of the parts `keys` with their values (`dval'`). -/
def table (ds : List κ) (A : List (κ × Bool)) (keys : List (List (ℕ × ℕ) × ℕ)) :
    List ((List (ℕ × ℕ) × ℕ) × κ) :=
  keys.map fun k ↦ (k, dval' ds A k)

/-- The value of `k` in the table `T`, else computed. -/
def look (ds : List κ) (A : List (κ × Bool)) (k : List (ℕ × ℕ) × ℕ) :
    List ((List (ℕ × ℕ) × ℕ) × κ) → κ
  | [] => dval' ds A k
  | (k', v) :: T => if k' == k then v else look ds A k T

theorem look_table (ds : List κ) (A : List (κ × Bool)) (k : List (ℕ × ℕ) × ℕ) :
    ∀ keys, look ds A k (table ds A keys) = dval' ds A k
  | [] => rfl
  | k' :: keys => by
    simp only [table, List.map_cons, look]
    split
    · next h => rw [beq_iff_eq.mp h]
    · exact look_table ds A k keys

/-- The parts of the terms of `P` homogenised to degree `E`. -/
def keysOf (A : List (κ × Bool)) (E : ℕ) (P : IntTerms) : List (List (ℕ × ℕ) × ℕ) :=
  P.map fun t ↦ (dpart A t.2, E - ddeg A t.2)

/-- `∑ c (∏ aᵢ ^ eᵢ) δ ^ (E - deg)` like `hval`, each part over `δ` from the table `T`. -/
def hvalT (ds : List κ) (A : List (κ × Bool)) (E : ℕ) (T : List ((List (ℕ × ℕ) × ℕ) × κ)) :
    IntTerms → κ
  | [] => ofInt 0
  | t :: P => ofInt t.1 * look ds A (dpart A t.2, E - ddeg A t.2) T * mval A (spart A t.2) +
      hvalT ds A E T P

theorem hvalT_re {δ : κ} (A : List (κ × Bool)) (hδ : re δ ≠ 0) {E F : ℕ} (hEF : E ≤ F)
    (keys : List (List (ℕ × ℕ) × ℕ)) :
    ∀ P : IntTerms, (∀ t ∈ P, ddeg A t.2 ≤ E) →
      re (hvalT (dpows δ F) A E (table (dpows δ F) A keys) P) = re δ ^ E * ieval P (pt δ A)
  | [], _ => by simp [hvalT, ieval, re_ofInt]
  | t :: P, h => by
    have ht := h t List.mem_cons_self
    have ih := hvalT_re A hδ hEF keys P fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    have hE : re δ ^ E = re δ ^ ddeg A t.2 * re δ ^ (E - ddeg A t.2) := by
      rw [← pow_add]; congr 1; omega
    have hm := monomial_split A (pt δ A) t.2
    rw [hvalT, re_add, re_mul, re_mul, re_ofInt, look_table, dval', re_mul,
      re_dpows δ (by omega : E - ddeg A t.2 ≤ F), mval_re A hδ, mval_re A hδ, ddeg_dpart,
      ddeg_spart, ih]
    simp only [ieval, List.map_cons, List.sum_cons]
    rw [hE, ← hm]
    ring

/-- The equation `e.1 = e.2` holds at the point (`eqOkT_sound`), its parts over `δ` from `T`, the
powers of `δ` up to `F`. -/
def eqOkT (A : List (κ × Bool)) (ds : List κ) (F : ℕ)
    (T : List ((List (ℕ × ℕ) × ℕ) × κ)) (e : RationalPolynomial × RationalPolynomial) : Bool :=
  let d := e.1 ++ neg e.2
  let L : ℤ := denL d
  let P := toInt L d
  let E := maxDeg A P
  L != 0 && intOk L d && decide (E ≤ F) && isZero (hvalT ds A E T P)

theorem eqOkT_sound {δ : κ} {A : List (κ × Bool)} (hδ : re δ ≠ 0) {F : ℕ}
    {keys : List (List (ℕ × ℕ) × ℕ)} {e : RationalPolynomial × RationalPolynomial}
    (h : eqOkT A (dpows δ F) F (table (dpows δ F) A keys) e = true) :
    e.1.eval (pt δ A) = e.2.eval (pt δ A) := by
  simp only [eqOkT, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hi⟩, hEF⟩, hz⟩ := h
  have h0 := isZero_sound _ hz
  rw [hvalT_re A hδ hEF keys _ (le_maxDeg _ _), ieval_toInt _ _ hi, eval_append, eval_neg] at h0
  have hL' : ((denL (e.1 ++ neg e.2) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hL
  have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hδ)
  have := (mul_eq_zero.mp this).resolve_left hL'
  linarith

/-! ### Roots -/

/-- The difference of an equation's sides as integer terms (`eqOkT`'s). -/
def eqTerms (e : RationalPolynomial × RationalPolynomial) : IntTerms :=
  toInt (denL (e.1 ++ neg e.2)) (e.1 ++ neg e.2)

/-- The highest degree over `δ` of the system's equations, and the parts of all their terms. -/
def sysDeg (A : List (κ × Bool)) (S : PolynomialSystem) : ℕ :=
  S.eqs.foldr (fun e m ↦ max (maxDeg A (eqTerms e)) m) 0

/-- The distinct parts over `δ` of all the system's terms, each with its power of `δ`. -/
def sysKeys (A : List (κ × Bool)) (S : PolynomialSystem) : List (List (ℕ × ℕ) × ℕ) :=
  (S.eqs.flatMap fun e ↦ keysOf A (maxDeg A (eqTerms e)) (eqTerms e)).eraseDups

/-- **The check of an exact root**: `δ > 0`, every interval of the box holds the point's
coordinate, and every equation holds there; each distinct part over `δ` of the terms is computed
once (`table`). -/
def pointOk (S : PolynomialSystem) (δ : κ) (A : List (κ × Bool)) : Bool :=
  let F := sysDeg A S
  let ds := dpows δ F
  let T := table ds A (sysKeys A S)
  pos δ && (List.range S.box.length).all (fun i ↦
      ivOk (dval δ (coord A i)) (coord A i).1 (S.box.getD i (0, 0))) &&
    S.eqs.all (eqOkT A ds F T)

theorem solves_of_pointOk {S : PolynomialSystem} {δ : κ} {A : List (κ × Bool)}
    (h : pointOk S δ A = true) : S.Solves (pt δ A) := by
  simp only [pointOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hb⟩, he⟩ := h
  have hδ := pos_sound _ hp
  exact ⟨fun i hi ↦ ivOk_sound (re_dval_pos hδ _) (hb i hi),
    fun e he' ↦ eqOkT_sound hδ.ne' (he e he')⟩

/-- **The point's scale**: if every system of `Ss` has exactly one root, at the scale `N`, and the
point solves one of them, its first coordinate is `N`. -/
theorem scale_eq_of_pointOk {Ss : List PolynomialSystem} {N : ℝ}
    (hN : PolynomialSystem.IsRootEq Ss N) {S : PolynomialSystem} (hS : S ∈ Ss) {δ : κ}
    {A : List (κ × Bool)} (h : pointOk S δ A = true) : pt δ A 0 = N := by
  have hs : pt δ A 0 ∈ PolynomialSystem.scales [S] :=
    ⟨S, List.mem_singleton_self _, _, solves_of_pointOk h, rfl⟩
  rw [(hN.2 S hS).2] at hs
  exact hs

/-- **A checked exact root fixes the scale**: a system with exactly one root that the point
`((a, δ) :: A)` solves has the one scale `a / δ`. -/
theorem scales_of_pointOk {S : PolynomialSystem} (h1 : S.HasUniqueRoot) {δ a : κ} {A : List (κ × Bool)}
    (h : pointOk S δ ((a, true) :: A) = true) : PolynomialSystem.scales [S] = {re a / re δ} := by
  obtain ⟨v, hv⟩ := h1.scales_eq
  have hm : pt δ ((a, true) :: A) 0 ∈ PolynomialSystem.scales [S] :=
    ⟨S, List.mem_singleton_self _, _, solves_of_pointOk h, rfl⟩
  have e : pt δ ((a, true) :: A) 0 = re a / re δ := by simp [pt, coord, dval]
  rw [hv, e] at hm
  rw [hv, Set.mem_singleton_iff.mp hm]

theorem polyEval_cons (c : ℚ) (f : List ℚ) (x : ℝ) :
    polyEval (c :: f) x = c + x * polyEval f x := by
  simp only [polyEval, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero, pow_zero, mul_one, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Horner's scheme, homogenised with `δ`: for `f` of length `n`, `∑ fᵢ xⁱ δ^(n-1-i)` and `δ ^ n`
(`hornerQ_re`); `2 n` products. Coefficients are read as integers (`uniOk` checks them). -/
def hornerQ (δ x : κ) : List ℚ → κ × κ
  | [] => (ofInt 0, ofInt 1)
  | c :: f => let r := hornerQ δ x f; (ofInt c.num * r.2 + x * r.1, r.2 * δ)

theorem hornerQ_snd (δ x : κ) : ∀ f : List ℚ, re (hornerQ δ x f).2 = re δ ^ f.length
  | [] => by simp [hornerQ, re_ofInt]
  | c :: f => by
    simp only [hornerQ]
    rw [re_mul, hornerQ_snd δ x f, List.length_cons, pow_succ]

theorem hornerQ_re {δ x : κ} (hδ : re δ ≠ 0) :
    ∀ f : List ℚ, f.all (fun c : ℚ ↦ c.den == 1) = true →
      re (hornerQ δ x f).1 * re δ = re δ ^ f.length * polyEval f (re x / re δ)
  | [], _ => by simp [hornerQ, re_ofInt, polyEval]
  | c :: f, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := hornerQ_re (x := x) hδ f h.2
    have hc : ((c.num : ℤ) : ℝ) = (c : ℝ) := by
      have := Rat.coe_int_num_of_den_eq_one h.1
      have h' : ((c.num : ℚ) : ℝ) = ((c : ℚ) : ℝ) := by rw [this]
      push_cast at h'
      exact h'
    simp only [hornerQ]
    rw [re_add, re_mul, re_mul, re_ofInt, hornerQ_snd, hc, polyEval_cons, List.length_cons]
    set y := re x / re δ with hy
    have hxy : re x = y * re δ := by rw [hy, div_mul_cancel₀ _ hδ]
    rw [hxy, pow_succ]
    linear_combination (y * re δ) * ih

/-- The polynomial `f` in one variable, with integer coefficients, vanishes at the point's first
coordinate (`uniOk_sound`): Horner's scheme homogenised with its denominator gives `0`. -/
def uniOk (δ : κ) (A : List (κ × Bool)) (f : List ℚ) : Bool :=
  pos δ && f.all (fun c : ℚ ↦ c.den == 1) &&
    isZero (hornerQ (dval δ (coord A 0)) (coord A 0).1 f).1

theorem uniOk_sound {δ : κ} {A : List (κ × Bool)} {f : List ℚ} (h : uniOk δ A f = true) :
    polyEval f (pt δ A 0) = 0 := by
  simp only [uniOk, Bool.and_eq_true] at h
  obtain ⟨⟨hp, hf⟩, hz⟩ := h
  have hd := (re_dval_pos (pos_sound _ hp) (coord A 0)).ne'
  have := hornerQ_re (x := (coord A 0).1) hd f hf
  rw [isZero_sound _ hz, zero_mul] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hd)

/-- **A root of `f`**: if every system of `Ss` has exactly one root, at the scale `N`, and an exact
point solves one of them with `f(x 0) = 0`, then `f(N) = 0`. -/
theorem polyEval_eq_zero_of_uniOk {Ss : List PolynomialSystem} {N : ℝ}
    (hN : PolynomialSystem.IsRootEq Ss N) {S : PolynomialSystem} (hS : S ∈ Ss) {δ : κ}
    {A : List (κ × Bool)} (h : pointOk S δ A = true) {f : List ℚ} (hf : uniOk δ A f = true) :
    polyEval f N = 0 := by
  rw [← scale_eq_of_pointOk hN hS h]
  exact uniOk_sound hf

end FieldPoint

end Nieuwland.Check
