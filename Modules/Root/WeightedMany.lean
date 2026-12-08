import Modules.Root.Weighted

/-!
# Several roots, each touch leaf with its own weights of `c`

`Modules/Root/Assembly.lean` assembles several roots whose touch leaves have no weights
(`certOk`, `nieuwland_eq_of_certOk`), and `Modules/Root/Weighted.lean` one root whose leaf has
them (`certOkW`, `nieuwland_eq_of_certOkW_one`). Here: several roots, root `i` checked by
`RootRec.okW` with its own list `cwᵢ` (`[]` for a leaf without weights, whose checks are then the
plain ones). The Nieuwland number is again the largest of the roots' scales (`topScale`), each
root's scale the scale coordinate of the only zero of its system in its box. The proofs are those
of `Assembly.lean` with `RootRec.factsW` for `RootRec.facts`.

A separate module, so that no module of the library changes (the solids built before it keep
their compiled modules). First used by the 5-vertex optimum (`other/lowest-nu-triangular-bipyramid`,
2026-12-06): four roots, one of whose leaves has weights.
-/

set_option linter.style.longLine false

open Nieuwland.Check

namespace Nieuwland.Root

section Assembly

variable {κ : Type} [Add κ] [Sub κ] [Mul κ] [ExactBasis κ] [RootBasis κ]

/-- The checks of a certificate's root records, each touch leaf with its own weights of `c`: every
root's (`RootRec.okW` with its list), and the far field's scale `θ` at most the first root's. -/
def certOkWs (pts : List (V3 κ)) (θ : Scale κ) (R : RootRec) (cw : List ℤ)
    (Rs : List (RootRec × List ℤ)) : Bool :=
  ((R, cw) :: Rs).all (fun r ↦ r.1.okW pts r.2) &&
    scaleLe θ (R.sys pts).n (R.kraw pts).zballs (nx R.cen)

theorem okW_of_certOkWs {pts : List (V3 κ)} {θ : Scale κ} {R : RootRec} {cw : List ℤ}
    {Rs : List (RootRec × List ℤ)} (hok : certOkWs pts θ R cw Rs = true)
    {r : RootRec × List ℤ} (h : r ∈ (R, cw) :: Rs) : r.1.okW pts r.2 = true := by
  simp only [certOkWs, Bool.and_eq_true] at hok
  exact List.all_eq_true.mp hok.1 r h

/-- Every root of a checked certificate passes its checks with its weights. -/
theorem exists_okW_of_certOkWs {pts : List (V3 κ)} {θ : Scale κ} {R : RootRec} {cw : List ℤ}
    {Rs : List (RootRec × List ℤ)} (hok : certOkWs pts θ R cw Rs = true) {R' : RootRec}
    (h : R' ∈ R :: Rs.map Prod.fst) : ∃ cw', R'.okW pts cw' = true := by
  rcases List.mem_cons.mp h with h | h
  · rw [h]
    exact ⟨cw, okW_of_certOkWs (r := (R, cw)) hok List.mem_cons_self⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨r.2, okW_of_certOkWs (r := r) hok (List.mem_cons_of_mem _ hr)⟩

/-- The facts of a root of a checked certificate (`RootRec.factsW`). -/
theorem factsWs {pts : List (V3 κ)} {θ : Scale κ} {R : RootRec} {cw : List ℤ}
    {Rs : List (RootRec × List ℤ)} (hok : certOkWs pts θ R cw Rs = true)
    (hdim : (Polyhedron.ofPoints pts).FullDim) {R' : RootRec} (h : R' ∈ R :: Rs.map Prod.fst) :
    (∃ y, (R'.kraw pts).IsZero (basisPar κ) y ∧
      R'.scale pts = (R'.kraw pts).env (basisPar κ) y (nx R'.cen)) ∧
    0 ≤ R'.scale pts ∧ R'.scale pts ≤ (Polyhedron.ofPoints pts).nieuwland ∧
    (Polyhedron.ofPoints pts).NoFitRot R'.L.B.poses
      (R'.scale pts • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (Kraw.zball (R'.kraw pts).zballs (nx R'.cen)).Encl (R'.scale pts) :=
  RootRec.factsW (exists_okW_of_certOkWs hok h).choose_spec hdim

/-- The zero of a root of a checked certificate, and its scale (`exists_scale` with weights). -/
theorem exists_scaleWs {pts : List (V3 κ)} {θ : Scale κ} {R : RootRec} {cw : List ℤ}
    {Rs : List (RootRec × List ℤ)} {i j k l : ℕ} (hspan : spanOk pts i j k l = true)
    (hok : certOkWs pts θ R cw Rs = true) {R' : RootRec} (h : R' ∈ R :: Rs.map Prod.fst) :
    ∃ y, (R'.kraw pts).IsZero (basisPar κ) y ∧
      R'.scale pts = (R'.kraw pts).env (basisPar κ) y (nx R'.cen) :=
  (factsWs hok (Polyhedron.fullDim_of_spanOk hspan) h).1

/-- **Exact Nieuwland numbers in root form, leaves with weights.** `nieuwland_eq_of_certOk` with
each root's touch leaf checked with its own weights of `c` (`certOkWs`): the Nieuwland number of
`P = a • (polyhedron of pts)` is the largest of the roots' scales. -/
theorem nieuwland_eq_of_certOkWs [Countable κ] {pts : List (V3 κ)} {D : SymmData κ}
    {i j k l : ℕ} (hspan : spanOk pts i j k l = true) {roots : List ChartBox}
    (hroots : unitsIn roots = true) {claims : List ChartBox} {θ : Scale κ} (hθ : θ.ok = true)
    (h : roots.Forall fun B ↦ ∀ p ∈ B.poses, SettledS pts D θ.re p ∨ ∃ C ∈ claims, p ∈ C.poses)
    {P : Polyhedron} {a : ℝ} (hP : P = (Polyhedron.ofPoints pts).smul a) (ha : a ≠ 0)
    {R : RootRec} {cw : List ℤ} {Rs : List (RootRec × List ℤ)}
    (hcl : claims = (R :: Rs.map Prod.fst).map fun R ↦ R.L.B)
    (hok : certOkWs pts θ R cw Rs = true) : P.nieuwland = topScale pts R (Rs.map Prod.fst) := by
  have hdim := Polyhedron.fullDim_of_spanOk hspan
  have hle : θ.re ≤ topScale pts R (Rs.map Prod.fst) := by
    obtain ⟨⟨y, hy, hs⟩, -⟩ := factsWs hok hdim (R' := R) List.mem_cons_self
    have hsc : scaleLe θ (R.sys pts).n (R.kraw pts).zballs (nx R.cen) = true := by
      simp only [certOkWs, Bool.and_eq_true] at hok
      exact hok.2
    have h1 := RootRec.scale_le
      (RootRec.parCheck_of_okW (okW_of_certOkWs (r := (R, cw)) hok List.mem_cons_self)) hsc hy.1.1 hy.1.2
    rw [← hs] at h1
    exact h1.trans (le_topScale pts R _ List.mem_cons_self)
  have hlo : topScale pts R (Rs.map Prod.fst) ≤ P.nieuwland := by
    obtain ⟨R', hR', hR⟩ := topScale_mem pts R (Rs.map Prod.fst)
    rw [hP, Polyhedron.nieuwland_smul ha, hR]
    exact (factsWs hok hdim hR').2.2.1
  refine Polyhedron.nieuwland_eq_of_claims hspan hroots (Scale.re_nonneg_of_ok hθ) hle h ?_ hP ha
    hlo
  intro C hC
  rw [hcl, List.mem_map] at hC
  obtain ⟨R', hR', rfl⟩ := hC
  exact Polyhedron.NoFitRot.smul_of_le (factsWs hok hdim hR').2.2.2.1 (factsWs hok hdim hR').2.1
    (le_topScale pts R _ hR')

/-- **The decimals of a root-form Nieuwland number, leaves with weights**
(`nieuwland_mem_Icc_of_certOk` with `certOkWs`). -/
theorem nieuwland_mem_Icc_of_certOkWs [Countable κ] {pts : List (V3 κ)} {D : SymmData κ}
    {i j k l : ℕ} (hspan : spanOk pts i j k l = true) {roots : List ChartBox}
    (hroots : unitsIn roots = true) {claims : List ChartBox} {θ : Scale κ} (hθ : θ.ok = true)
    (h : roots.Forall fun B ↦ ∀ p ∈ B.poses, SettledS pts D θ.re p ∨ ∃ C ∈ claims, p ∈ C.poses)
    {P : Polyhedron} {a : ℝ} (hP : P = (Polyhedron.ofPoints pts).smul a) (ha : a ≠ 0)
    {R : RootRec} {cw : List ℤ} {Rs : List (RootRec × List ℤ)}
    (hcl : claims = (R :: Rs.map Prod.fst).map fun R ↦ R.L.B)
    (hok : certOkWs pts θ R cw Rs = true) {lo hi : ℤ} {n : ℕ}
    (hin : ballsIn pts (R :: Rs.map Prod.fst) lo hi n = true) :
    P.nieuwland ∈ Set.Icc ((lo : ℝ) / 10 ^ n) ((hi : ℝ) / 10 ^ n) := by
  rw [nieuwland_eq_of_certOkWs hspan hroots hθ h hP ha hcl hok]
  obtain ⟨R', hR', hR⟩ := topScale_mem pts R (Rs.map Prod.fst)
  rw [hR]
  exact mem_Icc_of_ballIn (factsWs hok (Polyhedron.fullDim_of_spanOk hspan) hR').2.2.2.2
    (List.all_eq_true.mp hin R' hR')

end Assembly

end Nieuwland.Root
