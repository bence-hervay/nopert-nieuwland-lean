import Polyhedra.Other.RectifiedRhombicDodecahedron.Proof.Points
import Modules.Check.Leaf.FullDim
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Weak
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Claim0
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root0
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root1
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root2
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root3
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root4
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root5
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root6
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root7
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root8
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root9
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root10
import Polyhedra.Other.RectifiedRhombicDodecahedron.Certificates.Root11

set_option linter.style.longLine false

/-!
# The fixture `other/rectified-rhombic-dodecahedron`: the far field of an exact Nieuwland number

The far field of the scaled certificate `gs://main-69696-data/noperts-results/nieuwland-exact-2026-12-08-other/rectified-rhombic-dodecahedron/exact.jsonl`, exported by `code/lean-export scaled`: the roots cover the twelve unit chart boxes (`unitsIn`) and every pose of every root is settled at the leaves' largest plug scale `theta` or lies in one of the claim boxes `claimBoxes` (`far_field`). The claims are hypotheses: for every `Θ ≥ theta` at which no pose of a claim box fits, the polyhedron scaled by `Θ` does not fit through itself (`not_fitsThrough_of_claims`), and with the lower bound `Θ ≤ nieuwland` (a weak fit at `Θ`) the Nieuwland number of `Other.RectifiedRhombicDodecahedron.polyhedron` is `Θ` (`otherRectifiedRhombicDodecahedron_nieuwland_eq_of_claims`).
-/

namespace Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron

open Check Cert

/-- The roots of the cover. -/
def roots : List ChartBox :=
  [Root0.box, Root1.box, Root2.box, Root3.box, Root4.box, Root5.box, Root6.box, Root7.box, Root8.box, Root9.box, Root10.box, Root11.box]

/-- **The far field**: every pose of every root is settled at `theta` or lies in a claim box. -/
theorem far_field : roots.Forall fun B ↦ ∀ p ∈ B.poses, SettledS points symm theta.re p ∨ ∃ C ∈ claimBoxes, p ∈ C.poses := by
  simp only [roots, List.Forall]; exact ⟨Root0.settled, Root1.settled, Root2.settled, Root3.settled, Root4.settled, Root5.settled, Root6.settled, Root7.settled, Root8.settled, Root9.settled, Root10.settled, Root11.settled⟩

/-- **The certificate with the claims as hypotheses**: for `Θ ≥ theta` with no fit at `Θ` in the claim boxes, the polyhedron of Lean's points scaled by `Θ` does not fit through it. -/
theorem not_fitsThrough_of_claims {Θ : ℝ} (hle : theta.re ≤ Θ) (hc : ∀ C ∈ claimBoxes, (Polyhedron.ofPoints points).NoFitRot C.poses (Θ • 1)) : ¬ ((Polyhedron.ofPoints points).smul Θ).FitsThrough (Polyhedron.ofPoints points) :=
  Polyhedron.not_fitsThrough_smul_of_claims span_ok (roots := roots) (by decide +kernel) (Check.Scale.re_nonneg_of_ok (by decide +kernel)) hle far_field hc

end Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron

namespace Nieuwland.Polyhedra

/-- **The fixture `other/rectified-rhombic-dodecahedron`: the exact Nieuwland number from the far field and the claims.** For `Θ ≥ theta` with no fit at `Θ` in the claim boxes and `Θ ≤ nieuwland`, the Nieuwland number is `Θ`. -/
theorem otherRectifiedRhombicDodecahedron_nieuwland_eq_of_claims {Θ : ℝ} (hle : Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.theta.re ≤ Θ) (hc : ∀ C ∈ Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.claimBoxes, (Polyhedron.ofPoints Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.points).NoFitRot C.poses (Θ • 1)) (hlo : Θ ≤ Other.RectifiedRhombicDodecahedron.polyhedron.nieuwland) : Other.RectifiedRhombicDodecahedron.polyhedron.nieuwland = Θ :=
  Check.Polyhedron.nieuwland_eq_of_claims Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.span_ok (roots := Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.roots) (by decide +kernel) (Check.Scale.re_nonneg_of_ok (by decide +kernel)) hle Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.far_field hc Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.eq_smul (by norm_num) hlo

end Nieuwland.Polyhedra

namespace Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron

open Check Cert

/-- The claims' chart trees as texts, in the order of `claimBoxes`. -/
def claimTexts : List String :=
  [Lift.Claim0.data]

/-- **The claims**: every claim's chart tree checks at the exact scale `Θ` on its box. -/
theorem claims_ok : List.Forall₂ (fun C t ↦ NativeS.checkT Lift.Theta Lift.points C t = true) claimBoxes claimTexts :=
  .cons Lift.Claim0.t_ok (.nil)

end Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron

namespace Nieuwland.Polyhedra

/-- **The fixture `other/rectified-rhombic-dodecahedron`: the Nieuwland number.** From the far field at `theta`, the claims' chart trees at the exact scale `Θ ≥ theta` and the weak fit at `Θ` (`Check.Polyhedron.nieuwland_eq_of_lift`), with `Θ` as a real number (`Lift.Theta_re`). -/
theorem otherRectifiedRhombicDodecahedron_nieuwland : Other.RectifiedRhombicDodecahedron.polyhedron.nieuwland = realRoot [484/81, 0, -1354/81, 0, 5425/324, 0, -7, 0, 1] 1 (17/16) := by
  have hdim : Other.RectifiedRhombicDodecahedron.polyhedron.FullDim := by
    rw [Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.eq_smul]
    exact (Check.Polyhedron.fullDim_of_spanOk Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.span_ok).smul (by norm_num)
  rw [← Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.Lift.Theta_re]
  exact Check.Polyhedron.nieuwland_eq_of_lift Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.span_ok (roots := Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.roots) (by decide +kernel) (θ := Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.theta) (by decide +kernel) Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.far_field Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.Lift.points_eq (Check.Scale.re_lift _ Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.theta) Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.Lift.theta_le (Check.noFitRot_of_texts Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.claims_ok) Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.Lift.weak_check rfl rfl Nieuwland.Certs.NieuwlandOtherRectifiedRhombicDodecahedron.eq_smul (by norm_num) hdim

end Nieuwland.Polyhedra
