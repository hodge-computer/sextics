import Proposal.GeometricHodgeCotangentChartPresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The actual hypersurface cotangent is a finite projective module

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original cotangent presentation has the single actual gradient relation.
A Bézout row for that gradient gives an explicit splitting of its quotient
map. Thus projectivity follows over the whole hypersurface, with no chosen
free basis for its cotangent module and no smoothness comparison premise.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeHypersurfaceCotangentProjective

open Module
open scoped KaehlerDifferential
open CycleQ2HodgeEulerChartDerivations (Poly Hyp)
open CycleQ2HodgeCotangentChartPresentation
  (Tuple Presented gradientVector relation coordinateMap coordinateMap_surjective cotangentEquiv)

variable {K : Type} [CommRing K] (q : Poly K)
  (hg : Ideal.span (Set.range (gradientVector q)) = ⊤)

include hg in
private theorem bezout : ∃ c : Fin 4 → Hyp q, ∑ j, c j * gradientVector q j = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hg)

private def coefficient : Fin 4 → Hyp q := Classical.choose (bezout q hg)

private theorem coefficient_identity :
    ∑ j, coefficient q hg j * gradientVector q j = 1 :=
  Classical.choose_spec (bezout q hg)

private def row : Tuple q →ₗ[Hyp q] Hyp q :=
  ∑ j : Fin 4, coefficient q hg j • LinearMap.proj j

private theorem row_apply (v : Tuple q) :
    row q hg v = ∑ j, coefficient q hg j * v j := by
  simp [row]

private theorem row_gradient : row q hg (gradientVector q) = 1 := by
  rw [row_apply, coefficient_identity]

private def correction : Tuple q →ₗ[Hyp q] Tuple q :=
  LinearMap.id -
    (LinearMap.toSpanSingleton (Hyp q) (Tuple q) (gradientVector q)).comp (row q hg)

private theorem correction_apply (v : Tuple q) :
    correction q hg v = v - row q hg v • gradientVector q := rfl

private theorem correction_relation : relation q ≤ (correction q hg).ker := by
  rintro v ⟨a, rfl⟩
  change correction q hg (a • gradientVector q) = 0
  rw [correction_apply, map_smul, row_gradient, smul_eq_mul, mul_one, sub_self]

/-- A literal splitting of the published gradient quotient map. -/
def quotientSplitting : Presented q →ₗ[Hyp q] Tuple q :=
  (relation q).liftQ (correction q hg) (correction_relation q hg)

theorem quotientSplitting_rightInverse :
    (relation q).mkQ.comp (quotientSplitting q hg) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (relation q).mkQ_surjective u
  change (relation q).mkQ (correction q hg v) = (relation q).mkQ v
  rw [correction_apply, map_sub]
  have hz : (relation q).mkQ (row q hg v • gradientVector q) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relation q)).mpr ⟨row q hg v, rfl⟩
  rw [hz, sub_zero]

include hg in
theorem presented_projective : Module.Projective (Hyp q) (Presented q) :=
  Module.Projective.of_split (quotientSplitting q hg) (relation q).mkQ
    (quotientSplitting_rightInverse q hg)

/-- The original coordinate differentials generate the original Kähler
module, hence it is finite even before using the gradient-unit certificate. -/
theorem cotangent_finite : Module.Finite (Hyp q) Ω[Hyp q⁄K] :=
  Module.Finite.of_surjective (coordinateMap q) (coordinateMap_surjective q)

include hg in
/-- Projectivity is transported through the original proved cotangent
presentation, not through a replacement differential module. -/
theorem cotangent_projective : Module.Projective (Hyp q) Ω[Hyp q⁄K] := by
  let := presented_projective q hg
  exact Module.Projective.of_equiv (cotangentEquiv q)

end CycleQ2NativeHypersurfaceCotangentProjective

#print axioms CycleQ2NativeHypersurfaceCotangentProjective.quotientSplitting_rightInverse
#print axioms CycleQ2NativeHypersurfaceCotangentProjective.cotangent_finite
#print axioms CycleQ2NativeHypersurfaceCotangentProjective.cotangent_projective
