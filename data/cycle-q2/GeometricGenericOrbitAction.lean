import Proposal.GeometricMonicGenericSupport
import Proposal.GeometricLiteralOrbitAction
import Proposal.SeedLinkageComponents

/-!
# The cyclic action on the generic marked threefold

The diagonal coordinate action fixes the invariant sextic. It descends to the
homogeneous coordinate ring and induces a scheme automorphism over the coefficient
base. Its cube is the identity, and it preserves all four weight-one opens.
Conjugating by the generic Hodge comparison gives the automorphism of the ambient
scheme used by the marked graph.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option maxHeartbeats 280000
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2GenericOrbitAction

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (z : R) (hz : z ^ 3 = 1)

section Transport

variable {T : Scheme} (e : threefold φ ≅ T)

/-- Transport of the same generator to an isomorphic model of the threefold. -/
def transportIso : T ≅ T := e.symm ≪≫ modelIso φ z hz ≪≫ e

theorem transport_over (s : T ⟶ Spec (CommRingCat.of R)) (he : e.hom ≫ s = toBase φ) :
    (transportIso φ z hz e).hom ≫ s = s := by
  change (e.inv ≫ (modelIso φ z hz).hom ≫ e.hom) ≫ s = s
  rw [Category.assoc, Category.assoc, he, model_over, ← he, e.inv_hom_id_assoc]

theorem transport_cube :
    ((transportIso φ z hz e).hom ≫ (transportIso φ z hz e).hom) ≫
      (transportIso φ z hz e).hom = 𝟙 _ := by
  have hc := model_cube φ z hz
  rw [Category.assoc] at hc
  simp only [transportIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% hc, Iso.inv_hom_id]

end Transport

open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
local notation "ambientToField" => CategoryTheory.Limits.pullback.snd
  CycleQ2LiteralIncidenceRelativeCorrespondence.ambientStructure
  CycleQ2LiteralIncidenceGenericCorrespondence.genericPoint

variable (w : K) (hw : w^3 = 1)

/-- The same action on the exact generic ambient scheme that carries the graph correspondence. -/
def ambientIso : genericAmbient ≅ genericAmbient :=
  transportIso coeff w hw genericHodgeIso

theorem ambient_over : (ambientIso w hw).hom ≫ ambientToField = ambientToField :=
  transport_over coeff w hw genericHodgeIso ambientToField genericHodgeIso_over

theorem ambient_cube :
    ((ambientIso w hw).hom ≫ (ambientIso w hw).hom) ≫ (ambientIso w hw).hom = 𝟙 _ :=
  transport_cube coeff w hw genericHodgeIso

/-- The image of the primitive root used by the original marked orbit. -/
abbrev primitive : K := algebraMap ℂ K CycleQ2LinkageComponentAlgebra.complexRoot

theorem primitive_root : IsPrimitiveRoot primitive 3 :=
  CycleQ2LinkageComponentAlgebra.complexRoot_primitive.map_of_injective
    (algebraMap ℂ K).injective

def generator : genericAmbient ≅ genericAmbient := ambientIso primitive primitive_root.pow_eq_one

theorem generator_over : generator.hom ≫ ambientToField = ambientToField := ambient_over _ _

theorem generator_cube : (generator.hom ≫ generator.hom) ≫ generator.hom = 𝟙 _ :=
  ambient_cube _ _

end CycleQ2GenericOrbitAction

#print axioms CycleQ2GenericOrbitAction.ambient_over
#print axioms CycleQ2GenericOrbitAction.ambient_cube

#print axioms CycleQ2GenericOrbitAction.model_preimage_coordinate
#print axioms CycleQ2GenericOrbitAction.generator_over
#print axioms CycleQ2GenericOrbitAction.generator_cube
