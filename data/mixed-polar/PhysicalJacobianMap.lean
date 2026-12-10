import Proposal.PhysicalJacobianCoordinates
import Proposal.PhysicalCubicJets
import Proposal.PhysicalJacobianCoefficients
import Proposal.JacobianSource

/-! Embedding the exact Jacobian function field in the physical sextic
function field. The monic-root embedding and derivation compatibility are
provided by the shared `WeierstrassJacobian` and `HoldoutCover` constructions,
credited to fqlx and collaborators.
Adapted to the actual mixed-polar quadratic extension with Codex assistance.
Every coefficient and source is bound to the exact fixed target. -/
noncomputable section
namespace MixedPolarPhysicalJacobianMap
open HoldoutConstruction MixedPolarPhysical MixedPolarPhysicalCoordinates
open MixedPolarPhysicalJacobianCoordinates MixedPolarPhysicalCubicJets
open MixedPolarPhysicalShear MixedPolarPhysicalTangent
local instance : Algebra ℤ Extension := Ring.toIntAlgebra _

def constantMap : ℂ →+* Extension := (ι.comp residueMap).comp MvPolynomial.C
def coefficientMap : MixedPolarJacobianDomain.Coeff →+* Extension :=
  MvPolynomial.eval₂Hom constantMap passive
lemma coefficientMap_injective : Function.Injective coefficientMap :=
  by simpa only [coefficientMap,constantMap,RingHom.comp_assoc] using coefficient_evaluation_injective
@[simp] lemma coefficientMap_C (c : ℂ) : coefficientMap (MvPolynomial.C c)=constantMap c :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma coefficientMap_X (i : Fin 5) : coefficientMap (MvPolynomial.X i)=passive i :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma a8_scaling : MixedPolarJacobian.a8 (ι cOne) (ι cTwo) 1 (ι radial) targetTime=432*(ι radial)^4*aWeierstrass := by
  simpa only [targetTime,aWeierstrass] using MixedPolarPhysicalJacobianCoefficients.a8_scaling
lemma b256_scaling :
    MixedPolarJacobian.b256 (ι cOne) (ι cTwo) 1 (ι radial) targetTime=432*(ι radial)^6*bWeierstrass := by
  simpa only [targetTime,bWeierstrass] using MixedPolarPhysicalJacobianCoefficients.b256_scaling
lemma coefficient_rhs : coefficientMap MixedPolarJacobianDomain.rhs=
    targetX^3+(1/432)*MixedPolarJacobian.a8 (ι cOne) (ι cTwo) 1 (ι radial) targetTime*targetX+
      (1/432)*MixedPolarJacobian.b256 (ι cOne) (ι cTwo) 1 (ι radial) targetTime := by
  simp only [MixedPolarJacobianDomain.rhs,MixedPolarJacobian.a8,MixedPolarJacobian.b256,
    MixedPolarJacobian.a432,MixedPolarJacobian.b432,
    map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,
    coefficientMap_C,coefficientMap_X]
  norm_num [passive,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.head_cons,Matrix.tail_cons,map_div₀,map_ofNat]
lemma physical_root : MixedPolarJacobianDomain.target.equation.eval₂ coefficientMap targetY=0 := by
  rw [WeierstrassJacobian.Target.equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_C]
  change targetY^2 - coefficientMap MixedPolarJacobianDomain.rhs = 0
  rw [coefficient_rhs,a8_scaling,b256_scaling]
  simp only [targetX,targetY]
  linear_combination (ι radial)^6*curve

def coordinates : Fin 6 → Extension := Fin.cons targetY passive
@[simp] lemma coordinates_zero : coordinates 0=targetY := rfl
@[simp] lemma coordinates_one : coordinates 1=targetTime := rfl
@[simp] lemma coordinates_two : coordinates 2=ι cOne := rfl
@[simp] lemma coordinates_three : coordinates 3=ι cTwo := rfl
@[simp] lemma coordinates_four : coordinates 4=ι radial := rfl
@[simp] lemma coordinates_five : coordinates 5=targetX := rfl

def evaluation : WeierstrassJacobian.Ambient →+* Extension :=
  MvPolynomial.eval₂Hom constantMap coordinates
@[simp] lemma evaluation_C (c : ℂ) : evaluation (MvPolynomial.C c)=constantMap c :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma evaluation_X (i : Fin 6) : evaluation (MvPolynomial.X i)=coordinates i :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma evaluation_source : evaluation MixedPolarJacobianSource.source=
    ι (cOne*cTwo)*(ι radial)^5/144*(aDot*xi+bDot) := by
  have hs : evaluation MixedPolarJacobianSource.source=
      MixedPolarScaling.jacobianSource (ι cOne) (ι cTwo) (ι radial) targetTime targetX := by
    simp only [MixedPolarJacobianSource.source,MixedPolarJacobianSource.sourceNumerator,
      map_add,map_sub,map_mul,map_pow,map_ofNat,evaluation_X,evaluation_C]
    simp only [coordinates_one,coordinates_two,coordinates_three,
      coordinates_four,coordinates_five,map_div₀,map_ofNat,map_one,
      MixedPolarScaling.jacobianSource]
    ring
  rw [hs]
  simpa only [targetTime,targetX] using
    MixedPolarPhysicalJacobianCoefficients.jacobian_source_scaling

lemma source_normal : MvPolynomial.pderiv 0 MixedPolarJacobianSource.source=0 :=
  MixedPolarJacobianSource.source_normal

theorem mapped_source_solution : ∃ w : Fin 5 → Extension,
    residueDivergence coordinateDerivation (2*targetY) w=
      ι (cOne*cTwo)*(aDot*xi+bDot)/(288*(ι radial)*eta^2) := by
  obtain ⟨w,hw⟩ := MixedPolarJacobianDomain.target.embed_residue_solution
    constantMap passive targetY coordinateDerivation
    targetY_nonzero coefficientMap_injective physical_root
    coordinateDerivation_constant coordinateDerivation_passive
    MixedPolarJacobianSource.source source_normal MixedPolarJacobianSource.source_residue_solution
  refine ⟨w,?_⟩
  rw [hw,show MvPolynomial.eval₂Hom constantMap (Fin.cons targetY passive)
      MixedPolarJacobianSource.source = evaluation MixedPolarJacobianSource.source from rfl,
    evaluation_source]
  have hr := lifted_radial_ne_zero
  have hy := MixedPolarPhysicalCubicJets.eta_nonzero
  unfold targetY
  simp only [map_mul]
  field_simp
  ring

end MixedPolarPhysicalJacobianMap
