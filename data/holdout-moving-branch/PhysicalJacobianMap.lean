import Proposal.PhysicalJacobianCoordinates
import Proposal.PhysicalCubicJets
import Proposal.PhysicalJacobianCoefficients
import Proposal.JacobianSource

/-! Embedding the exact Jacobian function field in the physical sextic
function field. The monic-root embedding and derivation compatibility are
provided by the shared `WeierstrassJacobian` and `HoldoutCover` constructions,
credited to fqlx and collaborators.
Original cycle-three construction prepared with OpenAI Codex assistance.
The transitive-cubic adaptation is due to fqlx. Adapted here to holdout-moving-branch for benediamond with OpenAI Codex assistance. -/
noncomputable section
namespace CyclePhysicalJacobianMap
open HoldoutConstruction CyclePhysical CyclePhysicalCoordinates
open CyclePhysicalJacobianCoordinates CyclePhysicalCubicJets
open CycleCubicFieldDifferential.Physical
local instance : Algebra ℤ FunctionField := Ring.toIntAlgebra _

def constantMap : ℂ →+* FunctionField := residueMap.comp MvPolynomial.C
def coefficientMap : CycleJacobianDomain.Coeff →+* FunctionField :=
  MvPolynomial.eval₂Hom constantMap passive
lemma coefficientMap_injective : Function.Injective coefficientMap :=
  coefficient_evaluation_injective
@[simp] lemma coefficientMap_C (c : ℂ) : coefficientMap (MvPolynomial.C c)=constantMap c :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma coefficientMap_X (i : Fin 5) : coefficientMap (MvPolynomial.X i)=passive i :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma a8_scaling : CycleJacobian.a8 cOne cTwo 1 radial targetTime=4116*radial^4*aWeierstrass := by
  simpa only [targetTime,aWeierstrass] using CyclePhysicalJacobianCoefficients.a8_scaling
lemma b256_scaling :
    CycleJacobian.b256 cOne cTwo 1 radial targetTime=111132*radial^6*bWeierstrass := by
  simpa only [targetTime,bWeierstrass] using CyclePhysicalJacobianCoefficients.b256_scaling
lemma coefficient_rhs : coefficientMap CycleJacobianDomain.rhs=
    targetX^3+(1/4116)*CycleJacobian.a8 cOne cTwo 1 radial targetTime*targetX+
      (1/111132)*CycleJacobian.b256 cOne cTwo 1 radial targetTime := by
  simp only [CycleJacobianDomain.rhs,CycleJacobian.a8,CycleJacobian.b256,
    map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,
    coefficientMap_C,coefficientMap_X]
  norm_num [passive,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.head_cons,Matrix.tail_cons,map_div₀,map_ofNat]
lemma physical_root : CycleJacobianDomain.target.equation.eval₂ coefficientMap targetY=0 := by
  rw [WeierstrassJacobian.Target.equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_C]
  change targetY^2 - coefficientMap CycleJacobianDomain.rhs = 0
  rw [coefficient_rhs,a8_scaling,b256_scaling]
  simp only [targetX,targetY]
  linear_combination radial^6*curve

def coordinates : Fin 6 → FunctionField := Fin.cons targetY passive
@[simp] lemma coordinates_zero : coordinates 0=targetY := rfl
@[simp] lemma coordinates_one : coordinates 1=targetTime := rfl
@[simp] lemma coordinates_two : coordinates 2=cOne := rfl
@[simp] lemma coordinates_three : coordinates 3=cTwo := rfl
@[simp] lemma coordinates_four : coordinates 4=radial := rfl
@[simp] lemma coordinates_five : coordinates 5=targetX := rfl

def evaluation : WeierstrassJacobian.Ambient →+* FunctionField :=
  MvPolynomial.eval₂Hom constantMap coordinates
@[simp] lemma evaluation_C (c : ℂ) : evaluation (MvPolynomial.C c)=constantMap c :=
  MvPolynomial.eval₂Hom_C _ _ _
@[simp] lemma evaluation_X (i : Fin 6) : evaluation (MvPolynomial.X i)=coordinates i :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma evaluation_source : evaluation CycleJacobianSource.source=
    radial^5/144*(aDot*xi+bDot) := by
  simp only [CycleJacobianSource.source,CycleJacobianSource.sourceNumerator,
    map_add,map_mul,map_pow,map_neg,map_ofNat,evaluation_X,evaluation_C]
  simp only [coordinates_one,coordinates_two,coordinates_three,
    coordinates_four,map_div₀,map_ofNat,map_one]
  simp only [targetTime,aDot_formula,bDot_formula,
    coeffA,coeffB,coeffC,coeffE,t]
  ring

lemma source_normal : MvPolynomial.pderiv 0 CycleJacobianSource.source=0 := by
  norm_num [CycleJacobianSource.source,CycleJacobianSource.sourceNumerator,
    MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X,
    WeierstrassJacobian.pderiv_ofNat,Pi.single_apply,Fin.ext_iff]

theorem mapped_source_solution : ∃ w : Fin 5 → FunctionField,
    residueDivergence coordinateDerivation (2*targetY) w=
      (aDot*xi+bDot)/(288*radial*eta^2) := by
  obtain ⟨w,hw⟩ := CycleJacobianDomain.target.embed_residue_solution
    constantMap passive targetY coordinateDerivation
    targetY_nonzero coefficientMap_injective physical_root
    coordinateDerivation_constant coordinateDerivation_passive
    CycleJacobianSource.source source_normal CycleJacobianSource.source_residue_solution
  refine ⟨w,?_⟩
  rw [hw,show MvPolynomial.eval₂Hom constantMap (Fin.cons targetY passive)
      CycleJacobianSource.source = evaluation CycleJacobianSource.source from rfl,
    evaluation_source]
  have hr := radial_ne_zero
  have hy := CyclePhysicalCubicJets.eta_nonzero
  unfold targetY
  field_simp
  ring

end CyclePhysicalJacobianMap
