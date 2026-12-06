import Proposal.PencilMarkedCurveDivisorChart

/-! On the actual surface pivot and minor chart, the differential of the
Cartier equation and that of the complementary coordinate form a basis.
The quotient map carries the second vector to the curve's differential frame. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCurveDivisorForms
open MvPolynomial Module CycleQ2GeometricSurfaceAdjunction CycleQ2PencilMarkedCurveMinorOpens
  CycleQ2PencilMarkedCurveWedge CycleQ2PencilMarkedCurveJacobianFrame CycleQ2PencilMarkedCurveDivisorChart
  CycleQ2IncidenceDehomogenizedChart CycleQ2RelativeCurveChart CycleQ2GeometricAffineOverlap
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2LiteralAbelJacobiSeedLiftChart
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
private abbrev seed := seedPoint (57 : ℂ) Complex.I
variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart)
  (q : Fin 3 ↪ Option (Fin 3)) (k : FreeIndex q)
private abbrev A := Ring t i p q
private abbrev B := SurfacePatch q k t i p
private abbrev J := augmentedJacobian (eqs i) (row t i p) (X k.val)
abbrev poly : SurfacePoly →+* P t i p q := (algebraMap (base i) _).comp (dehomogenizedMap seed i)

theorem jacobian_unit : IsUnit (algebraMap (base i) (P t i p q) (J t i p q k)) := by
  let f := poly t i p q
  have hd : IsUnit (algebraMap (base i) (P t i p q) (jac t i p q)) :=
    IsLocalization.Away.isUnit_of_dvd (den t i p q) (dvd_mul_left _ _)
  have h := augmented_unit q k f (eqs i) (row t i p) hd
  rw [J,augmentedJacobian_polynomial,RingHom.map_det]
  exact h

private local instance : Algebra (base i) (B t i p q k) :=
  inferInstanceAs (Algebra (SurfaceChartRing (eqs i)) (B t i p q k))
private local instance : Algebra (SurfaceChartRing (eqs i)) (P t i p q) :=
  inferInstanceAs (Algebra (base i) (P t i p q))
private local instance : IsLocalization.Away (show base i from J t i p q k) (B t i p q k) :=
  inferInstanceAs (IsLocalization.Away (J t i p q k) (AdjunctionPatch (eqs i) (row t i p) (X k.val)))
private local instance : IsScalarTower ℂ (base i) (B t i p q k) :=
  inferInstanceAs (IsScalarTower ℂ (SurfaceChartRing (eqs i)) (B t i p q k))

private def fromFrame : B t i p q k →+* P t i p q :=
  IsLocalization.Away.lift (J t i p q k) (jacobian_unit t i p q k)
private local instance : Algebra (B t i p q k) (P t i p q) := (fromFrame t i p q k).toAlgebra
private local instance : IsScalarTower (base i) (B t i p q k) (P t i p q) :=
  IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq (S := B t i p q k)
    (J t i p q k) (jacobian_unit t i p q k) r).symm

private local instance : IsScalarTower ℂ (B t i p q k) (P t i p q) :=
  IsScalarTower.to₁₃₄ ℂ (base i) (B t i p q k) (P t i p q)

private local instance : IsLocalization.Away (algebraMap (base i) (B t i p q k) (den t i p q)) (P t i p q) := by
  let S := P t i p q
  have : IsLocalization.Away (algebraMap (base i) S (J t i p q k)) S :=
    IsLocalization.away_of_isUnit_of_bijective S (jacobian_unit t i p q k) Function.bijective_id
  exact IsLocalization.Away.commutes (R := base i) (B t i p q k) S S (show base i from J t i p q k) (den t i p q)

def basis : Basis (Fin 2) (P t i p q) Ω[P t i p q⁄ℂ] :=
  (localSurfaceKaehlerBasis (eqs i) (row t i p) (X k.val)).ofIsLocalizedModule _
    (Submonoid.powers (algebraMap (base i) (B t i p q k) (den t i p q)))
    (KaehlerDifferential.map ℂ ℂ (B t i p q k) (P t i p q))

theorem basis_apply (j : Fin 2) : basis t i p q k j =
    KaehlerDifferential.D ℂ _ (poly t i p q (![row t i p,X k.val] j)) := by
  rw [basis,Module.Basis.ofIsLocalizedModule_apply,localSurfaceKaehlerBasis_apply,KaehlerDifferential.map_D]
  congr 1
  exact IsLocalization.Away.lift_eq (S := B t i p q k) _ (jacobian_unit t i p q k)
    (dehomogenizedMap seed i _)

def projection : P t i p q →+* A t i p q :=
  (curveIso t i p q).toRingHom.comp (Ideal.Quotient.mk _)

theorem projection_poly (a : SurfacePoly) :
    projection t i p q (poly t i p q a) = polynomialMap q t i p a :=
  curveIso_base t i p q (dehomogenizedMap seed i a)

def projectionAlg : P t i p q →ₐ[ℂ] A t i p q where
  toRingHom := projection t i p q
  commutes' c := (projection_poly t i p q (C c)).trans (by rfl)

theorem projection_surjective : Function.Surjective (projection t i p q) :=
  (curveIso t i p q).surjective.comp Ideal.Quotient.mk_surjective

theorem projection_kernel : RingHom.ker (projection t i p q) = Ideal.span {equation t i p q} := by
  rw [projection,RingHom.ker_comp_of_injective _ (curveIso t i p q).injective,Ideal.mk_ker]

theorem normal : basis t i p q k 0 = KaehlerDifferential.D ℂ _ (equation t i p q) := basis_apply t i p q k 0

theorem reduce_basis (j : Fin 2) : differentialMap (projectionAlg t i p q) (basis t i p q k j) =
    ![0,KaehlerDifferential.D ℂ _ (coord t i p q k)] j := by
  rw [basis_apply,differentialMap_D]
  change KaehlerDifferential.D ℂ _ (projection t i p q (poly t i p q _)) = _
  rw [projection_poly]
  induction j using Fin.cases with
  | zero =>
    have h : polynomialMap q t i p (row t i p) = 0 := by
      have : equation t i p q ∈ RingHom.ker (projection t i p q) := (projection_kernel t i p q).symm ▸ Ideal.subset_span (Set.mem_singleton _)
      exact (projection_poly t i p q (row t i p)).symm.trans this
    change KaehlerDifferential.D ℂ _ (polynomialMap q t i p (row t i p)) = 0
    rw [h,map_zero]
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

end CycleQ2PencilMarkedCurveDivisorForms
#print axioms CycleQ2PencilMarkedCurveDivisorForms.reduce_basis
