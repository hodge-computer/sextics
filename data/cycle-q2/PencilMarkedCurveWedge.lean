import Proposal.PencilMarkedCurveMinorOpens
import Proposal.GeometricSurfaceResidueFunctoriality

/-! On each matrix-pivot and minor open of the actual marked curve, the surface
augmented Jacobian for the moving equation and the complementary variable is
a unit. These are the two polynomials in the surface residue frame. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCurveWedge
open MvPolynomial Matrix Module CycleQ2GeometricSurfaceAdjunction CycleQ2PencilMarkedCurveJacobianFrame
  CycleQ2LiteralAbelJacobiSeedLift CycleQ2PencilMarkedCurveMinorOpens

variable (q : Fin 3 ↪ Option (Fin 3)) (k : FreeIndex q)
private def columns : Fin 4 ≃ Option (Fin 3) :=
  Equiv.ofBijective (Fin.snoc q k.val) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨Fin.snoc_injective_of_injective q.injective k.property,by decide⟩)

private theorem rows_cast (v : Fin 2 → SurfacePoly) (g : SurfacePoly) (j : Fin 3) :
    augmentedPolynomialRows v g (X k.val) j.castSucc = (Fin.snoc v g : Fin 3 → SurfacePoly) j := by
  fin_cases j <;> rfl

variable {A : Type} [CommRing A] (f : SurfacePoly →+* A)
private def matrix (v : Fin 2 → SurfacePoly) (g : SurfacePoly) : Matrix (Fin 4) (Fin 4) A :=
  fun i j => f (pderiv ((finSuccEquiv 3) j) (augmentedPolynomialRows v g (X k.val) i))

private def perm : Equiv.Perm (Fin 4) := (columns q k).trans (finSuccEquiv 3).symm

private theorem reorder (v : Fin 2 → SurfacePoly) (g : SurfacePoly) :
    ((matrix q k f v g).submatrix id (perm q k)).det = f (minorPolynomial (Fin.snoc v g) q) := by
  classical
  let B := (matrix q k f v g).submatrix id (perm q k)
  have entry (i j : Fin 4) : B i j =
      f (pderiv ((columns q k) j) (augmentedPolynomialRows v g (X k.val) i)) := by
    change f (pderiv (finSuccEquiv 3 ((finSuccEquiv 3).symm _)) _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have diag : B (Fin.last 3) (Fin.last 3) = 1 := by
    rw [entry]
    change f (pderiv ((Fin.snoc q k.val : Fin 4 → Option (Fin 3)) (Fin.last 3)) (X k.val)) = 1
    rw [Fin.snoc_last,pderiv_X_self,map_one]
  have off (j : Fin 3) : B (Fin.last 3) j.castSucc = 0 := by
    rw [entry]
    change f (pderiv ((Fin.snoc q k.val : Fin 4 → Option (Fin 3)) j.castSucc) (X k.val)) = 0
    rw [Fin.snoc_castSucc,pderiv_X_of_ne (fun he => k.property ⟨j,he.symm⟩),map_zero]
  change B.det = _
  rw [Matrix.det_succ_row B (Fin.last 3),Fin.sum_univ_castSucc]
  simp only [off,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,diag,mul_one,Fin.val_last]
  norm_num
  rw [minorPolynomial,RingHom.map_det,←Matrix.det_transpose]
  apply congrArg Matrix.det
  ext a b
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  change B ((Fin.last 3).succAbove b) ((Fin.last 3).succAbove a) = _
  rw [Fin.succAbove_last,entry,rows_cast]
  exact congrArg (fun j => f (pderiv j _)) (show (columns q k) a.castSucc = q a from Fin.snoc_castSucc (α := fun _ => Option (Fin 3)) k.val q a)

theorem augmented_unit (v : Fin 2 → SurfacePoly) (g : SurfacePoly)
    (h : IsUnit (f (minorPolynomial (Fin.snoc v g) q))) : IsUnit (matrix q k f v g).det := by
  rw [←reorder q k f v g,Matrix.det_permute'] at h
  exact (IsUnit.mul_iff.mp h).2

open CycleQ2IncidenceEtaleParameter CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceDehomogenizedChart CycleQ2RelativeCurveChart CycleQ2FirstOrderCurveChartFlat
  CycleQ2LiteralAbelJacobiSeedLiftChart CycleQ2RelativeCurveChartFiber CycleQ2RelativeConstantSection
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
private abbrev seed := seedPoint (57 : ℂ) Complex.I
variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart)
abbrev eqs := dehomogenizedEquations seed i
abbrev row := dehomogenize i (relativeSectionPolynomial seed t p.1)
abbrev polynomialMap : SurfacePoly →+* Ring t i p q :=
  (algebraMap _ _).comp ((toCurve seed t i p).toRingHom.comp (Ideal.Quotient.mk _))

theorem minor_unit : IsUnit (polynomialMap q t i p (minorPolynomial (chartEquations seed t i p) q)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Ring t i p q) (denominator t i p q)
  let φ := (algebraMap _ (Ring t i p q)).comp (toCurve seed t i p).toRingHom
  have hh : IsUnit (φ (rowPivot seed t i p) * φ (minor t i p q)) :=
    (congrArg IsUnit (φ.map_mul _ _)).mp h
  have hd := (IsUnit.mul_iff.mp hh).2
  exact (congrArg (fun x => IsUnit (φ x)) (threeRowPresentation_jacobian (chartEquations seed t i p) q)).mp hd

theorem curve_wedge_unit : IsUnit (matrix q k (polynomialMap q t i p) (eqs i) (row t i p)).det :=
  augmented_unit q k _ _ _ (minor_unit q t i p)

abbrev surfaceMap : SurfaceChartRing (eqs i) →+* Ring t i p q :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (affineSectionIdeal seed t i))

theorem augmented_image : surfaceMap q t i p (augmentedJacobian (eqs i) (row t i p) (X k.val)) =
    (matrix q k (polynomialMap q t i p) (eqs i) (row t i p)).det := by
  rw [augmentedJacobian_polynomial,RingHom.map_det]
  rfl

theorem augmented_image_unit : IsUnit (surfaceMap q t i p (augmentedJacobian (eqs i) (row t i p) (X k.val))) :=
  (augmented_image q k t i p).symm ▸ curve_wedge_unit q k t i p

abbrev SurfacePatch := AdjunctionPatch (eqs i) (row t i p) (X k.val)

def surfacePull : SurfacePatch q k t i p →+* Ring t i p q :=
  IsLocalization.Away.lift (augmentedJacobian (eqs i) (row t i p) (X k.val))
    (augmented_image_unit q k t i p)

theorem surfacePull_polynomial (a : SurfacePoly) :
    surfacePull q k t i p (algebraMap SurfacePoly (SurfacePatch q k t i p) a) = polynomialMap q t i p a := by
  change surfacePull q k t i p (algebraMap (SurfaceChartRing (eqs i)) _ (Ideal.Quotient.mk _ a)) = _
  exact IsLocalization.Away.lift_eq (S := SurfacePatch q k t i p) _ (augmented_image_unit q k t i p) (Ideal.Quotient.mk _ a)

end CycleQ2PencilMarkedCurveWedge
#print axioms CycleQ2PencilMarkedCurveWedge.curve_wedge_unit
