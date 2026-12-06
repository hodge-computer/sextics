import Proposal.PencilMarkedCurveWedge

/-! The conormal wedge on a matrix-pivot and Jacobian-minor chart identifies
the actual curve's ordinary one-forms with its coefficients in the surface
residue frame. The comparison holds for every pulled-back surface one-form. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCurveAdjunction
open MvPolynomial Module CycleQ2GeometricSurfaceAdjunction CycleQ2PencilMarkedCurveMinorOpens
  CycleQ2PencilMarkedCurveWedge CycleQ2PencilMarkedCurveJacobianFrame
  CycleQ2GeometricAffineOverlap CycleQ2SurfaceResidueWedge
  CycleQ2LiteralAbelJacobiSeedLiftChart
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
variable (q : Fin 3 ↪ Option (Fin 3)) (k : FreeIndex q)
  (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart)

private abbrev B := SurfacePatch q k t i p
private abbrev A := Ring t i p q
private abbrev b := localSurfaceKaehlerBasis (eqs i) (row t i p) (X k.val)
private abbrev J := augmentedJacobian (eqs i) (row t i p) (X k.val)
private abbrev dx := KaehlerDifferential.D ℂ (A q t i p) (coord t i p q k)

def pull : B q k t i p →ₐ[ℂ] A q t i p where
  toRingHom := surfacePull q k t i p
  commutes' c := (surfacePull_polynomial q k t i p (C c)).trans (by rfl)

private theorem pull_row : polynomialMap q t i p (row t i p) = 0 := by
  have hh : row t i p ∈ Ideal.span (Set.range (chartEquations (CycleQ2IncidencePolynomialJacobianBinding.seedPoint (57 : ℂ) Complex.I) t i p)) :=
    Ideal.subset_span ⟨Fin.last 2,Fin.snoc_last ..⟩
  let seed := CycleQ2IncidencePolynomialJacobianBinding.seedPoint (57 : ℂ) Complex.I
  let φ := (algebraMap (CycleQ2RelativeCurveChart.AffineCurveChart seed t i) (A q t i p)).comp (toCurve seed t i p).toRingHom
  exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr hh)).trans φ.map_zero

private theorem pull_basis_zero : differentialMap (pull q k t i p) (b q k t i p 0) = 0 := by
  rw [b,localSurfaceKaehlerBasis_apply,differentialMap_D]
  change KaehlerDifferential.D ℂ (A q t i p) (surfacePull q k t i p (algebraMap _ _ (row t i p))) = 0
  rw [surfacePull_polynomial,pull_row,map_zero]

private theorem pull_basis_one : differentialMap (pull q k t i p) (b q k t i p 1) = dx q k t i p := by
  rw [b,localSurfaceKaehlerBasis_apply,differentialMap_D]
  exact congrArg (KaehlerDifferential.D ℂ (A q t i p)) (surfacePull_polynomial q k t i p (X k.val))

def curveFrame : A q t i p ≃ₗ[A q t i p] Ω[A q t i p⁄ℂ] :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (dx q k t i p))
    ((Function.bijective_iff_existsUnique _).mpr (CycleQ2PencilMarkedCurveMinorOpens.unique_coefficient t i p q k))

private def weight : (A q t i p)ˣ := (augmented_image_unit q k t i p).unit

/-- A curve form is sent to the coefficient of its conormal wedge in the
surface's ordered determinant frame. -/
def adjunction : Ω[A q t i p⁄ℂ] ≃ₗ[A q t i p] A q t i p :=
  (curveFrame q k t i p).symm.trans (LinearEquiv.smulOfUnit (weight q k t i p))

private theorem curve_coordinate (ω : Ω[B q k t i p⁄ℂ]) :
    (curveFrame q k t i p).symm (differentialMap (pull q k t i p) ω) =
      pull q k t i p ((b q k t i p).repr ω 1) := by
  apply (curveFrame q k t i p).symm_apply_eq.mpr
  change differentialMap (pull q k t i p) ω = pull q k t i p ((b q k t i p).repr ω 1) • dx q k t i p
  have h := congrArg (differentialMap (pull q k t i p)) (basis_two_decomposition (b q k t i p) ω)
  simpa only [map_add,differentialMap_smul,pull_basis_zero,pull_basis_one,smul_zero,zero_add] using h.symm

/-- With the equation in the first wedge slot, the algebraic adjunction map
agrees with the PR's surface determinant on all surface forms. -/
theorem adjunction_pull (ω : Ω[B q k t i p⁄ℂ]) :
    adjunction q k t i p (differentialMap (pull q k t i p) ω) =
      surfacePull q k t i p (localSurfaceDeterminantEquiv (eqs i) (row t i p) (X k.val)
        (exteriorPower.ιMulti (B q k t i p) 2 ![b q k t i p 0,ω])) := by
  change (weight q k t i p : A q t i p) * (curveFrame q k t i p).symm _ = _
  rw [curve_coordinate,localSurfaceDeterminantEquiv_apply,determinantEquiv_pair]
  simp only [Basis.repr_self,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    one_mul,zero_mul,sub_zero,map_mul]
  change _ = surfacePull q k t i p (algebraMap (SurfaceChartRing (eqs i)) _ (J q k t i p)) * _
  exact congrArg (· * _) ((IsUnit.unit_spec _).trans
    (IsLocalization.Away.lift_eq (S := B q k t i p) _ (augmented_image_unit q k t i p) (J q k t i p)).symm)

end CycleQ2PencilMarkedCurveAdjunction
#print axioms CycleQ2PencilMarkedCurveAdjunction.adjunction_pull
