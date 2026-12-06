import Proposal.PencilMarkedCurveDivisorForms

/-! On each of the actual moving divisor's pivot and minor charts,
the conormal wedge induces an isomorphism between ordinary curve differentials
and surface two-forms modulo multiples of its Cartier equation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
namespace CycleQ2PencilMarkedCurveDivisorResidue
open Module CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricAffineOverlap
  CycleQ2PencilMarkedCurveMinorOpens CycleQ2PencilMarkedCurveJacobianFrame
  CycleQ2PencilMarkedCurveDivisorChart CycleQ2PencilMarkedCurveDivisorForms
  CycleQ2PencilMarkedCurveAdjunction
variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3)) (k : FreeIndex q)
private abbrev R := P t i p q
private abbrev A := Ring t i p q
private abbrev b := CycleQ2PencilMarkedCurveDivisorForms.basis t i p q k
abbrev Two := ⋀[R t i p q]^2 Ω[R t i p q⁄ℂ]
abbrev principal := Ideal.span {equation t i p q}
abbrev multiples := principal t i p q • (⊤ : Submodule (R t i p q) (Two t i p q))

def numeratorCoordinate : (Two t i p q ⧸ multiples t i p q) ≃ₗ[R t i p q] (R t i p q ⧸ principal t i p q) :=
  Submodule.Quotient.equiv _ _ (determinantEquiv (b t i p q k)) (by
    rw [multiples,Submodule.map_smul'',Submodule.map_top,LinearEquiv.range]
    exact Ideal.smul_eq_mul _ _ |>.trans (Ideal.mul_top _))

def residueIso : Ω[A t i p q⁄ℂ] ≃+ (Two t i p q ⧸ multiples t i p q) :=
  (curveFrame q k t i p).symm.toAddEquiv.trans
    ((curveIso t i p q).symm.toAddEquiv.trans (numeratorCoordinate t i p q k).symm.toAddEquiv)

theorem residueIso_pull (ω : Ω[R t i p q⁄ℂ]) :
    residueIso t i p q k (differentialMap (projectionAlg t i p q) ω) =
      (multiples t i p q).mkQ (exteriorPower.ιMulti (R t i p q) 2
        ![KaehlerDifferential.D ℂ _ (equation t i p q),ω]) := by
  let F := curveFrame q k t i p
  let e := numeratorCoordinate t i p q k
  let β := b t i p q k
  apply e.injective
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  apply (curveIso t i p q).injective
  change (curveIso t i p q) ((curveIso t i p q).symm (F.symm _)) = _
  rw [RingEquiv.apply_symm_apply]
  change F.symm (differentialMap (projectionAlg t i p q) ω) =
    projection t i p q (determinantEquiv β (exteriorPower.ιMulti (R t i p q) 2 ![_,ω]))
  rw [←normal t i p q k,determinantEquiv_pair]
  simp only [β,b,Basis.repr_self,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    one_mul,zero_mul,sub_zero]
  apply F.symm_apply_eq.mpr
  change differentialMap (projectionAlg t i p q) ω = projection t i p q (β.repr ω 1) • KaehlerDifferential.D ℂ (A t i p q) (coord t i p q k)
  have h := congrArg (differentialMap (projectionAlg t i p q)) (basis_two_decomposition β ω)
  rw [map_add,differentialMap_smul,differentialMap_smul,reduce_basis,reduce_basis] at h
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,smul_zero,zero_add] at h
  exact h.symm

/-- Multiplication is the ordinary quotient action on the numerator module. -/
theorem residueIso_smul (r : R t i p q) (ω : Ω[A t i p q⁄ℂ]) :
    residueIso t i p q k (projection t i p q r • ω) = r • residueIso t i p q k ω := by
  let F := curveFrame q k t i p
  let e := numeratorCoordinate t i p q k
  apply e.injective
  let c := curveIso t i p q
  change e (e.symm (c.symm (F.symm (projection t i p q r • ω)))) =
    e (r • e.symm (c.symm (F.symm ω)))
  rw [e.map_smul,e.apply_symm_apply,e.apply_symm_apply]
  change (curveIso t i p q).symm (F.symm (projection t i p q r • ω)) =
    Ideal.Quotient.mk _ r * (curveIso t i p q).symm (F.symm ω)
  rw [F.symm.map_smul]
  change (curveIso t i p q).symm (projection t i p q r * F.symm ω) = _
  rw [map_mul]
  exact congrArg (· * _) ((curveIso t i p q).symm_apply_apply _)

/-- A quotient differential morphism satisfying the conormal rule on
derivatives equals this isomorphism on all ordinary curve one-forms. -/
theorem eq_residueIso (f : Ω[A t i p q⁄ℂ] →+ (Two t i p q ⧸ multiples t i p q))
    (hsmul : ∀ (r : R t i p q) ω, f (projection t i p q r • ω) = r • f ω)
    (hD : ∀ x : R t i p q,
      f (KaehlerDifferential.D ℂ _ (projection t i p q x)) = (multiples t i p q).mkQ
        (exteriorPower.ιMulti (R t i p q) 2 ![KaehlerDifferential.D ℂ _ (equation t i p q),KaehlerDifferential.D ℂ _ x])) :
    f = (residueIso t i p q k).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro ω
  obtain ⟨a,ha,_⟩ := CycleQ2PencilMarkedCurveMinorOpens.unique_coefficient t i p q k ω
  obtain ⟨r,rfl⟩ := projection_surjective t i p q a
  rw [←ha]
  change f (projection t i p q r • _) = residueIso t i p q k (projection t i p q r • _)
  rw [hsmul,residueIso_smul]
  apply congrArg (r • ·)
  let x := poly t i p q (MvPolynomial.X k.val)
  have hx : projection t i p q x = coord t i p q k := projection_poly t i p q _
  rw [←hx]
  have h := residueIso_pull t i p q k (KaehlerDifferential.D ℂ _ x)
  rw [differentialMap_D] at h
  exact (hD x).trans h.symm

end CycleQ2PencilMarkedCurveDivisorResidue
#print axioms CycleQ2PencilMarkedCurveDivisorResidue.residueIso_pull
