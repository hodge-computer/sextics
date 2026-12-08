import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricRelativeSectionIdeal
import Proposal.GeometricIncidenceFamilyContainment
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The actual moving generator cuts out the marked divisor after restriction to
any affine overlap in a projective pivot. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierEdgeDivisor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2CartierMarkedSurfaceFiber CycleQ2GeometricSurfaceAdjunction CycleQ2FirstOrderCurve
  CycleQ2FirstOrderCurveSeedFiber CycleQ2FirstOrderSurface CycleQ2IncidenceFirstOrder
  CycleQ2SpecializedProjectiveCurve CycleQ2GeometricIncidenceProj CycleQ2IncidenceEtaleParameter
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2RelativeConstantCurve CycleQ2RelativeCurveSeedProj
  CycleQ2IncidenceImageLine CycleQ2RelativeConstantSection

private abbrev y := seedPoint (57 : ℂ) Complex.I
abbrev markedDivisor (t : Fin 3 → ℂ) := specializedCurveToSurface y t ≫ literalCartierProjectiveIso.hom
abbrev toIncidence := signedInclusion ≫ firstOrderSurfaceToSurface

@[reassoc] theorem markedDivisor_inclusion (t : Fin 3 → ℂ) :
    markedDivisor t ≫ signedInclusion = seedCurveToFirstOrderCurve t ≫ firstOrderCurveToSurface t := by
  simpa only [markedDivisor, signedInclusion, signedSurfaceIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, seedInclusion] using curve_square t

theorem divisor_square (t : Fin 3 → ℂ) :
    IsPullback (seedCurveToRelative t) (markedDivisor t) (relativeCurveToSurface incidencePoint t) toIncidence := by
  let b := signedSurfaceIso.hom ≫ pullback.fst firstOrderClosedPoint firstOrderSurfaceToBase
  have hS : IsPullback b signedInclusion firstOrderClosedPoint firstOrderSurfaceToBase :=
    IsPullback.of_iso_pullback ⟨by simp [b, signedInclusion, pullback.condition]⟩ signedSurfaceIso rfl rfl
  have hb : markedDivisor t ≫ b = specializedCurveToBase y t := by
    simp only [markedDivisor, b, signedSurfaceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      seedIso_base, Iso.hom_inv_id_assoc]
    rfl
  have hC : IsPullback (markedDivisor t ≫ b) (seedCurveToFirstOrderCurve t)
      firstOrderClosedPoint (firstOrderCurveToSurface t ≫ firstOrderSurfaceToBase) := by
    rw [hb]
    exact IsPullback.of_iso_pullback ⟨(seedCurveToFirstOrderCurve_overBase t).symm⟩ (firstOrderCurveSeedFiberIso t)
      (firstOrderCurveSeedFiberIso_hom_fst t) (firstOrderCurveSeedFiberIso_hom_snd t)
  have h := (hC.of_right (markedDivisor_inclusion t) hS).flip.paste_horiz (firstOrderCurveToSurface_isPullback t)
  simpa only [toIncidence, seedCurveToFirstOrderCurve_original] using h

private theorem principal_pushout {A B S C : CommRingCat} {a : A ⟶ B} {b : A ⟶ S}
    {c : B ⟶ C} {d : S ⟶ C} (sq : IsPushout a b c d) (hs : Function.Surjective a.hom)
    (g : A) (hg : RingHom.ker a.hom = Ideal.span {g}) :
    RingHom.ker d.hom = Ideal.span {b g} := by
  let q := Ideal.Quotient.mk (Ideal.span {b g})
  have hq : RingHom.ker a.hom ≤ RingHom.ker (q.comp b.hom) := by
    rw [hg, Ideal.span_singleton_le_iff_mem]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let l := a.hom.liftOfSurjective hs ⟨q.comp b.hom, hq⟩
  have w : a ≫ CommRingCat.ofHom l = b ≫ CommRingCat.ofHom q :=
    CommRingCat.hom_ext (a.hom.liftOfSurjective_comp hs _)
  let m := sq.desc _ _ w
  have hm : d ≫ m = CommRingCat.ofHom q := sq.inr_desc _ _ w
  apply le_antisymm
  · intro s hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (congrArg (fun k => CommRingCat.Hom.hom k s) hm).symm.trans
      ((congrArg m.hom hz).trans (map_zero _))
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hg0 : a g = 0 := hg.ge (Ideal.subset_span (Set.mem_singleton _))
    change (b ≫ d).hom g = 0
    rw [← sq.w]
    exact (congrArg c.hom hg0).trans (map_zero _)

/-- A principal Cartier equation pulls back to the actual section-ring kernel
on every affine subopen in the inverse image of its chart. -/
theorem restricted_kernel {X Y S T : Scheme} {f : T ⟶ S} {g : Y ⟶ X} {i : X ⟶ S} {j : Y ⟶ T}
    [IsClosedImmersion i] (sq : IsPullback g j i f) {U : S.Opens} (hU : IsAffineOpen U)
    {W : T.Opens} (hW : IsAffineOpen W) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(S,U))
    (hs : RingHom.ker (i.app U).hom = Ideal.span {s}) :
    RingHom.ker (j.app W).hom = Ideal.span {f.appLE U W h s} := by
  have hle : j ⁻¹ᵁ W ≤ g ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    change j ⁻¹ᵁ W ≤ (g ≫ i) ⁻¹ᵁ U
    rw [sq.w]
    exact j.preimage_mono h
  have he : j ⁻¹ᵁ W = g ⁻¹ᵁ (i ⁻¹ᵁ U) ⊓ j ⁻¹ᵁ W := (inf_eq_right.mpr hle).symm
  have hp := (isIso_pushoutSection_iff sq h le_rfl he).mp
    (isIso_pushoutSection_of_isAffineOpen sq h le_rfl he hU hW (hU.preimage i))
  simp only [Scheme.Hom.appLE_eq_app] at hp
  exact principal_pushout hp (i.app_surjective U hU) s hs

open CycleQ2IncidenceTraceGeometry CycleQ2IncidencePolynomialRelations CycleQ2IncidenceCoefficientRelations

/-- The moving equation also generates the ideal before reduction to the
closed surface. Its pullback to the first-order curve therefore vanishes. -/
theorem firstOrder_kernel (t : Fin 3 → ℂ) (p : CycleQ2SegreCech.Chart)
    {O : firstOrderSurface.Opens} (hO : IsAffineOpen O)
    (h : O ≤ firstOrderSurfaceToSurface ⁻¹ᵁ relativePivotOpen incidencePoint p) :
    RingHom.ker ((firstOrderCurveToSurface t).app O).hom =
      Ideal.span {firstOrderSurfaceToSurface.appLE _ O h (relativeEquationSection incidencePoint t p)} := by
  apply restricted_kernel (firstOrderCurveToSurface_isPullback t) (relativePivotOpen_isAffineOpen _ p) hO h
  exact CycleQ2RelativeSectionIdeal.relativeSectionKernel_principal incidencePoint t
    (tracePoint_original_equations splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint)
    (tracePoint_leading_unit splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint) p

/-- On the signed projective surface the pulled moving pivot equation generates
the ideal of its original marked curve on every affine subopen in that pivot. -/
theorem marked_kernel (t : Fin 3 → ℂ) (p : CycleQ2SegreCech.Chart)
    {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens} (hW : IsAffineOpen W)
    (h : W ≤ toIncidence ⁻¹ᵁ relativePivotOpen incidencePoint p) :
    RingHom.ker ((markedDivisor t).app W).hom =
      Ideal.span {toIncidence.appLE _ W h (relativeEquationSection incidencePoint t p)} := by
  apply restricted_kernel (divisor_square t) (relativePivotOpen_isAffineOpen _ p) hW h
  exact CycleQ2RelativeSectionIdeal.relativeSectionKernel_principal incidencePoint t
    (tracePoint_original_equations splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint)
    (tracePoint_leading_unit splitting.P splitting.B _ sliceCoordinate incidence_isTracePoint) p

end CycleQ2CartierEdgeDivisor
end
#print axioms CycleQ2CartierEdgeDivisor.marked_kernel
