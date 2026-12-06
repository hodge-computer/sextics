import Proposal.PencilMarkedOrbitCurveKernel
import Proposal.PencilMarkedOrbitDivisorSummands
import Proposal.GeometricIntrinsicNormal

/-! On any affine subopen the marked curve's normal functional is exactly
evaluation in its intrinsic normal sheaf. The comparison is canonical on
sections and respects changes of affine chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitIntrinsicSections
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2GeometricIntrinsicNormal CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2GeometricProjectiveCurve

section BaseChange
variable {X Y X' Y' : Scheme.{0}} (j : X ⟶ Y) (i : Y' ⟶ Y) (k : X' ⟶ X)
    (j' : X' ⟶ Y') [IsOpenImmersion i] [IsOpenImmersion k] (H : IsPullback j' k i j)

private abbrev D := i ''ᵁ (⊤ : Y'.Opens)
private abbrev pullIdeal := normalOpenIdealPullback j i k j' H ⊤
private abbrev coeff := baseChangeStructureSectionIso j i k j' H ⊤
private abbrev functional (j : X ⟶ Y) (V : Y.Opens) :=
  RingHom.ker (j.app V).hom →ₗ[Γ(Y,V)] (imageStructureModule j).val.obj (op V)

private theorem coeff_app (a : Γ(Y,D i)) :
    (coeff j i k j' H).hom (j.app _ a) = j'.app ⊤ ((i.appIso ⊤).hom a) := by
  let e := i.appIso ⊤
  have h := ConcreteCategory.congr_hom (baseChangeStructureSectionIso_app j i k j' H ⊤) (e.hom a)
  change (coeff j i k j' H).hom (j.app _ (e.inv (e.hom a))) = _ at h
  simpa only [Iso.hom_inv_id_apply] using h

private theorem pullIdeal_surj : Function.Surjective (pullIdeal j i k j' H) := by
  intro a
  have mem : j'.app ⊤ ((i.appIso ⊤).hom a) = 0 :=
    (coeff_app j i k j' H a).symm.trans ((congrArg (coeff j i k j' H).hom a.property).trans (map_zero _))
  refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
  exact (normalOpenIdealPullback_coe j i k j' H ⊤ _).trans ((i.appIso ⊤).hom_inv_id_apply _)

private def pullFunctional (v : functional j (D i)) : functional j' ⊤ where
  toFun a := (coeff j i k j' H).hom (v (pullIdeal j i k j' H a))
  map_add' x y := by
    have h : pullIdeal j i k j' H (x+y) = pullIdeal j i k j' H x + pullIdeal j i k j' H y := by
      apply Subtype.ext
      simp only [pullIdeal,normalOpenIdealPullback_coe, Submodule.coe_add,map_add]
    rw [h,map_add,map_add]
  map_smul' r x := by
    let c := (i.appIso ⊤).inv r
    have h : pullIdeal j i k j' H (r • x) = c • pullIdeal j i k j' H x := by
      apply Subtype.ext
      simp only [pullIdeal,normalOpenIdealPullback_coe,Submodule.coe_smul_of_tower, smul_eq_mul,map_mul,c]
    rw [h,map_smul]
    change (coeff j i k j' H).hom (j.app _ c * _) = j'.app ⊤ r * _
    rw [map_mul,coeff_app]
    exact congrArg (fun a : Γ(Y',⊤) => j'.app ⊤ a * _) ((i.appIso ⊤).inv_hom_id_apply r)

private theorem pullFunctional_inj : Function.Injective (pullFunctional j i k j' H) := by
  intro v w hv
  ext a
  obtain ⟨b,rfl⟩ := pullIdeal_surj j i k j' H a
  exact (coeff j i k j' H).commRingCatIsoToRingEquiv.injective (LinearMap.congr_fun hv b)

include H in
private theorem evaluation_open (hj : Function.Bijective (normalSectionEvaluate j' ⊤)) :
    Function.Bijective (normalSectionEvaluate j (D i)) := by
  let R := ((normalDirectImageSheaf j).val.map (homOfLE (i.image_le_opensRange ⊤)).op)
  let E := normalSectionOpenBaseChangeEquiv j i k j' H
  have hR : Function.Surjective R := by
    let e : D i = i.opensRange := i.image_top_eq_opensRange
    let iso := (normalDirectImageSheaf j).val.presheaf.mapIso (eqToIso e).op
    exact (ConcreteCategory.bijective_of_isIso iso.hom).surjective
  have compat (s) : normalSectionEvaluate j' ⊤ (E s) = pullFunctional j i k j' H (normalSectionEvaluate j (D i) (R s)) :=
    LinearMap.ext (normalSectionOpenBaseChangeEquiv_evaluate j i k j' H s)
  constructor
  · intro a b e
    obtain ⟨s,rfl⟩ := hR a
    obtain ⟨t,rfl⟩ := hR b
    exact congrArg R (E.injective (hj.injective ((compat s).trans ((congrArg (pullFunctional j i k j' H) e).trans (compat t).symm))))
  · intro v
    obtain ⟨t,ht⟩ := hj.surjective (pullFunctional j i k j' H v)
    obtain ⟨s,rfl⟩ := E.surjective t
    exact ⟨R s,pullFunctional_inj j i k j' H ((compat s).symm.trans ht)⟩

end BaseChange

theorem evaluation_bijective {X Y : Scheme.{0}} (j : X ⟶ Y) [IsAffineHom j]
    (V : Y.Opens) (h : IsAffineOpen V) : Function.Bijective (normalSectionEvaluate j V) := by
  let h' := h.preimage j
  have H : IsPullback (Spec.map (j.app V)) h'.fromSpec h.fromSpec j := by
    apply IsOpenImmersion.isPullback
    · simpa only [Scheme.Hom.appLE_eq_app] using (IsAffineOpen.SpecMap_appLE_fromSpec j h h' le_rfl).symm
    · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  have eq : D h.fromSpec = V := h.fromSpec.image_top_eq_opensRange.trans h.opensRange_fromSpec
  exact eq ▸ evaluation_open j h.fromSpec h'.fromSpec (Spec.map (j.app V)) H
    (affineNormalSectionEquiv (j.app V)).bijective

end CycleQ2PencilMarkedOrbitIntrinsicSections
#print axioms CycleQ2PencilMarkedOrbitIntrinsicSections.evaluation_bijective
