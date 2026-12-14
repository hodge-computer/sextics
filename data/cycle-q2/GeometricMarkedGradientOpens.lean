import Proposal.GeometricMarkedPivotAlgebra
import Proposal.GeometricLiteralThreefoldHodgeCech
import Proposal.GeometricLiteralThreefoldGradientAtlas

/-!
# The gradient cover of the marked threefold

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! The four homogeneous gradient opens cover each affine weight-one chart of the marked threefold.
-/
noncomputable section
namespace CycleQ2MarkedGradientCover
open AlgebraicGeometry MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2MarkedPivotAlgebra
  CycleQ2LiteralAbelJacobiEquations CycleQ2IncidenceChartDerivatives CycleQ2LiteralAmbientChartJacobian
  CycleQ2LiteralThreefoldKodairaSpencer
open CycleQ2LiteralThreefoldChartLift (q)
def den (i : Fin 4) (a : Option (Fin 3)) : T i := (q i) (pivotDerivative i a (seedF i))

theorem homogeneous_span (i : Fin 4) : Ideal.span (Set.range (den i)) = ⊤ := by
  let I := Ideal.span (Set.range (den i))
  have h (a : Option (Fin 3)) : den i a ∈ I := Ideal.subset_span ⟨a,rfl⟩
  have hnormal : q i (pderiv none (seedF i)) ∈ I := by
    simpa [den,pivotDerivative,shiftDerivative] using h none
  apply top_unique
  rw [← derivatives_span_top i]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have hh := (I.sub_mem (h a) (I.mul_mem_left (q i (shiftDerivative i a)) hnormal))
  simpa [den,pivotDerivative, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
    map_mul,map_add,add_sub_cancel_right,derivative] using hh

theorem affine_cover (i : Fin 4) :
    (⨆ a, PrimeSpectrum.basicOpen (den i a)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (homogeneous_span i)

end CycleQ2MarkedGradientCover

end

/-!
The sixteen homogeneous gradient opens cover the marked threefold. Their chosen derivatives are units on all subopens.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CycleQ2MarkedGradientCover
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts CycleQ2LiteralAbelJacobiContraction
open CycleQ2MarkedPivotAlgebra
open CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralThreefoldChartLift
open CycleQ2IncidenceChartDerivatives CycleQ2IncidenceDehomogenizedChart CycleQ2GeometricAffineChartSections
open CycleQ2LiteralAmbientChartJacobian
abbrev Vertex := Fin 4 × Option (Fin 3)
def patch (v : Vertex) : Threefold.Opens := chartInclusion v.1 ''ᵁ PrimeSpectrum.basicOpen (den v.1 v.2)

theorem patch_le (v : Vertex) : patch v ≤ fixedOpen v.1 := by
  calc
    _ ≤ (chartInclusion v.1).opensRange := Scheme.Hom.image_le_opensRange _ _
    _ = _ := (Scheme.Hom.opensRange_comp_of_isIso (fixedChart v.1).hom (fixedOpen v.1).ι).trans
      (Scheme.Opens.opensRange_ι _)

theorem cover : (⨆ v, patch v) = ⊤ := by
  have hi (i : Fin 4) : (⨆ a, patch (i,a)) = fixedOpen i := by
    have hc := affine_cover i
    change (⨆ a, chartInclusion i ''ᵁ PrimeSpectrum.basicOpen (den i a)) = _
    rw [← Scheme.Hom.image_iSup,hc,Scheme.Hom.image_top_eq_opensRange]
    exact (Scheme.Hom.opensRange_comp_of_isIso (fixedChart i).hom (fixedOpen i).ι).trans
      (Scheme.Opens.opensRange_ι _)
  rw [iSup_prod]
  simpa only [hi] using fixedOpen_cover

def patchIso (v : Vertex) : (patch v).toScheme ≅ Spec (CommRingCat.of (Localization.Away (den v.1 v.2))) :=
  ((chartInclusion v.1).isoImage (PrimeSpectrum.basicOpen (den v.1 v.2))).symm ≪≫
    basicOpenIsoSpecAway (R := CommRingCat.of (T v.1)) (den v.1 v.2)

theorem patchIso_inv (v : Vertex) :
    (patchIso v).inv ≫ (patch v).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (T v.1) (Localization.Away (den v.1 v.2)))) ≫ chartInclusion v.1 := by
  let f := chartInclusion v.1
  let U := PrimeSpectrum.basicOpen (den v.1 v.2)
  have h := basicOpenIsoSpecAway_hom_SpecMap_assoc (R := CommRingCat.of (T v.1)) (den v.1 v.2) f
  have h' : (patchIso v).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ f = (patch v).ι := by
    simp only [patchIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact (congrArg (fun m => (f.isoImage U).inv ≫ m) h).trans (f.isoImage_inv_ι U)
  rw [←h', Iso.inv_hom_id_assoc]

theorem unit_on (v : Vertex) (W : Threefold.Opens) (h : W ≤ patch v) :
    IsUnit (chartAlgebraMap v.1 W (h.trans (patch_le v)) (den v.1 v.2)) := by
  let e := chartSection (patchIso v) (Over.mk (homOfLE h))
  have hh := CycleQ2GeometricPrincipalChartSections.chartSection_compatible
    (fixedChart v.1).symm (patchIso v) (patch_le v)
    (algebraMap (T v.1) (Localization.Away (den v.1 v.2))) (patchIso_inv v)
    (Over.mk (homOfLE h)) (den v.1 v.2)
  exact hh ▸ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (den v.1 v.2))
    (den v.1 v.2)).map e

end CycleQ2MarkedGradientCover

end
