import Proposal.GeometricHodgeEulerChartBinding
import Proposal.GeometricChartSectionPullback

/-! The normalized weight-one affine chart ring and the corresponding sections
on every subopen of the projective chart. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2HodgeCubicSectionComparison
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeEulerChartBinding (affineChart chartEquiv)
open CycleQ2GeometricAffineChartSections (chartSection chartSection_top chartSection_naturality)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

private theorem cancel_chart_isos {C : Type*} [Category C] {A B D E : C}
    (e : A ≅ B) (d : D ≅ E) (f : B ⟶ E) :
    e.inv ≫ (e.hom ≫ f ≫ d.inv) ≫ d.hom = f := by simp

private theorem identity_on_section {X : Scheme} (U : X.Opens) (h : U ≤ (𝟙 X) ⁻¹ᵁ U)
    (z : Γ(X,U)) : (𝟙 X :).appLE U U h z = z :=
  ConcreteCategory.congr_hom ((Scheme.Hom.appLE_eq_app (𝟙 X) (U := U)).trans
    (Scheme.Hom.id_app U)) z

theorem coordinateChartSection_top (i : Fin 4) (p : ChartRing φ i) :
    chartSection (coordinateChart φ i) (Over.mk (𝟙 (coordinateOpen φ i))) p =
      Proj.awayToSection (grade φ) (coord φ i.castSucc) p := by
  have h : CommRingCat.ofHom (chartSection (coordinateChart φ i)
      (Over.mk (𝟙 (coordinateOpen φ i)))) =
      Proj.awayToSection (grade φ) (coord φ i.castSucc) := by
    rw [chartSection_top]
    simp only [coordinateChart, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top]
    exact cancel_chart_isos (Scheme.ΓSpecIso (CommRingCat.of (ChartRing φ i))) (coordinateOpen φ i).topIso _
  exact ConcreteCategory.congr_hom h p

theorem affineChartSection (i : Fin 4) (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ i) (p : ChartRing φ i) :
    chartSection (affineChart φ i) (Over.mk (homOfLE hW)) (chartEquiv φ i p) =
      (threefold φ).presheaf.map (homOfLE hW).op
        (Proj.awayToSection (grade φ) (coord φ i.castSucc) p) := by
  have hc : (affineChart φ i).inv ≫ (coordinateOpen φ i).ι ≫ 𝟙 (threefold φ) =
      Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
        (coordinateChart φ i).inv ≫ (coordinateOpen φ i).ι := by
    change (Spec.map (CommRingCat.ofHom (chartEquiv φ i).toRingHom) ≫
      (coordinateChart φ i).inv) ≫ (coordinateOpen φ i).ι ≫ 𝟙 _ = _
    simp only [Category.comp_id,Category.assoc]
  have ht : chartSection (coordinateChart φ i) (Over.mk (𝟙 (coordinateOpen φ i))) p =
      chartSection (affineChart φ i) (Over.mk (𝟙 (coordinateOpen φ i)))
        (chartEquiv φ i p) := by
    exact (identity_on_section (coordinateOpen φ i) (le_refl _) _).symm.trans
      (CycleQ2ChartSectionPullback.chartSection_pullback_top
        (𝟙 (threefold φ)) (coordinateChart φ i) (affineChart φ i)
        (chartEquiv φ i).toRingHom (le_refl _) hc p)
  rw [coordinateChartSection_top] at ht
  exact (chartSection_naturality (affineChart φ i)
    (Over.homMk (homOfLE hW) : Over.mk (homOfLE hW) ⟶
      Over.mk (𝟙 (coordinateOpen φ i))) (chartEquiv φ i p)).symm.trans
    (congrArg ((threefold φ).presheaf.map (homOfLE hW).op) ht.symm)

end CycleQ2HodgeCubicSectionComparison
end
#print axioms CycleQ2HodgeCubicSectionComparison.affineChartSection
