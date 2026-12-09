import Proposal.SupportedProductScaleSwap
import Proposal.SupportedCoefficientGraph
import Proposal.ActualSurfaceGysinRestriction

/-! Local generator independence for the coefficient morphism inside the
published surface Gysin map. The determinant and pivot neighborhoods are
the actual affine neighborhoods of the smooth closed immersion.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SupportedProductUnitPivot

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2LocalPrincipalGysin (locus)
open CycleQ2ClosedGraphSupport (support)
open CycleQ2ClosedGraphGeneratorChanges (swap_locus scale_locus)
open CycleQ2SupportedCoefficientGraph (gysin)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (i : Z ⟶ X) [IsClosedImmersion i]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

variable (ω : Form k Γ(X,W.1) 2)

private abbrev represents (f g : Γ(X,W.1)) :=
  locus f g = (W.1 : Set X) ∩ Set.range i

private def value (f g : Γ(X,W.1)) :
    Ext (support i W.1) (term p 4 4) 2 := by
  classical
  exact if he : represents p W i f g then
    gysin p W f g i he (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)
  else 0

private theorem value_swap (f g : Γ(X,W.1)) :
    value p W i ω g f = value p W i ω f g := by
  by_cases he : represents p W i f g
  · have he' : represents p W i g f := (swap_locus f g).trans he
    simp only [value, dif_pos he, dif_pos he']
    exact (CycleQ2SupportedProductSwap.graphSupportedProduct_swap p W f g i he ω).symm
  · have he' : ¬ represents p W i g f :=
      fun hs => he ((swap_locus f g).symm.trans hs)
    simp only [value, dif_neg he, dif_neg he']

private theorem value_scale (f g : Γ(X,W.1)) (u : Γ(X,W.1)ˣ) :
    value p W i ω ((u : Γ(X,W.1))*f) g = value p W i ω f g := by
  by_cases he : represents p W i f g
  · have he' : represents p W i ((u : Γ(X,W.1))*f) g := (scale_locus f g u).trans he
    simp only [value, dif_pos he, dif_pos he']
    exact (CycleQ2SupportedProductScale.graphSupportedProduct_scale p W f g u i he ω).symm
  · have he' : ¬ represents p W i ((u : Γ(X,W.1))*f) g :=
      fun hs => he ((scale_locus f g u).symm.trans hs)
    simp only [value, dif_neg he, dif_neg he']

private theorem value_shear (f g a : Γ(X,W.1)) :
    value p W i ω f (g+a*f) = value p W i ω f g := by
  have hl : locus f (g+a*f) = locus f g := by
    apply CycleQ2ClosedGraphGeneratorChanges.locus_eq_of_union_eq
    exact (CycleQ2PrincipalLogSupportClass.shear_refined_cover_new f g a).symm.trans
      (CycleQ2PrincipalLogSupportClass.shear_refined_cover f g a)
  by_cases he : represents p W i f g
  · have he' : represents p W i f (g+a*f) := hl.trans he
    simp only [value, dif_pos he, dif_pos he']
    exact CycleQ2SupportedProductShear.graphSupportedProduct_shear p W f g a i he ω
  · have he' : ¬ represents p W i f (g+a*f) := fun hs => he (hl.symm.trans hs)
    simp only [value, dif_neg he, dif_neg he']

/-- An invertible change of the two actual normal equations preserves the
coefficient Gysin class of every ambient two-form on a unit-pivot chart. -/
theorem gysin_change_projection (f g a b c d : Γ(X,W.1))
    (hd : IsUnit (a*d-b*c)) (hp : IsUnit a ∨ IsUnit c)
    (he : locus f g = (W.1 : Set X) ∩ Set.range i)
    (he' : locus (a*f+b*g) (c*f+d*g) = (W.1 : Set X) ∩ Set.range i) :
    gysin p W (a*f+b*g) (c*f+d*g) i he'
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (a*f+b*g) (c*f+d*g))) 2 ω) =
      gysin p W f g i he
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) := by
  have h := CycleQ2LocalPairChange.invariant_of_pivot (value p W i ω)
    (value_scale p W i ω) (value_shear p W i ω) (value_swap p W i ω)
    f g a b c d hd hp
  simpa only [value, dif_pos he, dif_pos he'] using h

end CycleQ2SupportedProductUnitPivot

namespace CycleQ2SupportedProductPivotRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2FiniteExactAffineAtlas (hasFrame_of_affine_le)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2LocalPrincipalGysin (locus)
open CycleQ2ClosedGraphSupport (support complement)
open CycleQ2ClosedGraphRestriction (locus_restrict)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SupportedCoefficientGraph (gysin gysin_projection_restrict)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (W : FramedOpen p 4) (i : Z ⟶ X) [IsClosedImmersion i]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private abbrev cle (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) :
  U ⊓ complement i ≤ U := inf_le_left

/-- Localize the actual determinant and one actual matrix pivot. Both
coefficient classes then agree after the same graph-support refinement. -/
theorem exists_comparison (x : X) (f g a b c d : Γ(X,W.1))
    (hd : x ∈ X.basicOpen (a*d-b*c))
    (ho : locus f g = (W.1 : Set X) ∩ Set.range i)
    (hn : locus (a*f+b*g) (c*f+d*g) = (W.1 : Set X) ∩ Set.range i)
    (ω : Form k Γ(X,W.1) 2) :
    ∃ (V : X.affineOpens) (h : V.1 ≤ W.1), x ∈ V.1 ∧
      let m := (supportMap (cle i V.1) (cle i W.1) (inf_le_inf h le_rfl) h).τ₃
      (Ext.mk₀ m).comp
          (gysin p W f g i ho
            (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
        (Ext.mk₀ m).comp
          (gysin p W (a*f+b*g) (c*f+d*g) i hn
            (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (a*f+b*g) (c*f+d*g))) 2 ω))
          (zero_add 2) := by
  obtain ⟨V,h,hx,hu,hp⟩ :=
    CycleQ2LocalPairPivotChart.exists_pivot_chart ⟨W.1,W.2.1⟩ x a b c d hd
  let ρ := (X.presheaf.map (homOfLE h).op).hom
  let f' := a*f+b*g
  let g' := c*f+d*g
  let q := ρ a * ρ f + ρ b * ρ g
  let t := ρ c * ρ f + ρ d * ρ g
  have hr : ρ f' = q := by simp only [f',q,map_add,map_mul]
  have hs : ρ g' = t := by simp only [g',t,map_add,map_mul]
  let VW : FramedOpen p 4 :=
    ⟨V.1,V.2,hasFrame_of_affine_le p 4 h W.2.1 V.2 W.2.2⟩
  let ωV := exteriorPullback (restrict p h) 2 ω
  have ho' : locus (ρ f) (ρ g) = (V.1 : Set X) ∩ Set.range i :=
    locus_restrict i h f g ho
  have hn' : locus (ρ f') (ρ g') = (V.1 : Set X) ∩ Set.range i :=
    locus_restrict i h f' g' hn
  have hqt : locus q t = (V.1 : Set X) ∩ Set.range i := by
    rw [← hr,← hs]
    exact hn'
  have hd' : IsUnit (ρ a * ρ d - ρ b * ρ c) := by
    change IsUnit (ρ (a*d-b*c)) at hu
    simpa only [map_sub,map_mul] using hu
  have hchange :
      gysin p VW q t i hqt
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal q t)) 2 ωV) =
        gysin p VW (ρ f) (ρ g) i ho'
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (ρ f) (ρ g))) 2 ωV) :=
    CycleQ2SupportedProductUnitPivot.gysin_change_projection p VW i ωV
      (ρ f) (ρ g) (ρ a) (ρ b) (ρ c) (ρ d) hd' hp ho' hqt
  have hcongr (u v s' t' : Γ(X,V.1)) (hu' : u = s') (hv' : v = t')
      (e : locus u v = (V.1 : Set X) ∩ Set.range i)
      (e' : locus s' t' = (V.1 : Set X) ∩ Set.range i) :
      gysin p VW u v i e (exteriorPullback (Ideal.Quotient.mkₐ k (ideal u v)) 2 ωV) =
        gysin p VW s' t' i e'
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal s' t')) 2 ωV) := by
    subst s'
    subst t'
    rfl
  refine ⟨V,h,hx,?_⟩
  have left := gysin_projection_restrict p W f g i ho (V := VW) h ω
  have right := gysin_projection_restrict p W f' g' i hn (V := VW) h ω
  exact left.trans
    (hchange.symm.trans ((hcongr q t (ρ f') (ρ g') hr.symm hs.symm hqt hn').trans right.symm))

end CycleQ2SupportedProductPivotRestriction

namespace CycleQ2SmoothSurfaceCoefficientOverlap

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2SupportedCoefficientGraph (gysin)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (s : Z ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
  (i : Z ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = s)
  [SmoothOfRelativeDimension 2 s] [SmoothOfRelativeDimension 4 p]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private abbrev cle (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) :
  U ⊓ complement i ≤ U := inf_le_left

include hi in
/-- At each actual surface point, any two pairs generating the actual
closed-immersion ideal give the same coefficient class on a smaller
affine neighborhood. The equality is before the map to de Rham degree six. -/
theorem exists_agreement (W : FramedOpen p 4) (x : Z) (hx : i x ∈ W.1)
    (f g f' g' : Γ(X,W.1))
    (hf : Ideal.span {f,g} = i.ker.ideal ⟨W.1,W.2.1⟩)
    (hg : Ideal.span {f',g'} = i.ker.ideal ⟨W.1,W.2.1⟩)
    (ω : Form k Γ(X,W.1) 2) :
    ∃ (V : X.affineOpens) (h : V.1 ≤ W.1), i x ∈ V.1 ∧
      let m := (supportMap (cle i V.1) (cle i W.1) (inf_le_inf h le_rfl) h).τ₃
      (Ext.mk₀ m).comp
          (gysin p W f g i (locus_of_span i ⟨W.1,W.2.1⟩ f g hf)
            (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
        (Ext.mk₀ m).comp
          (gysin p W f' g' i (locus_of_span i ⟨W.1,W.2.1⟩ f' g' hg)
            (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f' g')) 2 ω)) (zero_add 2) := by
  obtain ⟨a,b,c,d,he,he',hd⟩ :=
    CycleQ2SmoothAffineGeneratorChange.exists_matrix s p i hi ⟨W.1,W.2.1⟩
      x hx f g f' g' hf hg
  subst f'
  subst g'
  exact CycleQ2SupportedProductPivotRestriction.exists_comparison p W i (i x)
    f g a b c d hd (locus_of_span i ⟨W.1,W.2.1⟩ f g hf)
      (locus_of_span i ⟨W.1,W.2.1⟩ _ _ hg) ω

end CycleQ2SmoothSurfaceCoefficientOverlap

namespace CycleQ2ActualSurfaceCoefficientAgreement

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2SmoothSurfaceGysin (Chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2LocalGysinProjection (surfaceRestriction)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2ActualSurfaceCoefficientGysin (onSurface onSurface_pullback)
open CycleQ2ActualSurfaceGysinRestriction (restrictChart surfaceRestriction_restrict)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private abbrev cle (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) :
  U ⊓ complement i ≤ U := inf_le_left

/-- Refinement compatibility for all actual ordinary surface two-forms,
with the coefficient Ext class retained before the de Rham comparison. -/
theorem onSurface_restrict (C : Chart p i) (V : X.affineOpens)
    (e : V.1 ≤ C.U.1) (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    (Ext.mk₀ (supportMap (cle i V.1) (cle i C.U.1) (inf_le_inf e le_rfl) e).τ₃).comp
        (onSurface p i C η) (zero_add 2) =
      onSurface p i (restrictChart p i C V e)
        (exteriorPullback (restrict (i ≫ p) (i.preimage_mono e)) 2 η) := by
  obtain ⟨ω,rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  rw [← exteriorPullback_comp, surfaceRestriction_restrict p i C V e,
    exteriorPullback_comp, onSurface_pullback p i C,
    onSurface_pullback p i (restrictChart p i C V e)]
  exact CycleQ2SupportedCoefficientGraph.gysin_projection_restrict p
    (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
      (locus_of_span i C.U C.f C.g C.equations)
    (V := ⟨V.1,V.2,(restrictChart p i C V e).frame⟩) e ω

/-- Change only the two actual generators of the same closed-immersion
ideal on the same affine open. -/
def changeChart (C : Chart p i) (f g : Γ(X,C.U.1))
    (he : Ideal.span {f,g} = i.ker.ideal C.U) : Chart p i where
  U := C.U
  f := f
  g := g
  frame := C.frame
  equations := he

variable [SmoothOfRelativeDimension 2 (i ≫ p)]

/-- Every actual surface two-form has a coefficient Gysin image that is
locally independent of the chosen two generators. The ambient lift used
in the proof is supplied by the actual affine closed immersion. -/
theorem onSurface_exists_agreement (C : Chart p i) (x : Z) (hx : i x ∈ C.U.1)
    (f g : Γ(X,C.U.1)) (he : Ideal.span {f,g} = i.ker.ideal C.U)
    (η : Form k Γ(Z,i ⁻¹ᵁ C.U.1) 2) :
    ∃ (V : X.affineOpens) (h : V.1 ≤ C.U.1), i x ∈ V.1 ∧
      let m := (supportMap (cle i V.1) (cle i C.U.1) (inf_le_inf h le_rfl) h).τ₃
      (Ext.mk₀ m).comp (onSurface p i C η) (zero_add 2) =
        (Ext.mk₀ m).comp (onSurface p i (changeChart p i C f g he) η) (zero_add 2) := by
  obtain ⟨ω,rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (surfaceRestriction p i C.U.1) (i.app_surjective C.U.1 C.U.2) 2 η
  rw [onSurface_pullback p i C,
    onSurface_pullback p i (changeChart p i C f g he)]
  exact CycleQ2SmoothSurfaceCoefficientOverlap.exists_agreement
    (i ≫ p) p i rfl (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) x hx
    C.f C.g f g C.equations he ω

end CycleQ2ActualSurfaceCoefficientAgreement
end

#print axioms CycleQ2SupportedProductUnitPivot.gysin_change_projection
#print axioms CycleQ2SupportedProductPivotRestriction.exists_comparison
#print axioms CycleQ2SmoothSurfaceCoefficientOverlap.exists_agreement
#print axioms CycleQ2ActualSurfaceCoefficientAgreement.onSurface_restrict
#print axioms CycleQ2ActualSurfaceCoefficientAgreement.onSurface_exists_agreement
