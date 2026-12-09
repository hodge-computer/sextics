import Proposal.ActualSurfaceGysinAgreement
import Proposal.SmoothSurfaceCoefficientDescent

/-! The actual local logarithmic product, glued before de Rham
totalization. It defines a natural additive map on ordinary ambient
two-forms over every open, normalized by the original graph equations.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SmoothSurfaceCoefficientProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2FramedCechFormRow (term)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2DoubleGysinCotangent (ideal)
open CycleQ2ClosedGraphSupport (support complement)
open CycleQ2SmoothSurfaceGysin (Chart exists_chart)
open CycleQ2SmoothTwoChartAgreement (locus_of_span)
open CycleQ2SupportedCoefficientGraph (gysin gysin_projection_restrict)
open CycleQ2ActualSurfaceGysinRestriction (restrictChart)
open CycleQ2SmoothSurfaceCoefficientDescent (res res_comp res_self)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i] [SmoothOfRelativeDimension 2 (i ≫ p)]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance (O : Z.Opens) : Algebra k Γ(Z,O) :=
  (sectionCoefficients (i ≫ p) O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _

/-- Ordinary exterior pullback for the actual open inclusion. -/
def restrictForm {V W : X.Opens} (e : V ≤ W) :
    Form k Γ(X,W) 2 →+ Form k Γ(X,V) 2 :=
  (exteriorPullback (restrict p e) 2).toAddMonoidHom

theorem restrictForm_comp {D V W : X.Opens} (e : D ≤ V) (h : V ≤ W)
    (ω : Form k Γ(X,W) 2) :
    restrictForm p e (restrictForm p h ω) = restrictForm p (e.trans h) ω := by
  change exteriorPullback (restrict p e) 2 (exteriorPullback (restrict p h) 2 ω) = _
  rw [← exteriorPullback_comp, ← CycleQ2FramedAffineSite.restrict_comp]
  rfl

theorem restrictForm_self (O : X.Opens) (ω : Form k Γ(X,O) 2) :
    restrictForm p (le_rfl : O ≤ O) ω = ω := by
  change exteriorPullback (restrict p (le_rfl : O ≤ O)) 2 ω = ω
  rw [CycleQ2FramedAffineSite.restrict_id,
    CycleQ2AffineDeRhamFunctorial.exteriorPullback_id]

/-- The unchanged original coefficient product on an actual equation
chart, with an ambient two-form restricted from the specified open. -/
def chartValue {O : X.Opens} (C : Chart p i) (e : C.U.1 ≤ O) :
    Form k Γ(X,O) 2 →+ Ext (support i C.U.1) (term p 4 4) 2 :=
  (gysin p (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
      (locus_of_span i C.U C.f C.g C.equations)).comp
    ((exteriorPullback (Ideal.Quotient.mkₐ k (ideal C.f C.g)) 2).toAddMonoidHom.comp
      (restrictForm p e))

theorem chartValue_restrict {O : X.Opens} (C : Chart p i) (e : C.U.1 ≤ O)
    (V : X.affineOpens) (a : V.1 ≤ C.U.1) (ω : Form k Γ(X,O) 2) :
    res p i a 2 (chartValue p i C e ω) =
      chartValue p i (restrictChart p i C V a) (a.trans e) ω := by
  have h := gysin_projection_restrict p
    (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i
    (locus_of_span i C.U C.f C.g C.equations)
    (V := ⟨V.1,V.2,(restrictChart p i C V a).frame⟩) a (restrictForm p e ω)
  change _ = gysin p
    (⟨V.1,V.2,(restrictChart p i C V a).frame⟩ : FramedOpen p 4)
    (restrictChart p i C V a).f (restrictChart p i C V a).g i _
    (exteriorPullback (Ideal.Quotient.mkₐ k
      (ideal (restrictChart p i C V a).f (restrictChart p i C V a).g)) 2
      (restrictForm p a (restrictForm p e ω))) at h
  rw [restrictForm_comp] at h
  exact h

theorem chartValue_restrict_ambient {O P : X.Opens} (h : P ≤ O)
    (C : Chart p i) (e : C.U.1 ≤ P) (ω : Form k Γ(X,O) 2) :
    chartValue p i C e (restrictForm p h ω) = chartValue p i C (e.trans h) ω := by
  change gysin p _ _ _ _ _
      (exteriorPullback _ 2 (restrictForm p e (restrictForm p h ω))) = _
  rw [restrictForm_comp]
  rfl

/-- Two actual equation charts agree locally on the same ambient form.
The comparison uses the original smooth-immersion change-of-generators
matrix after restricting both charts to an actual common affine open. -/
theorem chartValue_agreement {O : X.Opens} (C D : Chart p i)
    (c : C.U.1 ≤ O) (d : D.U.1 ≤ O) (ω : Form k Γ(X,O) 2)
    (x : Z) (hxC : i x ∈ C.U.1) (hxD : i x ∈ D.U.1) :
    ∃ (T : X.affineOpens) (a : T.1 ≤ C.U.1) (b : T.1 ≤ D.U.1), i x ∈ T.1 ∧
      res p i a 2 (chartValue p i C c ω) = res p i b 2 (chartValue p i D d ω) := by
  have hx : i x ∈ C.U.1 ⊓ D.U.1 := ⟨hxC,hxD⟩
  obtain ⟨V',⟨hV,hfr⟩,hxV,hVW⟩ :=
    (Opens.isBasis_iff_nbhd.mp (CycleQ2FiniteExactAffineAtlas.isBasis p 4)) hx
  let V : X.affineOpens := ⟨V',hV⟩
  have a : V.1 ≤ C.U.1 := hVW.trans inf_le_left
  have b : V.1 ≤ D.U.1 := hVW.trans inf_le_right
  let C' := restrictChart p i C V a
  let D' := restrictChart p i D V b
  let F : FramedOpen p 4 := ⟨V.1,V.2,hfr⟩
  let ωV := restrictForm p (a.trans c) ω
  obtain ⟨T,m,hxT,hcomp⟩ := CycleQ2SmoothSurfaceCoefficientOverlap.exists_agreement
    (i ≫ p) p i rfl F x hxV C'.f C'.g D'.f D'.g C'.equations D'.equations ωV
  have mid : res p i m 2 (chartValue p i C' (a.trans c) ω) =
      res p i m 2 (chartValue p i D' (b.trans d) ω) := hcomp
  have left := chartValue_restrict p i C c V a ω
  have right := chartValue_restrict p i D d V b ω
  refine ⟨T,m.trans a,m.trans b,hxT,?_⟩
  rw [← res_comp, ← res_comp]
  exact (congrArg (res p i m 2) left).trans
    (mid.trans (congrArg (res p i m 2) right).symm)

theorem chartValue_agreement_at_ambient_point {O : X.Opens} (C D : Chart p i)
    (c : C.U.1 ≤ O) (d : D.U.1 ≤ O) (ω : Form k Γ(X,O) 2)
    (y : X) (hyC : y ∈ C.U.1) (hyD : y ∈ D.U.1) :
    ∃ (T : X.affineOpens) (a : T.1 ≤ C.U.1) (b : T.1 ≤ D.U.1), y ∈ T.1 ∧
      res p i a 2 (chartValue p i C c ω) = res p i b 2 (chartValue p i D d ω) := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy
    exact chartValue_agreement p i C D c d ω x hyC hyD
  · have hy' : y ∈ (C.U.1 ⊓ D.U.1) ⊓ complement i := ⟨⟨hyC,hyD⟩,hy⟩
    obtain ⟨T,hT,hyT,h⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hy'
    refine ⟨⟨T,hT⟩,(h.trans inf_le_left).trans inf_le_left,
      (h.trans inf_le_left).trans inf_le_right,hyT,?_⟩
    apply Ext.ext
    exact ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i T (h.trans inf_le_right))).eq_of_src _ _

structure ChartIn (O : X.Opens) where
  chart : Chart p i
  within : chart.U.1 ≤ O

def atlasOpen (O : X.Opens) : Option (ChartIn p i O) → X.Opens
  | none => O ⊓ complement i
  | some C => C.chart.U.1

def atlasLe (O : X.Opens) (n : Option (ChartIn p i O)) : atlasOpen p i O n ≤ O := by
  cases n with
  | none => exact inf_le_left
  | some C => exact C.within

def atlasValue (O : X.Opens) (ω : Form k Γ(X,O) 2)
    (n : Option (ChartIn p i O)) : Ext (support i (atlasOpen p i O n)) (term p 4 4) 2 := by
  cases n with
  | none => exact 0
  | some C => exact chartValue p i C.chart C.within ω

theorem atlas_cover (O : X.Opens) (y : X) (hy : y ∈ O) :
    ∃ n, y ∈ atlasOpen p i O n := by
  by_cases hy' : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy'
    obtain ⟨U,f,g,hx,hU,hfr,he⟩ := exists_chart (i ≫ p) p i rfl x O hy
    exact ⟨some ⟨⟨U,f,g,hfr,he⟩,hU⟩,hx⟩
  · exact ⟨none,hy,hy'⟩

theorem atlas_agreement (O : X.Opens) (ω : Form k Γ(X,O) 2)
    (m n : Option (ChartIn p i O)) (y : X)
    (hm : y ∈ atlasOpen p i O m) (hn : y ∈ atlasOpen p i O n) :
    ∃ (D : X.Opens) (d : D ≤ atlasOpen p i O m) (e : D ≤ atlasOpen p i O n), y ∈ D ∧
      res p i d 2 (atlasValue p i O ω m) = res p i e 2 (atlasValue p i O ω n) := by
  cases m with
  | none =>
    refine ⟨_ ⊓ _,inf_le_left,inf_le_right,⟨hm,hn⟩,?_⟩
    apply Ext.ext
    exact ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i _
        (inf_le_left.trans inf_le_right))).eq_of_src _ _
  | some C =>
    cases n with
    | none =>
      refine ⟨_ ⊓ _,inf_le_left,inf_le_right,⟨hm,hn⟩,?_⟩
      apply Ext.ext
      exact ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map_isZero
        (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i _
          (inf_le_right.trans inf_le_right))).eq_of_src _ _
    | some D =>
      obtain ⟨T,a,b,hyT,he⟩ := chartValue_agreement_at_ambient_point p i
        C.chart D.chart C.within D.within ω y hm hn
      exact ⟨T.1,a,b,hyT,he⟩

variable [NoetherianSpace X]

/-- Existence follows from the proved lower coefficient vanishing and
the actual two-chart comparisons; no gluing or trace premise is supplied. -/
theorem exists_product (O : X.Opens) (ω : Form k Γ(X,O) 2) :
    ∃ z : Ext (support i O) (term p 4 4) 2, ∀ n,
      res p i (atlasLe p i O n) 2 z = atlasValue p i O ω n :=
  CycleQ2SmoothSurfaceCoefficientDescent.exists_on p i O
    (atlasOpen p i O) (atlasLe p i O) (atlasValue p i O ω)
    (atlas_cover p i O) (atlas_agreement p i O ω)

/-- The globally normalized coefficient product on the actual ambient
open. Its normalization is the unchanged local logarithmic Gysin map. -/
def product (O : X.Opens) (ω : Form k Γ(X,O) 2) :
    Ext (support i O) (term p 4 4) 2 :=
  (exists_product p i O ω).choose

theorem product_atlas (O : X.Opens) (ω : Form k Γ(X,O) 2)
    (n : Option (ChartIn p i O)) :
    res p i (atlasLe p i O n) 2 (product p i O ω) = atlasValue p i O ω n :=
  (exists_product p i O ω).choose_spec n

theorem product_on_chart (O : X.Opens) (ω : Form k Γ(X,O) 2)
    (C : Chart p i) (e : C.U.1 ≤ O) :
    res p i e 2 (product p i O ω) = chartValue p i C e ω :=
  product_atlas p i O ω (some ⟨C,e⟩)

/-- On an equation chart the assembled map is precisely the coefficient
part of the published surface Gysin map after actual surface pullback. -/
theorem product_on_same_chart (C : Chart p i) (ω : Form k Γ(X,C.U.1) 2) :
    product p i C.U.1 ω = CycleQ2ActualSurfaceCoefficientGysin.onSurface p i C
      (exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i C.U.1) 2 ω) := by
  have h := product_on_chart p i C.U.1 ω C le_rfl
  rw [res_self] at h
  change product p i C.U.1 ω =
    gysin p (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i _
      (exteriorPullback (Ideal.Quotient.mkₐ k (ideal C.f C.g)) 2
        (restrictForm p le_rfl ω)) at h
  rw [restrictForm_self] at h
  exact h.trans (CycleQ2ActualSurfaceCoefficientGysin.onSurface_pullback p i C ω).symm

theorem product_zero (O : X.Opens) : product p i O 0 = 0 := by
  apply CycleQ2SmoothSurfaceCoefficientDescent.eq_of_local p i
  intro y hy
  obtain ⟨n,hn⟩ := atlas_cover p i O y hy
  refine ⟨atlasOpen p i O n,atlasLe p i O n,hn,?_⟩
  rw [product_atlas, map_zero]
  cases n with
  | none => rfl
  | some C => exact map_zero (chartValue p i C.chart C.within)

theorem product_add (O : X.Opens) (ω η : Form k Γ(X,O) 2) :
    product p i O (ω+η) = product p i O ω + product p i O η := by
  apply CycleQ2SmoothSurfaceCoefficientDescent.eq_of_local p i
  intro y hy
  obtain ⟨n,hn⟩ := atlas_cover p i O y hy
  refine ⟨atlasOpen p i O n,atlasLe p i O n,hn,?_⟩
  rw [map_add, product_atlas, product_atlas, product_atlas]
  cases n with
  | none => exact (zero_add _).symm
  | some C => exact map_add (chartValue p i C.chart C.within) ω η

def productAddHom (O : X.Opens) : Form k Γ(X,O) 2 →+
    Ext (support i O) (term p 4 4) 2 where
  toFun := product p i O
  map_zero' := product_zero p i O
  map_add' := product_add p i O

private theorem surfaceRestriction_natural {V W : X.Opens} (e : V ≤ W) :
    (restrict (i ≫ p) (i.preimage_mono e)).comp
        (CycleQ2LocalGysinProjection.surfaceRestriction p i W) =
      (CycleQ2LocalGysinProjection.surfaceRestriction p i V).comp (restrict p e) := by
  ext a
  exact (ConcreteCategory.congr_hom (i.naturality (homOfLE e).op) a).symm

/-- The global coefficient product kills every ambient form whose actual
restriction to the closed surface is zero. No chosen normal equations or
chosen ambient lift remain in this factorization statement. -/
theorem product_zero_of_surface_pullback_zero (O : X.Opens) (ω : Form k Γ(X,O) 2)
    (hω : exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i O) 2 ω = 0) :
    product p i O ω = 0 := by
  apply CycleQ2SmoothSurfaceCoefficientDescent.eq_of_local p i
  intro y hy
  by_cases hy' : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy'
    obtain ⟨U,f,g,hx,hU,hfr,he⟩ := exists_chart (i ≫ p) p i rfl x O hy
    let C : Chart p i := ⟨U,f,g,hfr,he⟩
    have hs : exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i U.1) 2
        (restrictForm p hU ω) = 0 := by
      change exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i U.1) 2
        (exteriorPullback (restrict p hU) 2 ω) = 0
      rw [← exteriorPullback_comp, ← surfaceRestriction_natural p i hU,
        exteriorPullback_comp, hω, map_zero]
    refine ⟨U.1,hU,hx,?_⟩
    rw [product_on_chart p i O ω C hU, map_zero]
    change gysin p (⟨C.U.1,C.U.2,C.frame⟩ : FramedOpen p 4) C.f C.g i _
      (exteriorPullback (Ideal.Quotient.mkₐ k (ideal C.f C.g)) 2
        (restrictForm p hU ω)) = 0
    rw [← CycleQ2ActualSurfaceCoefficientGysin.onSurface_pullback p i C, hs, map_zero]
  · refine ⟨O ⊓ complement i,inf_le_left,⟨hy,hy'⟩,?_⟩
    apply Ext.ext
    exact ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i _ inf_le_right)).eq_of_src _ _

theorem product_eq_of_surface_pullback_eq (O : X.Opens) (ω η : Form k Γ(X,O) 2)
    (h : exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i O) 2 ω =
      exteriorPullback (CycleQ2LocalGysinProjection.surfaceRestriction p i O) 2 η) :
    product p i O ω = product p i O η := by
  apply sub_eq_zero.mp
  have hz := product_zero_of_surface_pullback_zero p i O (ω-η) (by
    rw [map_sub, h, sub_self])
  calc
    product p i O ω - product p i O η = product p i O (ω-η) :=
      (map_sub (productAddHom p i O) ω η).symm
    _ = 0 := hz

/-- The assembled coefficient product commutes with the actual open
restrictions. This is the naturality needed before applying it to an
upper Čech one-cochain. -/
theorem product_restrict {V W : X.Opens} (e : V ≤ W) (ω : Form k Γ(X,W) 2) :
    res p i e 2 (product p i W ω) = product p i V (restrictForm p e ω) := by
  apply CycleQ2SmoothSurfaceCoefficientDescent.eq_of_local p i
  intro y hy
  by_cases hy' : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy'
    obtain ⟨U,f,g,hx,hU,hfr,he⟩ := exists_chart (i ≫ p) p i rfl x V hy
    let C : Chart p i := ⟨U,f,g,hfr,he⟩
    refine ⟨U.1,hU,hx,?_⟩
    rw [res_comp, product_on_chart p i W ω C (hU.trans e),
      product_on_chart p i V (restrictForm p e ω) C hU,
      chartValue_restrict_ambient]
  · refine ⟨V ⊓ complement i,inf_le_left,⟨hy,hy'⟩,?_⟩
    apply Ext.ext
    exact ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i _ inf_le_right)).eq_of_src _ _

end CycleQ2SmoothSurfaceCoefficientProduct
end

#print axioms CycleQ2SmoothSurfaceCoefficientProduct.chartValue_agreement
#print axioms CycleQ2SmoothSurfaceCoefficientProduct.exists_product
#print axioms CycleQ2SmoothSurfaceCoefficientProduct.product_on_chart
#print axioms CycleQ2SmoothSurfaceCoefficientProduct.product_on_same_chart
#print axioms CycleQ2SmoothSurfaceCoefficientProduct.product_zero_of_surface_pullback_zero
#print axioms CycleQ2SmoothSurfaceCoefficientProduct.product_restrict
