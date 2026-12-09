import Proposal.SupportedCoefficientGraph
import Proposal.GeometricSmoothSurfaceGysin

/-! Descent for the actual degree-two coefficient target of the smooth
surface Gysin construction. The lower supported coefficient groups vanish
because the actual smooth closed immersion has adapted regular equations.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SmoothSurfaceCoefficientDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2FramedCechFormRow (term adapted_augmentedRows)
open CycleQ2LocalPrincipalGysin (cover union_le supportedQuotient locus)
open CycleQ2ClosedGraphSupport (support complement union_eq_complement)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2AdaptedAffineFrame (ExactOnOpen)
open CycleQ2SupportedCechLower
  (restriction_bijective supported_zero_vanishing supported_one_vanishing)
open CycleQ2SmoothSurfaceGysin (Chart exists_chart adapted_chart)

variable {k : Type} [Field k] [CharZero k] {X Z : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]
  (i : Z ⟶ X) [IsClosedImmersion i] [SmoothOfRelativeDimension 2 (i ≫ p)]

local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0
private abbrev K : DerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  E.obj (term p 4 4)

/-- The original coefficient Ext restriction induced by the original
support-source map. -/
def res {V W : X.Opens} (e : V ≤ W) (n : ℕ) :
    Ext (support i W) (term p 4 4) n →+ Ext (support i V) (term p 4 4) n :=
  (Ext.mk₀ (supportMap
    (show V ⊓ complement i ≤ V from inf_le_left)
    (show W ⊓ complement i ≤ W from inf_le_left)
    (inf_le_inf e le_rfl) e).τ₃).precomp (term p 4 4) (zero_add n)

theorem res_hom {V W : X.Opens} (e : V ≤ W) (n : ℕ)
    (a : Ext (support i W) (term p 4 4) n) :
    (res p i e n a).hom = CycleQ2NoetherianSupport.res (complement i) e a.hom := by
  change ((Ext.mk₀ (supportMap
    (show V ⊓ complement i ≤ V from inf_le_left)
    (show W ⊓ complement i ≤ W from inf_le_left)
    (inf_le_inf e le_rfl) e).τ₃).comp a (zero_add n)).hom = _
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  rfl

theorem res_comp {D V W : X.Opens} (e : D ≤ V) (h : V ≤ W) (n : ℕ)
    (a : Ext (support i W) (term p 4 4) n) :
    res p i e n (res p i h n a) = res p i (e.trans h) n a := by
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp a (zero_add n)) (zero_add n) =
    (Ext.mk₀ _).comp a (zero_add n)
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    CycleQ2RelativeSupportComposition.supportMap_comp]

theorem res_self (W : X.Opens) (n : ℕ)
    (a : Ext (support i W) (term p 4 4) n) : res p i le_rfl n a = a := by
  have hm : CycleQ2SupportMV.inc (complement i) (le_rfl : W ≤ W) = 𝟙 _ := by
    apply (cancel_epi (CycleQ2SupportMV.π (complement i) W)).mp
    rw [CycleQ2SupportMV.natural, Category.comp_id]
    have he : CycleQ2InjectiveCech.freeOpenMap (le_rfl : W ≤ W) = 𝟙 _ :=
      CycleQ2MayerVietorisRestriction.freeOpenSheaf.map_id W
    rw [he, Category.id_comp]
  change (Ext.mk₀ (CycleQ2SupportMV.inc (complement i) (le_rfl : W ≤ W))).comp a
    (zero_add n) = a
  rw [hm, Ext.mk₀_id_comp]

/-- The two lower coefficient groups vanish on an adapted actual affine
chart. This uses the existing regular augmented Čech rows, with no
differential exactness or integration hypothesis. -/
theorem adapted_below_two (W : FramedOpen p 4) [IsNoetherianRing Γ(X,W.1)]
    (u : Fin 4 → Γ(X,W.1)) (hu : ExactOnOpen p u) (n : ℕ) (hn : n < 2) :
    Subsingleton (Ext (supportedQuotient (u 0) (u 1)) (term p 4 4) n) := by
  letI : Algebra k Γ(X,W.1) := (sectionCoefficients p W.1).toAlgebra
  obtain ⟨b,hb⟩ := hu
  have rows := adapted_augmentedRows p W u b hb
  have hr := restriction_bijective (cover (u 0) (u 1)) (union_le (u 0) (u 1))
    (term p 4 4) (rows.1 4) (rows.2 4)
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact supported_zero_vanishing _ _ _ hr.injective
  · exact supported_one_vanishing _ _ _ hr.surjective
      (CycleQ2FramedOpenFormCoefficients.term_acyclic p 4 W 4 0)

/-- At every ambient point, the original support restriction kills every
lower coefficient class on some genuine affine neighborhood. On the
surface this is an adapted equation chart; off the surface the source
itself is zero. -/
theorem local_hom_zero (n : ℕ) (hn : n < 2) (W : X.Opens)
    (a : E.obj (support i W) ⟶ (K p)⟦(n:ℤ)⟧)
    (y : X) (hy : y ∈ W) :
    ∃ (V : X.Opens) (e : V ≤ W), y ∈ V ∧
      CycleQ2NoetherianSupport.res (complement i) e a = 0 := by
  by_cases hy' : y ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hy'
    obtain ⟨U,f,g,hxU,hUW,hfr,hspan⟩ := exists_chart (i ≫ p) p i rfl x W hy
    let C : Chart p i := ⟨U,f,g,hfr,hspan⟩
    obtain ⟨T,e,hxT,w,hw,hf,hg⟩ := adapted_chart (i ≫ p) p i rfl C x hxU
    let F : FramedOpen p 4 := ⟨T.1,T.2,⟨w,hw⟩⟩
    letI : Smooth p := SmoothOfRelativeDimension.smooth 4 p
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsNoetherianRing Γ(X,T.1) := IsLocallyNoetherian.component_noetherian T
    have hzero := adapted_below_two p F w hw n hn
    have hl : locus (w 0) (w 1) = (T.1 : Set X) ∩ Set.range i := by
      rw [hf,hg]
      exact CycleQ2ClosedGraphRestriction.locus_restrict i e C.f C.g
        (CycleQ2SmoothTwoChartAgreement.locus_of_span i U C.f C.g C.equations)
    have he := union_eq_complement i (w 0) (w 1) hl
    have hQ {V' W' T' : X.Opens} (h : V' = W') (v : V' ≤ T') (w' : W' ≤ T') :
        CycleQ2RelativeOpenSupport.quotient v = CycleQ2RelativeOpenSupport.quotient w' := by
      subst W'
      rfl
    have hsrc : support i T.1 = supportedQuotient (w 0) (w 1) := hQ he.symm _ _
    have hsmall : Subsingleton (Ext (support i T.1) (term p 4 4) n) := by
      rw [hsrc]
      exact hzero
    have hhom : Subsingleton (E.obj (support i T.1) ⟶ (K p)⟦(n:ℤ)⟧) := by
      constructor
      intro a b
      obtain ⟨a',rfl⟩ := Ext.homEquiv.surjective a
      obtain ⟨b',rfl⟩ := Ext.homEquiv.surjective b
      exact congrArg Ext.hom (hsmall.elim a' b')
    exact ⟨T.1,e.trans hUW,hxT,hhom.allEq _ _⟩
  · refine ⟨W ⊓ complement i,inf_le_left,⟨hy,hy'⟩,?_⟩
    exact (E.map_isZero
      (CycleQ2SmoothTwoChartAgreement.isZero_support_off_graph i _ inf_le_right)).eq_of_src _ _

variable [NoetherianSpace X]

private theorem negative_hom_zero (W : X.Opens)
    (a : E.obj (support i W) ⟶ (K p)⟦(-1:ℤ)⟧) : a = 0 := by
  apply DerivedCategory.TStructure.t.zero_of_isLE_of_isGE a 0 1 (by decide)
  · infer_instance
  · exact DerivedCategory.TStructure.t.isGE_shift (K p) 0 (-1) 1 (by decide)

/-- The actual coefficient-support groups below degree two vanish on
every open of the Noetherian ambient fourfold. -/
theorem lower_hom_zero (n : ℕ) (hn : n < 2) (W : X.Opens)
    (a : E.obj (support i W) ⟶ (K p)⟦(n:ℤ)⟧) : a = 0 := by
  induction n generalizing W with
  | zero =>
    refine CycleQ2NoetherianSupport.eq_of_local (complement i) (K p) 0 ?_ (W := W) ?_
    · intro D f
      exact negative_hom_zero p i D f
    · intro y hy
      obtain ⟨V,e,hyV,he⟩ := local_hom_zero p i 0 hn W a y hy
      exact ⟨V,e,hyV,by
        simpa only [CycleQ2NoetherianSupport.res,CategoryTheory.Limits.comp_zero] using he⟩
  | succ n ih =>
    refine CycleQ2NoetherianSupport.eq_of_local (complement i) (K p) ((n+1:ℕ):ℤ)
      ?_ (W := W) ?_
    · intro D f
      have he : ((n+1:ℕ):ℤ)-1 = (n:ℤ) := by omega
      rw [he] at f
      exact ih (by omega) D f
    · intro y hy
      obtain ⟨V,e,hyV,he⟩ := local_hom_zero p i (n+1) hn W a y hy
      exact ⟨V,e,hyV,by
        simpa only [CycleQ2NoetherianSupport.res,CategoryTheory.Limits.comp_zero] using he⟩

theorem lower_ext_zero (n : ℕ) (hn : n < 2) (W : X.Opens)
    (a : Ext (support i W) (term p 4 4) n) : a = 0 := by
  apply Ext.ext
  rw [Ext.zero_hom]
  exact lower_hom_zero p i n hn W a.hom

/-- Equality in the coefficient target is detected on actual open
neighborhoods. The lower-group hypothesis is proved from the smooth
closed immersion inside this theorem. -/
theorem eq_of_local {W : X.Opens} {a b : Ext (support i W) (term p 4 4) 2}
    (h : ∀ y ∈ W, ∃ (V : X.Opens) (e : V ≤ W), y ∈ V ∧
      res p i e 2 a = res p i e 2 b) : a = b := by
  apply Ext.ext
  apply CycleQ2NoetherianSupport.eq_of_local (complement i) (K p) 2
    (fun V g => lower_hom_zero p i 1 (by decide) V g)
  intro y hy
  obtain ⟨V,e,hyV,he⟩ := h y hy
  refine ⟨V,e,hyV,?_⟩
  simpa only [res_hom] using congrArg Ext.hom he

/-- Locally compatible coefficient classes glue on every actual ambient
open. The gluing source and all restriction maps are the original
graph-support quotients. -/
theorem exists_on (O : X.Opens) {ι : Type*} (U : ι → X.Opens)
    (hU : ∀ n, U n ≤ O) (a : ∀ n, Ext (support i (U n)) (term p 4 4) 2)
    (cover : ∀ y ∈ O, ∃ n, y ∈ U n)
    (agree : ∀ n m (y : X), y ∈ U n → y ∈ U m →
      ∃ (D : X.Opens) (d : D ≤ U n) (e : D ≤ U m), y ∈ D ∧
        res p i d 2 (a n) = res p i e 2 (a m)) :
    ∃ z : Ext (support i O) (term p 4 4) 2, ∀ n, res p i (hU n) 2 z = a n := by
  obtain ⟨z,hz⟩ := CycleQ2NoetherianSupport.global_on (complement i) (K p) 2 O
    (fun V _ g => lower_hom_zero p i 1 (by decide) V g)
    U hU (fun n => (a n).hom) cover (by
      intro n m y hyU hyV
      obtain ⟨D,d,e,hyD,he⟩ := agree n m y hyU hyV
      refine ⟨D,d,e,hyD,?_⟩
      simpa only [res_hom] using congrArg Ext.hom he)
  obtain ⟨z',rfl⟩ := Ext.homEquiv.surjective z
  refine ⟨z',fun n => ?_⟩
  apply Ext.ext
  rw [res_hom]
  exact hz n

end CycleQ2SmoothSurfaceCoefficientDescent
end

#print axioms CycleQ2SmoothSurfaceCoefficientDescent.adapted_below_two
#print axioms CycleQ2SmoothSurfaceCoefficientDescent.lower_ext_zero
#print axioms CycleQ2SmoothSurfaceCoefficientDescent.eq_of_local
#print axioms CycleQ2SmoothSurfaceCoefficientDescent.exists_on
