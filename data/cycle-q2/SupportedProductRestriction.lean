import Proposal.GeometricLocalGysinProjection

/-! Restriction of the actual logarithmic two-form Gysin product.

The section equality is before either support boundary. The two derived
equalities retain the original relative support quotient and the original
closed-graph support map. They do not assume a global trace, a filtered lift
of the closure class, or a comparison of ordinary local restrictions.

Development source: not yet compiled against the pinned proposal.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2SupportedDoubleConnectingRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections freeOpen freeOpenSections freeOpenMap)
open CycleQ2RelativeOpenSupport (quotient shortExact)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2MayerVietorisRestriction (shortComplexMap)
open CycleQ2SupportedCechExt (doubleConnecting)

variable {X : TopCat.{0}}
local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _

private theorem boundary_restrict {S T : ShortComplex (AbSheaf X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (m : S ⟶ T)
    {F : AbSheaf X} {n : ℕ} (x : Ext T.X₁ F n) :
    (Ext.mk₀ m.τ₃).comp (hT.extClass.comp x rfl) (zero_add (1+n)) =
      hS.extClass.comp ((Ext.mk₀ m.τ₁).comp x (zero_add n)) rfl := by
  rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_naturality hT m]
  exact (Ext.comp_assoc (Ext.mk₀ m.τ₃) hT.extClass x
    (zero_add 1) rfl (by omega)).symm

/-- Source naturality of the original double boundary, also for maps of
Mayer--Vietoris sequences such as the signed interchange of the two opens. -/
theorem doubleConnecting_natural_source
    (S T : (Opens.grothendieckTopology X).MayerVietorisSquare)
    {W W' : Opens X} (h : S.X₄ ≤ W) (h' : T.X₄ ≤ W')
    (u : S.X₄ ≤ T.X₄) (w : W ≤ W') (f : S.shortComplex ⟶ T.shortComplex)
    (hf : f.τ₃ = freeOpenMap u) (F : AbSheaf X)
    (s : Sections F T.X₁) (s' : Sections F S.X₁)
    (hs : f.τ₁ ≫ (freeOpenSections F T.X₁).symm s =
      (freeOpenSections F S.X₁).symm s') :
    (Ext.mk₀ (supportMap h h' u w).τ₃).comp
        (doubleConnecting T h' F s) (zero_add 2) =
      doubleConnecting S h F s' := by
  let m := supportMap h h' u w
  let z := (freeOpenSections F T.X₁).symm s
  let z' := (freeOpenSections F S.X₁).symm s'
  change (Ext.mk₀ m.τ₃).comp
      ((shortExact h').extClass.comp
        (T.shortComplex_shortExact.extClass.comp (Ext.mk₀ z) rfl) rfl) (zero_add 2) =
    (shortExact h).extClass.comp
      (S.shortComplex_shortExact.extClass.comp (Ext.mk₀ z') rfl) rfl
  rw [boundary_restrict (shortExact h) (shortExact h') m]
  change (shortExact h).extClass.comp
      ((Ext.mk₀ (freeOpenMap u)).comp
        (T.shortComplex_shortExact.extClass.comp (Ext.mk₀ z) rfl) (zero_add 1)) rfl = _
  rw [← hf, boundary_restrict S.shortComplex_shortExact T.shortComplex_shortExact f,
    Ext.mk₀_comp_mk₀]
  exact congrArg (fun t => (shortExact h).extClass.comp
    (S.shortComplex_shortExact.extClass.comp (Ext.mk₀ t) rfl) rfl) hs

/-- The two genuine source boundaries are natural under refinement of
both principal opens and of their ambient open. This equality is in Ext,
before passing from the coefficient sheaf into the de Rham complex. -/
theorem doubleConnecting_restrict
    {U' V' U V W' W : Opens X} (hU : U' ≤ U) (hV : V' ≤ V)
    (h' : U' ⊔ V' ≤ W') (h : U ⊔ V ≤ W) (hW : W' ≤ W)
    (F : AbSheaf X) (s : Sections F (U ⊓ V)) :
    (Ext.mk₀ (supportMap h' h (sup_le_sup hU hV) hW).τ₃).comp
        (doubleConnecting (Opens.mayerVietorisSquare U V) h F s) (zero_add 2) =
      doubleConnecting (Opens.mayerVietorisSquare U' V') h' F
        (F.obj.map (homOfLE (inf_le_inf hU hV)).op s) := by
  let S := Opens.mayerVietorisSquare U V
  let S' := Opens.mayerVietorisSquare U' V'
  let m := shortComplexMap hU hV
  let u := supportMap h' h (sup_le_sup hU hV) hW
  let z : freeOpen (U ⊓ V) ⟶ F := (freeOpenSections F (U ⊓ V)).symm s
  let z' : freeOpen (U' ⊓ V') ⟶ F := (freeOpenSections F (U' ⊓ V')).symm
    (F.obj.map (homOfLE (inf_le_inf hU hV)).op s)
  have hz : m.τ₁ ≫ z = z' := by
    apply (freeOpenSections F (U' ⊓ V')).injective
    change freeOpenSections F (U' ⊓ V')
        (freeOpenMap (inf_le_inf hU hV) ≫ z) = _
    rw [CycleQ2InjectiveCech.freeOpenSections_naturality]
    simp only [z, z', AddEquiv.apply_symm_apply]
  change (Ext.mk₀ u.τ₃).comp
      ((shortExact h).extClass.comp
        (S.shortComplex_shortExact.extClass.comp (Ext.mk₀ z) rfl) rfl) (zero_add 2) =
    (shortExact h').extClass.comp
      (S'.shortComplex_shortExact.extClass.comp (Ext.mk₀ z') rfl) rfl
  rw [boundary_restrict (shortExact h') (shortExact h) u]
  change (shortExact h').extClass.comp
      ((Ext.mk₀ m.τ₃).comp
        (S.shortComplex_shortExact.extClass.comp (Ext.mk₀ z) rfl) (zero_add 1)) rfl = _
  rw [boundary_restrict S'.shortComplex_shortExact S.shortComplex_shortExact m,
    Ext.mk₀_comp_mk₀, hz]

end CycleQ2SupportedDoubleConnectingRestriction

namespace CycleQ2OrdinaryExteriorSurjectivity

open Module
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (onePullback exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap_wedge)

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

/-- The original semilinear Kähler pullback is surjective for a surjective
algebra homomorphism. -/
theorem onePullback_surjective (φ : A →ₐ[K] B) (hφ : Function.Surjective φ) :
    Function.Surjective (onePullback φ) := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algHom φ
  exact KaehlerDifferential.map_surjective_of_surjective K K A B hφ

/-- Surjectivity holds for the original semilinear exterior pullback,
including its change of coefficient ring. -/
theorem exteriorPullback_surjective (φ : A →ₐ[K] B)
    (hφ : Function.Surjective φ) (n : ℕ) :
    Function.Surjective (exteriorPullback φ n) := by
  have h₁ := onePullback_surjective φ hφ
  intro η
  have hη : η ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    choose w hw using fun j => h₁ (v j)
    refine ⟨exteriorPower.ιMulti A n w, ?_⟩
    rw [exteriorPullback, exteriorMap_wedge]
    exact congrArg (exteriorPower.ιMulti B n) (funext hw)
  | zero => exact ⟨0, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a+b, map_add _ _ _⟩
  | smul b x _ hx =>
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨x, rfl⟩ := hx
    exact ⟨a • x, (exteriorPullback φ n).map_smulₛₗ a x⟩

end CycleQ2OrdinaryExteriorSurjectivity

namespace CycleQ2SupportedProductRestriction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2IntrinsicFramedAffineSite (FramedOpen)
open CycleQ2FramedCechFormRow (term coordinates coordinates_restrict intersection first second)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback onePullback)
open CycleQ2AffineDeRhamFunctorial (exteriorPullback_comp)
open CycleQ2LocalGysinProjection (cup22 exteriorMap_cup22)
open CycleQ2LocalPrincipalGysin (cover locus union_le)
open CycleQ2LocalPrincipalRestriction (res basic_le)
open CycleQ2PrincipalLogSupportClass (restrictionUnit restrictionUnit_val)
open CycleQ2PrincipalLogRestriction (unit_restrict)
open CycleQ2IntrinsicLogSupportClass (logForm ordinaryRestrict)
open CycleQ2IntrinsicPrincipalScale (log_restrict)
open CycleQ2RelativeSupportRefinement (supportMap)
open CycleQ2RelativeSupportComparison (pullback_class)
open CycleQ2RelativeSupportComposition (supportMap_comp)
open CycleQ2RelativeOpenSupport (relativeOfSection)
open CycleQ2FourfoldTopSupport (complex target shifted_closed)
open CycleQ2DoubleGysinCotangent (ideal intersectionRing)
open CycleQ2DoubleGysinTwoDeRham
  (productSection gysinTwo gysinTwo_projection graphSourceMap graphGysinTwo
    graphGysinTwo_eq_precomp)
open CycleQ2ClosedGraphSupport (complement union_eq_complement)
open CycleQ2ClosedGraphRestriction (locus_restrict)
open CycleQ2SupportedCechExt (doubleConnecting)
open CycleQ2SupportedDoubleConnectingRestriction (doubleConnecting_restrict)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 4 p]

local instance (O : X.Opens) : Algebra k Γ(X,O) :=
  (sectionCoefficients p O).toAlgebra
local instance : HasExt.{1} (AbSheaf (show TopCat from X)) := HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from X)) :=
  HasDerivedCategory.standard _

private abbrev E := DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0

private theorem unit_res {V W : X.Opens} (e : V ≤ W) (f : Γ(X,W))
    {T : X.Opens} (h : T ≤ X.basicOpen (res e f)) :
    restrictionUnit (res e f) h =
      restrictionUnit f (h.trans (basic_le e f)) := by
  apply Units.ext
  rw [restrictionUnit_val, restrictionUnit_val]
  dsimp only [res]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact congrArg (fun a => X.presheaf.map a f) (Subsingleton.elim _ _)

variable {W V : FramedOpen p 4} (e : V.1 ≤ W.1) (f g : Γ(X,W.1))

private theorem ideal_restrict :
    ideal f g ≤ (ideal (res e f) (res e g)).comap (restrict p e) := by
  apply Ideal.span_le.mpr
  intro a ha
  change restrict p e a ∈ ideal (res e f) (res e g)
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · change res e f ∈ Ideal.span {res e f, res e g}
    exact Ideal.subset_span (by simp)
  · rcases Set.mem_singleton_iff.mp ha with rfl
    change res e g ∈ Ideal.span {res e f, res e g}
    exact Ideal.subset_span (by simp)

/-- Restriction on the literal two-equation quotient rings, induced by
the original scheme restriction and the same ordered pair of equations. -/
def quotientRestrict : intersectionRing f g →ₐ[k]
    intersectionRing (res e f) (res e g) :=
  Ideal.quotientMapₐ (ideal (res e f) (res e g)) (restrict p e)
    (ideal_restrict p e f g)

theorem quotientRestrict_comp :
    (quotientRestrict p e f g).comp (Ideal.Quotient.mkₐ k (ideal f g)) =
      (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))).comp (restrict p e) := by
  ext a
  rfl

/-- Equality of the actual top-form sections on the restricted double
principal intersection, before taking either source boundary. -/
theorem productSection_restrict (ω : Form k Γ(X,W.1) 2) :
    (term p 4 4).obj.map
        (homOfLE (inf_le_inf (basic_le e f) (basic_le e g))).op
        (productSection p W f g ω) =
      productSection p V (res e f) (res e g)
        (exteriorPullback (restrict p e) 2 ω) := by
  let B := intersection p 4 W f g
  let C := intersection p 4 V (res e f) (res e g)
  let h : C.1 ≤ B.1 := inf_le_inf (basic_le e f) (basic_le e g)
  let j : C ⟶ B := homOfLE h
  let a := restrictionUnit f (first p 4 W f g).le
  let b := restrictionUnit g (second p 4 W f g).le
  let a' := restrictionUnit (res e f) (first p 4 V (res e f) (res e g)).le
  let b' := restrictionUnit (res e g) (second p 4 V (res e f) (res e g)).le
  let hB : B.1 ≤ W.1 := (first p 4 W f g).le.trans (X.basicOpen_le f)
  let hC : C.1 ≤ V.1 :=
    (first p 4 V (res e f) (res e g)).le.trans (X.basicOpen_le (res e f))
  have ha : Units.map (restrict p h).toRingHom a = a' :=
    (unit_restrict f inf_le_left h).trans (unit_res e f inf_le_left).symm
  have hb : Units.map (restrict p h).toRingHom b = b' :=
    (unit_restrict g inf_le_right h).trans (unit_res e g inf_le_right).symm
  have hlog : exteriorPullback (restrict p h) 2 (logForm p 4 B a b) =
      logForm p 4 C a' b' := by
    change ordinaryRestrict p 4 B j (logForm p 4 B a b) = _
    rw [log_restrict, ha, hb]
  have hω : exteriorPullback (restrict p h) 2
        (exteriorPullback (restrict p hB) 2 ω) =
      exteriorPullback (restrict p hC) 2
        (exteriorPullback (restrict p e) 2 ω) := by
    rw [← exteriorPullback_comp, ← exteriorPullback_comp,
      ← CycleQ2FramedAffineSite.restrict_comp,
      ← CycleQ2FramedAffineSite.restrict_comp]
  apply (coordinates p 4 C 4).injective
  rw [coordinates_restrict p 4 j 4]
  simp only [productSection, AddEquiv.apply_symm_apply]
  change exteriorPullback (restrict p h) 4
      (cup22 (logForm p 4 B a b) (exteriorPullback (restrict p hB) 2 ω)) =
    cup22 (logForm p 4 C a' b')
      (exteriorPullback (restrict p hC) 2 (exteriorPullback (restrict p e) 2 ω))
  exact (exteriorMap_cup22 (restrict p h).toRingHom (onePullback (restrict p h))
      (logForm p 4 B a b) (exteriorPullback (restrict p hB) 2 ω)).trans
    (congrArg₂ cup22 hlog hω)

/-- Coefficient-level naturality of the original surface two-form Gysin
map. Retaining this Ext equality allows coherent gluing before the top
form term is included in the full de Rham complex. -/
theorem supportedGysinTwo_projection_restrict (ω : Form k Γ(X,W.1) 2) :
    (Ext.mk₀ (supportMap (union_le (res e f) (res e g)) (union_le f g)
        (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃).comp
        (CycleQ2DoubleGysinTwoSupported.supportedGysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω)) (zero_add 2) =
      CycleQ2DoubleGysinTwoSupported.supportedGysinTwo p V (res e f) (res e g)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))) 2
          (exteriorPullback (restrict p e) 2 ω)) := by
  rw [CycleQ2DoubleGysinTwoSupported.supportedGysinTwo_projection,
    CycleQ2DoubleGysinTwoSupported.supportedGysinTwo_projection]
  change (Ext.mk₀ (supportMap (union_le (res e f) (res e g)) (union_le f g)
      (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃).comp
      (doubleConnecting (cover f g) (union_le f g) (term p 4 4)
        (productSection p W f g ω)) (zero_add 2) =
    doubleConnecting (cover (res e f) (res e g)) (union_le (res e f) (res e g))
      (term p 4 4) (productSection p V (res e f) (res e g)
        (exteriorPullback (restrict p e) 2 ω))
  rw [doubleConnecting_restrict, productSection_restrict]

/-- Naturality on every ordinary two-form of the actual equation
quotient. The lift used in the proof is supplied by the quotient map,
and is not an additional hypothesis. -/
theorem supportedGysinTwo_restrict (η : Form k (intersectionRing f g) 2) :
    (Ext.mk₀ (supportMap (union_le (res e f) (res e g)) (union_le f g)
        (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃).comp
        (CycleQ2DoubleGysinTwoSupported.supportedGysinTwo p W f g η) (zero_add 2) =
      CycleQ2DoubleGysinTwoSupported.supportedGysinTwo p V (res e f) (res e g)
        (exteriorPullback (quotientRestrict p e f g) 2 η) := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (Ideal.Quotient.mkₐ k (ideal f g)) Ideal.Quotient.mk_surjective 2 η
  rw [← exteriorPullback_comp, quotientRestrict_comp, exteriorPullback_comp]
  exact supportedGysinTwo_projection_restrict p e f g ω

private theorem relativeOfSection_congr
    {K : CochainComplex (AbSheaf (show TopCat from X)) ℤ} (q : ℤ)
    (S : (Opens.grothendieckTopology (show TopCat from X)).MayerVietorisSquare)
    {O : X.Opens} (h : S.X₄ ≤ O)
    {a b : ((K⟦q⟧).X 0).obj.obj (op S.X₁)}
    (ha : ((K⟦q⟧).d 0 1).hom.app (op S.X₁) a = 0)
    (hb : ((K⟦q⟧).d 0 1).hom.app (op S.X₁) b = 0) (hab : a = b) :
    relativeOfSection q S h a ha = relativeOfSection q S h b hb := by
  subst b
  rfl

/-- Restriction commutes with the original two-form Gysin map on an
ambient two-form, with the same two support boundaries and coefficient +1.
The ambient two-form is arbitrary: no closedness assumption is needed. -/
theorem gysinTwo_projection_restrict (ω : Form k Γ(X,W.1) 2) :
    E.map (supportMap (union_le (res e f) (res e g)) (union_le f g)
        (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃ ≫
        gysinTwo p W f g
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) =
      gysinTwo p V (res e f) (res e g)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))) 2
          (exteriorPullback (restrict p e) 2 ω)) := by
  rw [gysinTwo_projection, gysinTwo_projection]
  have hr := pullback_class (K := complex p) 4 (basic_le e f) (basic_le e g)
    (union_le (res e f) (res e g)) (union_le f g) e
    (productSection p W f g ω)
    (shifted_closed p (cover f g).X₁ (productSection p W f g ω))
  refine hr.trans ?_
  exact relativeOfSection_congr 4 _ _ _ _ (productSection_restrict p e f g ω)

theorem gysinTwo_restrict (η : Form k (intersectionRing f g) 2) :
    E.map (supportMap (union_le (res e f) (res e g)) (union_le f g)
        (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃ ≫
        gysinTwo p W f g η =
      gysinTwo p V (res e f) (res e g)
        (exteriorPullback (quotientRestrict p e f g) 2 η) := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (Ideal.Quotient.mkₐ k (ideal f g)) Ideal.Quotient.mk_surjective 2 η
  rw [← exteriorPullback_comp, quotientRestrict_comp, exteriorPullback_comp]
  exact gysinTwo_projection_restrict p e f g ω

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (he : locus f g = (W.1 : Set X) ∩ Set.range i)

/-- The genuine graph-source refinement commutes with restricting both
equations and the ambient open. This equality is in the sheaf category,
before any derived functor is applied. -/
theorem graphSourceMap_restrict :
    (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃ ≫ graphSourceMap p W f g i he =
      graphSourceMap p V (res e f) (res e g) i (locus_restrict i e f g he) ≫
        (supportMap (union_le (res e f) (res e g)) (union_le f g)
          (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃ := by
  unfold graphSourceMap
  exact (supportMap_comp
    (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
    (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
    (union_le f g) (inf_le_inf e le_rfl)
    (union_eq_complement i f g he).ge e le_rfl).trans
      (supportMap_comp
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (union_le (res e f) (res e g)) (union_le f g)
        (union_eq_complement i (res e f) (res e g)
          (locus_restrict i e f g he)).ge
        (sup_le_sup (basic_le e f) (basic_le e g)) le_rfl e).symm

/-- The local supported Gysin product is natural on the actual closed-graph
support. In particular this comparison keeps the supported normalization
needed for gluing; it does not pass through the vanishing ordinary local
restriction of the graph cycle class. -/
theorem graphGysinTwo_projection_restrict (ω : Form k Γ(X,W.1) 2) :
    E.map (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃ ≫
        graphGysinTwo p W f g i he
          (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) =
      graphGysinTwo p V (res e f) (res e g) i (locus_restrict i e f g he)
        (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))) 2
          (exteriorPullback (restrict p e) 2 ω)) := by
  let m := (supportMap
    (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
    (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
    (inf_le_inf e le_rfl) e).τ₃
  let a := graphSourceMap p W f g i he
  let b := graphSourceMap p V (res e f) (res e g) i (locus_restrict i e f g he)
  let u := (supportMap (union_le (res e f) (res e g)) (union_le f g)
    (sup_le_sup (basic_le e f) (basic_le e g)) e).τ₃
  have hs : m ≫ a = b ≫ u := graphSourceMap_restrict p e f g i he
  have hm : E.map m ≫ E.map a = E.map b ≫ E.map u := by
    rw [← E.map_comp, hs, E.map_comp]
  rw [graphGysinTwo_eq_precomp, graphGysinTwo_eq_precomp]
  change E.map m ≫ E.map a ≫
      gysinTwo p W f g (exteriorPullback (Ideal.Quotient.mkₐ k (ideal f g)) 2 ω) =
    E.map b ≫ gysinTwo p V (res e f) (res e g)
      (exteriorPullback (Ideal.Quotient.mkₐ k (ideal (res e f) (res e g))) 2
        (exteriorPullback (restrict p e) 2 ω))
  rw [← Category.assoc, hm, Category.assoc]
  exact congrArg (fun c => E.map b ≫ c) (gysinTwo_projection_restrict p e f g ω)

/-- The graph-support refinement is natural for every surface two-form,
with the actual quotient restriction and no ambient lift among its inputs. -/
theorem graphGysinTwo_restrict (η : Form k (intersectionRing f g) 2) :
    E.map (supportMap
        (show V.1 ⊓ complement i ≤ V.1 from inf_le_left)
        (show W.1 ⊓ complement i ≤ W.1 from inf_le_left)
        (inf_le_inf e le_rfl) e).τ₃ ≫
        graphGysinTwo p W f g i he η =
      graphGysinTwo p V (res e f) (res e g) i (locus_restrict i e f g he)
        (exteriorPullback (quotientRestrict p e f g) 2 η) := by
  obtain ⟨ω, rfl⟩ := CycleQ2OrdinaryExteriorSurjectivity.exteriorPullback_surjective
    (Ideal.Quotient.mkₐ k (ideal f g)) Ideal.Quotient.mk_surjective 2 η
  rw [← exteriorPullback_comp, quotientRestrict_comp, exteriorPullback_comp]
  exact graphGysinTwo_projection_restrict p e f g i he ω

#print axioms productSection_restrict
#print axioms supportedGysinTwo_projection_restrict
#print axioms supportedGysinTwo_restrict
#print axioms gysinTwo_projection_restrict
#print axioms graphSourceMap_restrict
#print axioms graphGysinTwo_projection_restrict
#print axioms graphGysinTwo_restrict

end CycleQ2SupportedProductRestriction

#print axioms CycleQ2SupportedDoubleConnectingRestriction.doubleConnecting_restrict
