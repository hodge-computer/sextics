import Proposal.IncidenceAtlasCharts

/-!
# The incidence atlas over the split generic point

Restrict the ambient cover to one affine neighbourhood of the time
point. The new affine rings are obtained by base change along a
localization followed by a separable extension.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open scoped TensorProduct

section Pullback

private theorem formallyEtale_of_etale {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} (h : f.Etale) : f.FormallyEtale := by
  let := f.toAlgebra
  let : Algebra.Etale A B := h
  exact Algebra.Etale.formallyEtale

private theorem formallyEtale_pushout {A B S C : CommRingCat.{0}} {a : A ⟶ B} {b : A ⟶ S}
    {c : B ⟶ C} {d : S ⟶ C} (sq : IsPushout a b c d) (h : b.hom.FormallyEtale) :
    c.hom.FormallyEtale := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let := d.hom.toAlgebra
  let := (c.hom.comp a.hom).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A S C := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  let : Algebra.IsPushout A B S C := CommRingCat.isPushout_iff_isPushout.mp sq
  let : Algebra.FormallyEtale A S := h
  exact Algebra.FormallyEtale.of_equiv (Algebra.IsPushout.equiv A B S C)

variable {Z Y X C : Scheme.{0}} {q : Y ⟶ Z} {f : Y ⟶ X} {e : Z ⟶ C} {p : X ⟶ C}
  {W : C.Opens} (sq : IsPullback q f e p)
  (hW : IsAffineOpen W) (he : ⊤ ≤ e ⁻¹ᵁ W)
  (het : (e.appLE W ⊤ he).hom.FormallyEtale)

include sq hW het in
private theorem pullback_app {U : X.Opens} (hU : IsAffineOpen U) (h : U ≤ p ⁻¹ᵁ W)
    [IsAffine Z] : (f.app U).hom.FormallyEtale := by
  have hu : f ⁻¹ᵁ U = f ⁻¹ᵁ U ⊓ q ⁻¹ᵁ ⊤ := by simp
  have hp := (isIso_pushoutSection_iff sq.flip he h hu).mp
    (isIso_pushoutSection_of_isAffineOpen sq.flip he h hu hW (isAffineOpen_top _) hU)
  rw [Scheme.Hom.appLE_eq_app] at hp
  exact formallyEtale_pushout hp het

private theorem restrict_app {V U : X.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (h : U ≤ V) (happ : (f.app U).hom.FormallyEtale) :
    (f.appLE V (f ⁻¹ᵁ U) (f.preimage_mono h)).hom.FormallyEtale := by
  have hr := formallyEtale_of_etale (Scheme.Hom.etale_appLE (𝟙 X) hV hU h)
  have eq := Scheme.Hom.appLE_comp_appLE f (𝟙 X) V U (f ⁻¹ᵁ U) h le_rfl
  simp only [Scheme.Hom.appLE_eq_app, Category.comp_id] at eq
  rw [← eq, CommRingCat.hom_comp]
  exact hr.comp happ

private theorem affine_inf {V : X.Opens} (hV : IsAffineOpen V) (p : X ⟶ C)
    [C.IsSeparated] (hW : IsAffineOpen W) : IsAffineOpen (V ⊓ p ⁻¹ᵁ W) := by
  let : IsAffine V.toScheme := hV
  let : IsAffineHom (V.ι ≫ p) := IsAffineHom.of_comp _ (terminal.from C)
  have h := (hW.preimage (V.ι ≫ p)).image_of_isOpenImmersion V.ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at h

include sq hW het in
private theorem pullback_cover [IsAffine Z] [C.IsSeparated] (R A : FinAffineCover X)
    (ρ : Refinement A R) :
    ∃ (B : FinAffineCover Y) (d : Fin B.m → Fin R.m) (hd : Subordinate f B R d),
      ∀ i, (f.appLE (A.open_ (ρ.index (d i))) (B.open_ i)
        ((hd i).trans (f.preimage_mono (ρ.le_open (d i))))).hom.FormallyEtale := by
  let U (i) := R.open_ i ⊓ p ⁻¹ᵁ W
  have hU (i) : IsAffineOpen (U i) := affine_inf (R.isAffine i) p hW
  let : IsAffineHom e := IsAffineHom.of_comp _ (terminal.from C)
  let : IsAffineHom f := MorphismProperty.of_isPullback sq inferInstance
  have cover : ⨆ i, f ⁻¹ᵁ U i = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show f y ∈ ⨆ i, R.open_ i by rw [R.covers]; trivial)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi, ?_⟩
    change (f ≫ p) y ∈ W
    rw [← sq.w]
    exact he (show q y ∈ (⊤ : Z.Opens) from trivial)
  let B : FinAffineCover Y := ⟨R.m, fun i => f ⁻¹ᵁ U i, fun i => (hU i).preimage f, cover⟩
  refine ⟨B, id, fun i => f.preimage_mono (show U i ≤ R.open_ i from inf_le_left), fun i => ?_⟩
  exact restrict_app (A.isAffine _) (hU i) (inf_le_left.trans (ρ.le_open i))
    (pullback_app sq hW he het (hU i) inf_le_right)

end Pullback

open CycleQ2CurveGenericSections (GenericField generic_mem)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2AffineResidueEvaluation (specBase)

section GenericTime
variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (E : Type) [Field E] [Algebra (GenericField c) E]
  [Algebra.IsSeparable (GenericField c) E]
local notation "L" => GenericField c

private theorem specApp {A B : Type} [Field A] [Field B] [Algebra A B]
    [Algebra.IsSeparable A B] (h : ⊤ ≤ specBase A B ⁻¹ᵁ ⊤) :
    ((specBase A B).appLE ⊤ ⊤ h).hom.FormallyEtale := by
  have eq : (specBase A B).appLE ⊤ ⊤ h =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom (algebraMap A B) ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact (specBase A B).appLE_eq_app
  have alg : (algebraMap A B).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isSeparable A B)
  rw [eq, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (formallyEtale_of_etale (.of_bijective (ConcreteCategory.bijective_of_isIso _))).comp
    (alg.comp (formallyEtale_of_etale (.of_bijective (ConcreteCategory.bijective_of_isIso _))))

private theorem genericApp {W : C.Opens} (hW : IsAffineOpen W) [Nonempty W]
    (h : ⊤ ≤ fromGeneric c ⁻¹ᵁ W) :
    ((fromGeneric c).appLE W ⊤ h).hom.FormallyEtale := by
  have eq : (fromGeneric c).appLE W ⊤ h =
      C.germToFunctionField W ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
    have hw := generic_mem W
    change (C.fromSpecStalk (genericPoint C)).appLE W ⊤ h = _
    erw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hw, Category.assoc, Category.assoc,
      ← Functor.map_comp]
  let : IsFractionRing Γ(C,W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C W hW
  have alg : (C.germToFunctionField W).hom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (Rₘ := C.functionField) (nonZeroDivisors Γ(C,W)))
  rw [eq]
  exact alg.comp (g := (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom)
    (formallyEtale_of_etale (.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of L)).inv)))

private theorem genericTime {W : C.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    ∃ h : ⊤ ≤ (specBase L E ≫ fromGeneric c) ⁻¹ᵁ W,
      ((specBase L E ≫ fromGeneric c).appLE W ⊤ h).hom.FormallyEtale := by
  have hu : ⊤ ≤ fromGeneric c ⁻¹ᵁ W := generic_le c (𝟙 C) (fromGeneric c) (Category.comp_id _) W
  have he := le_preimage_top (specBase L E) ⊤
  refine ⟨he.trans ((specBase L E).preimage_mono hu), ?_⟩
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ hu he, CommRingCat.hom_comp]
  exact (genericApp c hW hu).comp (specApp he)

end GenericTime

open CycleQ2IncidenceAtlasClass (testEmbedding testOpen_isSeparated)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2GeometricHodgeThreefold (threefold toBase)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated
local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  [IsIntegral C]

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "G" => incidenceAtlas V t r c hc j a ha hs
local notation "L" => GenericField c
local notation "d" => pullback.fst (j ≫ c) ambientToField

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

variable (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E] [Algebra.IsSeparable (GenericField c) E]

local notation "φ" => extendedCoeff E
local notation "s" => toBase (φ)
local notation "sX" => (s) ≫ specBase genericField E
local notation "P" => monicProduct E
local notation "fₑ" => fromSplit c j v hv E (P)
local notation "hf" => fromSplit_base c j v hv E (P)

local instance : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) := extended_smooth E
local instance : IsLocallyNoetherian (threefold (extendedCoeff E)) := by
  let : Smooth (s) := SmoothOfRelativeDimension.smooth 3 (s)
  exact LocallyOfFiniteType.isLocallyNoetherian (s)

/-- Over a separable splitting field, the pullback of the actual incidence atlas
agrees with the atlas of the base-changed immersion in coherent cohomology. -/
theorem atlasPullback : AtlasPullback V t r c hc j a ha hs v hv E := by
  intro Y' g _ w sq R ρ
  let : C.IsSeparated := testOpen_isSeparated c (𝟙 C)
  have hj : IsPullback (d) (𝟙 _) j ((d) ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have cart := (marked_ambient_square c j v hv E).paste_vert hj
  rw [Category.comp_id, Category.assoc, hv] at cart
  obtain ⟨W, hW, hm, _⟩ := exists_isAffineOpen_mem_and_subset
    (show _root_.genericPoint C ∈ (⊤ : C.Opens) from trivial)
  let : Nonempty W := ⟨⟨_, hm⟩⟩
  obtain ⟨he, het⟩ := genericTime c E hW
  obtain ⟨B, l, hl, hl'⟩ := pullback_cover cart hW he het R (G).V ρ
  exact Atlas.pullback_of_formallyEtale (hf) (G)
    (testEmbedding_ker V t r c hc j a ha hs) sq ρ B l hl hl'

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.atlasPullback
