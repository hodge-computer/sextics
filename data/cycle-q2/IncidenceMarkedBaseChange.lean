import Proposal.IncidenceMarkedCut

/-!
# Base change of the marked incidence scheme

The generic curve after scalar extension is a closed subscheme of the
monic threefold. Its Cartesian square with the original test embedding
keeps track of both the spatial map and the projection to the time field.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField genericPoint)
open CycleQ2GenericSmoothCurveGraph
open CycleQ2IncidenceBoundaryGenericFiber (XL fromGeneric)
open CycleQ2IncidenceBoundaryProjection (spatialMap)
open CycleQ2IncidenceBoundaryDimension (test_image_square)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2IncidenceAtlasClass (testEmbedding testEmbedding_fst
  productInclusion_snd_assoc testEmbedding_inclusion_assoc)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2HodgeTwistCoefficientChange (morphism)

section Curve

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "J" => testEmbedding V t r c hc j a ha
local notation "d" => pullback.fst (j ≫ c) ambientToField
local notation "ω" => spatial (j ≫ c)

private theorem test_projection :
    (J) ≫ (ω) = (M).toImage ≫ (q) := by
  unfold spatial
  rw [← productInclusion_snd_assoc c j, testEmbedding_inclusion_assoc]
  simp only [spatialMap, Category.id_comp, Category.assoc, Scheme.Hom.toImage_imageι_assoc]
  erw [embeddingGeneric_toAmbient_assoc]

variable [IsIntegral C] (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
  (hv : v ≫ j = fromGeneric c)

local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)

include hv in
/-- The original incidence surface specializes to the generic curve
over the generic point of the time chart. -/
theorem marked_generic_square :
    ∃ w : (Y) ⟶ TestSurface V t a,
      IsPullback (x₂) w v ((J) ≫ (d)) ∧ w ≫ (J) ≫ (ω) = (x₁) ≫ (q) := by
  have hs : IsPullback (x₂) (x₁) (v ≫ j) (p) := by
    rw [hv]
    exact (IsPullback.of_hasPullback _ _).flip
  have hi : IsPullback (pullback.fst a (curveMap toRaw V t)) (M).toImage j (p) := by
    rw [Category.id_comp]
    exact test_image_square _ _ _ _ (test_square V t r j a ha)
  rw [testEmbedding_fst]
  refine ⟨_, hs.of_bot' hi, ?_⟩
  rw [test_projection, hi.lift_snd_assoc]

variable (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E]

local notation "e" => specBase (GenericField c) E
local notation "f" => fromSplit c j v hv E (monicProduct E)
local notation "T" => toBase (extendedCoeff E)
local notation "π" => morphism coeff (algebraMap genericField E)

/-- The ambient square above the extended time point. -/
theorem marked_ambient_square : IsPullback (T) (f) ((e) ≫ v) (d) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback (j ≫ c) ambientToField)
  · rw [fromSplit, pullback.lift_snd, extended_over_base c j v hv E]
    exact extended_cartesian E
  · exact (pullback.lift_fst _ _ _).symm

local notation "X" => pullback (e) (x₂)
local notation "y₁" => pullback.fst (e) (x₂)
local notation "y₂" => pullback.snd (e) (x₂)

/-- The base-changed curve is the closed pullback of the same test
embedding used by the incidence cup. -/
theorem marked_closed_embedding :
    ∃ (g : (X) ⟶ threefold (extendedCoeff E)) (_ : IsClosedImmersion g)
      (w : (X) ⟶ TestSurface V t a), IsPullback w g (J) (f) ∧
      g ≫ (T) = (y₁) ∧ g ≫ (π) = (y₂) ≫ (x₁) ≫ (q) := by
  obtain ⟨u, hu, hq⟩ := marked_generic_square V t r c hc j a ha v hv
  have h := (IsPullback.of_hasPullback (e) (x₂)).paste_vert hu
  have H := (marked_ambient_square c j v hv E).flip
  obtain ⟨g, hg, ht⟩ : ∃ g : (X) ⟶ threefold (extendedCoeff E),
      IsPullback ((y₂) ≫ u) g (J) (f) ∧ g ≫ (T) = (y₁) :=
    ⟨_, h.flip.of_bot' H, H.lift_snd _ _ _⟩
  refine ⟨g, MorphismProperty.of_isPullback hg inferInstance, _, hg, ht, ?_⟩
  rw [← fromSplit_spatial c j v hv E, ← Category.assoc g (f) (ω), ← hg.w,
    Category.assoc (y₂) u, Category.assoc (y₂) (u ≫ (J)), Category.assoc u, hq]

end Curve

section Sections

open CycleQ2IncidenceBoundaryProjection (rectangleEquiv baseEquiv rectangle_tmul)
open CycleQ2IncidencePencilSplit (SplitEquation)
open scoped TensorProduct

variable {L : Type} [Field L] (E : Type) [Field E] [Algebra L E]
  {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of L)) {O : Y.Opens} (hO : IsAffineOpen O)

local notation "e" => specBase L E
local notation "s" => pullback.fst (e) p
local notation "q" => pullback.snd (e) p
local notation "B" => Sec p O
local notation "α" => rectangleEquiv (e) rfl O hO (AlgEquiv.refl (R := L) (A₁ := B))

/-- Sections on the extended affine open, with the algebra structure
over the splitting field itself. -/
def extendedSections : E ⊗[L] (B) ≃ₐ[E] Sec (s) ((q) ⁻¹ᵁ O) where
  toRingEquiv := (α).toRingEquiv
  commutes' t := by
    change (α) (t ⊗ₜ[L] (1 : B)) = _
    rw [rectangle_tmul, map_one, map_one, mul_one]
    rfl

theorem extendedSections_one (b : B) :
    extendedSections E p hO ((1 : E) ⊗ₜ[L] b) =
      (secToΓ (s) ((q) ⁻¹ᵁ O)).symm ((q).app O (secToΓ p O b)) := by
  change (α) ((1 : E) ⊗ₜ[L] b) = _
  rw [rectangle_tmul, map_one, map_one, one_mul]
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (q) (U := O)) b

end Sections

section Closed

open CycleQ2AffineResidueEvaluation (sectionEquiv)

variable {E F : Type} [Field E] [CommRing F] [Algebra E F]
  {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of E))
  {W : X.Opens} (hW : IsAffineOpen W) (r : Sec s W →ₐ[E] F)

private def cutMap : Spec (CommRingCat.of F) ⟶ X :=
  Spec.map (CommRingCat.ofHom r.toRingHom : Γ(X,W) ⟶ CommRingCat.of F) ≫ hW.fromSpec

local notation "l" => cutMap s hW r

private theorem cutMap_base : (l) ≫ s = specBase E F := by
  have hs : Spec.map (CommRingCat.ofHom (secStrHom s W)) = hW.fromSpec ≫ s := by
    change Spec.map ((Scheme.ΓSpecIso _).inv ≫ s.appLE ⊤ W _) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top _) hW _
  erw [cutMap, Category.assoc, ← hs, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun e => r.commutes e)))

private theorem cutMap_closed [Module.Finite E F] [IsSeparated s] (hr : Function.Surjective r) :
    IsClosedImmersion (l) := by
  have : IsFinite ((l) ≫ s) := by
    rw [cutMap_base]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom r.toRingHom : Γ(X,W) ⟶ CommRingCat.of F)) :=
    IsClosedImmersion.spec_of_surjective _ hr
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ s, by unfold cutMap; infer_instance⟩

private theorem cutMap_kernel : RingHom.ker ((l).app W).hom = RingHom.ker r.toRingHom := by
  let φ : Γ(X,W) ⟶ CommRingCat.of F := CommRingCat.ofHom r.toRingHom
  have e : ⊤ = (l) ⁻¹ᵁ W := by
    rw [cutMap, Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  have ha : (l).appLE W ⊤ e.le = φ ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).inv := by
    apply Spec.map_injective
    apply (cancel_mono hW.fromSpec).mp
    rw [IsAffineOpen.SpecMap_appLE_fromSpec _ hW (isAffineOpen_top _),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, Spec.map_comp, Category.assoc]
    rfl
  have he : ∀ (P : (Spec (CommRingCat.of F)).Opens) (h : P = (l) ⁻¹ᵁ W),
      RingHom.ker ((l).appLE W P h.le).hom = RingHom.ker ((l).app W).hom := by
    rintro _ rfl
    rw [Scheme.Hom.appLE_eq_app]
  rw [← he ⊤ e, ha]
  exact RingHom.ker_comp_of_injective φ.hom (f := (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom)
    (ConcreteCategory.bijective_of_isIso _).injective

end Closed

section Quotient

open CycleQ2IncidencePencilSplit (SplitEquation)
open CycleQ2AffineResidueEvaluation (sectionEquiv)
open scoped TensorProduct

private theorem principal_kernel {E A B : Type} [Field E] [CommRing A] [CommRing B]
    [Algebra E A] [Algebra E B] (i : A ≃ₐ[E] B) (w : A) :
    RingHom.ker ((Ideal.Quotient.mkₐ E (Ideal.span {w})).comp i.symm.toAlgHom).toRingHom =
      Ideal.span {i w} := by
  change Ideal.comap i.toRingEquiv.symm (RingHom.ker
    (Ideal.Quotient.mkₐ E (Ideal.span {w})).toRingHom) = _
  erw [Ideal.Quotient.mkₐ_ker E (Ideal.span {w}), Ideal.comap_symm, Ideal.map_span, Set.image_singleton]
  rfl

variable {L : Type} [Field L] (E : Type) [Field E] [Algebra L E]
  {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of L)) {O : Y.Opens} (hO : IsAffineOpen O)

local notation "e" => specBase L E
local notation "s" => pullback.fst (e) p
local notation "q" => pullback.snd (e) p
local notation "B₀" => Sec p O

private theorem extended_affine (hO : IsAffineOpen O) : IsAffineOpen ((q) ⁻¹ᵁ O) := by
  let : IsAffineHom (e) := isAffineHom_of_isAffine _
  have : IsAffineHom (q) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (e) p) inferInstance
  exact hO.preimage _

private theorem cutMap_project {F : Type} [CommRing F] [Algebra E F]
    (r : E ⊗[L] (B₀) →ₐ[E] F) :
    cutMap (s) (extended_affine E p hO) (r.comp (extendedSections E p hO).symm.toAlgHom) ≫ (q) =
    Spec.map (CommRingCat.ofHom (r.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := L) (A := E) (B := Sec p O)).toRingHom) :
        Γ(Y,O) ⟶ CommRingCat.of F) ≫ hO.fromSpec := by
  let W := (q) ⁻¹ᵁ O
  let hW := extended_affine E p hO
  let ρ := r.comp (extendedSections E p hO).symm.toAlgHom
  let τ : Γ(pullback (e) p,W) ⟶ CommRingCat.of F := CommRingCat.ofHom ρ.toRingHom
  have h : (q).app O ≫ τ = CommRingCat.ofHom (r.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := L) (A := E) (B := Sec p O)).toRingHom) := by
    ext x
    change r ((extendedSections E p hO).symm
      ((secToΓ (s) W).symm ((q).app O x))) = r ((1 : E) ⊗ₜ[L] (show B₀ from x))
    exact congrArg r ((extendedSections E p hO).symm_apply_eq.mpr
      (extendedSections_one E p hO x).symm)
  have hq := IsAffineOpen.SpecMap_appLE_fromSpec (q) hO hW le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hq
  change (Spec.map τ ≫ hW.fromSpec) ≫ (q) = _
  rw [Category.assoc, ← hq, ← Category.assoc, ← Spec.map_comp, h]
  rfl

def primesOver (U : Y.Opens) : Set (PrimeSpectrum (B₀)) :=
  (hO.fromSpec ⁻¹ᵁ U : (Spec Γ(Y,O)).Opens).1

/-- Realize a split equation as a closed immersion into the extended
curve, even though the equation is only written on the affine overlap.
The morphism is proper because its source is finite over the field.
The kernel on the overlap is generated by the actual pulled equation. -/
theorem realize_split [IsSeparated p] (w : B₀) (U : Y.Opens)
    (hs : SplitEquation L E (B₀) w (primesOver p hO U)) :
    ∃ (Z : Scheme.{0}) (l : Z ⟶ pullback (e) p) (_ : IsClosedImmersion l),
      (∀ z, (l ≫ (q)) z ∈ U) ∧ (∀ z, (l ≫ (q)) z ∈ O) ∧
      RingHom.ker (l.app ((q) ⁻¹ᵁ O)).hom = Ideal.span {(q).app O (secToΓ p O w)} ∧
      ∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty (Sec (l ≫ (s)) ⊤ ≃ₐ[E] (ι → E)) := by
  let I := Ideal.span ({(1 : E) ⊗ₜ[L] w} : Set (E ⊗[L] B₀))
  let F := (E ⊗[L] B₀) ⧸ I
  let ψ := Ideal.Quotient.mkₐ E I
  obtain ⟨⟨ι, hi, hn, ⟨b⟩⟩, hμ⟩ := hs
  let : Module.Finite E F :=
    Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  let W := (q) ⁻¹ᵁ O
  let hW := extended_affine E p hO
  let i := extendedSections E p hO
  let r := ψ.comp i.symm.toAlgHom
  let l := cutMap (s) hW r
  have hr : Function.Surjective r :=
    (Ideal.Quotient.mkₐ_surjective E I).comp i.symm.surjective
  have : IsSeparated (s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (e) p).flip inferInstance
  refine ⟨_, l, cutMap_closed (s) hW r hr, ?_, ?_, ?_, ι, hi, hn, ?_⟩
  · intro z
    unfold l r i hW
    rw [cutMap_project]
    exact hμ z
  · intro z
    change l z ∈ W
    exact (hW.isoSpec.inv (Spec.map (CommRingCat.ofHom r.toRingHom) z)).property
  · have hk := principal_kernel i ((1 : E) ⊗ₜ[L] w)
    rw [show i _ = _ from extendedSections_one E p hO w] at hk
    exact (cutMap_kernel (s) hW r).trans hk
  · rw [show l ≫ (s) = _ from cutMap_base (s) hW r]
    exact ⟨(sectionEquiv E F).symm.trans b⟩

end Quotient

section Charts

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidenceSupported.Hyperplane (equation equation_res equation_mul
  equation_open PrincipalFiber)

variable {k : Type} [Field k] [CharZero k] {φ : CoeffRing →+* k}
    {Y Z : Scheme.{0}} (s : Y ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ threefold φ)
    (l : Z ⟶ Y) [IsClosedImmersion l] {V W : Y.Opens}
    {a c : Fin 4 → k} (b : Fin 4 → k)

private theorem change_frame (ha : W ≤ q ⁻¹ᵁ linearOpen φ a) (hc : W ≤ q ⁻¹ᵁ linearOpen φ c) :
    Ideal.span {secToΓ s W (equation s q ha b)} =
      Ideal.span {secToΓ s W (equation s q hc b)} := by
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← equation_mul s q ha hc b, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← equation_mul s q hc ha b, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

private theorem germ_res_ideal {W T : Y.Opens} (I : Ideal Γ(Y,W))
    (h : T ≤ W) (x : Y) (hx : x ∈ T) :
    (I.map (Y.presheaf.map (homOfLE h).op).hom).map (Y.presheaf.germ T x hx).hom =
      I.map (Y.presheaf.germ W x (h hx)).hom := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, Y.presheaf.germ_res]

private theorem ker_stalk_outside (hW : IsAffineOpen W) (x : Y) (hx : x ∈ W)
    (ho : x ∉ Set.range l) :
    (RingHom.ker (l.app W).hom).map (Y.presheaf.germ W x hx).hom = ⊤ := by
  have he : x ∉ (l.ker.support : Set Y) := by
    rwa [Scheme.Hom.support_ker, l.isClosedEmbedding.isClosed_range.closure_eq]
  change x ∉ l.ker.support at he
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) hx,
    Scheme.Hom.ker_apply, Scheme.mem_zeroLocus_iff] at he
  push Not at he
  obtain ⟨f, hf, hu⟩ := he
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) ((Y.mem_basicOpen f x hx).mp hu)

/-- Recover the equation on every affine frame from its value on one
affine neighborhood of the cut. -/
theorem kernel_from_overlap [Y.IsSeparated] (hV : IsAffineOpen V)
    (ha : V ≤ q ⁻¹ᵁ linearOpen φ a)
    (hk : RingHom.ker (l.app V).hom = Ideal.span {secToΓ s V (equation s q ha b)})
    (hr : ∀ z, l z ∈ V) (ho : ∀ y, q y ∉ linearOpen φ b → y ∈ V)
    (hW : IsAffineOpen W) (hc : W ≤ q ⁻¹ᵁ linearOpen φ c) :
    RingHom.ker (l.app W).hom = Ideal.span {secToΓ s W (equation s q hc b)} := by
  apply hW.ideal_ext_iff.mpr
  intro x hx
  by_cases h : x ∈ V
  · let T := W ⊓ V
    have ht : IsAffineOpen T := hW.inf hV
    have he : x ∈ T := ⟨hx, h⟩
    have hi : T ≤ W := inf_le_left
    have hj : T ≤ V := inf_le_right
    rw [← germ_res_ideal _ hi x he, ← germ_res_ideal (Ideal.span _) hi x he]
    congr 1
    erw [← l.ker_apply ⟨W, hW⟩, l.ker.map_ideal (U := ⟨T, ht⟩) (V := ⟨W, hW⟩) hi,
      ← l.ker.map_ideal (U := ⟨T, ht⟩) (V := ⟨V, hV⟩) hj, l.ker_apply, hk,
      Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    change Ideal.span {secToΓ s T (secRes s hj (equation s q ha b))} =
      Ideal.span {secToΓ s T (secRes s hi (equation s q hc b))}
    rw [equation_res, equation_res]
    exact change_frame s q b _ _
  · have hl : x ∉ Set.range l := by
      rintro ⟨z, rfl⟩
      exact h (hr z)
    have hu : x ∈ Y.basicOpen (secToΓ s W (equation s q hc b)) := by
      rw [equation_open]
      exact ⟨hx, not_not.mp (mt (ho x) h)⟩
    rw [ker_stalk_outside l hW x hx hl]
    symm
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
      (Ideal.mem_span_singleton_self _)) ((Y.mem_basicOpen _ x hx).mp hu)

private theorem pull_equation {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of k))
    (g : Y ⟶ X) (r : X ⟶ threefold φ) (he : g ≫ r = q) {P : X.Opens}
    (ha : P ≤ r ⁻¹ᵁ linearOpen φ a)
    (ha' : g ⁻¹ᵁ P ≤ q ⁻¹ᵁ linearOpen φ a) :
    g.app P (secToΓ sX P (equation sX r ha b)) =
      secToΓ s (g ⁻¹ᵁ P) (equation s q ha' b) := by
  subst q
  have h := KunnethPullbackAux.appLE_appLE_apply g r _ _ (g ⁻¹ᵁ P) ha le_rfl
    (CycleQ2HodgeBoundaryPencil.ratio φ a b _ le_rfl)
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

theorem principal_from_overlap [Y.IsSeparated] (hV : IsAffineOpen V)
    (ha : V ≤ q ⁻¹ᵁ linearOpen φ a)
    (hk : RingHom.ker (l.app V).hom = Ideal.span {secToΓ s V (equation s q ha b)})
    (hr : ∀ z, l z ∈ V) (ho : ∀ y, q y ∉ linearOpen φ b → y ∈ V)
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of k))
    (g : Y ⟶ X) [IsClosedImmersion g] (r : X ⟶ threefold φ) (he : g ≫ r = q)
    (P : FinAffineCover X) (A : Fin P.m → Fin 4 → k)
    (hA : ∀ i, P.open_ i ≤ r ⁻¹ᵁ linearOpen φ (A i)) :
    PrincipalFiber sX r A hA b g l := by
  intro i
  have hi : g ⁻¹ᵁ P.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i) := by
    rw [← he, Scheme.Hom.comp_preimage]
    exact g.preimage_mono (hA i)
  rw [pull_equation s q b sX g r he (hA i) hi]
  exact kernel_from_overlap s q l b hV ha hk hr ho ((P.isAffine i).preimage g) hi

end Charts

section Hyperplane

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidenceSupported.Hyperplane (equation PrincipalFiber)
open CycleQ2IncidencePencilSplit (SplitEquation)

variable {k L : Type} [Field k] [CharZero k] [Field L] {φ : CoeffRing →+* k}
  (E : Type) [Field E] [Algebra L E]
  {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of L)) [IsSeparated p]
  (sY : Y ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ threefold φ)

local notation "e" => specBase L E
local notation "s" => pullback.fst (e) p
local notation "d" => pullback.snd (e) p
local notation "T" => pullback (e) p

/-- Realize the split quotient of a linear equation on the original
curve as a closed fiber after base change. The ideal condition holds
on every choice of linear frames for the ambient cover. -/
theorem realize_hyperplane {O : Y.Opens} (hO : IsAffineOpen O)
    {a : Fin 4 → k} (ha : O ≤ q ⁻¹ᵁ linearOpen φ a)
    (b : Fin 4 → k) (ho : ∀ y, q y ∉ linearOpen φ b → y ∈ O)
    (U : Y.Opens) (hs : SplitEquation L E (Sec p O) (equation sY q ha b) (primesOver p hO U))
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of k))
    (g : (T) ⟶ X) [IsClosedImmersion g] (r : X ⟶ threefold φ) (he : g ≫ r = (d) ≫ q) :
    ∃ (Z : Scheme.{0}) (l : Z ⟶ (T)) (_ : IsClosedImmersion l),
      (∀ z, (l ≫ (d)) z ∈ U) ∧
      (∀ (P : FinAffineCover X) (A : Fin P.m → Fin 4 → k)
        (hA : ∀ i, P.open_ i ≤ r ⁻¹ᵁ linearOpen φ (A i)), PrincipalFiber sX r A hA b g l) ∧
      ∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty (Sec (l ≫ (s)) ⊤ ≃ₐ[E] (ι → E)) := by
  obtain ⟨Z, l, hl, hu, hr, hk, hι⟩ := realize_split E p hO (equation sY q ha b) U hs
  have : IsSeparated (s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (e) p).flip inferInstance
  have : (T).IsSeparated := by
    refine ⟨?_⟩
    rw [← terminal.comp_from (s)]
    infer_instance
  have hd : (d) ⁻¹ᵁ O ≤ ((d) ≫ q) ⁻¹ᵁ linearOpen φ a := (d).preimage_mono ha
  have hh := pull_equation (g ≫ sX) ((d) ≫ q) b sY (d) q rfl ha hd
  refine ⟨Z, l, hl, hu, ?_, hι⟩
  apply principal_from_overlap (g ≫ sX) ((d) ≫ q) l b (extended_affine E p hO) hd
    (hk.trans (congrArg (fun t => Ideal.span {t}) hh)) hr _ sX g r he
  exact fun y => ho ((d) y)

end Hyperplane

section Marked

open CycleQ2IncidenceBoundaryProjection (affine_overlap U₀ Uinf)
open CycleQ2IncidenceSupported.Hyperplane (pencil_zero PrincipalFiber)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2RelativeHodgePencil (lineMap)
open CycleQ2IncidencePencilSplit (marked_hyperplane_cut)

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V)
  (ha : j ≫ r = a ≫ inclusion V)

local notation "M" => fromTest V t r j a ha
local notation "p" => 𝟙 (Scheme.Hom.image (M)) ≫ Scheme.Hom.imageι (M) ≫ toCurve V t r
local notation "q" => spatialMap V t r c hc j a ha (𝟙 (Scheme.Hom.image (M)))
local notation "J" => testEmbedding V t r c hc j a ha

variable [IsIntegral C] (v : Spec (CommRingCat.of (GenericField c)) ⟶ D)
  (hv : v ≫ j = fromGeneric c)

local notation "Y" => XL c (p)
local notation "x₁" => pullback.fst (p) (fromGeneric c)
local notation "x₂" => pullback.snd (p) (fromGeneric c)

variable (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E]

local notation "e" => specBase (GenericField c) E
local notation "f" => fromSplit c j v hv E (monicProduct E)
local notation "T" => toBase (extendedCoeff E)
local notation "π" => morphism coeff (algebraMap genericField E)

local notation "X" => pullback (e) (x₂)
local notation "y₁" => pullback.fst (e) (x₂)
local notation "y₂" => pullback.snd (e) (x₂)

variable [IsOpenImmersion j] [Nonempty (TestSurface V t a)] [IsAlgClosed E]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "sL" => fromGeneric c ≫ c
local notation "line" => CycleQ2ProjectiveLineStructure.structureMap genericField
local notation "πₓ" => (x₁) ≫ (q)
local notation "sX" => (T) ≫ specBase genericField E

include hs in
/-- The marked fiber in the monic threefold. The chosen open is imposed
on the spatial projection before extending the coefficient field. -/
theorem marked_closed_fiber (F : (Y) ⟶ pullback (sL) (line)) [IsFinite F]
    (hF : F ≫ pullback.fst (sL) (line) = (x₂))
    (a₀ a₁ : Fin 4 → genericField)
    (h : ∀ x, (πₓ) x ∈ linearOpen coeff a₀ ⊔ linearOpen coeff a₁)
    (he : F ≫ pullback.snd (sL) (line) = lineMap coeff (πₓ) a₀ a₁ h)
    (U : (threefold coeff).Opens)
    (hu : ∀ x ∈ genericPoints (Y), (πₓ) x ∈ U) :
    ∃ (g : (X) ⟶ threefold (extendedCoeff E)) (_ : IsClosedImmersion g)
      (w : (X) ⟶ TestSurface V t a), IsPullback w g (J) (f) ∧
      g ≫ (T) = (y₁) ∧ g ≫ (π) = (y₂) ≫ (πₓ) ∧
      ∃ (u : genericFieldˣ) (Z : Scheme.{0}) (l : Z ⟶ (X)) (_ : IsClosedImmersion l),
        (∀ z, ((l ≫ g) ≫ (π)) z ∈ U) ∧
        (∀ (P : FinAffineCover (threefold (extendedCoeff E))) (A : Fin P.m → Fin 4 → genericField)
          (hA : ∀ i, P.open_ i ≤ (π) ⁻¹ᵁ linearOpen coeff (A i)),
          PrincipalFiber (sX) (π) A hA (a₁ - (u : genericField) • a₀) g l) ∧
        ∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty (Sec ((l ≫ g) ≫ (T)) ⊤ ≃ₐ[E] (ι → E)) := by
  obtain ⟨g, hg, w, hw, ht, hp⟩ := marked_closed_embedding V t r c hc j a ha v hv E
  obtain ⟨u, ho, hcut⟩ :=
    marked_hyperplane_cut V t r c j a ha hs hc F hF a₀ a₁ h he E ((πₓ) ⁻¹ᵁ U) hu
  have : IsProper (p) := inferInstance
  have : IsSeparated (x₂) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (p) (fromGeneric c)) inferInstance
  have h₀ : U₀ (sL) F ⊓ Uinf (sL) F ≤ (πₓ) ⁻¹ᵁ linearOpen coeff a₀ :=
    inf_le_left.trans (pencil_zero (sL) F (πₓ) a₀ a₁ h he).le
  obtain ⟨Z, l, hl, hr, hk, hι⟩ := realize_hyperplane E (x₂) ((x₂) ≫ (sL)) (πₓ)
    (affine_overlap (sL) F) h₀ (a₁ - (u : genericField) • a₀) ho ((πₓ) ⁻¹ᵁ U) hcut (sX) g (π) hp
  refine ⟨g, hg, w, hw, ht, hp, u, Z, l, hl, ?_, hk, ?_⟩
  · intro z
    rw [Category.assoc l g, hp]
    exact hr z
  · rw [Category.assoc l g, ht]
    exact hι

end Marked

section Gradient

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeNormalFirstChart (polynomial gradient_entry)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeEuler (F)
open CycleQ2IncidencePointTrace (chartRingEquiv GoodFiber)
open CycleQ2WeightedChartTransition (gradientOpen)
open CycleQ2NativeCanonicalContractionFaces (sectionMap_chartEquiv)
open CycleQ2IncidenceTimeTrace (pull_gradient)

variable {k E : Type} [Field k] [CharZero k] [Field E] [CharZero E] (φ : CoeffRing →+* k)

/-- Undo the permutation moving the cubic variable to the front of the
affine chart. Its partial derivative is the last projective normal. -/
theorem vertical_open :
    (threefold φ).basicOpen (chartRingEquiv φ (gradientEntry (polynomial φ 0) 0)) =
      gradientOpen φ 0 3 := by
  have he : finRotate 4 3 = 0 := rfl
  have hg := gradient_entry φ 0 3
  rw [he] at hg
  rw [hg, gradientOpen]
  exact congrArg (threefold φ).basicOpen
    (sectionMap_chartEquiv φ 0 (coordinateOpen φ 0) le_rfl (gradientEntry (F φ 0) 3))

omit [CharZero k] in
/-- The good-fiber condition can be tested before scalar extension. -/
theorem goodFiber_iff (ρ : k →+* E) {Z : Scheme.{0}} (j : Z ⟶ threefold (ρ.comp φ)) :
    GoodFiber (ρ.comp φ) j ↔ ∀ z, (j ≫ morphism φ ρ) z ∈ gradientOpen φ 0 3 := by
  rw [GoodFiber, vertical_open, ← pull_gradient]
  exact Set.range_subset_iff

end Gradient

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.marked_generic_square
#print axioms CycleQ2IncidenceCupGlobal.marked_ambient_square
#print axioms CycleQ2IncidenceCupGlobal.marked_closed_embedding
#print axioms CycleQ2IncidenceCupGlobal.extendedSections
#print axioms CycleQ2IncidenceCupGlobal.extendedSections_one
#print axioms CycleQ2IncidenceCupGlobal.realize_split
#print axioms CycleQ2IncidenceCupGlobal.kernel_from_overlap
#print axioms CycleQ2IncidenceCupGlobal.principal_from_overlap
#print axioms CycleQ2IncidenceCupGlobal.realize_hyperplane
#print axioms CycleQ2IncidenceCupGlobal.marked_closed_fiber

#print axioms CycleQ2IncidenceCupGlobal.vertical_open
#print axioms CycleQ2IncidenceCupGlobal.goodFiber_iff
