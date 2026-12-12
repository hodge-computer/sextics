import Proposal.IncidenceCutResidues

/-!
# The exceptional projection fibers are finite closed sets

The quotient of the monic affine algebra by the horizontal parameters
is spanned by the first three powers of the vertical coordinate. The
exceptional set of the translated cover lies in the spectrum of this
quotient, and is closed in the entire threefold.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

section Algebra

open MvPolynomial
variable {E B : Type} [Field E] [CommRing B] [Algebra E B]

private theorem finite_cubic (f : MvPolynomial (Fin 4) E →ₐ[E] B)
    (hf : Function.Surjective f) (s : Fin 3 → E)
    (hs : ∀ j, f (X j.succ) = algebraMap E B (s j))
    (c : Fin 3 → E) (h : equation (algebraMap E B ∘ c) (f (X 0)) = 0) :
    Module.Finite E B := by
  let z := f (X 0)
  let S : Set B := {1, z, z ^ 2}
  let M := Submodule.span E S
  have h₀ : (1 : B) ∈ M := Submodule.subset_span (by simp [S])
  have h₁ : z ∈ M := Submodule.subset_span (by simp [S])
  have h₂ : z ^ 2 ∈ M := Submodule.subset_span (by simp [S])
  have ha (a : E) : algebraMap E B a ∈ M := by
    simpa only [Algebra.smul_def, mul_one] using M.smul_mem a h₀
  have h₃ : z ^ 3 ∈ M := by
    have he : algebraMap E B (c 0) + c 1 • z + c 2 • z ^ 2 + z ^ 3 = 0 := by
      simpa only [equation, Function.comp_apply, Algebra.smul_def, z] using h
    rw [eq_neg_of_add_eq_zero_right he]
    exact M.neg_mem (M.add_mem (M.add_mem (ha _) (M.smul_mem _ h₁)) (M.smul_mem _ h₂))
  have step (a : B) (ha : a ∈ M) : a * z ∈ M := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | hx
      · rwa [one_mul]
      · rwa [← sq]
      · rw [Set.mem_singleton_iff.mp hx, ← pow_succ]
        exact h₃
    | zero => rw [zero_mul]; exact M.zero_mem
    | add a b _ _ ia ib => rw [add_mul]; exact M.add_mem ia ib
    | smul t a _ ia => rw [smul_mul_assoc]; exact M.smul_mem t ia
  have htop : M = ⊤ := by
    apply top_unique
    intro a htop
    clear htop
    obtain ⟨p, rfl⟩ := hf a
    induction p using MvPolynomial.induction_on with
    | C t => exact (f.commutes t).symm ▸ ha t
    | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      induction i using Fin.cases with
      | zero => exact step _ hp
      | succ j => rw [hs, mul_comm, ← Algebra.smul_def]; exact M.smul_mem _ hp
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (by unfold S; simp)

end Algebra

private theorem finite_closed {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : Type} [CommRing R] (e : R ≃+* Γ(X,U)) (J : Ideal R) [IsArtinianRing (R ⧸ J)]
    (V : X.Opens) (h : ∀ x : X, x ∉ V → ∃ hx : x ∈ U,
      J ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.comap e.toRingHom) :
    {x : X | x ∉ V}.Finite ∧ ∀ x : X, x ∉ V → IsClosed ({x} : Set X) := by
  let f := (Ideal.Quotient.mk J).comp e.symm.toRingHom
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp e.symm.surjective
  let g := hU.fromSpec ∘ PrimeSpectrum.comap f
  have sub : {x : X | x ∉ V} ⊆ Set.range g := by
    intro x hx
    obtain ⟨hu, hp⟩ := h x hx
    have hr : hU.primeIdealOf ⟨x, hu⟩ ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [range_comap_of_surjective _ _ hf]
      intro a ha
      have he : e (e.symm a) ∈ (hU.primeIdealOf ⟨x, hu⟩).asIdeal :=
        hp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rwa [e.apply_symm_apply] at he
    obtain ⟨p, hp⟩ := hr
    exact ⟨p, (congrArg hU.fromSpec hp).trans (hU.fromSpec_primeIdealOf ⟨x, hu⟩)⟩
  refine ⟨(Set.finite_range g).subset sub, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := sub hx
  have hc := PrimeSpectrum.comap_singleton_isClosed_of_surjective _ f hf p
    (p.isClosed_singleton_iff_isMaximal.mpr inferInstance)
  obtain ⟨S, hs, he⟩ := hU.fromSpec.isOpenEmbedding.isInducing.image_eq_isClosed_inter_range hc
  erw [Set.image_singleton, show hU.fromSpec (PrimeSpectrum.comap f p) = x from hp] at he
  have eq : S ∩ (V : Set X)ᶜ = {x} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨?_, hx⟩)
    · intro y hy
      rw [he, hU.range_fromSpec]
      exact ⟨hy.1, (h y hy.2).choose⟩
    · exact (show x ∈ S ∩ Set.range hU.fromSpec by rw [← he]; rfl).1
  rw [← eq]
  exact hs.inter V.isOpen.isClosed_compl

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen toBase)
open CycleQ2HodgeNormalFirstChart (polynomial affineChart)
open CycleQ2HodgeEulerChartDerivations (mk Hyp)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {E : Type} [Field E] (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
    (v : Hyp (polynomial φ 0) →ₐ[E] E)

local notation "P" => polynomial φ 0
local notation "R" => Hyp (P)
local notation "J" => fiberIdeal φ v

open MvPolynomial in
include hm in
theorem fiber_finite : Module.Finite E ((R) ⧸ (J)) := by
  let π := Ideal.Quotient.mkₐ E (J)
  let f := π.comp (mk (P))
  refine finite_cubic (B := ((R) ⧸ (J))) f
    ((Ideal.Quotient.mkₐ_surjective E (J)).comp (Ideal.Quotient.mkₐ_surjective E _))
    (v ∘ horizontal φ) ?_ (v ∘ chartCoeff φ hm) ?_
  · intro j
    refine Eq.trans ?_ (π.commutes (v (horizontal φ j)))
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (shifted_mem φ v j)
  · have h := congrArg π (chart_equation φ hm)
    unfold equation at *
    have hc (j : Fin 3) : π (chartCoeff φ hm j) =
        algebraMap E ((R) ⧸ (J)) (v (chartCoeff φ hm j)) :=
      (coeff_at φ hm v j).trans (π.commutes _)
    simp only [map_add, map_mul, map_pow, map_zero, hc] at h
    exact h

variable [CharZero E]

open CycleQ2GeometricHodgeThreefold (quotient coord grade quotient_mem_grade)
open CycleQ2HodgeBoundaryPencil (linearOpen linearCombination linearCombination_single
  ratio ratio_basicOpen ratio_restrict)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2SeedFermatProj (geometricWeight_castSucc)
open CycleQ2NativeActualVolumeAction (sectionMapSec_coordinate)
open CycleQ2WeightedChartTransition (evaluate evaluate_eq_normalized evaluate_C_sec evaluate_frame)

local notation "O" => coordinateOpen φ 0
local notation "L" => Pi.single (0 : Fin 4) (1 : E)

open MvPolynomial in
private theorem shifted_ratio (j : Fin 3) :
    chartRingEquiv φ (shifted φ v j) =
      ratio φ (L) (translated (v (horizontal φ j)) j) (O) (base_le φ le_rfl) := by
  let a := v (horizontal φ j)
  let p : MvPolynomial (Fin 5) E := X j.succ.castSucc - C a * X (0 : Fin 4).castSucc
  have hp : p.IsWeightedHomogeneous geometricWeight 1 := by
    apply IsWeightedHomogeneous.sub
    · simpa only [geometricWeight_castSucc] using
        isWeightedHomogeneous_X E geometricWeight j.succ.castSucc
    · simpa only [zero_add, geometricWeight_castSucc] using
        (isWeightedHomogeneous_C geometricWeight a).mul
          (isWeightedHomogeneous_X E geometricWeight (0 : Fin 4).castSucc)
  have hb : linearCombination φ (translated a j) = quotient φ p := by
    rw [translated_combination]
    unfold p
    rw [map_sub, ← smul_eq_C_mul]
    rfl
  refine Eq.trans (b := evaluate φ 0 (O) le_rfl p) ?_ ?_
  · change sectionMapSec φ (O) le_rfl (shifted φ v j) = _
    rw [shifted, map_sub, AlgHom.commutes, horizontal, sectionMapSec_coordinate]
    unfold p
    rw [map_sub, map_mul, evaluate_frame, mul_one, evaluate_C_sec]
    rfl
  · rw [evaluate_eq_normalized φ 0 (O) le_rfl p hp]
    apply Subtype.ext
    funext q
    apply HomogeneousLocalization.val_injective
    let u : q.val.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨linearCombination φ (L), base_le φ le_rfl q.property⟩
    let w : q.val.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨coord φ (0 : Fin 4).castSucc, q.property⟩
    change Localization.mk (quotient φ p) (w ^ 1) =
      Localization.mk (linearCombination φ (translated a j)) (u ^ 1)
    have hu : u = w := Subtype.ext (linearCombination_single φ 0)
    rw [hb, hu]

theorem shifted_basicOpen (j : Fin 3) :
    (threefold φ).basicOpen (chartRingEquiv φ (shifted φ v j)) =
      (O) ⊓ linearOpen φ (translated (v (horizontal φ j)) j) := by
  rw [shifted_ratio, ← ratio_restrict φ (L) _ le_rfl (base_le φ (le_refl (O)))]
  refine (Scheme.basicOpen_res (threefold φ)
    (ratio φ (L) (translated (v (horizontal φ j)) j) _ le_rfl)
    (homOfLE (base_le φ (le_refl (O)))).op).trans ?_
  rw [ratio_basicOpen]
  rw [← inf_assoc, inf_eq_left.mpr (base_le φ (le_refl (O)))]

theorem projection_fiber :
    {x : threefold φ | x ∉ ⨆ j, (pointCharts φ hm v).V j}.Finite ∧
      ∀ x : threefold φ, x ∉ ⨆ j, (pointCharts φ hm v).V j →
        IsClosed ({x} : Set (threefold φ)) := by
  let hO : IsAffineOpen (O) := IsAffine.of_isIso (affineChart φ 0).hom
  let := fiber_finite φ hm v
  let : IsArtinianRing ((R) ⧸ (J)) := isArtinian_of_tower E inferInstance
  apply finite_closed hO (chartRingEquiv φ) (J)
  intro x hx
  have h : x ∈ (O) := by
    let A := translatedCover φ hm (v ∘ horizontal φ)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, A.open_ i by rw [A.covers]; trivial)
    induction i using Fin.cases with
    | zero => exact (translatedCover_zero φ hm (v ∘ horizontal φ)).le hi
    | succ j => exact (hx (Opens.mem_iSup.mpr ⟨j, hi⟩)).elim
  refine ⟨h, Ideal.span_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  by_contra hn
  have he := (hO.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, h⟩
    (chartRingEquiv φ (shifted φ v j))).mpr hn
  exact hx (Opens.mem_iSup.mpr ⟨j, (show x ∈ (O) ⊓ linearOpen φ (translated (v (horizontal φ j)) j) by
    rwa [← shifted_basicOpen]).2⟩)

theorem chartPoint_exceptional :
    chartPoint φ v ∉ ⨆ j, (pointCharts φ hm v).V j := by
  intro hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  have he : chartPoint φ v ∈ (threefold φ).basicOpen (chartRingEquiv φ (shifted φ v j)) := by
    rw [shifted_basicOpen]
    exact ⟨chartPoint_mem φ v, hj⟩
  apply (evalPoint_mem (IsAffine.of_isIso (affineChart φ 0).hom)
    (chartRingEquiv φ) v (shifted φ v j)).mp he
  rw [shifted, map_sub, v.commutes, Algebra.algebraMap_self_apply, sub_self]

private theorem complement_union {X : Scheme.{0}} {ι : Type} [Finite ι] (D : ι → X.Opens)
    (h : ∀ i, {x : X | x ∉ D i}.Finite ∧ ∀ x : X, x ∉ D i → IsClosed ({x} : Set X)) :
    {x : X | x ∉ ⨅ i, D i}.Finite ∧ ∀ x : X, x ∉ ⨅ i, D i → IsClosed ({x} : Set X) := by
  have e : {x : X | x ∉ ⨅ i, D i} ⊆ ⋃ i, {x : X | x ∉ D i} := by
    intro x hx
    by_contra hn
    have he (i) : x ∈ D i := Classical.byContradiction fun a ↦ hn (Set.mem_iUnion.mpr ⟨i, a⟩)
    let T : X.Opens := ⟨⋂ i, (D i : Set X), isOpen_iInter_of_finite fun i ↦ (D i).isOpen⟩
    have hp : T ≤ ⨅ i, D i := le_iInf fun i _ hy ↦ Set.mem_iInter.mp hy i
    exact hx (hp (Set.mem_iInter.mpr he))
  refine ⟨(Set.finite_iUnion fun i ↦ (h i).1).subset e, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (e hx)
  exact (h i).2 x hi

/-- The common exceptional set is finite and closed, and contains the
chosen points even for a non-injective horizontal projection. -/
theorem projection_complement {ι : Type} [Finite ι] (points : ι → Hyp (polynomial φ 0) →ₐ[E] E) :
    ∃ W : (threefold φ).Opens, {x : threefold φ | x ∉ W}.Finite ∧
      (∀ x : threefold φ, x ∉ W → IsClosed ({x} : Set (threefold φ))) ∧
      (∀ i, W ≤ ⨆ j, (pointCharts φ hm (points i)).V j) ∧
      (∀ i, chartPoint φ (points i) ∉ W) := by
  let D := fun i ↦ ⨆ j, (pointCharts φ hm (points i)).V j
  have h := complement_union D (fun i ↦ projection_fiber φ hm (points i))
  exact ⟨_, h.1, h.2, iInf_le D, fun i hi ↦ chartPoint_exceptional φ hm (points i)
    (iInf_le D i hi)⟩

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.projection_fiber
#print axioms CycleQ2IncidencePointTrace.projection_complement
