import Proposal.IncidenceSplitTimeWedge
import Proposal.IncidenceCutCover
import Proposal.IncidencePencilCut
import Proposal.IncidenceCupRestriction

/-!
# The residue degree of a transverse hyperplane cut

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Residues of a transverse cut on the cubic chart

Associate a geometric point to an evaluation of the affine cubic algebra.
A function vanishing at that point annihilates the sheet selector modulo
the horizontal coordinate ideal. Off the point such a function can be
made invertible, even when other sheets of the projection coincide.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidencePointSupport

namespace CycleQ2IncidencePointTrace

section Affine

variable {E R : Type} [Field E] [CommRing R] [Algebra E R]
  {X : Scheme.{0}} {O : X.Opens} (hO : IsAffineOpen O)
  (e : R ≃+* Γ(X, O)) (v : R →ₐ[E] E)

private def primeAt : PrimeSpectrum Γ(X, O) :=
  PrimeSpectrum.comap e.symm.toRingHom
    ⟨RingHom.ker v.toRingHom, RingHom.ker_isPrime v.toRingHom⟩

def evalPoint : X := hO.fromSpec (primeAt e v)

theorem evalPoint_mem (a : R) :
    evalPoint hO e v ∈ X.basicOpen (e a) ↔ v a ≠ 0 := by
  change primeAt e v ∈ hO.fromSpec ⁻¹ᵁ X.basicOpen (e a) ↔ _
  rw [hO.fromSpec_preimage_basicOpen]
  change v (e.symm (e a)) ≠ 0 ↔ _
  rw [e.symm_apply_apply]

theorem evalPoint_injective : Function.Injective (evalPoint (E := E) hO e) := by
  intro u v h
  ext a
  have hl := evalPoint_mem hO e u (a - algebraMap E R (u a))
  rw [h, evalPoint_mem, map_sub, map_sub, u.commutes, v.commutes,
    Algebra.algebraMap_self_apply, sub_self] at hl
  exact (sub_eq_zero.mp (not_not.mp (fun hn ↦ (hl.mp hn) rfl))).symm

theorem separates {x : X} (hx : x ∈ O) (h : x ≠ evalPoint hO e v) :
    ∃ a : R, v a = 0 ∧ x ∈ X.basicOpen (e a) := by
  by_contra! ha
  let p := hO.primeIdealOf ⟨x, hx⟩
  have hp : RingHom.ker v.toRingHom ≤ p.asIdeal.comap e.toRingHom := by
    intro a hv
    exact not_not.mp fun hn ↦ ha a hv
      ((hO.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ (e a)).mpr hn)
  have hm : (RingHom.ker v.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun z ↦
      ⟨algebraMap E R z, (v.commutes z).trans (Algebra.algebraMap_self_apply z)⟩)
  have he := hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hp
  have hq : p = primeAt e v := by
    ext f
    obtain ⟨a, rfl⟩ := e.surjective f
    change e a ∈ p.asIdeal ↔ e.symm (e a) ∈ RingHom.ker v.toRingHom
    rw [e.symm_apply_apply, he]
    rfl
  exact h ((hO.fromSpec_primeIdealOf ⟨x, hx⟩).symm.trans (congrArg _ hq))

end Affine

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial affineChart affineChart_overBase)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2RelativeAffineChartSections (chartAlgHom_top_bijective)
open CycleQ2IncidenceSupported.TimeKernel (timeForm timeForm_res)
open scoped KaehlerDifferential

variable {E : Type} [Field E] [CharZero E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (v : Hyp (polynomial φ 0) →ₐ[E] E)

local notation "R" => Hyp (polynomial φ 0)
local notation "O" => coordinateOpen φ 0
local notation "s" => toBase φ
local notation "c" => sectionMapSec φ (O) (le_refl _)

def chartRingEquiv : (R) ≃+* Γ(threefold φ, O) :=
  RingEquiv.ofBijective ((secToΓ (s) (O)).toRingHom.comp (c).toRingHom)
    (chartAlgHom_top_bijective (affineChart φ 0) (s) (affineChart_overBase φ 0))

open MvPolynomial in
omit [CharZero E] in
private theorem mul_ext {A : Type} [CommRing A] [Algebra E A]
    (f g : MvPolynomial (Fin 4) E →ₐ[E] A) (w : A)
    (hX : ∀ j, f (X j) * w = g (X j) * w) (p : MvPolynomial (Fin 4) E) :
    f p * w = g p * w := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    change f (algebraMap E _ z) * w = g (algebraMap E _ z) * w
    rw [f.commutes, g.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, add_mul, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, mul_assoc, hX, mul_left_comm, hp, mul_left_comm, mul_assoc]

open MvPolynomial in
omit [CharZero E] in
/-- The whole point ideal annihilates the selector in the projection fiber. -/
theorem weight_annihilator (a : R) (ha : v a = 0) :
    a * weight φ hm v ∈ fiberIdeal φ v := by
  let I := fiberIdeal φ v
  let π := Ideal.Quotient.mkₐ E I
  let f := π.comp (mk (polynomial φ 0))
  let g := π.comp ((Algebra.ofId E (R)).comp v)
  let w := π (weight φ hm v)
  have hX (j : Fin 4) : f (X j) * w = (g.comp (mk (polynomial φ 0))) (X j) * w := by
    apply sub_eq_zero.mp
    refine (sub_mul _ _ w).symm.trans ?_
    change (π (mk _ (X j)) - π (algebraMap E (R) (v (mk _ (X j))))) * π (weight φ hm v) = 0
    rw [← map_sub, ← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [weight, mul_left_comm]
      exact I.mul_mem_left _ (divisor_mem φ hm v)
    · exact I.mul_mem_right _ (shifted_mem φ v i)
  have he := mul_ext f (g.comp (mk (polynomial φ 0))) w hX
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (Ideal.span ({polynomial φ 0} :
    Set (MvPolynomial (Fin 4) E))) a
  change v (mk (polynomial φ 0) p) = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (mk _ p * weight φ hm v) = 0
  rw [map_mul]
  refine (he p).trans ?_
  change π (algebraMap E (R) (v (mk _ p))) * w = 0
  rw [ha, map_zero, map_zero]
  exact zero_mul w

def chartPoint : threefold φ :=
  evalPoint (IsAffine.of_isIso (affineChart φ 0).hom) (chartRingEquiv φ) v

omit [CharZero E] in
theorem chartPoint_injective : Function.Injective (chartPoint φ) :=
  evalPoint_injective _ _

theorem chartPoint_mem : chartPoint φ v ∈ (O) := by
  exact (threefold φ).basicOpen_le _ ((evalPoint_mem
    (IsAffine.of_isIso (affineChart φ 0).hom) (chartRingEquiv φ) v 1).mpr
      (by rw [map_one]; exact one_ne_zero))

def onChart (P : (threefold φ).Opens) (h : P ≤ (O)) : (R) →+* Sec (s) P :=
  (sectionMapSec φ P h).toRingHom

theorem unit_on_basic (a : R) {P : (threefold φ).Opens}
    (h : P ≤ (threefold φ).basicOpen (chartRingEquiv φ a)) :
    IsUnit (onChart φ P (h.trans ((threefold φ).basicOpen_le _)) a) := by
  let hO := (threefold φ).basicOpen_le (chartRingEquiv φ a)
  have hu : IsUnit (secRes (s) hO ((c) a)) :=
    (threefold φ).toRingedSpace.isUnit_res_basicOpen (chartRingEquiv φ a)
  have he := hu.map (secRes (s) h)
  rw [sectionMapSec_restrict, sectionMapSec_restrict] at he
  exact he

variable {k : Type} [Field k] [Algebra k E]
  (τ : E) (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)

local notation "D" => pointCharts φ hm v
local notation "A" => translatedCover φ hm (v ∘ horizontal φ)
local notation "Z" => FinAffineCover.open_ (A) (0 : Fin 4)
local notation "hZ" => Eq.le (translatedCover_zero φ hm (v ∘ horizontal φ))
local notation "c₀" => sectionMapSec φ (Z) (hZ)
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "dτ" => timeForm k (s) τ ⊤

def pointSheet : Sheet (dτ) ((pointCocycle φ hm v).timeLift (s) τ hτ) where
  d := (0 : Fin 4)
  t := (c₀) ∘ shifted φ v
  w := (c₀) (weight φ hm v)
  ρ := overGround (s) (selectedOpens φ hm v) (selectedLabels φ hm v) k
  eq := by
    rw [timeForm_res]
    exact point_time_residue φ hm v τ hτ

local notation "G" => pointSheet φ hm v τ hτ

theorem map_horizontal {P : (threefold φ).Opens} (h : P ≤ (Z)) :
    (fiberIdeal φ v).map (onChart φ P (h.trans (hZ))) =
      Ideal.span (Set.range (secRes (s) h ∘ ((c₀) ∘ shifted φ v))) := by
  rw [fiberIdeal, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact (sectionMapSec_restrict φ (hZ) h (shifted φ v i)).symm

include hτ in
theorem point_misses {x : threefold φ} (hx : x ≠ chartPoint φ v) :
    ∃ N : (threefold φ).Opens, x ∈ N ∧ ∀ P : (threefold φ).Opens, P ≤ N → (G).misses P := by
  by_cases h : x ∈ ⨆ j, (D).V j
  · exact ⟨_, h, fun _ hp ↦ Or.inl hp⟩
  have hxO : x ∈ O := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, (A).open_ i by rw [(A).covers]; trivial)
    induction i using Fin.cases with
    | zero => exact (hZ) hi
    | succ j => exact (h (Opens.mem_iSup.mpr ⟨j, hi⟩)).elim
  obtain ⟨a, ha, hx'⟩ := separates (IsAffine.of_isIso (affineChart φ 0).hom) (chartRingEquiv φ)
    v hxO hx
  refine ⟨_, hx', fun P hp ↦ Or.inr ?_⟩
  have hz : P ≤ Z := (hp.trans ((threefold φ).basicOpen_le _)).trans
    (translatedCover_zero φ hm (v ∘ horizontal φ)).ge
  refine ⟨hz, ?_⟩
  change secRes (s) hz ((c₀) (weight φ hm v)) ∈ Ideal.span
    (Set.range (secRes (s) hz ∘ ((c₀) ∘ shifted φ v)))
  rw [← map_horizontal, sectionMapSec_restrict]
  apply (Ideal.unit_mul_mem_iff_mem _ (unit_on_basic φ a hp)).mp
  let f := onChart φ P (hz.trans (hZ))
  change f a * f (weight φ hm v) ∈ _
  rw [← map_mul]
  exact Ideal.mem_map_of_mem f (weight_annihilator φ hm v a ha)

include hτ in
/-- A cotangent-space computation suffices for every sufficiently
small restriction of the cut at the selected point. -/
theorem point_selects (hr : derivativeAt φ hm v ≠ 0) (I : Ideal (R))
    (hI : I ⊔ (RingHom.ker v.toRingHom) ^ 2 = RingHom.ker v.toRingHom) :
    ∃ N : (threefold φ).Opens, chartPoint φ v ∈ N ∧
      ∀ P : (threefold φ).Opens, P ≤ N → ∃ h : P ≤ (O),
        (G).selects P (I.map (onChart φ P h)) := by
  obtain ⟨a, ha, e⟩ := chart_point_near φ hm v hr I hI
  have hx := (evalPoint_mem (IsAffine.of_isIso (affineChart φ 0).hom)
    (chartRingEquiv φ) v a).mpr ha
  refine ⟨_, hx, fun P hp ↦ ?_⟩
  have hz : P ≤ Z := (hp.trans ((threefold φ).basicOpen_le _)).trans
    (translatedCover_zero φ hm (v ∘ horizontal φ)).ge
  let f := onChart φ P (hz.trans (hZ))
  obtain ⟨he, hw⟩ := e f (unit_on_basic φ a hp)
  refine ⟨hz.trans (hZ), hz, he.trans (map_horizontal φ hm v hz), ?_⟩
  change secRes (s) hz ((c₀) (weight φ hm v)) - 1 ∈ I.map f
  rw [sectionMapSec_restrict]
  exact hw

end CycleQ2IncidencePointTrace
end

/-!
## The exceptional projection fibers are finite closed sets

The quotient of the monic affine algebra by the horizontal parameters
is spanned by the first three powers of the vertical coordinate. The
exceptional set of the translated cover lies in the spectrum of this
quotient, and is closed in the entire threefold.
-/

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

/-!
## The coefficient of a transverse hyperplane cut

A split cut in the monic chart gives a sum of point residues. The
comparison is first proved on a cover separating the projection fibers.
Injectivity of refinement brings the resulting class identity back to
the given cover of the threefold.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidencePointSupport

namespace CycleQ2IncidencePointSupport.PairRefinement

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {B D : Charts X} {p : ℕ}

theorem descend_degree (r : PairRefinement D B) (z : Cocycle sX D p)
    {T : FinAffineCover X} (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3)
    (h : (3 : ℕ) • (-(r.transport z).ambientClass) =
      m • (r.ambient.comp ρ).mapH p 3 w) :
    (3 : ℕ) • (-z.ambientClass) = m • ρ.mapH p 3 w := by
  apply (r.ambient.formComplexMap_isQuasiIso sX p 3).injective
  change r.ambient.mapH (sX := sX) p 3 _ = r.ambient.mapH p 3 _
  rw [map_nsmul, map_neg, map_nsmul]
  rw [Refinement.mapH_comp, LinearMap.comp_apply] at h
  exact h

/-- The absolute class identity with its multiplicity and the sign
of the coordinate connecting cocycle. -/
def degreeComparison {T : FinAffineCover X}
    (z : Cocycle sX D p) (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3) : Prop :=
  (3 : ℕ) • (-z.ambientClass) = m • ρ.mapH p 3 w

/-- Descend a calculation available only on a separating refinement.
The test on that cover can use independent choices of point labels. -/
theorem degree_by_refinement {T : FinAffineCover X}
    (z : Cocycle sX D p) (ρ : Refinement T D.U) (m : ℕ) (w : H_cech sX T p 3)
    {ι : Type} (Y : ι → Charts X)
    (P : ∀ A : Charts X, (∀ i, PairRefinement (Y i) A) → Cocycle sX A p → Prop)
    (h : ∃ (A : Charts X) (f : PairRefinement D A) (σ : ∀ i, PairRefinement (Y i) A),
      A.Separating ∧ P A σ (f.transport z))
    (hdeg : ∀ (A : Charts X) (σ : ∀ i, PairRefinement (Y i) A), A.Separating →
      ∀ y : Cocycle sX A p, P A σ y → ∀ ν : Refinement T A.U,
      (3 : ℕ) • (-y.ambientClass) = m • ν.mapH p 3 w) :
    degreeComparison z ρ m w := by
  obtain ⟨A, f, σ, hs, he⟩ := h
  exact f.descend_degree z ρ m w (hdeg A σ hs _ he _)

end CycleQ2IncidencePointSupport.PairRefinement

namespace CycleQ2IncidencePointTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidenceSupported (Atlas)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts cupCocycle cutIdeal exists_residue_cover)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open scoped KaehlerDifferential

variable {k E : Type} [Field k] [CharZero k] [Field E] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  {ψ : CoeffRing →+* k} (q : threefold φ ⟶ threefold ψ)
  (τ : E) (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)
  {U : FinAffineCover (threefold φ)}
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V U) (A : Fin U.m → Fin 4 → k)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i)) (b : Fin 4 → k)

local notation "R" => Hyp (polynomial φ 0)
local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "dτ" => timeForm k (s) τ ⊤
local notation "H" => ofLinear q (dτ) U A hA b
local notation "T" => V φ hm
local notation "C" => charts (H) F ν
local notation "z" => cupCocycle (H) F ν

/-- A chart ideal for the three equations, transverse at the given
evaluation. The equations need agree only on a neighborhood. -/
def TransverseAt (v : Hyp (polynomial φ 0) →ₐ[E] E) : Prop :=
  ∃ a, chartPoint φ v ∈ U.open_ a ∧ ∃ J : Ideal (R),
    J ⊔ (RingHom.ker v.toRingHom) ^ 2 = RingHom.ker v.toRingHom ∧
    ∃ N : (threefold φ).Opens, chartPoint φ v ∈ N ∧
      ∀ P : (threefold φ).Opens, P ≤ N → ∀ (h : P ≤ U.open_ a) (h₀ : P ≤ coordinateOpen φ 0),
        cutIdeal F ν q A hA b a P h = J.map (onChart φ P h₀)

omit [SmoothOfRelativeDimension 3 (toBase φ)] in
include hτ in
theorem select_of_transverse (v : Hyp (polynomial φ 0) →ₐ[E] E)
    (hr : derivativeAt φ hm v ≠ 0) (ht : TransverseAt φ q F ν A hA b v) :
    ∃ a, chartPoint φ v ∈ U.open_ a ∧ ∃ N : (threefold φ).Opens, chartPoint φ v ∈ N ∧
      ∀ P : (threefold φ).Opens, P ≤ N → ∀ h : P ≤ U.open_ a,
        (pointSheet φ hm v τ hτ).selects P (cutIdeal F ν q A hA b a P h) := by
  obtain ⟨a, ha, J, hJ, N, hn, he⟩ := ht
  obtain ⟨M, hm', e⟩ := point_selects φ hm v τ hτ hr J hJ
  refine ⟨a, ha, N ⊓ M, ⟨hn, hm'⟩, fun P hP h ↦ ?_⟩
  obtain ⟨h₀, hsel⟩ := e P (hP.trans inf_le_right)
  rw [he P (hP.trans inf_le_left) h h₀]
  exact hsel

variable {ι : Type} [Fintype ι] (points : ι ↪ (Hyp (polynomial φ 0) →ₐ[E] E))

omit [CharZero E] [SmoothOfRelativeDimension 3 (toBase φ)] in
/-- For a reduced split fiber the cotangent condition follows from
the ideal of the evaluation map to the product of fields. -/
theorem transverse_of_split
    (i : ι) (a : Fin U.m) (ha : chartPoint φ (points i) ∈ U.open_ a)
    (N : (threefold φ).Opens) (hn : chartPoint φ (points i) ∈ N)
    (he : ∀ P : (threefold φ).Opens, P ≤ N → ∀ (h : P ≤ U.open_ a)
      (h₀ : P ≤ coordinateOpen φ 0),
      cutIdeal F ν q A hA b a P h = (RingHom.ker (AlgHom.pi points)).map (onChart φ P h₀)) :
    TransverseAt φ q F ν A hA b (points i) :=
  ⟨a, ha, _, CycleQ2IncidencePencilSplit.finite_points_sup_sq (AlgHom.pi points) i, N, hn, he⟩

variable [(threefold φ).IsSeparated] [IsLocallyNoetherian (threefold φ)] [Nonempty ι]

omit [SmoothOfRelativeDimension 3 (toBase φ)] in
include hτ in
/-- The residue criterion for the degree computation follows from
the geometry of the cut, including the points on other sheets. -/
theorem transverse_residues
    (hsupp : ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → ∃ i, chartPoint φ (points i) = x)
    (hr : ∀ i, derivativeAt φ hm (points i) ≠ 0)
    (hcut : ∀ i, TransverseAt φ q F ν A hA b (points i)) :
    ∃ (B : Charts (threefold φ)) (f : PairRefinement (C) B)
      (σ : ∀ i, PairRefinement (pointCharts φ hm (points i)) B),
      B.Separating ∧ PointResidues φ hm τ hτ Finset.univ points B σ (f.transport (z)) := by
  obtain ⟨W, hfin, hcl, hd, hp⟩ := projection_complement φ hm points
  have ht : W ≤ ⨆ j, (C).V j := by
    intro x hx
    by_contra hn
    obtain ⟨i, rfl⟩ := hsupp x hn
    exact hp i hx
  exact exists_residue_cover F ν q (dτ) A hA b (fun i ↦ pointSheet φ hm (points i) τ hτ)
    (points.trans ⟨chartPoint φ, chartPoint_injective φ⟩) W hfin hcl ht hd hsupp
    (fun i _ hx ↦ point_misses φ hm (points i) τ hτ hx)
    (fun i ↦ select_of_transverse φ hm q τ hτ F ν A hA b (points i) (hr i) (hcut i))

include hτ in
/-- A transverse split cut has the predicted absolute class on the
original cover, with no choices of neighborhoods in the conclusion. -/
theorem transverse_cut_degree
    (hsupp : ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → ∃ i, chartPoint φ (points i) = x)
    (hr : ∀ i, derivativeAt φ hm (points i) ≠ 0)
    (hcut : ∀ i, TransverseAt φ q F ν A hA b (points i))
    (ρ : Refinement (T) (C).U) (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 w) = 0)
    (htr : orderedSectionTrace φ hg hm (changeRow k (s) (T).open_ 3 3 w (I φ hm)) = 3)
    (hw' : cechDiff (r) (T).open_ 4 3 (prefixForm (dτ) (fun _ ↦ le_top) w) = 0) :
    PairRefinement.degreeComparison (z) ρ (Finset.univ : Finset ι).card
      ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ ↦ le_top) w) hw') :=
  PairRefinement.degree_by_refinement (z) ρ (Finset.univ : Finset ι).card
    ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ ↦ le_top) w) hw')
    (fun i ↦ pointCharts φ hm (points i)) (PointResidues φ hm τ hτ Finset.univ points)
    (transverse_residues φ hm q τ hτ F ν A hA b points hsupp hr hcut)
    (fun B σ hs y he η ↦ split_time_wedge φ hm hg τ hτ Finset.univ points B σ hs
      (fun i _ ↦ hr i) y he η w hw htr hw')

end CycleQ2IncidencePointTrace
end

/-!
## Recognizing the cut by its affine evaluation ideal

On the monic chart it suffices to identify the ideal of the three
equations with the kernel of the split evaluation map. The same ideal
equality gives both the list of supporting points and transversality.
The comparison uses all restricted equations, before taking radicals.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

namespace CycleQ2IncidenceSupported.Hyperplane

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)

private theorem contract_generator {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (e : R) :
    (Ideal.span {f e}).comap f = RingHom.ker f ⊔ Ideal.span {e} := by
  have h := Ideal.comap_map_of_surjective f hf (Ideal.span {e})
  rw [Ideal.map_span, Set.image_singleton, sup_comm] at h
  exact h

variable {K : Type} [Field K] [CharZero K] {X Z : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover X} (F : Atlas sX) (ν : Refinement F.V U)
  {φ : CoeffRing →+* K} (q : X ⟶ threefold φ) (A : Fin U.m → Fin 4 → K)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i)) (b : Fin 4 → K)
  (i : Fin U.m) {P : X.Opens} (h : P ≤ U.open_ i)

/-- In the ambient chart the cut ideal is the contraction of the single
hyperplane equation on the closed incidence subscheme. -/
theorem cutIdeal_of_closed {g : Z ⟶ X} [IsClosedImmersion g]
    (hg : g ≫ sX = sZ) (hI : g.ker = F.I) (hp : IsAffineOpen P) :
    let f := (secPullback hg (le_refl (g ⁻¹ᵁ P))).toRingHom
    cutIdeal F ν q A hA b i P h =
      (Ideal.span {f (equation sX q (h.trans (hA i)) b)}).comap f := by
  intro f
  rw [contract_generator f (secPullback_surjective hg hp),
    F.tuple_kernel hg hI (h.trans (ν.le_open i)) hp, ← Ideal.span_union]
  unfold cutIdeal
  refine congrArg Ideal.span ?_
  rw [← F.tuple_res (ν.le_open i) h, ← equation_res sX q (hA i) b h]
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, rfl⟩ | ha)
    · fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · exact ⟨2, (Set.mem_singleton_iff.mp ha).symm⟩

end CycleQ2IncidenceSupported.Hyperplane

namespace CycleQ2IncidencePointTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial affineChart)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidenceSupported (Atlas)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts cutIdeal cutTuple cut_open idx)
open CycleQ2IncidenceSupported.TimeKernel (timeForm)

variable {E : Type} [Field E] [CharZero E]
  (φ : CoeffRing →+* E) {ι : Type} [Fintype ι]
  (points : ι ↪ (Hyp (polynomial φ 0) →ₐ[E] E))

local notation "R" => Hyp (polynomial φ 0)
local notation "O" => coordinateOpen φ 0
local notation "s" => toBase φ
local notation "J" => RingHom.ker (AlgHom.pi points)

open scoped TensorProduct LaurentPolynomial

omit [CharZero E] [Fintype ι] in
/-- Contracting the principal ideal of the split pencil to the monic
chart gives the evaluation kernel. The chart map need only be defined
on the chosen overlap algebra. -/
theorem pencil_kernel {L B : Type} [Field L] [CommRing B] [Algebra L B] [Algebra L E]
    [Algebra L[T;T⁻¹] B] (t : E) (f : (R) →ₐ[E] (E ⊗[L] B))
    (p : (E ⊗[L] B) →ₐ[E] (ι → E)) (he : ∀ x i, p (f x) i = points i x)
    (hp : RingHom.ker p = Ideal.span {CycleQ2IncidencePencilSplit.cut L B t}) :
    (J) = (Ideal.span {CycleQ2IncidencePencilSplit.cut L B t}).comap f := by
  rw [← hp]
  ext x
  change (AlgHom.pi points) x = 0 ↔ p (f x) = 0
  rw [show p (f x) = (AlgHom.pi points) x from funext (he x)]

omit [CharZero E] in
private theorem point_of_kernel {x : threefold φ} (hx : x ∈ (O))
    (h : ∀ a ∈ (J), x ∉ (threefold φ).basicOpen (chartRingEquiv φ a)) :
    ∃ i, chartPoint φ (points i) = x := by
  classical
  by_contra! hn
  let hO : IsAffineOpen (O) := IsAffine.of_isIso (affineChart φ 0).hom
  choose a ha hu using fun i ↦ separates hO (chartRingEquiv φ) (points i) hx
    (Ne.symm (hn i))
  have he : ∏ i, a i ∈ (J) := by
    rw [RingHom.mem_ker]
    funext i
    change points i (∏ j, a j) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ha i)
  apply h _ he
  rw [hO.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩, map_prod, Ideal.IsPrime.prod_mem_iff]
  rintro ⟨i, _, hi⟩
  exact ((hO.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ _).mp (hu i)) hi

private theorem onChart_res {P Q : (threefold φ).Opens} (h : P ≤ O) (e : Q ≤ P) :
    (secRes (s) e).toRingHom.comp (onChart φ P h) = onChart φ Q (e.trans h) := by
  apply RingHom.ext
  exact fun a ↦ sectionMapSec_restrict φ h e a

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {ψ : CoeffRing →+* k} (q : threefold φ ⟶ threefold ψ)
  (τ : E) {U : FinAffineCover (threefold φ)}
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V U) (A : Fin U.m → Fin 4 → k)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i)) (b : Fin 4 → k)

local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "H" => ofLinear q (timeForm k (s) τ ⊤) U A hA b
local notation "C" => charts (H) F ν
local notation "V" => fun a ↦ (O) ⊓ U.open_ a

/-- A single ideal equality on each intersection with the monic chart. -/
def ReducedCut : Prop :=
  ∀ a, cutIdeal F ν q A hA b a ((V) a) inf_le_right = (J).map (onChart φ ((V) a) inf_le_left)

local notation "red" => ReducedCut φ points q F ν A hA b

omit [Fintype ι] in
theorem reduced_restrict (h : red) (a : Fin U.m) (P : (threefold φ).Opens)
    (hu : P ≤ U.open_ a) (ho : P ≤ O) :
    cutIdeal F ν q A hA b a P hu = (J).map (onChart φ P ho) := by
  let e := le_inf ho hu
  have he := congrArg (Ideal.map (secRes (r) e).toRingHom) (h a)
  change (cutIdeal F ν q A hA b a ((V) a) inf_le_right).map (secRes (r) e).toRingHom =
    ((J).map (onChart φ ((V) a) inf_le_left)).map (secRes (s) e).toRingHom at he
  rw [Ideal.map_map, onChart_res] at he
  refine Eq.trans ?_ he
  rw [cutIdeal, cutIdeal, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range ?_)
  funext i
  exact (AlgHom.congr_fun (secRes_comp (r) e inf_le_right)
    (cutTuple q A hA b F ν a i)).symm

theorem reduced_transverse (h : red) (i : ι) :
    TransverseAt φ q F ν A hA b (points i) := by
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp
    (show chartPoint φ (points i) ∈ ⨆ a, U.open_ a by rw [U.covers]; trivial)
  exact transverse_of_split φ q F ν A hA b points i a ha ⊤ trivial
    (fun P _ ↦ reduced_restrict φ points q F ν A hA b h a P)

variable [(threefold φ).IsSeparated]

omit [CharZero E] in
/-- Outside the three principal opens, every element of the restricted
equation ideal vanishes. -/
private theorem vanishes_at_cut {x : threefold φ} (hx : x ∉ ⨆ j, (C).V j)
    (a : Fin U.m) (ha : x ∈ U.open_ a) (ho : x ∈ O)
    (z : Sec (r) ((V) a)) (hz : z ∈ cutIdeal F ν q A hA b a ((V) a) inf_le_right) :
    x ∉ (threefold φ).basicOpen (secToΓ (r) ((V) a) z) := by
  let hO : IsAffineOpen (O) := IsAffine.of_isIso (affineChart φ 0).hom
  let hV : IsAffineOpen ((V) a) := hO.inf (U.isAffine a)
  let p := hV.primeIdealOf ⟨x, ho, ha⟩
  have he : cutIdeal F ν q A hA b a ((V) a) inf_le_right ≤
      p.asIdeal.comap (secToΓ (r) ((V) a)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_contra hn
    have hm := (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, ho, ha⟩
      (secToΓ (r) ((V) a) (secRes (r) inf_le_right (cutTuple q A hA b F ν a i)))).mpr hn
    have eq := Scheme.basicOpen_res (threefold φ)
      (secToΓ (r) (U.open_ a) (cutTuple q A hA b F ν a i))
      (homOfLE (inf_le_right : (V) a ≤ U.open_ a)).op
    rw [cut_open q (timeForm k (s) τ ⊤) A hA b F ν a i] at eq
    exact hx (Opens.mem_iSup.mpr ⟨idx a i, (eq.le hm).2⟩)
  exact fun hm ↦ ((hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, ho, ha⟩ _).mp hm) (he hz)

/-- Chart containment and the evaluation ideal identify all supporting points. -/
theorem reduced_support (h : red)
    (ho : ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → x ∈ O) :
    ∀ x : threefold φ, x ∉ ⨆ j, (C).V j → ∃ i, chartPoint φ (points i) = x := by
  intro x hx
  have hxO := ho x hx
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ a, U.open_ a by rw [U.covers]; trivial)
  apply point_of_kernel φ points hxO
  intro u hu hxu
  let z := onChart φ ((V) a) inf_le_left u
  have hz : z ∈ cutIdeal F ν q A hA b a ((V) a) inf_le_right := by
    rw [h a]
    exact Ideal.mem_map_of_mem _ hu
  apply vanishes_at_cut φ q τ F ν A hA b hx a ha hxO z hz
  have eq := Scheme.basicOpen_res (threefold φ) (chartRingEquiv φ u)
    (homOfLE (inf_le_left : (V) a ≤ O)).op
  have hmem := eq.ge (show x ∈ ((V) a) ⊓ (threefold φ).basicOpen (chartRingEquiv φ u) from
    ⟨⟨hxO, ha⟩, hxu⟩)
  change x ∈ (threefold φ).basicOpen (secToΓ (s) ((V) a)
    (secRes (s) inf_le_left (sectionMapSec φ (O) le_rfl u))) at hmem
  rw [sectionMapSec_restrict] at hmem
  exact hmem

end CycleQ2IncidencePointTrace
end
