import Proposal.IncidenceTransverseCut
import Proposal.IncidenceCupRestriction

/-!
# Recognizing the cut by its affine evaluation ideal

On the monic chart it suffices to identify the ideal of the three
equations with the kernel of the split evaluation map. The same ideal
equality gives both the list of supporting points and transversality.
The comparison uses all restricted equations, before taking radicals.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceSupported.Hyperplane.cutIdeal_of_closed
#print axioms CycleQ2IncidencePointTrace.pencil_kernel
#print axioms CycleQ2IncidencePointTrace.reduced_support
#print axioms CycleQ2IncidencePointTrace.reduced_transverse
