import Proposal.IncidenceReducedCut

/-!
# The ideal and support of a closed hyperplane fiber

The projection from the incidence scheme is cut by a single linear
equation on the chosen charts. Contract that equation to the threefold
and compare the resulting ideal sheaf with the kernel of evaluation on
the split fiber. This reduces the geometric inputs of the degree theorem
to a single affine evaluation and containment in the unramified chart.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeBoundaryPencil (linearOpen)

namespace CycleQ2IncidenceSupported.Hyperplane

variable {K : Type} [Field K] [CharZero K] {X Y Z : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X} (F : Atlas sX)
  (ν : Refinement F.V U) {φ : CoeffRing →+* K} (q : X ⟶ threefold φ)
  (A : Fin U.m → Fin 4 → K) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
  (b : Fin 4 → K) (g : Y ⟶ X) (l : Z ⟶ Y)

/-- On the incidence scheme the fiber has one equation. -/
def PrincipalFiber (sX : X ⟶ Spec (CommRingCat.of K)) (q : X ⟶ threefold φ)
    (A : Fin U.m → Fin 4 → K) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
    (b : Fin 4 → K) (g : Y ⟶ X) (l : Z ⟶ Y) : Prop :=
  ∀ i, RingHom.ker (l.app (g ⁻¹ᵁ U.open_ i)).hom =
    Ideal.span {g.app (U.open_ i) (secToΓ sX (U.open_ i) (equation sX q (hA i) b))}

variable [IsClosedImmersion g] [IsClosedImmersion l]
    (hg : g.ker = F.I) (hl : PrincipalFiber sX q A hA b g l)

include hg hl in
private theorem kernel_on_cover (i : Fin U.m) :
    (l ≫ g).ker.ideal ⟨U.open_ i, U.isAffine i⟩ =
      cutIdeal F ν q A hA b i (U.open_ i) le_rfl := by
  rw [cutIdeal_of_closed F ν q A hA b i le_rfl (g := g) rfl hg (U.isAffine i)]
  dsimp only
  rw [Scheme.Hom.ker_apply, Scheme.Hom.comp_app]
  change (RingHom.ker (l.app (g ⁻¹ᵁ U.open_ i)).hom).comap (g.app (U.open_ i)).hom = _
  rw [hl i]
  let e := secToΓ sX (U.open_ i) (equation sX q (hA i) b)
  change _ = (Ideal.span {g.appLE (U.open_ i) _ le_rfl e}).comap
    (g.appLE (U.open_ i) _ le_rfl).hom
  rw [Scheme.Hom.appLE_eq_app]

include hg hl in
theorem kernel_on_affine (i : Fin U.m) {P : X.Opens} (h : P ≤ U.open_ i)
    (hp : IsAffineOpen P) :
    (l ≫ g).ker.ideal ⟨P, hp⟩ = cutIdeal F ν q A hA b i P h := by
  rw [← (l ≫ g).ker.map_ideal (U := ⟨P, hp⟩) (V := ⟨U.open_ i, U.isAffine i⟩) h,
    kernel_on_cover F ν q A hA b g l hg hl i]
  change (cutIdeal F ν q A hA b i (U.open_ i) le_rfl).map (secRes sX h).toRingHom = _
  rw [cutIdeal, cutIdeal, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range ?_)
  funext j
  exact AlgHom.congr_fun (secRes_comp sX h le_rfl) _

include hg hl in
theorem mem_fiber [X.IsSeparated] (ω : deRhamSec sX ⊤ 1) (x : X)
    (hx : x ∉ ⨆ j, ((ofLinear q ω U A hA b).charts F ν).V j) :
    x ∈ Set.range (l ≫ g) := by
  have he : x ∈ (l ≫ g).ker.support := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U.open_ i by rw [U.covers]; trivial)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨_, U.isAffine i⟩) hi,
      kernel_on_cover F ν q A hA b g l hg hl i]
    change x ∈ X.zeroLocus (U := U.open_ i) (Ideal.span
      (Set.range (secToΓ sX (U.open_ i) ∘ secRes sX (le_refl (U.open_ i)) ∘
        cutTuple q A hA b F ν i)))
    erw [Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    rintro _ ⟨a, rfl⟩ ha
    change x ∈ X.basicOpen (secToΓ sX _ (secRes sX (le_refl (U.open_ i))
      (cutTuple q A hA b F ν i a))) at ha
    rw [secRes_id, AlgHom.id_apply, cut_open q ω A hA b F ν i a] at ha
    exact hx (Opens.mem_iSup.mpr ⟨idx i a, ha⟩)
  change x ∈ ((l ≫ g).ker.support : Set X) at he
  rwa [Scheme.Hom.support_ker, (l ≫ g).isClosedEmbedding.isClosed_range.closure_eq] at he

end CycleQ2IncidenceSupported.Hyperplane

namespace CycleQ2IncidencePointTrace

private theorem restrict_eval {X Z : Scheme.{0}} {O P : X.Opens} (j : Z ⟶ X) [QuasiCompact j]
    {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* Γ(X,O)) (p : R →+* S)
    (he : ∀ a, j.app O (e a) = 0 ↔ p a = 0)
    (hO : IsAffineOpen O) (hP : IsAffineOpen P) (h : P ≤ O) :
    j.ker.ideal ⟨P, hP⟩ = (RingHom.ker p).map
      ((X.presheaf.map (homOfLE h).op).hom.comp e.toRingHom) := by
  have hf : j.ker.ideal ⟨O, hO⟩ = (RingHom.ker p).map e.toRingHom := by
    rw [j.ker_apply]
    ext x
    obtain ⟨a, rfl⟩ := e.surjective x
    change j.app O (e a) = 0 ↔ e a ∈ _
    rw [he, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, eq⟩ ↦ (e.injective eq) ▸ hb⟩
  rw [← j.ker.map_ideal (U := ⟨_, hP⟩) (V := ⟨_, hO⟩) h, hf, Ideal.map_map]
  rfl

open CycleQ2HodgeNormalFirstChart (polynomial affineChart)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2IncidenceSupported (Atlas)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts PrincipalFiber kernel_on_affine mem_fiber)
open CycleQ2IncidenceSupported.TimeKernel (timeForm)

variable {E : Type} [Field E] [CharZero E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  {ι : Type} (points : ι ↪ (Hyp (polynomial φ 0) →ₐ[E] E))

local notation "R" => Hyp (polynomial φ 0)
local notation "O" => coordinateOpen φ 0
local notation "s" => toBase φ
local notation "u" => gradientEntry (polynomial φ 0) 0

omit [CharZero E] in
/-- The pointwise evaluation of the vertical partial derivative. -/
theorem derivative_eval (v : Hyp (polynomial φ 0) →ₐ[E] E) :
    v (u) = derivativeAt φ hm v := by
  rw [chart_gradient φ hm]
  simp only [derivativeAt, slope, Function.comp_apply, map_add, map_mul, map_pow, map_ofNat]

variable {Z : Scheme.{0}} (j : Z ⟶ threefold φ)

/-- The monic chart contains the whole closed fiber, and projection
is unramified there. -/
def GoodFiber : Prop :=
  Set.range j ⊆ (threefold φ).basicOpen (chartRingEquiv φ (u))

/-- Kernel of the single evaluation homomorphism on the monic chart. -/
def SplitEvaluation : Prop :=
  ∀ a, j.app (O) (chartRingEquiv φ a) = 0 ↔ (AlgHom.pi points) a = 0

theorem split_ideal [QuasiCompact j] (he : SplitEvaluation φ points j)
    {P : (threefold φ).Opens} (hp : IsAffineOpen P) (h : P ≤ O) :
    j.ker.ideal ⟨P, hp⟩ = (RingHom.ker (AlgHom.pi points)).map (onChart φ P h) := by
  refine (restrict_eval j (chartRingEquiv φ) (AlgHom.pi points).toRingHom he
    (IsAffine.of_isIso (affineChart φ 0).hom) hp h).trans ?_
  apply congrArg (fun f : (R) →+* Γ(threefold φ,P) ↦ (RingHom.ker (AlgHom.pi points)).map f)
  exact RingHom.ext fun a ↦ sectionMapSec_restrict φ (le_refl (O)) h a

theorem chartPoint_in_fiber [IsClosedImmersion j] (he : SplitEvaluation φ points j) (i : ι) :
    chartPoint φ (points i) ∈ Set.range j := by
  have hO : IsAffineOpen (O) := IsAffine.of_isIso (affineChart φ 0).hom
  rw [← j.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨_, hO⟩)
    (chartPoint_mem φ (points i))).mpr
  rw [j.ker_apply, Scheme.mem_zeroLocus_iff]
  intro f hf
  obtain ⟨a, rfl⟩ := (chartRingEquiv φ).surjective f
  have ha := (he a).mp hf
  exact fun hx ↦ ((evalPoint_mem hO (chartRingEquiv φ) (points i) a).mp hx) (congrFun ha i)

private theorem eval_embedding {B : Type} [CommRing B] [Algebra E B]
    (p : B →ₐ[E] (ι → E)) (hp : Function.Surjective p) :
    ∃ v : ι ↪ (B →ₐ[E] E), AlgHom.pi v = p := by
  classical
  let v (i : ι) := (Pi.evalAlgHom E (fun _ : ι ↦ E) i).comp p
  have hv : Function.Injective v := by
    intro i j h
    by_contra hn
    obtain ⟨a, ha⟩ := hp (Pi.single i 1)
    have he : p a i = p a j := DFunLike.congr_fun h a
    rw [ha, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn)] at he
    exact one_ne_zero he
  exact ⟨⟨v, hv⟩, by ext; rfl⟩

/-- Extract the points and evaluation kernel from a splitting of the
global sections. Closed immersion ensures the point labels are distinct. -/
theorem split_evaluation_of_sections [IsClosedImmersion j]
    {sZ : Z ⟶ Spec (CommRingCat.of E)} (hj : j ≫ toBase φ = sZ)
    (ho : GoodFiber φ j) (e : Sec sZ ⊤ ≃ₐ[E] (ι → E)) :
    ∃ v : ι ↪ (Hyp (polynomial φ 0) →ₐ[E] E), SplitEvaluation φ v j := by
  have h : j ⁻¹ᵁ (O) = ⊤ := by
    apply top_unique
    intro z _
    exact (threefold φ).basicOpen_le _ (ho (Set.mem_range_self z))
  have h' : Nonempty (Sec sZ (j ⁻¹ᵁ (O)) ≃ₐ[E] (ι → E)) := by
    rw [h]
    exact ⟨e⟩
  obtain ⟨d⟩ := h'
  let p := secPullback hj (le_refl (j ⁻¹ᵁ (O)))
  let c := sectionMapSec φ (O) le_rfl
  have hp : Function.Surjective p :=
    CycleQ2IncidenceSupported.secPullback_surjective hj (IsAffine.of_isIso (affineChart φ 0).hom)
  have hc : Function.Surjective c := (chartRingEquiv φ).surjective
  obtain ⟨v, hv⟩ := eval_embedding (d.toAlgHom.comp (p.comp c))
    (d.surjective.comp (hp.comp hc))
  refine ⟨v, fun a ↦ ?_⟩
  rw [hv]
  change _ ↔ d (p (c a)) = 0
  have hd : d (p (c a)) = 0 ↔ p (c a) = 0 := EmbeddingLike.map_eq_zero_iff
  rw [hd]
  change _ ↔ j.appLE (O) _ le_rfl (chartRingEquiv φ a) = 0
  rw [Scheme.Hom.appLE_eq_app]

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {ψ : CoeffRing →+* k} (q : threefold φ ⟶ threefold ψ) (τ : E)
  {U : FinAffineCover (threefold φ)}
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V U) (A : Fin U.m → Fin 4 → k)
  (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i)) (b : Fin 4 → k)
  {Y : Scheme.{0}} (g : Y ⟶ threefold φ) (l : Z ⟶ Y)
  [IsClosedImmersion g] [IsClosedImmersion l] [(threefold φ).IsSeparated]

local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "H" => ofLinear q (timeForm k (s) τ ⊤) U A hA b
local notation "C" => charts (H) F ν

/-- All three geometric hypotheses of the transverse cut degree theorem
from the closed fiber. No local equations for a point need be chosen. -/
theorem fiber_conditions [Fintype ι] (hg : g.ker = F.I)
    (hl : PrincipalFiber (r) q A hA b g l)
    (he : SplitEvaluation φ points (l ≫ g)) (ho : GoodFiber φ (l ≫ g)) :
    (∀ x : threefold φ, x ∉ ⨆ a, (C).V a → ∃ i, chartPoint φ (points i) = x) ∧
    (∀ i, derivativeAt φ hm (points i) ≠ 0) ∧
    (∀ i, TransverseAt φ q F ν A hA b (points i)) := by
  have hO : IsAffineOpen (O) := IsAffine.of_isIso (affineChart φ 0).hom
  have h : ReducedCut φ points q F ν A hA b := by
    intro a
    have hp := hO.inf (U.isAffine a)
    exact (kernel_on_affine F ν q A hA b g l hg hl a inf_le_right hp).symm.trans
      (split_ideal φ points (l ≫ g) he hp inf_le_left)
  refine ⟨reduced_support φ points q τ F ν A hA b h ?_, ?_,
    reduced_transverse φ points q F ν A hA b h⟩
  · intro x hx
    exact (threefold φ).basicOpen_le _
      (ho (mem_fiber F ν q A hA b g l hg hl (timeForm k (s) τ ⊤) x hx))
  · intro i
    rw [← derivative_eval]
    exact (evalPoint_mem hO (chartRingEquiv φ) (points i) (u)).mp
      (ho (chartPoint_in_fiber φ points (l ≫ g) he i))

open CycleQ2IncidencePointSupport (PairRefinement)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2IncidenceSupported.Hyperplane (cupCocycle)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (changeRow)
open scoped KaehlerDifferential

variable [SmoothOfRelativeDimension 3 (toBase φ)] [IsLocallyNoetherian (threefold φ)]
  [Fintype ι] [Nonempty ι]

local notation "dτ" => timeForm k (s) τ ⊤
local notation "T" => V φ hm
local notation "z" => cupCocycle (H) F ν

/-- A nonempty closed fiber splitting into copies of the base field
has the corresponding positive degree in the absolute class identity. -/
theorem closed_fiber_degree
    (grad : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (hτ : ∀ ω : Ω[E⁄k], ∃ a : E, a • KaehlerDifferential.D k E τ = ω)
    (hg : g.ker = F.I) (hl : PrincipalFiber (r) q A hA b g l)
    (ho : GoodFiber φ (l ≫ g)) (e : Sec ((l ≫ g) ≫ toBase φ) ⊤ ≃ₐ[E] (ι → E))
    (ρ : Refinement (T) (C).U) (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 w) = 0)
    (htr : orderedSectionTrace φ grad hm (changeRow k (s) (T).open_ 3 3 w (I φ hm)) = 3)
    (hw' : cechDiff (r) (T).open_ 4 3 (prefixForm (dτ) (fun _ ↦ le_top) w) = 0) :
    PairRefinement.degreeComparison (z) ρ (Finset.univ : Finset ι).card
      ((cechFormComplex (r) (T) 4).mkH 3 (prefixForm (dτ) (fun _ ↦ le_top) w) hw') := by
  obtain ⟨v, hv⟩ := split_evaluation_of_sections φ (l ≫ g) rfl ho e
  have h := fiber_conditions φ hm v q τ F ν A hA b g l hg hl hv ho
  exact transverse_cut_degree φ hm grad q τ hτ F ν A hA b v h.1 h.2.1 h.2.2 ρ w hw htr hw'

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidenceSupported.Hyperplane.kernel_on_affine
#print axioms CycleQ2IncidencePointTrace.split_evaluation_of_sections
#print axioms CycleQ2IncidencePointTrace.fiber_conditions
#print axioms CycleQ2IncidencePointTrace.closed_fiber_degree

section Pencil

namespace CycleQ2IncidencePencilSplit

open scoped LaurentPolynomial TensorProduct

variable {E R ι : Type} [Field E] [CommRing R] [Algebra E R]

private theorem prime_of_product [Finite ι] (p : R →ₐ[E] (ι → E))
    (x : PrimeSpectrum R) (h : RingHom.ker p ≤ x.asIdeal) :
    ∃ i, RingHom.ker ((Pi.evalAlgHom E (fun _ => E) i).comp p) = x.asIdeal := by
  classical
  let := Fintype.ofFinite ι
  let v (i : ι) := (Pi.evalAlgHom E (fun _ => E) i).comp p
  by_contra hn
  have sep (i : ι) : ∃ r : R, v i r = 0 ∧ r ∉ x.asIdeal := by
    by_contra! he
    have hm : (RingHom.ker (v i)).IsMaximal := RingHom.ker_isMaximal_of_surjective _
      (fun c ↦ ⟨algebraMap E R c, ((v i).commutes c).trans (Algebra.algebraMap_self_apply c)⟩)
    exact hn ⟨i, hm.eq_of_le x.isPrime.ne_top (fun _ hr ↦ he _ hr)⟩
  choose r hr hm using sep
  have he : ∏ i, r i ∈ RingHom.ker p := by
    rw [RingHom.mem_ker]
    funext i
    change v i (∏ j, r j) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hr i)
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (h he)
  exact hm i hi

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] [Algebra L E]
  [Algebra L[T;T⁻¹] B]

/-- The sections of the principal fiber split, and every prime of the
fiber lies over the prescribed open of the pencil overlap. -/
theorem sections_of_split {t : E} {U : Set (PrimeSpectrum B)}
    (h : SplitCut L B E t U) (f : (E ⊗[L] B) →ₐ[E] R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {cut L B t}) :
    (∃ ι : Type, Finite ι ∧ Nonempty ι ∧ Nonempty (R ≃ₐ[E] (ι → E))) ∧
      ∀ x : PrimeSpectrum R, PrimeSpectrum.comap (f.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := L) (A := E) (B := B)).toRingHom) x ∈ U := by
  obtain ⟨ι, hi, hn, v, p, _, hp, he, hu, _, hker, _⟩ := h
  let e := (Ideal.quotientKerAlgEquivOfSurjective hf).symm.trans
    ((Ideal.quotientEquivAlgOfEq E (hk.trans hker.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective hp))
  refine ⟨⟨ι, hi, hn, ⟨e⟩⟩, fun x ↦ ?_⟩
  have hle : RingHom.ker p ≤ (PrimeSpectrum.comap f.toRingHom x).asIdeal := by
    rw [hker, ← hk]
    intro a ha
    change f a ∈ x.asIdeal
    rw [RingHom.mem_ker] at ha
    rw [ha]
    exact x.asIdeal.zero_mem
  obtain ⟨i, hxi⟩ := prime_of_product p _ hle
  refine (congrArg (· ∈ U) ?_).mp (hu i)
  ext a
  change v i a ∈ (⊥ : Ideal E) ↔ (1 : E) ⊗ₜ[L] a ∈ (PrimeSpectrum.comap f.toRingHom x).asIdeal
  rw [← hxi, Ideal.mem_bot, RingHom.mem_ker]
  change v i a = 0 ↔ p ((1 : E) ⊗ₜ[L] a) i = 0
  rw [he, one_mul]

end CycleQ2IncidencePencilSplit
end Pencil

#print axioms CycleQ2IncidencePencilSplit.sections_of_split
