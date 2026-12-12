import Proposal.IncidenceSplitTimeWedge
import Proposal.IncidenceCutCover

/-!
# Residues of a transverse cut on the cubic chart

Associate a geometric point to an evaluation of the affine cubic algebra.
A function vanishing at that point annihilates the sheet selector modulo
the horizontal coordinate ideal. Off the point such a function can be
made invertible, even when other sheets of the projection coincide.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidencePointTrace.weight_annihilator
#print axioms CycleQ2IncidencePointTrace.point_misses
#print axioms CycleQ2IncidencePointTrace.point_selects
