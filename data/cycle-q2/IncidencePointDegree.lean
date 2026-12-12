import Proposal.IncidenceCupHyperplaneSelected
import Proposal.MonicTopTrace

/-!
# Computing the spatial coherent class from its degree

The ordered trace detects a coherent class even after changing covers.
In particular, a finite sum of simple point classes is a prescribed
multiple of any class of ordered trace three. The equality is in
coherent cohomology before taking the wedge with the time form.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)

variable {k : Type} [Field k]

private theorem rowH_surjective {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    (U : FinAffineCover X) (x : H_cech s U 3 3) :
    ∃ (w : cechObj s U.open_ 3 3) (hw : cechDiff s U.open_ 3 3 w = 0), rowH s U w hw = x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact ⟨x.val, x.property, rfl⟩

section General

variable [CharZero k] {X : Scheme.{0}} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of k))
  (T U : FinAffineCover X) (ρ : Refinement T U) (β : Fin 4 → Fin T.m)
  (hβ : Function.Bijective β) (τ : deRhamSec s (T.inter β) 3 →ₗ[k] k)
  (hf : ∀ a, τ a = 0 →
    ∃ t : ∀ j : Fin 4, deRhamSec s (T.inter (β ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes s (opensInter_le_face T.open_ β j) 3 (t j)) = a)
  (F : H_cech s U 3 3 →ₗ[k] k)
  (hF : ∀ (z : cechObj s T.open_ 3 3) (hz : cechDiff s T.open_ 3 3 z = 0),
    F (ρ.mapH (sX := s) 3 3 (rowH s T z hz)) = τ (z β))

include hβ hf hF in
private theorem trace_injective : Function.Injective F := by
  intro x y he
  obtain ⟨x', rfl⟩ := (ρ.formEquiv s 3 3).surjective x
  obtain ⟨y', rfl⟩ := (ρ.formEquiv s 3 3).surjective y
  obtain ⟨w, hw, rfl⟩ := rowH_surjective s T x'
  obtain ⟨v, hv, rfl⟩ := rowH_surjective s T y'
  have ht : τ (w β - v β) = 0 := by
    rw [map_sub, ← hF w hw, ← hF v hv]
    exact sub_eq_zero.mpr he
  obtain ⟨t, ht'⟩ := hf _ ht
  exact congrArg (ρ.formEquiv s 3 3) (class_eq_of_faces s T β hβ w v hw hv t ht'.symm)

omit [CharZero k] [X.IsSeparated] in
include hF in
private theorem degree_boundary (hi : Function.Injective F)
    (z : cechObj s U.open_ 3 3) (hz : cechDiff s U.open_ 3 3 z = 0)
    (w : cechObj s T.open_ 3 3) (hw : cechDiff s T.open_ 3 3 w = 0)
    (ht : τ (w β) = 3) (m : ℕ) (he : F (rowH s U z hz) = (m : k)) :
    ∃ b : cechObj s U.open_ 3 2, cechDiff s U.open_ 3 2 b =
      (3 : ℕ) • z - m • ρ.cochainMap 3 3 w := by
  let C := cechFormComplex s U 3
  have hz' : cechDiff s U.open_ 3 3 ((3 : ℕ) • z) = 0 := by
    rw [map_nsmul, hz, smul_zero]
  have hw' : cechDiff s U.open_ 3 3 (m • ρ.cochainMap 3 3 w) = 0 := by
    rw [map_nsmul, Refinement.cochainMap_diff, hw, map_zero, smul_zero]
  have e : (3 : ℕ) • rowH s U z hz = m • ρ.mapH (sX := s) 3 3 (rowH s T w hw) := by
    apply hi
    rw [map_nsmul, map_nsmul, hF, ht, he, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_ofNat, mul_comm]
  exact (C.mem_boundaries_succ_iff 2 _).mp ((C.mkH_eq_mkH_iff 3 _ _ hz' hw').mp e)

open CycleQ2IncidencePointSupport

omit [CharZero k] in
/-- Compare local residues on independent refinements, counting each
simple point with its trace on the common refinement. -/
theorem degree_of_local_residues {ι : Type} (J : Finset ι)
    (B : Charts X) (hs : B.Separating) (R : H_cech s B.U 3 3 →ₗ[k] k)
    {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle s B 3)
    (hy : ∀ i ∈ J, R ((σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) = 1)
    (h : ∀ j, B.residueMap s 3 j z.supported =
      ∑ i ∈ J, (B.localComplex s 3 j).mkH 2
        ((σ i).localize (y i) j) ((σ i).localize_closed (y i) j)) :
    R z.ambientClass = (J.card : k) := by
  rw [z.ambientClass_eq_sum hs J σ y h, map_sum]
  exact (Finset.sum_congr rfl hy).trans (by simp)

end General

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (U : FinAffineCover (threefold φ)) (ρ : Refinement (V φ hm) U)

local notation "s" => toBase φ
local notation "T" => V φ hm

/-- The four signed faces detect equality on any common refinement. -/
theorem spatialTrace_injective : Function.Injective (spatialTrace φ hm hg U ρ) := by
  exact trace_injective (s) (T) U ρ (I φ hm) Function.bijective_id
    (orderedSectionTrace φ hg hm) (CycleQ2MonicTopTrace.ordered_faces φ hm hg)
    _ (spatialTrace_apply φ hm hg U ρ)

/-- Convert a spatial degree to an equality of coherent classes. -/
theorem eq_trace_three_multiple (z : H_cech (s) U 3 3)
    (w : cechObj (s) (T).open_ 3 3) (hw : cechDiff (s) (T).open_ 3 3 w = 0)
    (ht : orderedSectionTrace φ hg hm (w (I φ hm)) = 3) (m : ℕ)
    (he : spatialTrace φ hm hg U ρ z = (m : k)) :
    z = ((m : k) / 3) • ρ.mapH (sX := (s)) 3 3 (rowH (s) (T) w hw) := by
  apply spatialTrace_injective φ hm hg U ρ
  rw [map_smul, spatialTrace_apply, ht, he, smul_eq_mul, div_mul_cancel₀ _ (by norm_num)]

/-- An integral comparison on cochains. Clearing the fixed denominator
lets us change the coefficient field using only additive maps. -/
theorem spatial_degree_boundary
    (z : cechObj (s) U.open_ 3 3) (hz : cechDiff (s) U.open_ 3 3 z = 0)
    (w : cechObj (s) (T).open_ 3 3) (hw : cechDiff (s) (T).open_ 3 3 w = 0)
    (ht : orderedSectionTrace φ hg hm (w (I φ hm)) = 3) (m : ℕ)
    (he : spatialTrace φ hm hg U ρ (rowH (s) U z hz) = (m : k)) :
    ∃ b : cechObj (s) U.open_ 3 2, cechDiff (s) U.open_ 3 2 b =
      (3 : ℕ) • z - m • ρ.cochainMap 3 3 w := by
  exact degree_boundary (s) (T) U ρ (I φ hm) (orderedSectionTrace φ hg hm) _
    (spatialTrace_apply φ hm hg U ρ) (spatialTrace_injective φ hm hg U ρ)
    z hz w hw ht m he

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.spatialTrace_injective
#print axioms CycleQ2IncidencePointTrace.eq_trace_three_multiple
#print axioms CycleQ2IncidencePointTrace.spatial_degree_boundary
#print axioms CycleQ2IncidencePointTrace.degree_of_local_residues
