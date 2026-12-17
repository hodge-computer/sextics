import Proposal.Lattice
import HodgeComputer.Constructions.DoubleOctic.Projection
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.ZMod.Basic

/-!
# The diagonal subalgebra and logarithmic derivatives

Keep both homogeneous coordinates on each copy of the projective line.
The ring of diagonal sections is the weight-zero part for the difference
of the two degrees. Reduction to this subalgebra commutes with all five
logarithmic derivatives and with multiplication by a diagonal section.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection

abbrev P (K : Type*) [CommRing K] := MvPolynomial (Fin 5) K
abbrev weight (w : Fin 5 → ℤ) := Finsupp.weight (R := ℕ) w
def diff : Fin 5 → ℤ := ![1,1,-1,0,-1]
def deg : Fin 5 → ℤ := ![1,1,0,4,0]
def parity : Fin 5 → ZMod 2 := ![0,1,1,0,0]

theorem diff_exp (n : Exp) : weight diff n = n 0 + (n 1 : ℤ) - n 2 - n 4 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [diff, Fin.sum_univ_succ]
  ring

theorem deg_exp (n : Exp) : weight deg n = wt (lat n) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  change _ = (n 0 : ℤ) + n 1 + 4*n 3
  simp [deg, Fin.sum_univ_succ]
  ring

theorem parity_exp (n : Exp) :
    Finsupp.weight parity n = ((n 1 + n 2 : ℕ) : ZMod 2) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [parity, Fin.sum_univ_succ, nsmul_eq_mul]

theorem diff_iff {n : Exp} : weight diff n = 0 ↔ n 0 + n 1 = n 2 + n 4 := by
  rw [diff_exp]; omega

theorem degree_nonneg (n : Exp) : 0 ≤ weight deg n := by
  rw [deg_exp]
  change 0 ≤ (n 0 : ℤ) + n 1 + 4*n 3
  omega

theorem label_diff {d r p} (i : Label d r p) : weight diff i.val = 0 :=
  diff_iff.mpr (by obtain ⟨h,k,_⟩ := i.property; omega)

theorem label_deg {d r p} (i : Label d r p) : weight deg i.val = d := by
  rw [deg_exp]
  change (i.val 0 : ℤ) + i.val 1 + 4*i.val 3 = d
  have := i.property.1
  omega

theorem label_parity {d r p} (i : Label d r p) :
    Finsupp.weight parity i.val = (p : ZMod 2) := by
  rw [parity_exp]
  simpa only [ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod 2)) i.property.2.2.2

variable {K L : Type*} [Field K] [Field L]

abbrev Diagonal (p : P K) := IsWeightedHomogeneous diff p 0
abbrev Degree (d : ℤ) (p : P K) := IsWeightedHomogeneous deg p d

def diagonal (K : Type*) [Field K] : Subalgebra K (P K) where
  carrier := {p | Diagonal p}
  algebraMap_mem' x := isWeightedHomogeneous_C _ _
  add_mem' := fun hp hq => IsWeightedHomogeneous.add hp hq
  mul_mem' := fun hp hq => by
    have h := IsWeightedHomogeneous.mul hp hq
    rwa [zero_add] at h

abbrev Diag (K : Type*) [Field K] := ↥(diagonal K)

theorem diagonal_iff {p : P K} : Diagonal p ↔
    ∀ n ∈ p.support, n 0 + n 1 = n 2 + n 4 := by
  simp only [Diagonal, IsWeightedHomogeneous, mem_support_iff, ← diff_iff]

def mono (K : Type*) [Field K] {n : Exp} (h : weight diff n = 0) : Diag K :=
  ⟨monomial n 1, isWeightedHomogeneous_monomial _ _ _ h⟩

abbrev part (w : Fin 5 → ℤ) (d : ℤ) : P K →ₗ[K] P K :=
  weightedHomogeneousComponent w d

theorem part_mul {p : P K} {w : Fin 5 → ℤ} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) (e : ℤ) (q : P K) :
    part w e (p*q) = p * part w (e-d) q := by
  ext n
  simp only [part,coeff_weightedHomogeneousComponent,coeff_mul]
  split
  · next hn =>
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases h : p.coeff b.1 = 0
    · rw [h,zero_mul,zero_mul]
    rw [← Finset.mem_antidiagonal.mp hb, map_add, hp h,add_comm] at hn
    rw [ite_eq_left (eq_sub_iff_add_eq.mpr hn)]
  · next hn =>
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases h : p.coeff b.1 = 0
    · rw [h,zero_mul]
    rw [← Finset.mem_antidiagonal.mp hb, map_add, hp h,add_comm] at hn
    rw [ite_eq_right (mt eq_sub_iff_add_eq.mp hn),mul_zero]

theorem part_preserves {p : P K} {G : Type*} [AddCommMonoid G] {w : Fin 5 → G}
    {d : G} (hp : IsWeightedHomogeneous w p d) (v : Fin 5 → ℤ) (e : ℤ) :
    IsWeightedHomogeneous w (part v e p) d := by
  intro n hn
  apply hp
  rw [coeff_weightedHomogeneousComponent] at hn
  split at hn
  · exact hn
  · contradiction

theorem part_zero {p : P K} {w : Fin 5 → ℤ} {d e : ℤ}
    (hp : IsWeightedHomogeneous w p d) (hne : d ≠ e) : part w e p = 0 := by
  apply weightedHomogeneousComponent_eq_zero'
  intro n hn
  rw [hp (mem_support_iff.mp hn)]
  exact hne

/-- A logarithmic derivative, regarded as a derivation over the prime ring. -/
def logD (K : Type*) [Field K] (i : Fin 5) : Derivation ℤ (P K) (P K) :=
  (X i : P K) • partialD K i

theorem logD_apply (i : Fin 5) (p : P K) : logD K i p = X i * pderiv i p := rfl

theorem logD_mono (i : Fin 5) (n : Exp) (c : K) :
    logD K i (monomial n c) = monomial n ((n i : K)*c) := by
  rw [logD_apply,X_mul_pderiv_monomial,← Nat.cast_smul_eq_nsmul K,smul_monomial,smul_eq_mul]

@[simp] theorem logD_coeff (i : Fin 5) (p : P K) (n : Exp) :
    (logD K i p).coeff n = (n i : K) * p.coeff n := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases h : m = n <;> simp [logD_mono,coeff_monomial,h]
  | add p q hp hq =>
    rw [map_add]
    change (logD K i p).coeff n + (logD K i q).coeff n =
      (n i : K) * (p.coeff n + q.coeff n)
    rw [hp,hq,mul_add]

theorem logD_comm (i j : Fin 5) : Function.Commute (logD K i) (logD K j) := by
  intro p
  ext n
  simp only [logD_coeff,mul_left_comm]

theorem logD_part (i : Fin 5) (p : P K) (w : Fin 5 → ℤ) (d : ℤ) :
    logD K i (part w d p) = part w d (logD K i p) := by
  ext n
  simp [part,coeff_weightedHomogeneousComponent, mul_ite]

theorem logD_smul (i : Fin 5) (a : K) (p : P K) :
    logD K i (a • p) = a • logD K i p := by
  ext n
  simp only [coeff_smul,logD_coeff,smul_eq_mul,mul_left_comm]

variable {G : Type*} [AddCommMonoid G] {w : Fin 5 → G} {d : G}

theorem logD_preserves (i : Fin 5) {p : P K} (hp : IsWeightedHomogeneous w p d) :
    IsWeightedHomogeneous w (logD K i p) d := by
  intro n hn
  rw [logD_coeff] at hn
  exact hp (right_ne_zero_of_mul hn)

theorem vertical_preserves (D : Derivation ℤ K K) {p : P K}
    (hp : IsWeightedHomogeneous w p d) :
    IsWeightedHomogeneous w (vertical D p) d := by
  rw [p.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro n hn
  rw [vertical_monomial]
  exact isWeightedHomogeneous_monomial _ _ _ (hp (mem_support_iff.mp hn))

theorem project_preserves [Algebra K L] (m : L →ₗ[K] K) {p : P L}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w (project m p) d := by
  intro n hn
  exact hp (fun h => hn (by rw [project_coeff,h,map_zero]))

theorem map_preserves (i : K →+* L) {p : P K} (hp : IsWeightedHomogeneous w p d) :
    IsWeightedHomogeneous w (MvPolynomial.map i p) d := by
  intro n hn
  exact hp (fun h => hn (by rw [coeff_map,h,map_zero]))

end OffPaired
