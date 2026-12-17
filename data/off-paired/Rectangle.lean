import Proposal.Diagonal
import HodgeComputer.Constructions.DoubleOctic.Koszul

/-!
# Four regular parameters on the diagonal cone

Use the elliptic coordinate and two opposite corners of the base
rectangle first. Modulo their powers, multiplication by the sum of
the other two corner powers is still injective. On each surviving
diagonal monomial at least one product survives, with no cancellation.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Rectangle

open MvPolynomial RingTheory.Sequence

abbrev Mark := {n : Exp // weight diff n = 0}

def term (K : Type*) [Field K] (n : Mark) : Diag K := mono K n.property

def avoids (s : List Mark) (n : Exp) := ∀ a ∈ s, ¬a.val ≤ n

variable {K : Type*} [Field K]

theorem mem (s : List Mark) (p : Diag K) :
    p ∈ Ideal.ofList (s.map (term K)) ↔
      ∀ n, avoids s n → p.val.coeff n = 0 := by
  constructor
  · induction s generalizing p with
    | nil =>
      rw [List.map_nil, Ideal.ofList_nil]
      intro h n _
      rw [show p = 0 from h]
      rfl
    | cons a s ih =>
      rw [List.map_cons,Ideal.ofList_cons,Submodule.mem_sup]
      rintro ⟨y,hy,z,hz,rfl⟩ n hn
      obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hy
      change (monomial a.val 1 * q.val).coeff n + z.val.coeff n = 0
      rw [ih z hz _ (fun b hb => hn b (List.mem_cons_of_mem _ hb)),add_zero,mul_comm,
        coeff_mul_monomial',ite_eq_right (hn a List.mem_cons_self)]
  · intro h
    let f : p.val.support → Diag K := fun n =>
      ⟨monomial n.val (p.val.coeff n.val), isWeightedHomogeneous_monomial _ _ _
        (p.property (mem_support_iff.mp n.property))⟩
    have he : ∑ n, f n = p := by
      apply Subtype.ext
      change (diagonal K).val (∑ n, f n) = _
      rw [map_sum]
      change ∑ n : p.val.support, monomial n.val (p.val.coeff n.val) = _
      exact (Finset.sum_coe_sort _ (fun n => monomial n (p.val.coeff n))).trans p.val.as_sum.symm
    rw [← he]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hn : ¬avoids s n.val := fun ht => mem_support_iff.mp n.property (h _ ht)
    unfold avoids at hn
    push Not at hn
    obtain ⟨a,ha,hle⟩ := hn
    have hu : weight diff (n.val-a.val) = 0 := by
      have hd := p.property (mem_support_iff.mp n.property)
      change weight diff n.val = 0 at hd
      rw [← tsub_add_cancel_of_le hle, map_add, a.property, add_zero] at hd
      exact hd
    let q : Diag K := ⟨monomial (n.val-a.val) (p.val.coeff n.val),
      isWeightedHomogeneous_monomial _ _ _ hu⟩
    have hm : term K a ∈ Ideal.ofList (s.map (term K)) :=
      Ideal.subset_span (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have hq : f n = q * term K a := by
      apply Subtype.ext
      change monomial n.val (p.val.coeff n.val) =
        monomial (n.val-a.val) (p.val.coeff n.val) * monomial a.val (1 : K)
      rw [monomial_mul_monomial,tsub_add_cancel_of_le hle,mul_one]
    rw [hq]
    exact Ideal.mul_mem_left _ _ hm

theorem cancel (s : List Mark) (a : Mark)
    (hs : ∀ m, avoids s m → avoids s (m + a.val))
    (p : Diag K) (h : term K a * p ∈ Ideal.ofList (s.map (term K))) :
    p ∈ Ideal.ofList (s.map (term K)) := by
  apply (mem _ _).mpr
  intro n hn
  have he := (mem _ _).mp h _ (hs n hn)
  change (monomial a.val 1 * p.val).coeff (n+a.val) = 0 at he
  rwa [mul_comm,coeff_mul_monomial,mul_one] at he

/-- The five monomials, expressed in the ambient polynomial ring. -/
def ell (d : ℕ) : Mark := ⟨Finsupp.equivFunOnFinite.symm ![0,0,0,d,0], by
  apply diff_iff.mpr; rfl⟩
def sw (d : ℕ) : Mark := ⟨Finsupp.equivFunOnFinite.symm ![d,0,0,0,d], by
  apply diff_iff.mpr; change d+0 = 0+d; omega⟩
def ne (d : ℕ) : Mark := ⟨Finsupp.equivFunOnFinite.symm ![0,d,d,0,0], by
  apply diff_iff.mpr; change 0+d = d+0; omega⟩
def nw (d : ℕ) : Mark := ⟨Finsupp.equivFunOnFinite.symm ![d,0,d,0,0], by
  apply diff_iff.mpr; rfl⟩
def se (d : ℕ) : Mark := ⟨Finsupp.equivFunOnFinite.symm ![0,d,0,0,d], by
  apply diff_iff.mpr; rfl⟩

variable {d : ℕ} {n : Exp}

@[simp] theorem ell_le : (ell d).val ≤ n ↔ d ≤ n 3 := by
  refine ⟨fun h => h 3,fun h => ?_⟩
  rw [Finsupp.le_def]
  intro i
  fin_cases i <;> first | exact h | exact Nat.zero_le _

@[simp] theorem sw_le : (sw d).val ≤ n ↔ d ≤ n 0 ∧ d ≤ n 4 := by
  refine ⟨fun h => ⟨h 0,h 4⟩,fun h => ?_⟩
  rw [Finsupp.le_def]
  intro i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact Nat.zero_le _

@[simp] theorem ne_le : (ne d).val ≤ n ↔ d ≤ n 1 ∧ d ≤ n 2 := by
  refine ⟨fun h => ⟨h 1,h 2⟩,fun h => ?_⟩
  rw [Finsupp.le_def]
  intro i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact Nat.zero_le _

@[simp] theorem nw_le : (nw d).val ≤ n ↔ d ≤ n 0 ∧ d ≤ n 2 := by
  refine ⟨fun h => ⟨h 0,h 2⟩,fun h => ?_⟩
  rw [Finsupp.le_def]
  intro i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact Nat.zero_le _

@[simp] theorem se_le : (se d).val ≤ n ↔ d ≤ n 1 ∧ d ≤ n 4 := by
  refine ⟨fun h => ⟨h 1,h 4⟩,fun h => ?_⟩
  rw [Finsupp.le_def]
  intro i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact Nat.zero_le _

def corners (d : ℕ) := [ell d,sw d,ne d]

theorem survives (h : avoids (corners d) n) (hd : n 0+n 1 = n 2+n 4) :
    (avoids (corners d) (n+(nw d).val) ∧ ¬(se d).val ≤ n+(nw d).val) ∨
      (avoids (corners d) (n+(se d).val) ∧ ¬(nw d).val ≤ n+(se d).val) := by
  simp [corners,avoids] at h
  rw [se_le,nw_le]
  simp [corners,avoids,Finsupp.add_apply,nw,se]
  omega

theorem corner_step (p : Diag K)
    (h : (term K (nw d) + term K (se d)) * p ∈ Ideal.ofList ((corners d).map (term K))) :
    p ∈ Ideal.ofList ((corners d).map (term K)) := by
  apply (mem _ _).mpr
  intro n hn
  by_contra hne
  have he := survives hn (diff_iff.mp (p.property hne))
  have hh := (mem _ _).mp h
  have hm (m) (ha : avoids (corners d) m) :
      (p.val * monomial (nw d).val 1).coeff m +
      (p.val * monomial (se d).val 1).coeff m = 0 := by
    specialize hh _ ha
    rw [mul_comm, mul_add] at hh
    exact hh
  rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hx := hm _ h₁
    rw [coeff_mul_monomial,mul_one,coeff_mul_monomial',ite_eq_right h₂, add_zero] at hx
    exact hne hx
  · have hx := hm _ h₁
    rw [coeff_mul_monomial',ite_eq_right h₂,zero_add,coeff_mul_monomial,mul_one] at hx
    exact hne hx

private theorem adjoin {s : List (Diag K)} {r : Diag K}
    (hs : IsWeaklyRegular (Diag K) s)
    (h : ∀ p, r*p ∈ Ideal.ofList s → p ∈ Ideal.ofList s) :
    IsWeaklyRegular (Diag K) (s ++ [r]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_on_quot_iff_lsmul_comap_le]
  exact ⟨hs,fun p hp => h p hp⟩

theorem regular (K : Type*) [Field K] (d : ℕ) :
    IsWeaklyRegular (Diag K) [term K (ell d),term K (sw d),term K (ne d),
      term K (nw d) + term K (se d)] := by
  have h0 : IsWeaklyRegular (Diag K) ([] : List (Diag K)) := by
    constructor; simp
  have h1 := adjoin h0 (cancel [] (ell d) (by simp [avoids]))
  have h2 := adjoin h1 (cancel [ell d] (sw d) (by simp [avoids,sw]))
  have h3 := adjoin h2 (cancel [ell d, sw d] (ne d) (by simp [avoids,ne]))
  exact adjoin h3 corner_step

end OffPaired.Rectangle
