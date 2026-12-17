import Proposal.ConeTest
import HodgeComputer.Constructions.DoubleOctic.Parameters

/-!
# A local quotient at the vertex

The ambient logarithmic ideal can have zeros away from the vertex.
Adjoin pure powers above the total bidegree of the determinant.
They disappear on projecting to degree sixty. This retains the
obstruction while giving a quotient supported at the origin.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Origin

open MvPolynomial DoubleOctic.Parameters

variable {K L : Type*} [Field K] [Field L]

def total : Fin 5 → ℤ := ![1,1,1,8,1]

theorem total_exp (n : Exp) :
    weight total n = n 0 + (n 1 : ℤ) + n 2 + 8*n 3 + n 4 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [total,Fin.sum_univ_succ]
  ring

theorem twice {p : P K} {d : ℤ} (hp : Diagonal p) (hd : Degree d p) :
    IsWeightedHomogeneous total p (2*d) := by
  intro n hn
  have he := hd hn
  change weight deg n = d at he
  rw [deg_exp] at he
  change (n 0 : ℤ) + n 1 + 4*n 3 = d at he
  have h := diff_iff.mp (hp hn)
  change weight total n = 2*d
  rw [total_exp]
  omega

def high (K : Type*) [Field K] : Ideal (P K) :=
  Ideal.span (Set.range fun i : Fin 5 => (X i : P K)^61)

def cut (H : P K) : Ideal (P K) := gradient H ⊔ high K

theorem radical (H : P K) :
    (cut H).radical = RingHom.ker (zeroEval K (Fin 5)).toRingHom := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime _).isRadical.radical_le_iff.mpr
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change zeroEval K (Fin 5) (logD K i.castSucc H) = 0
      simp [zeroEval,logD_apply]
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change zeroEval K (Fin 5) (X i ^ 61) = 0
      simp [zeroEval]
  · have hz (i : Fin 5) : X i ∈ (cut H).radical :=
      Ideal.mem_radical_iff.mpr ⟨61,show X i ^ 61 ∈ cut H from
        (show high K ≤ cut H from le_sup_right) (Ideal.subset_span ⟨i,rfl⟩)⟩
    have h (p : P K) : p - C (zeroEval K (Fin 5) p) ∈ (cut H).radical := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [zeroEval]
      | add p q hp hq =>
        rw [map_add,map_add,add_sub_add_comm]
        exact (cut H).radical.add_mem hp hq
      | mul_X p i =>
        simp only [map_mul,zeroEval,aeval_X,mul_zero,map_zero,sub_zero]
        exact (cut H).radical.mul_mem_left p (hz i)
    intro p hp
    change zeroEval K (Fin 5) p = 0 at hp
    simpa only [hp,map_zero,sub_zero] using h p

theorem high_vanish {q : P K} (hq : q ∈ high K) : part total 60 q = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm,part_mul ((isWeightedHomogeneous_X K total i).pow 61)]
  have hz : part total (60-61 • total i) (a i) = 0 := by
    apply weightedHomogeneousComponent_eq_zero'
    intro n _
    change weight total n ≠ 60 - 61 • total i
    rw [total_exp,nsmul_eq_mul]
    have h : 1 ≤ total i := by fin_cases i <;> decide
    omega
  rw [hz,mul_zero]

theorem gradient_part {H q : P K} (h : IsWeightedHomogeneous total H 24)
    (hq : q ∈ gradient H) : part total 60 q ∈ gradient H := by
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
  rw [map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_comm,part_mul (logD_preserves _ h)]
  exact (gradient H).mul_mem_right _ (grad_mem H i)

theorem survives {t : Col → K} {G : P K} (h : Seed t G) : G ∉ cut (family t) := by
  intro hg
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hg
  have hd : IsWeightedHomogeneous total G 60 := twice h.diag h.deg30
  have hf : IsWeightedHomogeneous total (family t) 24 := twice (assemble_diag t) (assemble_deg t)
  have h' := congrArg (part total 60 (K := K)) he
  rw [map_add,high_vanish hq,add_zero,hd.weightedHomogeneousComponent_same] at h'
  exact h.survives (h' ▸ gradient_part hf hp)

theorem log_map (j : K →+* L) (i : Fin 5) (p : P K) :
    MvPolynomial.map j (logD K i p) = logD L i (MvPolynomial.map j p) := by
  rw [logD_apply,logD_apply,map_mul,map_X,pderiv_map]

theorem cut_map (j : K →+* L) (H : P K) :
    Ideal.map (MvPolynomial.map j) (cut H) = cut (MvPolynomial.map j H) := by
  simp only [cut,gradient,high,Ideal.map_sup,Ideal.map_span,← Set.range_comp,
    Function.comp_def,log_map,map_pow,map_X]

end OffPaired.Origin
