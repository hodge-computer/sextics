import Proposal.Sections
import Proposal.Detection
import Proposal.Rectangle
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Depth of the generic logarithmic gradient

A closed point where the four logarithmic derivatives vanish also
annihilates H. Extend each coefficient derivative to the finite
residue field. The terms from the motion of the point vanish even at
zero coordinates, so every monomial in the family vanishes there.
The corner powers then give a regular sequence in the diagonal ring.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open MvPolynomial DoubleOctic.Directions ResidueCalculus Rectangle

variable {K L : Type*} [Field K] [Field L]

def gradient (H : P K) : Ideal (P K) :=
  Ideal.span (Set.range fun i : Fin 4 => logD K i.castSucc H)

def grad (t : Col → K) (i : Fin 4) : Diag K :=
  ⟨logD K i.castSucc (family t),logD_preserves _ (assemble_diag t)⟩

theorem grad_mem (H : P K) (i : Fin 4) : logD K i.castSucc H ∈ gradient H :=
  Ideal.subset_span ⟨i,rfl⟩

theorem in_diagonal_ideal (t : Col → K) (p : Diag K)
    (hp : p.val ∈ gradient (family t)) : p ∈ Ideal.span (Set.range (grad t)) := by
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  let w : Fin 4 → Diag K := fun i =>
    ⟨part diff 0 (v i),weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨w,?_⟩
  apply Subtype.ext
  change (diagonal K).val (∑ i, w i * grad t i) = p.val
  rw [map_sum,← (show Diagonal p.val from p.property).weightedHomogeneousComponent_same,← hv,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change part diff 0 (v i) * logD K i.castSucc (family t) =
    part diff 0 (v i * logD K i.castSucc (family t))
  rw [mul_comm (v i), part_mul (logD_preserves _ (assemble_diag t)),sub_zero,mul_comm]

theorem chain [Algebra K L] (d : Derivation ℤ K K) (D : Derivation ℤ L L)
    (ρ : P K →ₐ[K] L) (hD : ∀ x, D (algebraMap K L x) = algebraMap K L (d x))
    (p : P K) :
    D (ρ p) = ρ (vertical d p) + ∑ i, ρ (pderiv i p) * D (ρ (X i)) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    have h (a : K) : ρ (C a) = algebraMap K L a := ρ.commutes a
    simp [h,hD]
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    abel
  | mul_X p j hp =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,hp,vertical_X,mul_zero,zero_add,
      pderiv_X,Pi.single_apply,apply_ite,map_one,map_zero,map_add,ite_mul,
      add_mul,Finset.sum_add_distrib]
    simp only [zero_mul,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring

theorem vanish_at [Algebra K L] [CharZero K] [Module.Finite K L]
    (t : Col → K) (ρ : P K →ₐ[K] L)
    (hρ : ∀ i : Fin 4, ρ (logD K i.castSucc (family t)) = 0) (j : Col)
    (d : Derivation ℤ K K) (hd : ∀ i, d (t i) = if j = i then 1 else 0) :
    ρ (monomial j.val 1) = 0 := by
  let H := family t
  have h0 : ρ (logD K 0 H) = 0 := hρ 0
  have h1 : ρ (logD K 1 H) = 0 := hρ 1
  have h2 : ρ (logD K 2 H) = 0 := hρ 2
  have h3 : ρ (logD K 3 H) = 0 := hρ 3
  have h4 : ρ (logD K 4 H) = 0 := by
    rw [diag_relation (assemble_diag t),map_sub,map_add,h0,h1,h2,add_zero,sub_zero]
  have hH : ρ H = 0 := by
    have he := congrArg ρ (degree_relation (H := H) (assemble_deg t))
    rw [map_add,map_add,h0,h1,map_smul,h3,map_smul,smul_zero,zero_add,zero_add] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  let D := extendFiniteDerivation (L := L) d
  have hsum (i : Fin 5) : ρ (pderiv i H) * D (ρ (X i)) = 0 := by
    have h : ρ (logD K i H) = 0 := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    rw [logD_apply, map_mul, mul_eq_zero] at h
    rcases h with h | h
    · rw [h,map_zero,mul_zero]
    · rw [h,zero_mul]
  have hc := chain d D ρ (extendFiniteDerivation_apply d) H
  rw [hH,map_zero,Finset.sum_eq_zero (fun i _ => hsum i),add_zero] at hc
  rw [← family_vertical t d j hd]
  exact hc.symm

/-- Freedom of infinitesimal variation of the polynomial coefficients. -/
def Vary (t : Col → K) : Prop :=
  ∀ j : Col, ∃ d : Derivation ℤ K K, ∀ i, d (t i) = if j = i then 1 else 0

theorem monomial_radical [CharZero K] {t : Col → K} (ht : Vary t) (j : Col) :
    monomial j.val (1 : K) ∈ (gradient (family t)).radical := by
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  rintro I ⟨hi,hmax⟩
  let : Field (P K ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite K (P K ⧸ I) := finite_of_finite_type_of_isJacobsonRing K _
  obtain ⟨d,hd⟩ := ht j
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact vanish_at t (Ideal.Quotient.mkₐ K I)
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hi (grad_mem _ i))) j d hd

section Depth

variable [CharZero K] {t : Col → K}

theorem corner_radical (ht : Vary t) (m : Mark) (r : ℕ)
    (h : Fits 12 3 0 (r • m.val)) :
    (term K m).val ∈ (gradient (family t)).radical := by
  apply Ideal.mem_radical_of_pow_mem (m := r)
  change (monomial m.val (1 : K)) ^ r ∈ _
  rw [monomial_pow, one_pow]
  exact monomial_radical ht ⟨_,h⟩

omit [CharZero K] in
private theorem multiple (a : ℕ → Mark)
    (h : ∀ d, (a d).val = d • (a 1).val)
    (ha : (term K (a 1)).val ∈ (gradient (family t)).radical) :
    ∃ n : ℕ, ∀ d ≥ n, term K (a d) ∈ Ideal.span (Set.range (grad t)) := by
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp ha
  refine ⟨n, fun d hd => in_diagonal_ideal _ _ ?_⟩
  have hp := (gradient (family t)).pow_mem_of_pow_mem hn hd
  change (monomial (a 1).val (1 : K)) ^ d ∈ _ at hp
  change monomial (a d).val (1 : K) ∈ _
  rwa [monomial_pow,one_pow,← h] at hp

theorem depth (ht : Vary t) : DepthFour (grad t) := by
  obtain ⟨a,ha⟩ := multiple ell
    (by intro d; ext i; fin_cases i <;> simp [ell,Finsupp.smul_apply])
    (corner_radical ht _ 3 (by decide +kernel))
  obtain ⟨b,hb⟩ := multiple sw
    (by intro d; ext i; fin_cases i <;> simp [sw,Finsupp.smul_apply])
    (corner_radical ht _ 12 (by decide +kernel))
  obtain ⟨c,hc⟩ := multiple ne
    (by intro d; ext i; fin_cases i <;> simp [ne,Finsupp.smul_apply])
    (corner_radical ht _ 12 (by decide +kernel))
  obtain ⟨p,hp⟩ := multiple nw
    (by intro d; ext i; fin_cases i <;> simp [nw,Finsupp.smul_apply])
    (corner_radical ht _ 12 (by decide +kernel))
  obtain ⟨q,hq⟩ := multiple se
    (by intro d; ext i; fin_cases i <;> simp [se,Finsupp.smul_apply])
    (corner_radical ht _ 12 (by decide +kernel))
  let d := a+b+c+p+q
  refine ⟨![term K (nw d)+term K (se d),term K (ne d),term K (sw d),term K (ell d)],
    ?_,Rectangle.regular K d⟩
  intro i
  fin_cases i
  · exact Ideal.add_mem _ (hp _ (by unfold d; omega)) (hq _ (by unfold d; omega))
  · exact hc _ (by unfold d; omega)
  · exact hb _ (by unfold d; omega)
  · exact ha _ (by unfold d; omega)

end Depth
end OffPaired
