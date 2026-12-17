import Proposal.Correction
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable

/-!
# Passing to splitting fields

A finite splitting field supplies a cube root outside the one
forbidden value. Normalized trace takes the primitive back down.
The same descent and root selection will apply to the original
quartic.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open Polynomial

variable {K : Type} [Field K]

theorem distinct_roots {f : K[X]} (hf : f ≠ 0)
    (h : ∀ z, f.eval z = 0 → f.derivative.eval z ≠ 0) : f.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [f.count_roots]
  by_contra! hn
  obtain ⟨he,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hf).mp hn
  exact h x he hd

theorem avoid {f : K[X]} (hs : f.Splits) (hn : f.roots.Nodup) (s : Finset K)
    (h : s.card < f.natDegree) : ∃ z, f.eval z = 0 ∧ z ∉ s := by
  classical
  have hf : f ≠ 0 := by intro he; simp [he] at h
  rw [hs.natDegree_eq_card_roots,← Multiset.toFinset_card_of_nodup hn] at h
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨z,(mem_roots hf).mp (Multiset.mem_toFinset.mp hz),he⟩

variable [CharZero K]

theorem Chart.split {x : Fin 5 → K} (c : Chart K x) (f : K[X]) {z : K}
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [Module.Finite K L],
      (f.map (algebraMap K L)).Splits → ∀ v : Chart L (algebraMap K L ∘ x),
        Diverges v.D (algebraMap K L z)) : Diverges c.D z := by
  let L := f.SplittingField
  exact Diverges.descend (L := L) (h L (IsSplittingField.splits L f) (c.lift L))

omit [CharZero K] in
theorem map_five {L : Type} [Field L] (ι : K →+* L) (x a b c d : K) :
    ι ∘ ![x,a,b,c,d] = ![ι x,ι a,ι b,ι c,ι d] := by
  funext i; fin_cases i <;> rfl

namespace Plane

variable {y a q Q p k j i : K}

theorem choose_root (c : Chart K ![y,a,q,Q,p])
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0)
    (hs : (X^3 - C ((q+1/q)/k)).Splits) :
    ∃ m, k*m^3 = q+1/q ∧ velocity a q Q p k j m ≠ 0 := by
  classical
  have hk := k_ne c h hj hc
  have hp := alongP_ne c h hj hc
  have hb : q+1/q ≠ 0 := c.diff_ne 2 (db_ne _ (c.self 2))
  have hn := separable_X_pow_sub_C (n := 3) _ (by norm_num : ((3 : ℕ) : K) ≠ 0)
    (div_ne_zero hb hk)
  obtain ⟨m,hm,he⟩ := avoid hs (nodup_roots hn) { -alongQ a q Q p j / alongP a Q p k }
    (by rw [Finset.card_singleton,natDegree_X_pow_sub_C]; decide)
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hm
  rw [Finset.mem_singleton] at he
  refine ⟨m,by rw [hm,mul_div_cancel₀ _ hk],?_⟩
  intro e
  apply he
  apply (eq_div_iff hp).mpr
  unfold velocity at e
  linear_combination e

theorem solve (c : Chart K ![y,a,q,Q,p]) (hi : i^2 = -1)
    (h : j^2 = k^2-4) (hj : j ≠ 0) (hc : curve a q Q p k j = 0) :
    Diverges c.D (a^3/(y*q)*source Q p k j) := by
  apply c.split (X^3-C ((q+1/q)/k))
  intro L _ _ _ _ hs
  let ι := algebraMap K L
  rw [map_five]
  intro v
  have hij : (ι i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hj' : ι j ≠ 0 := (map_ne_zero ι).mpr hj
  have he : (ι j)^2 = (ι k)^2 - 4 := by rw [← map_pow,h,map_sub,map_pow,map_ofNat]
  have hc' : curve (ι a) (ι q) (ι Q) (ι p) (ι k) (ι j) = 0 := by
    have he' := congrArg ι hc
    simpa only [curve,base,H,map_add,map_sub,map_pow,map_mul,map_div₀,map_one,map_ofNat,map_zero]
      using he'
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_div₀,map_add,map_one] at hs
  obtain ⟨m,hm,hw⟩ := choose_root v he hj' hc' hs
  have hu := with_root v hij he hj' hc' hm hw
  simpa only [source,normal,T,T',H',H'',map_mul,map_div₀,map_neg,map_pow,map_sub,
    map_add,map_ofNat,map_one] using hu

end Plane
end OffPaired
