import Proposal.RootFrame

/-!
Norm of the denominator and trace of a fraction on the two sheets.
The involution fixes the even part of a polynomial in the root R.

Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial

variable {n : ℤ} {f l : K → K} {u : ℂ → ℂ}

theorem Sheet.neg (h : Sheet φ n f u) :
    Sheet φ n (fun r => -f r) (fun r => -u r) := by
  simpa using (Sheet.int φ (-1)).mul h

theorem Sheet.sub {h : K → K} {v : ℂ → ℂ} (a : Sheet φ n f u) (b : Sheet φ n h v) :
    Sheet φ n (fun r => f r - h r) (fun r => u r - v r) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem Sheet.div (a : Sheet φ n f u) (k : ℕ) :
    Sheet φ n (fun r => f r / k) (fun r => u r / k) := by
  have s : Sheet φ 0 (fun _ => (k : K)⁻¹) (fun _ => (k : ℂ)⁻¹) := by
    refine ⟨C (k : ℂ)⁻¹, 0, Homogeneous.of_isHomogeneous (isHomogeneous_C _ _),
      homogeneous_zero _, ?_, ?_⟩
    · intro r _
      simpa only [RingHom.comp_apply, map_natCast, map_zero, mul_zero, add_zero] using (map_inv₀ (φ.comp C) (k : ℂ)).symm
    · simp
  simpa only [add_zero, div_eq_mul_inv] using a.mul s

private theorem Sheet.flip (a : Sheet φ n f u) :
    Sheet φ n (fun r => f (-r)) (fun r => u (-r)) := by
  obtain ⟨p,q,hp,hq,h,k⟩ := a
  refine ⟨p,C (-1)*q,hp,hq.C_mul _,?_,?_⟩
  · intro r hr
    simp only [h (-r) (by simpa using hr), map_mul, map_neg, map_one]; ring
  · intro r hr
    simp only [k (-r) (by simpa using hr), map_mul, map_neg, map_one]; ring

theorem Sheet.norm (h : Sheet φ 204 l (fun _ => -(2^44))) :
    ∃ D : Poly, Homogeneous D 408 ∧ D ≠ 0 ∧ IsRelPrime HodgeSubmission.F D ∧
      φ D = l R * l (-R) := by
  obtain ⟨p,q,hp,_,h₁,h₂⟩ := h.mul h.flip
  have hv : eval base p = 2^88 := by
    have a := h₂ 1 (by norm_num)
    have b := h₂ (-1) (by norm_num)
    linear_combination -a/2-b/2
  have hn : eval base p ≠ 0 := by rw [hv]; norm_num
  refine ⟨p,hp,fun e => hn (by rw [e, map_zero]),?_,?_⟩
  · apply primeF.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hd
    have hu := map_dvd (eval base) hd
    rw [base_F,zero_dvd_iff] at hu
    exact hn hu
  · have a := h₁ R root_eq
    have b := h₁ (-R) (by simpa using root_eq)
    simp only [neg_neg] at b
    linear_combination -a/2-b/2

theorem Sheet.mean (s : Sheet φ n f u) (h : Sheet φ 204 l (fun _ => -(2^44)))
    {D : Poly} (hd : φ D ≠ 0) (he : φ D = l R * l (-R)) :
    ∃ V : Poly, Homogeneous V (n+204) ∧
      φ V / φ D = (f R / l R + f (-R) / l (-R))/2 := by
  obtain ⟨p,q,hp,_,h₁,_⟩ := s.mul h.flip
  have a := h₁ R root_eq
  have b := h₁ (-R) (by simpa using root_eq)
  simp only [neg_neg] at b
  refine ⟨p,hp,?_⟩
  rw [he] at hd ⊢
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd
  field_simp
  linear_combination -a-b

end Reflection408
