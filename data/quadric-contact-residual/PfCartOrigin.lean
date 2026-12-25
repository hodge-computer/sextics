import Proposal.PfCartBareiss
import Proposal.PfCartBound
import Proposal.PfCartSample

/-!
# Verification of the packed sample
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot.Sample
open Matrix Polynomial
noncomputable section

def B : ℤ := 2^410
def A : Mat 8 := sample (fun i => B ^ weight i)

set_option maxHeartbeats 30000000 in
theorem verify :
    exactDiv A 1 = true ∧ (Digit.digit B 11229 (compute A 1)) % 7 = 5 := by
  decide +kernel

end
end PfaffianCurrent.Pivot.Sample

/-!
## Isolating the marked Schur coefficient

Use weights (7,1,49,343,0,2401). At weight 11229 the exponents of the
marked monomial are the only ones of total degree 74 with at least
24 powers of each of X₁,Y₁. Indeed each positive carry in radix seven
would reduce the exponent of Y₁ by six, while only five are available.
We need the lower bounds only after reduction modulo seven.
-/

namespace PfaffianCurrent.Pivot.Sample
open Matrix Power.Extract
noncomputable section

abbrev F := ZMod 7

attribute [local irreducible] sample

lemma eval_eq (p : Polynomial ℤ) : Polynomial.eval B p = Polynomial.evalRingHom B p := rfl

theorem integer_value : ((sample Z).det.coeff 11229 : F) = 5 := by
  have hv : Polynomial.eval B (sample Z).det = A.det := by
    have h := map_sample (Polynomial.evalRingHom B) Z
    have hz : (Polynomial.evalRingHom B) ∘ Z = fun i => B^weight i := by
      funext i
      change Polynomial.eval B (Polynomial.X ^ weight i) = _
      rw [Polynomial.eval_pow, Polynomial.eval_X]
    rw [hz] at h
    rw [eval_eq, h, A]
  have hb : 2 * ((40320*(2^48)^8 : ℕ) : ℤ) + 1 < B := by decide +kernel
  rw [← Digit.digit_eq B hb _ small, hv, compute_eq A 1 verify.1, one_pow, one_mul,
    ← ZMod.intCast_mod]
  have hv' : Digit.digit B 11229 (compute A 1) % (7:ℕ) = 5 := verify.2
  rw [hv', Int.cast_ofNat]

def code (m : Exp) := ∑ i : Fin 6, weight i * m i

theorem code_unique (m : Exp) (ht : ∑ i, m i = 74)
    (h₁ : 24 ≤ m 1) (h₄ : 24 ≤ m 4) (hc : code m = 11229) : m = target := by
  have hc' : 7*m 0 + (1*m 1 + (49*m 2 + (343*m 3 + (0*m 4 + 2401*m 5)))) = 11229 := by
    simp only [code,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hc
    exact hc
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at ht
  change m 0 + (m 1 + (m 2 + (m 3 + (m 4 + m 5)))) = 74 at ht
  have c₁ : ∃ k, m 1 = 29 + 7*k := by refine ⟨(m 1 - 29 )/7,?_⟩; omega
  obtain ⟨k,hk⟩ := c₁
  have c₂ : ∃ l, m 0+k = 4 + 7*l := by refine ⟨(m 0+k-4 )/7,?_⟩; omega
  obtain ⟨l,hl⟩ := c₂
  have c₃ : ∃ q, m 2+l = 4 + 7*q := by refine ⟨(m 2+l-4 )/7,?_⟩; omega
  obtain ⟨q,hq⟩ := c₃
  have c₄ : ∃ z, m 3+q = 4 + 7*z := by refine ⟨(m 3+q-4 )/7,?_⟩; omega
  obtain ⟨z,hz⟩ := c₄
  have c₅ : m 5+z = 4 := by omega
  have cx : m 4 + 6*(k+l+q+z) = 29 := by omega
  ext i
  fin_cases i
  · change m 0 = 4; omega
  · change m 1 = 29; omega
  · change m 2 = 4; omega
  · change m 3 = 4; omega
  · change m 4 = 29; omega
  · change m 5 = 4; omega

open MvPolynomial

def encode : Poly F →+* Polynomial F :=
  eval₂Hom Polynomial.C (fun i => Polynomial.X ^ weight i)

theorem encoded (m : Exp) (c : F) :
    encode (monomial m c) = Polynomial.C c * Polynomial.X ^ code m := by
  rw [encode, eval₂Hom_monomial, Finsupp.prod_fintype m _ (fun _ => pow_zero _)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, code]

theorem detect (P : Poly F) (hh : P.IsHomogeneous 74) (ha : pivot F ^ 24 ∣ P) :
    (encode P).coeff 11229 = P.coeff target := by
  have hi (m : Exp) (hm : m ∈ P.support) (he : code m = 11229) : m = target := by
    have ht : ∑ i, m i = 74 := by
      rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hh (mem_support_iff.mp hm)
    have h := mem_support_iff.mp hm
    obtain ⟨Q,hQ⟩ := ha
    rw [hQ,pivot_power,coeff_monomial_mul'] at h
    have hle : (24 : ℕ) • extra ≤ m := by
      by_contra hn
      rw [ite_eq_right hn] at h
      contradiction
    have hx (i : Fin 6) (he : extra i = 1) : 24 ≤ m i := by
      simpa only [Finsupp.smul_apply,smul_eq_mul,he,mul_one] using (Finsupp.le_def.mp hle i)
    exact code_unique m ht (hx 1 (by decide +kernel)) (hx 4 (by decide +kernel)) he
  have ht : code target = 11229 := by
    simp only [code,Fin.sum_univ_succ]
    rfl
  conv_lhs => rw [as_sum P,map_sum,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single target]
  · rw [encoded, Polynomial.coeff_C_mul_X_pow, ht, ite_eq_left rfl]
  · intro m hm hn
    rw [encoded, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun he => hn (hi m hm he.symm))]
  · intro hn
    simp [notMem_support_iff.mp hn]

def actual : Poly F := (sample (fun i => X i : Fin 6 → Poly F)).det

theorem value_at_origin (hh : actual.IsHomogeneous 74) (ha : pivot F ^ 24 ∣ actual) :
    actual.coeff target = 5 := by
  rw [← detect _ hh ha]
  let φ := Polynomial.mapRingHom (Int.castRingHom F)
  have he : encode actual = φ (sample Z).det := by
    rw [actual, map_sample, map_sample]
    apply congrArg (fun x => (sample x).det)
    funext i
    rw [Function.comp_apply,Function.comp_apply,encode,eval₂Hom_X']
    simp [φ,Z]
  rw [he]
  change (Polynomial.map (Int.castRingHom F) _).coeff _ = _
  rw [Polynomial.coeff_map]
  exact integer_value

theorem coefficient (P : Poly F) (h : actual = P) (hh : P.IsHomogeneous 74)
    (hd : pivot F ^ 24 ∣ P) : P.coeff target = 5 := by
  subst P
  exact value_at_origin hh hd

end
end PfaffianCurrent.Pivot.Sample
