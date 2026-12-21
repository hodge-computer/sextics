import Proposal.PowerExtract
import Proposal.PowerPairs

/-!
# Cartier identity for the eight-entry Jacobian

For the marked coefficient at the diagonal sextic, the sixth
derivatives with respect to the two parameters give the negative
seventh power of that coefficient.
-/

namespace Power.Cartier
noncomputable section
open MvPolynomial Power.Eight DoubleOctic.Homotopy

def mark : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![4,1,4,1,4,4]

def diagonal (K : Type*) [CommRing K] : Fin 6 → K := ![2,5,2,6,5,1]

section
open Power.Carry Power.Extract
variable {K : Type*} [CommRing K] [CharP K 7] (d e : Derivation ℤ K K)

def term (K : Type*) [CommRing K] (i : Fin 6) : Poly K := C (diagonal K i) * X i ^ 6

theorem truncation (i : Fin 6) (p : Poly K) :
    Extract.integral d e mark (term K i ^ (shape i + 1) * p) = 0 := by
  have h : shifted mark (List.finRange 6) i < 6 * (shape i + 1) := by
    fin_cases i <;> decide +kernel
  rw [integral_apply, term, mul_pow, ← pow_mul, mul_comm (C _ ^ _), mul_assoc,
    small_coeff _ _ _ h, ← Closed.iter_apply e, map_zero, ← Closed.iter_apply d, map_zero]

theorem constant : (∏ i, diagonal K i ^ shape i) = 3 := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change (2:K)^5 * (5^2 * (2^5 * (6^2 * (5^5 * 1^5)))) = 3
  grind only

theorem product : (∏ i, term K i ^ shape i) = monomial ((6 : ℕ) • shape) (3 : K) := by
  simp only [term, mul_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    constant, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem at_mark (p : Poly K) :
    Extract.integral d e mark (p * ∏ i, term K i ^ shape i) =
      3 * (d^[6]) ((e^[6]) (p.coeff mark)) := by
  have h : shifted mark (List.finRange 6) = (6 : ℕ) • shape + mark := by
    ext i
    fin_cases i <;> decide +kernel
  rw [integral_apply, product, mul_comm, h, coeff_monomial_mul]
  let g := (Closed.iter d 6).comp (Closed.iter e 6)
  have hg (x : K) : g x = (d^[6]) ((e^[6]) x) := by
    rw [AddMonoidHom.comp_apply, Closed.iter_apply, Closed.iter_apply]
  have hs : ∀ x : K, g (3 * x) = 3 * g x := by
    intro x
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul g 3 x
  rw [← hg, hs, hg]

theorem signs {x y : K} (h : 5 * (3 * x) = 6 * y) : x = -y := by grind only

end

theorem cartier {K : Type*} [CommRing K] [CharP K 7]
    (d e : Derivation ℤ K K) (hc : Function.Commute d e)
    (hd : ∀ x : K, (d^[7]) x = 0) (he : ∀ x : K, (e^[7]) x = 0)
    (Y : Fin 8 → MvPolynomial (Fin 6) K)
    (hf : qform Y = ∑ i, C (diagonal K i) * X i ^ 6) :
    (d^[6]) ((e^[6]) ((jac (eight d e) Y).det.coeff mark)) =
      -((jac (eight d e) Y).det.coeff mark)^7 := by
  have h := Pairs.compare (eight d e) Y (Extract.integral d e mark) (term K) hf
    (truncation d e) (Extract.exactness d e hd he hc mark) (eight_commute hc)
  have hx := at_mark d e (jac (eight d e) Y).det
  have hy := Extract.extract d e hd he hc mark Y
  exact signs ((congrArg ((5:K) * ·) hx.symm).trans
    (h.trans (congrArg ((6:K) * ·) hy)))
end
end Power.Cartier
