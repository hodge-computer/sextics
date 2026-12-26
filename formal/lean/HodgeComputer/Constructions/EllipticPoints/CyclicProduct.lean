import HodgeComputer.Constructions.EllipticPoints.DenominatorSection
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cyclic product of a hypersurface section

The product of all six conjugates of P(a,b,c,d,e,v) has the same
homogeneous degree as P⁶ and only contains powers v^(6k). This gives
a degree bound when descending an arbitrary section to the base.
-/

noncomputable section
namespace EllipticPoints.Explicit.Cyclic
open MvPolynomial EllipticPoints.Projective

def scaled (t : ℂ) (i : Index) : P :=
  if i = 5 then C t * MvPolynomial.X 5 else MvPolynomial.X i

def rotate (t : ℂ) : P →ₐ[ℂ] P := aeval (scaled t)

theorem monomial_rotate (t : ℂ) (m : Index →₀ ℕ) (a : ℂ) :
    rotate t (monomial m a) = monomial m (t ^ m 5 * a) := by
  rw [rotate,aeval_monomial,monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change C a * _ = _
  simp [Fin.prod_univ_succ,scaled,mul_pow]
  ring

theorem coeff_rotate (t : ℂ) (p : P) (m : Index →₀ ℕ) :
    (rotate t p).coeff m = t ^ m 5 * p.coeff m := by
  conv_lhs => rw [← p.support_sum_monomial_coeff,map_sum,coeff_sum]
  simp only [monomial_rotate,coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ h
    simp [h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

theorem rotate_homogeneous {p : P} {d : ℕ} (hp : p.IsHomogeneous d) (t : ℂ) :
    (rotate t p).IsHomogeneous d := by
  intro m hm
  apply hp
  rw [coeff_rotate] at hm
  exact right_ne_zero_of_mul hm

theorem rotate_one (p : P) : rotate 1 p = p := by
  ext m
  rw [coeff_rotate,one_pow,one_mul]

theorem rotate_mul (t u : ℂ) (p : P) : rotate t (rotate u p) = rotate (t*u) p := by
  ext m
  rw [coeff_rotate,coeff_rotate,coeff_rotate,mul_pow,mul_assoc]

def product (ζ : ℂ) (p : P) : P := ∏ k ∈ Finset.range 6, rotate (ζ^k) p

theorem product_homogeneous {p : P} {d : ℕ} (hp : p.IsHomogeneous d) (ζ : ℂ) :
    (product ζ p).IsHomogeneous (6*d) := by
  simpa only [product,Finset.sum_const,Finset.card_range,smul_eq_mul] using
    (IsHomogeneous.prod (Finset.range 6) (fun k => rotate (ζ^k) p) (fun _ => d)
      (fun k _ => rotate_homogeneous hp _))

theorem rotate_product {ζ : ℂ} (hζ : ζ^6 = 1) (p : P) :
    rotate ζ (product ζ p) = product ζ p := by
  rw [product,map_prod]
  simp_rw [rotate_mul,← pow_succ']
  rw [Finset.prod_range_succ (fun k => rotate (ζ^(k+1)) p) 5,
    Finset.prod_range_succ' (fun k => rotate (ζ^k) p) 5]
  rw [show 5 + 1 = 6 from rfl,hζ,pow_zero]

theorem multiple {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) {p : P} {m : Index →₀ ℕ}
    (h : m ∈ (product ζ p).support) : 6 ∣ m 5 := by
  apply hζ.dvd_of_pow_eq_one
  apply mul_right_cancel₀ (mem_support_iff.mp h)
  rw [← coeff_rotate,rotate_product hζ.pow_eq_one,one_mul]

end EllipticPoints.Explicit.Cyclic
