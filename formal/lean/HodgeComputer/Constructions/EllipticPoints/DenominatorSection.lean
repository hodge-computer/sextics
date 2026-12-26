import HodgeComputer.Constructions.EllipticPoints.SelectedPatch

/-!
# The hypersurface defined by the common denominator

Homogenize S(b,c,d,e) with a, then multiply by av. The resulting
polynomial has degree deg S + 2 and evaluates to χ w S on the
a = 1, v = χw chart. Compare the finite-sum homogenization in
quadric-contact-residual/QcrSupportDivisor.lean.
-/

noncomputable section
namespace EllipticPoints.Explicit
open CyclicCover.Skew MvPolynomial EllipticPoints.Projective EllipticPoints.Affine

def slot (i : Fin 4) : Index := ⟨i.val+1,by omega⟩

def homogenize (S : Poly) : P :=
  ∑ m ∈ S.support, C (S.coeff m) * (∏ i : Fin 4, MvPolynomial.X (slot i) ^ m i) *
    MvPolynomial.X 0 ^ (S.totalDegree - m.degree)

theorem homog (S : Poly) : (homogenize S).IsHomogeneous S.totalDegree := by
  apply IsHomogeneous.sum
  intro m hm
  have hprod : (∏ i : Fin 4, (MvPolynomial.X (slot i) : P) ^ m i).IsHomogeneous m.degree := by
    have hd : (∑ i : Fin 4, m i) = m.degree :=
      (Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)).symm
    rw [← hd]
    exact IsHomogeneous.prod Finset.univ _ (fun i => m i) (fun i _ =>
      isHomogeneous_X_pow (slot i) (m i))
  have he := (hprod.C_mul (S.coeff m)).mul
    (isHomogeneous_X_pow 0 (S.totalDegree - m.degree))
  rwa [Nat.add_sub_of_le (show m.degree ≤ S.totalDegree from Finset.le_sup hm)] at he

theorem specialize {A : Type} [CommRing A] [Algebra ℂ A] (x : Index → A) (h : x 0 = 1)
    (S : Poly) : aeval x (homogenize S) = aeval (x ∘ slot) S := by
  rw [homogenize,map_sum]
  conv_rhs => rw [← S.support_sum_monomial_coeff,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul,map_mul,aeval_C,map_prod,map_pow,aeval_X,h,one_pow,mul_one,aeval_monomial]
  congr 1
  rw [Finsupp.prod_fintype m (fun j k => (x ∘ slot) j ^ k) (fun _ => pow_zero _)]
  simp only [map_pow,aeval_X,Function.comp_apply]

theorem chart_slots (χ : ℂ) : chartCoord χ ∘ slot = coord := by
  funext i
  fin_cases i <;> rfl

theorem chart_homog (χ : ℂ) (S : Poly) : aeval (chartCoord χ) (homogenize S) = polyMap S := by
  rw [specialize _ (coord_self χ),chart_slots]
  have he : aeval coord = polyMap := by
    apply MvPolynomial.algHom_ext
    exact fun i => aeval_X coord i
  rw [he]

def polynomial (S : Poly) : P := MvPolynomial.X 0 * MvPolynomial.X 5 * homogenize S

theorem homogeneous (S : Poly) : (polynomial S).IsHomogeneous (S.totalDegree + 2) := by
  rw [Nat.add_comm]
  exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 5)).mul (homog S)

theorem chart_eval (χ : ℂ) (S : Poly) :
    aeval (chartCoord χ) (polynomial S) = chartCoord χ 5 * polyMap S := by
  rw [polynomial,map_mul,map_mul,aeval_X,aeval_X,coord_self,one_mul,chart_homog]

end EllipticPoints.Explicit
