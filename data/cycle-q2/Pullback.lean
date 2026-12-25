import HodgeComputer.Constructions.ResidueCalculus.PolynomialFamilyBridge
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence

/-! Pull an arbitrary rational top-form primitive into a differential field
when the Jacobian determinant is nonzero. -/
noncomputable section
namespace CycleJet
open ResidueCalculus MvPolynomial
variable {k K L ι : Type*} [Fintype ι] [DecidableEq ι]
  [Field k] [CharZero k] [Field K] [Field L]
  [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]

def partials (k K : Type*) [Field k] [Field K]
    [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]
    (i : ι) : Derivation ℤ K K := extendRingDerivation (integerPartial (R := k) i)

theorem pullback (φ : k →+* L) (x : ι → L)
    (D : ι → Derivation ℤ L L) (hD : ∀ i j, Function.Commute (D i) (D j))
    (hc : ∀ i c, D i (φ c) = 0) (J : Matrix ι ι L)
    (hj : ∀ i j, J i j = D j (x i)) (hn : J.det ≠ 0)
    (a b : MvPolynomial ι k)
    (he : ∃ v : ι → K, fieldDivergence (partials k K) v =
      algebraMap (MvPolynomial ι k) K a / algebraMap (MvPolynomial ι k) K b) :
    ∃ w : ι → L, fieldDivergence D w =
      J.det * (eval₂Hom φ x a / eval₂Hom φ x b) := by
  let E (i : ι) := derivationLinearCombination D (fun j => J⁻¹ j i)
  have hM := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hn)
  have hN := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hn)
  have hE (i : ι) (t : L) : E i t = ∑ j, J⁻¹ j i * D j t :=
    derivationLinearCombination_apply _ _ _
  have hC (i : ι) (c : k) : E i (φ c) = 0 := by simp [hE, hc]
  have hX (i j : ι) : E i (x j) = if j = i then 1 else 0 := by
    have h := congrArg (fun U : Matrix ι ι L => U j i) hM
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hE, ← h]
    exact Finset.sum_congr rfl fun l _ => by rw [hj, mul_comm]
  have hi := ResidueCoordinateIndependence.injective_of_coordinate_derivations φ x E hC hX
  let σ : K →+* L := IsFractionRing.lift hi
  have hs (p : MvPolynomial ι k) :
      σ (algebraMap (MvPolynomial ι k) K p) = eval₂Hom φ x p :=
    IsFractionRing.lift_algebraMap hi p
  have hr (i : ι) (p : MvPolynomial ι k) :
      E i (σ (algebraMap (MvPolynomial ι k) K p)) =
        σ (partials k K i (algebraMap (MvPolynomial ι k) K p)) := by
    have hp : partials k K i (algebraMap (MvPolynomial ι k) K p) =
        algebraMap (MvPolynomial ι k) K (pderiv i p) :=
      extendRingDerivation_apply (L := K) (integerPartial (R := k) i) p
    rw [hp, hs, hs, derivation_eval₂_chain _ _ _ (hC i)]
    simp [hX]
  have hσ (i : ι) (t : K) : E i (σ t) = σ (partials k K i t) := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) t
    rw [map_div₀]
    simp only [Derivation.leibniz_div, smul_eq_mul, map_mul, map_inv₀, map_sub, map_pow, hr]
  obtain ⟨v,hv⟩ := he
  let w := fun l => J.det * ∑ r, J⁻¹ l r * σ (v r)
  have hw : (fun j => ∑ l, w l / J.det * J j l) = fun j => σ (v j) := by
    funext j
    simp only [w, mul_div_cancel_left₀ _ hn, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, (J*J⁻¹) j r * σ (v r) := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by simp [hM, Matrix.one_apply]
  have mix (i j l) : D l (J j i) = D i (J j l) := by rw [hj, hj, hD l i _]
  have hp := piola_divergence D E J J⁻¹ hM hN hn hE mix w
  rw [hw] at hp
  have hv' : fieldDivergence E (fun j => σ (v j)) = eval₂Hom φ x a / eval₂Hom φ x b := by
    have h := congrArg σ hv
    simp only [fieldDivergence, map_sum, map_div₀, hs] at h
    simpa only [fieldDivergence, hσ] using h
  rw [hv'] at hp
  exact ⟨w, (div_eq_iff hn).mp hp.symm |>.trans (mul_comm _ _)⟩

end CycleJet
