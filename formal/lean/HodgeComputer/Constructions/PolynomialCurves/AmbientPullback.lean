import HodgeComputer.Constructions.PolynomialCurves.AmbientCurve
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence

/-!
# Pullback of rational divergence in ambient coordinates

The common constants of a family of derivations form a coefficient field.
First substitute independent coordinates in a primitive. Then change the
coordinate frame using the determinant of the Jacobian.

Extracted from the cyclic triple-pole construction, with the constants
subfield following `off-paired` and Piola transport due to `fqlx` and
the Hodge Computer collaborators. Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace AmbientCurve
open ResidueCalculus MvPolynomial

variable {ι k K L : Type*} [Field K] [Field L]

/-- The coefficient field fixed by all spatial derivatives. -/
def constants (D : ι → Derivation ℤ K K) : Subfield K where
  carrier := {x | ∀ i, D i x = 0}
  add_mem' := fun ha hb i => by rw [map_add, ha i, hb i, add_zero]
  zero_mem' := fun i => map_zero _
  neg_mem' := fun ha i => by rw [map_neg, ha i, neg_zero]
  mul_mem' := fun ha hb i => by rw [Derivation.leibniz, ha i, hb i, smul_zero, smul_zero, add_zero]
  one_mem' := fun i => Derivation.map_one_eq_zero _
  inv_mem' := fun _ ha i => by rw [Derivation.leibniz_inv, ha i, smul_zero]

variable [Fintype ι] [DecidableEq ι]

/-- Coordinate derivations guarantee an injective substitution and hence
transport any rational primitive, without a condition on its poles. -/
theorem substitute [Field k] [CharZero k]
    [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]
    (φ : k →+* L) (x : ι → L) (E : ι → Derivation ℤ L L)
    (hc : ∀ i c, E i (φ c) = 0) (hx : ∀ i j, E i (x j) = if j = i then 1 else 0)
    (a b : MvPolynomial ι k) (m : ℕ)
    (he : ∃ v : ι → K, fieldDivergence (spatial k K) v =
      algebraMap _ K a / algebraMap _ K b ^ m) :
    ∃ w : ι → L, fieldDivergence E w = eval₂Hom φ x a / eval₂Hom φ x b ^ m := by
  have hi := ResidueCoordinateIndependence.injective_of_coordinate_derivations φ x E hc hx
  let ψ : K →+* L := IsFractionRing.lift hi
  have hψ (p : MvPolynomial ι k) : ψ (algebraMap _ K p) = eval₂Hom φ x p :=
    IsFractionRing.lift_algebraMap hi p
  have chain (i : ι) (z : K) : E i (ψ z) = ψ (spatial k K i z) := by
    have h (p : MvPolynomial ι k) : spatial k K i (algebraMap _ K p) =
        algebraMap _ K (pderiv i p) := extendRingDerivation_apply (integerPartial i) p
    apply derivation_intertwines_quotient_fraction (RingHom.id (MvPolynomial ι k))
      (fun a => ⟨a, rfl⟩) ψ (spatial k K i) (E i) _ _ z
    · intro c
      simp only [RingHom.id_apply, h, hψ, eval₂Hom_C, hc, pderiv_C, map_zero]
    · intro j
      simp only [RingHom.id_apply, h, hψ, eval₂Hom_X', hx, pderiv_X, Pi.single_apply,
        apply_ite, map_one, map_zero]
      split_ifs <;> rfl
  obtain ⟨v, hv⟩ := he
  refine ⟨ψ ∘ v, ?_⟩
  simp only [fieldDivergence, Function.comp_apply, chain, ← map_sum]
  rw [← fieldDivergence, hv, map_div₀, map_pow, hψ, hψ]

omit [DecidableEq ι] in
private theorem comm_formula (D E : ι → Derivation ℤ K K) (N : Matrix ι ι K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i x, E i x = ∑ j, N j i * D j x)
    (i j : ι) (x : K) :
    E i (E j x) - E j (E i x) =
      ∑ a, (E i (N a j) - E j (N a i)) * D a x := by
  have pair (u v : ι) : E u (E v x) =
      (∑ a, E u (N a v)*D a x) + ∑ a, ∑ b, N a v*(N b u*D b (D a x)) := by
    rw [hE v x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hE u (D a x), Finset.mul_sum,
      add_comm, mul_comm (D a x)]
  have hs : (∑ a, ∑ b, N a j*(N b i*D b (D a x))) =
      ∑ a, ∑ b, N a i*(N b j*D b (D a x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hD b a x, mul_left_comm]
  rw [pair i j, pair j i, hs, add_sub_add_right_eq_sub]
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- Use commuting derivatives in the new frame while keeping every original
constant fixed. The Jacobian multiplies the density on return. -/
theorem reframe (D : ι → Derivation ℤ K K) (y : ι → K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (J : Matrix ι ι K) (hj : ∀ i j, J i j = D j (y i)) (hn : J.det ≠ 0)
    (a : K)
    (solve : ∀ E : ι → Derivation ℤ K K,
      (∀ i j, Function.Commute (E i) (E j)) →
      (∀ i j, E i (y j) = if j = i then 1 else 0) →
      (∀ i x, (∀ j, D j x = 0) → E i x = 0) →
      ∃ V : ι → K, fieldDivergence E V = a) :
    ∃ V : ι → K, fieldDivergence D V = J.det * a := by
  let E (i : ι) := derivationLinearCombination D (fun j => J⁻¹ j i)
  have hM := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hn)
  have hN := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hn)
  have hE (i : ι) (t : K) : E i t = ∑ j, J⁻¹ j i * D j t :=
    derivationLinearCombination_apply _ _ _
  have hX (i j : ι) : E i (y j) = if j = i then 1 else 0 := by
    have h := congrArg (fun U : Matrix ι ι K => U j i) hM
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hE, ← h]
    exact Finset.sum_congr rfl fun l _ => by rw [hj, mul_comm]
  have hm (i j : ι) : Function.Commute (E i) (E j) := by
    intro x
    let c := fun a => E i (J⁻¹ a j) - E j (J⁻¹ a i)
    have hz (b : ι) : ∑ a, c a * J b a = 0 := by
      simp only [c, hj, ← comm_formula D E J⁻¹ hD hE, hX]
      split <;> split <;> simp
    apply sub_eq_zero.mp
    rw [comm_formula D E J⁻¹ hD hE]
    change ∑ a, c a * D a x = 0
    calc
      _ = ∑ a, c a * ∑ b, J b a * E b x := by
        exact Finset.sum_congr rfl fun a _ =>
          congrArg (c a * ·) (column_directional D E J J⁻¹ hN hE a x).symm
      _ = 0 := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
  obtain ⟨v,hv⟩ := solve E hm hX (fun i x hx => by simp [hE, hx])
  let w := fun l => J.det * ∑ r, J⁻¹ l r * v r
  have hw : (fun j => ∑ l, w l / J.det * J j l) = v := by
    funext j
    simp only [w, mul_div_cancel_left₀ _ hn, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, (J*J⁻¹) j r * v r := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by simp [hM, Matrix.one_apply]
  have mix (i j l) : D l (J j i) = D i (J j l) := by rw [hj, hj, hD l i _]
  have hp := piola_divergence D E J J⁻¹ hM hN hn hE mix w
  rw [hw,hv] at hp
  exact ⟨w, (div_eq_iff hn).mp hp.symm |>.trans (mul_comm _ _)⟩

end AmbientCurve
end
