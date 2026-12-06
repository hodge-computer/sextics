import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.GeometricGenericDoublePoleAtlas

/-! # The sixteen gradient opens are invariant under the diagonal automorphism

On each weight-one chart, the normalized partial derivative of the invariant sextic
is an eigenvector. Its eigenvalue is a unit, so its basic open is unchanged by pullback.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2GenericOrbitAction
open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricIncidenceProj CycleQ2WeightedChartTransition
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2SeedCyclicAction (polynomialAction polynomialAction_C)
open CycleQ2LiteralOrbitAction (cyclic_irrelevant_le_map)
open HodgeComputer.CechDeRham (Sec)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (z : R) (hz : z ^ 3 = 1)

private theorem pderiv_action (j : Fin 5) (p : MvPolynomial (Fin 5) R) :
    pderiv j (polynomialAction z p) = C (coordinateScale z j) * polynomialAction z (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add]
  | mul_X p k hp =>
    by_cases h : k = j
    · subst k
      simp only [pderiv_mul, map_mul, map_add, action_X, pderiv_C, zero_mul, zero_add,
        pderiv_X_self, mul_one] at hp ⊢
      rw [hp]
      ring
    · simp only [pderiv_mul, map_mul, action_X, pderiv_C, zero_mul,
        pderiv_X_of_ne h, mul_zero, add_zero] at hp ⊢
      rw [hp]
      ring

include hz in
private theorem action_partial (j : Fin 5) :
    polynomialAction z (pderiv j (equation φ)) = C (coordinateScale z j ^ 2) * pderiv j (equation φ) := by
  have hd := pderiv_action z j (equation φ)
  rw [equation_fixed φ z hz] at hd
  have hi : coordinateScale z j ^ 2 * coordinateScale z j = 1 := by
    rw [← pow_succ, coordinateScale_cube z hz]
  nth_rw 2 [hd]
  rw [← mul_assoc, ← map_mul, hi, map_one, one_mul]

include hz in
private theorem scale_unit (j : Fin 5) : IsUnit (coordinateScale z j) :=
  CycleQ2SeedCyclicLocalization.cube_root_isUnit _ (coordinateScale_cube z hz j)

theorem model_preimage_gradient (a k : Fin 4) :
    (modelIso φ z hz).hom ⁻¹ᵁ gradientOpen φ a k = gradientOpen φ a k := by
  let j := a.castSucc.succAbove k
  let d := 6 - geometricWeight j
  let p := pderiv j (equation φ)
  let U := coordinateOpen φ a
  let g := (modelIso φ z hz).hom
  let b := coordinateScale z j ^ 2 * (coordinateScale z a.castSucc ^ 2) ^ d
  have hx : gradedAction φ z hz (coord φ a.castSucc) =
      quotient φ (C (coordinateScale z a.castSucc)) * coord φ a.castSucc := by
    change quotient φ (polynomialAction z (X a.castSucc)) = _
    rw [action_X, map_mul]
    rfl
  have hp : gradedAction φ z hz (quotient φ p) = quotient φ (C (coordinateScale z j ^ 2)) * quotient φ p := by
    change quotient φ (polynomialAction z (pderiv j (equation φ))) = _
    rw [action_partial φ z hz, map_mul]
  have hdeg (l : Fin 5) : geometricWeight l ≤ 6 := by fin_cases l <;> decide
  have hd : p.IsWeightedHomogeneous geometricWeight d :=
    (equation_homogeneous φ).pderiv (Nat.sub_add_cancel (hdeg j))
  have hb : b * coordinateScale z a.castSucc ^ d = coordinateScale z j ^ 2 := by
    change (_ * _ ^ d) * _ ^ d = _
    rw [mul_assoc, ← mul_pow, ← pow_succ, coordinateScale_cube z hz, one_pow, mul_one]
  have hU : g ⁻¹ᵁ U = U := model_preimage_coordinate φ z hz a
  have hn : normalOn φ a k = evaluateAlg φ a U le_rfl p :=
    congrArg (onChart φ a U le_rfl) (CycleQ2HodgeEuler.partial_succAbove φ a k).symm
  let c : Γ(threefold φ, U) := algebraMap R (Sec (toBase φ) U) b
  have he : g.appLE U U hU.ge (normalOn φ a k) =
      c * (show Γ(threefold φ, U) from normalOn φ a k) := by
    rw [hn]
    exact CycleQ2OrbitProjectiveChart.evaluate_eigen φ (gradedAction φ z hz)
      (cyclic_irrelevant_le_map _ (graded_cube φ z hz)) a p hd _ _ b hx hp hb U U le_rfl le_rfl hU.ge
  have hu : IsUnit c :=
    (((scale_unit z hz j).pow 2).mul (((scale_unit z hz a.castSucc).pow 2).pow d)).map
      (algebraMap R (Sec (toBase φ) U))
  have h := Scheme.basicOpen_appLE g U U hU.ge (normalOn φ a k)
  have hD : (threefold φ).basicOpen (normalOn φ a k) ≤ U := gradientOpen_le φ a k
  have hpre : g ⁻¹ᵁ gradientOpen φ a k ≤ U :=
    (show g ⁻¹ᵁ gradientOpen φ a k ≤ g ⁻¹ᵁ U from fun _ hx => hD hx).trans hU.le
  change (threefold φ).basicOpen (g.appLE U U hU.ge (normalOn φ a k)) = U ⊓ g ⁻¹ᵁ gradientOpen φ a k at h
  rw [he, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu, inf_eq_right.mpr hD,
    inf_eq_right.mpr hpre] at h
  exact h.symm

open CycleQ2GenericDoublePoleAtlas (gradientPatch indices)
open CycleQ2MonicGenericSmooth (coeff)

/-- The physical generator preserves every open in the original sixteen-patch residue atlas. -/
theorem primitive_preimage_gradientPatch (i : Fin 16) :
    (modelIso coeff primitive primitive_root.pow_eq_one).hom ⁻¹ᵁ gradientPatch i = gradientPatch i :=
  model_preimage_gradient coeff primitive primitive_root.pow_eq_one (indices i).1 (indices i).2

end CycleQ2GenericOrbitAction
end
#print axioms CycleQ2GenericOrbitAction.primitive_preimage_gradientPatch
