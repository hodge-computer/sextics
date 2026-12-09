import Proposal.GeometricHodgeEulerSheaf

/-!
# Homogeneous polynomial slots under the original positive normal map

The original normal morphism sends the actual homogeneous section in its
j-th positive twist to the actual homogeneous section of P times the j-th
partial derivative of the original equation. The identity holds on every
open, including the global open; no chart anchor, smoothness, localization,
or cohomological comparison is assumed.

Prepared with OpenAI ChatGPT assistance. Development verification is
recorded separately from protected proposal acceptance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativePositiveHomogeneousNormal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold cone grade equation equation_homogeneous quotient quotient_mem_grade)
open CycleQ2HodgeTwistRatios (U normalized normalized_mul)
open CycleQ2HodgeThreefoldTwist (twist cocycle homogeneousSection)
open CycleQ2HodgeAtlasLine (component component_injective component_pack)
open CycleQ2HodgeEulerSheaf
  (pieces raw normalMap normal_component partialValue partial_mem)
open CycleQ2SeedSectionSheafLimits
  (sectionProductEquiv sectionProductEquiv_symm_apply)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

theorem partial_homogeneous (j : Fin 5) :
    (pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight
      (6 - geometricWeight j) :=
  (equation_homogeneous φ).pderiv
    (Nat.sub_add_cancel (by fin_cases j <;> decide))

theorem jacobianProduct_homogeneous (j : Fin 5) (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    (P * pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight 6 := by
  have hdeg : geometricWeight j + (6 - geometricWeight j) = 6 := by
    fin_cases j <;> decide
  simpa only [hdeg] using hP.mul (partial_homogeneous φ j)

theorem homogeneousSection_component {n : ℕ} (p : cone φ)
    (hp : p ∈ grade φ n) (i : Fin 4) (V : (threefold φ).Opens) :
    component (cocycle φ n) i V (homogeneousSection φ p hp V) =
      normalized φ i p hp (V ⊓ U φ i) inf_le_right :=
  component_pack (cocycle φ n) V _ _ i

/-- The actual homogeneous section in one original positive-twist slot. -/
def homogeneousSlot (V : (threefold φ).Opens) (j : Fin 5)
    (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) : Γ(raw φ,V) :=
  (sectionProductEquiv (pieces φ) V).symm
    (Pi.single j (homogeneousSection φ (quotient φ P) (quotient_mem_grade φ P hP) V))

theorem homogeneousSlot_component (V : (threefold φ).Opens) (j : Fin 5)
    (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (i : Fin 4) (l : Fin 5) :
    component (cocycle φ (geometricWeight l)) i V
        ((Pi.π (pieces φ) l).app V (homogeneousSlot φ V j P hP)) =
      if l = j then
        normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
          (V ⊓ U φ i) inf_le_right
      else 0 := by
  classical
  let s := homogeneousSection φ (quotient φ P) (quotient_mem_grade φ P hP) V
  have hp := sectionProductEquiv_symm_apply (pieces φ) V (Pi.single j s) l
  change (Pi.π (pieces φ) l).app V (homogeneousSlot φ V j P hP) =
    (Pi.single j s : ∀ k, Γ(pieces φ k,V)) l at hp
  by_cases hlj : l = j
  · subst l
    have hs : (Pi.single j s : ∀ k, Γ(pieces φ k,V)) j = s :=
      Pi.single_eq_same (M := fun k => Γ(pieces φ k,V)) j s
    have he := congrArg (fun t : Γ(pieces φ j,V) =>
      component (cocycle φ (geometricWeight j)) i V t) (hp.trans hs)
    exact (he.trans (homogeneousSection_component φ (quotient φ P)
      (quotient_mem_grade φ P hP) i V)).trans (ite_eq_left rfl).symm
  · have hs : (Pi.single j s : ∀ k, Γ(pieces φ k,V)) l = 0 :=
      Pi.single_eq_of_ne (M := fun k => Γ(pieces φ k,V)) hlj s
    have he := congrArg (fun t : Γ(pieces φ l,V) =>
      component (cocycle φ (geometricWeight l)) i V t) (hp.trans hs)
    have hz : component (cocycle φ (geometricWeight l)) i V 0 = 0 :=
      ((CycleQ2HodgeAtlasLine.projection (cocycle φ (geometricWeight l)) i).app V).hom.map_zero
    exact (he.trans hz).trans (ite_eq_right hlj).symm

/-- The normalized product is computed using the original cone quotient. -/
theorem normalized_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    normalized φ i (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP)) V hi =
      normalized φ i (partialValue φ j) (partial_mem φ j) V hi *
        normalized φ i (quotient φ P) (quotient_mem_grade φ P hP) V hi := by
  have hdeg : (6 - geometricWeight j) + geometricWeight j = 6 := by
    fin_cases j <;> decide
  have hq : partialValue φ j * quotient φ P = quotient φ (P * pderiv j (equation φ)) := by
    rw [partialValue, map_mul, mul_comm]
  simpa only [hdeg, hq] using
    (normalized_mul φ i (partialValue φ j) (quotient φ P)
      (partial_mem φ j) (quotient_mem_grade φ P hP) V hi)

/-- The original positive normal map sends a homogeneous slot to the
original degree-six Jacobian-product section on every actual open. -/
theorem normalMap_homogeneousSlot (V : (threefold φ).Opens) (j : Fin 5)
    (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    (normalMap φ).app V (homogeneousSlot φ V j P hP) =
      homogeneousSection φ (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP)) V := by
  classical
  apply component_injective (cocycle φ 6) V
  intro i
  refine (normal_component φ i V _).trans ?_
  refine (Finset.sum_congr rfl (fun l _ => congrArg
    (fun a => normalized φ i (partialValue φ l) (partial_mem φ l)
      (V ⊓ U φ i) inf_le_right * a)
    (homogeneousSlot_component φ V j P hP i l))).trans ?_
  refine Eq.trans ?_ (homogeneousSection_component φ
    (quotient φ (P * pderiv j (equation φ)))
    (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP)) i V).symm
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (normalized_jacobianProduct φ j P hP i (V ⊓ U φ i) inf_le_right).symm

end CycleQ2NativePositiveHomogeneousNormal

#print axioms CycleQ2NativePositiveHomogeneousNormal.normalized_jacobianProduct
#print axioms CycleQ2NativePositiveHomogeneousNormal.normalMap_homogeneousSlot
