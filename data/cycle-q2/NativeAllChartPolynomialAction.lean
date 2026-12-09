import Proposal.NativeActualVolumeAction

/-! # The original cyclic action on all four normal-first chart equations

Every statement refers to the original homogeneous variables and original
dehomogenized sextic. Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeAllChartPolynomialAction

open MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (equation equation_homogeneous)
open CycleQ2HodgeEulerChartDerivations (Poly)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeNormalCoordinateChange
  (normalDehom normalDehom_equation normalDehom_last normalDehom_linear)
open CycleQ2NativeHypersurfaceVolumeCharacter (diagonal diagonal_C diagonal_X)
open CycleQ2GenericOrbitAction (coordinateScale action_X equation_fixed coordinateScale_cube)
open CycleQ2SeedCyclicAction (polynomialAction)

def homogeneousIndex (a : Fin 4) : Fin 4 → Fin 5 :=
  Fin.cases (Fin.last 4) (fun j => (a.succAbove j).castSucc)

private theorem homogeneousIndex_eq (a j : Fin 4) :
    homogeneousIndex a j =
      ![![4,1,2,3], ![4,0,2,3], ![4,0,1,3], ![4,0,1,2]] a j := by
  fin_cases a <;> fin_cases j <;> rfl

def character {K : Type} [CommRing K] (z : K) (a : Fin 4) : Fin 4 → K :=
  ![![z ^ 2,1,z ^ 2,z], ![z ^ 2,1,z ^ 2,z],
    ![z,z,z,z ^ 2], ![1,z ^ 2,z ^ 2,z]] a

variable {K : Type} [CommRing K] (z : K) (hz : z ^ 3 = 1)

theorem normalDehom_coordinate (a : Fin 4) (j : Fin 4) :
    normalDehom (K := K) a (X (homogeneousIndex a j)) = X j := by
  induction j using Fin.cases with
  | zero => exact normalDehom_last a
  | succ j =>
    change normalDehom (K := K) a (X (a.succAbove j).castSucc) = X j.succ
    rw [normalDehom_linear, Fin.insertNth_apply_succAbove]

private theorem normalDehom_X (a : Fin 4) (j : Fin 5) :
    normalDehom (K := K) a (X j) =
      ![![1,X 1,X 2,X 3,X 0], ![X 1,1,X 2,X 3,X 0],
        ![X 1,X 2,1,X 3,X 0], ![X 1,X 2,X 3,1,X 0]] a j := by
  refine Fin.lastCases ?_ (fun l => ?_) j
  · rw [normalDehom_last]
    fin_cases a <;> rfl
  · rw [normalDehom_linear]
    fin_cases a <;> fin_cases l <;> rfl

include hz in
theorem chart_substitution (a : Fin 4) :
    (diagonal (character z a)).comp (normalDehom (K := K) a) =
      aeval (fun j : Fin 5 =>
        (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ geometricWeight j *
          normalDehom a (polynomialAction z (X j))) := by
  have h3 : (C z : Poly K) ^ 3 = 1 := by rw [← map_pow, hz, map_one]
  have h4 : (C z : Poly K) ^ 4 = C z := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, h3, one_mul]
  have h5 : (C z : Poly K) ^ 5 = C z ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, h3, one_mul]
  have h6 : (C z : Poly K) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  have h8 : (C z : Poly K) ^ 8 = C z ^ 2 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, h6, one_mul]
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, aeval_X, action_X, map_mul]
  rw [show normalDehom (K := K) a (C (coordinateScale z j)) = C (coordinateScale z j)
    from (normalDehom (K := K) a).commutes (coordinateScale z j)]
  simp only [normalDehom_X]
  fin_cases a <;> fin_cases j <;>
    norm_num [character, coordinateScale, geometricWeight, diagonal_X, map_pow] <;>
    ring_nf <;> try simp [h3, h4, h5, h6, h8]

include hz in
theorem normal_polynomial_fixed (φ : CoeffRing →+* K) (a : Fin 4) :
    diagonal (character z a) (polynomial φ a) = polynomial φ a := by
  let G : MvPolynomial (Fin 5) K →ₐ[K] Poly K :=
    (normalDehom (K := K) a).comp (polynomialAction z)
  let y : Fin 5 → Poly K := fun j => G (X j)
  have hy : aeval y = G := by
    apply MvPolynomial.algHom_ext
    intro j
    exact aeval_X y j
  have hscale := CycleQ2IncidenceDehomogenizedChart.weighted_homogeneous_eval_scale
    (algebraMap K (Poly K)) y (C (coordinateScale z a.castSucc ^ 2))
    (equation φ) 6 (equation_homogeneous φ)
  change aeval (fun j =>
      (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ geometricWeight j * y j)
      (equation φ) =
    (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ 6 * aeval y (equation φ) at hscale
  have h6 : (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ 6 = 1 := by
    rw [← map_pow]
    have he : (coordinateScale z a.castSucc ^ 2) ^ 6 = 1 := by
      rw [← pow_mul, show (2 * 6 : ℕ) = 3 * 4 from rfl, pow_mul,
        coordinateScale_cube z hz a.castSucc, one_pow]
    rw [he, map_one]
  calc
    diagonal (character z a) (polynomial φ a) =
        ((diagonal (character z a)).comp (normalDehom a)) (equation φ) := rfl
    _ = aeval (fun j =>
        (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ geometricWeight j * y j)
        (equation φ) := by
      rw [chart_substitution z hz a]
      rfl
    _ = (C (coordinateScale z a.castSucc ^ 2) : Poly K) ^ 6 * aeval y (equation φ) := hscale
    _ = polynomial φ a := by
      rw [h6, one_mul, hy]
      change normalDehom a (polynomialAction z (equation φ)) = polynomial φ a
      rw [equation_fixed φ z hz, normalDehom_equation]

include hz in
theorem character_formula (a : Fin 4) (j : Fin 4) :
    coordinateScale z (homogeneousIndex a j) *
        (coordinateScale z a.castSucc ^ 2) ^ geometricWeight (homogeneousIndex a j) =
      character z a j := by
  have h4 : z ^ 4 = z := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hz, one_mul]
  have h5 : z ^ 5 = z ^ 2 := by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hz, one_mul]
  have h6 : z ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz, one_pow]
  have h8 : z ^ 8 = z ^ 2 := by rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, h6, one_mul]
  rw [homogeneousIndex_eq]
  fin_cases a <;> fin_cases j <;>
    norm_num [homogeneousIndex, character, coordinateScale, geometricWeight] <;>
    ring_nf <;> simp [h4, h5, h6, h8]

include hz in
theorem character_product (a : Fin 4) : ∏ j : Fin 4, character z a j = z ^ 2 := by
  have h5 : z ^ 5 = z ^ 2 := by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hz, one_mul]
  fin_cases a <;>
    norm_num [Fin.prod_univ_four, character] <;>
    ring_nf <;> simp [h5]

end CycleQ2NativeAllChartPolynomialAction
end

#print axioms CycleQ2NativeAllChartPolynomialAction.normal_polynomial_fixed
#print axioms CycleQ2NativeAllChartPolynomialAction.character_product
