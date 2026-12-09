import Proposal.GeometricWeightedSexticAction
import Proposal.GeometricWeightedChartSectionAlgebra
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Tactic.Ring

/-! # Diagonal pullback of normalized sections on projective charts

A degree-n numerator and a degree-one denominator can have different
characters under a graded endomorphism. Their quotient is a section of
the original projective structure sheaf. Evaluate it at each homogeneous
prime to compute its character on every pair of compatible subopens.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2OrbitProjectiveChart
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization HomogeneousIdeal Graded

universe u
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (f : 𝒜 →+*ᵍ 𝒜) (hf : 𝒜₊ ≤ 𝒜₊.map f)

/-- The degree-zero section represented by the fraction of a homogeneous
numerator by a power of a degree-one chart coordinate. -/
def normalized (s : A) (hs : s ∈ 𝒜 1) {n : ℕ} (p : A) (hp : p ∈ 𝒜 n)
    (V : (Proj 𝒜).Opens) (hi : V ≤ Proj.basicOpen 𝒜 s) : Γ(Proj 𝒜,V) :=
  (Proj 𝒜).presheaf.map (homOfLE hi).op <| Proj.awayToSection 𝒜 s
    (Away.mk 𝒜 hs n p (by simpa using hp))

/-- Pullback of a homogeneous fraction along a diagonal endomorphism. The
character is defined by b * u^n = v, where u acts on its degree-one denominator. -/
theorem normalized_eigen (s : A) (hs : s ∈ 𝒜 1) {n : ℕ} (p : A) (hp : p ∈ 𝒜 n)
    (u v b : A) (hfs : f s = u * s) (hfp : f p = v * p)
    (hb : b * u ^ n = v) (hbp : b * p ∈ 𝒜 n)
    (V W : (Proj 𝒜).Opens) (hV : V ≤ Proj.basicOpen 𝒜 s) (hW : W ≤ Proj.basicOpen 𝒜 s)
    (hWV : W ≤ (Proj.map f hf) ⁻¹ᵁ V) :
    (Proj.map f hf).appLE V W hWV (normalized s hs p hp V hV) =
      normalized s hs (b * p) hbp W hW := by
  apply Subtype.ext
  funext x
  change {p : ProjectiveSpectrum 𝒜 // p ∈ W} at x
  apply HomogeneousLocalization.val_injective
  let t : x.1.1.toIdeal.primeCompl := ⟨s, hW x.2⟩
  change (localRingHom f _ x.1.1.toIdeal rfl _).val = Localization.mk (b*p) (t^n)
  refine (val_localRingHom (f := f) (I := Ideal.comap f x.1.1.toIdeal)
    (J := x.1.1.toIdeal) (hIJ := rfl) _).trans ?_
  change Localization.localRingHom _ _ _ _ (Localization.mk p _) = _
  refine (Localization.localRingHom_mk _ _ _ _ p _).trans ?_
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_iff_exists.mpr
  refine ⟨1, ?_⟩
  change (1 : A) * (s^n * (f p)) = 1 * (f (s^n) * (b*p))
  rw [map_pow, hfs, hfp, ← hb, mul_pow]
  ring
end CycleQ2OrbitProjectiveChart
end

#print axioms CycleQ2OrbitProjectiveChart.normalized_eigen

noncomputable section
namespace CycleQ2OrbitProjectiveChart
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization HomogeneousIdeal Graded MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricIncidenceProj
open CycleQ2WeightedChartTransition
open CycleQ2GenericSexticGradient (CoeffRing)
open HodgeComputer.CechDeRham (Sec)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)
    (f : grade φ →+*ᵍ grade φ) (hf : (grade φ)₊ ≤ (grade φ)₊.map f)

/-- Pullback multiplies the actual normalized polynomial section by its chart character. -/
theorem evaluate_eigen (a : Fin 4) {n : ℕ} (p : MvPolynomial (Fin 5) R)
    (hp : p.IsWeightedHomogeneous geometricWeight n) (u v b : R)
    (hfs : f (coord φ a.castSucc) = quotient φ (C u) * coord φ a.castSucc)
    (hfp : f (quotient φ p) = quotient φ (C v) * quotient φ p) (hb : b * u ^ n = v)
    (V W : (threefold φ).Opens) (hV : V ≤ coordinateOpen φ a) (hW : W ≤ coordinateOpen φ a)
    (hWV : W ≤ (Proj.map f hf) ⁻¹ᵁ V) :
    (Proj.map f hf).appLE V W hWV (evaluateAlg φ a V hV p) =
      algebraMap R (Sec (toBase φ) W) b * evaluateAlg φ a W hW p := by
  calc
    _ = evaluateAlg φ a W hW (C b * p) := by
      change (Proj.map f hf).appLE V W hWV (evaluate φ a V hV p) = evaluate φ a W hW (C b * p)
      have hp' : (C b * p).IsWeightedHomogeneous geometricWeight n := by
        simpa only [zero_add] using (isWeightedHomogeneous_C geometricWeight b).mul hp
      rw [evaluate_eq_normalized φ a V hV p hp, evaluate_eq_normalized φ a W hW _ hp']
      have hbp : quotient φ (C b) * quotient φ p ∈ grade φ n := by
        rw [← map_mul]
        exact quotient_mem_grade φ _ hp'
      have hscalar : quotient φ (C b) * quotient φ (C u) ^ n = quotient φ (C v) := by
        simpa only [map_mul, map_pow] using congrArg (fun c : R => quotient φ (C c)) hb
      have agree {d : ℕ} (c : cone φ) (hc : c ∈ grade φ d)
          (O : (threefold φ).Opens) (hO : O ≤ coordinateOpen φ a) :
          normalized (coord φ a.castSucc) (weightOne_mem_grade φ a) c hc O hO =
            CycleQ2HodgeTwistRatios.normalized φ a c hc O hO := by
        apply Subtype.ext
        funext x
        apply HomogeneousLocalization.val_injective
        rfl
      simpa only [agree, map_mul] using
        normalized_eigen f hf (coord φ a.castSucc) (weightOne_mem_grade φ a)
          (quotient φ p) (quotient_mem_grade φ p hp) (quotient φ (C u)) (quotient φ (C v))
          (quotient φ (C b)) hfs hfp hscalar hbp V W hV hW hWV
    _ = _ := by
      rw [map_mul]
      exact congrArg (fun c : Sec (toBase φ) W => c * evaluateAlg φ a W hW p)
        (evaluate_C_sec φ a W hW b)

end CycleQ2OrbitProjectiveChart
end
#print axioms CycleQ2OrbitProjectiveChart.evaluate_eigen

noncomputable section
namespace CycleQ2GenericOrbitAction
open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricIncidenceProj
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2LiteralOrbitAction (cyclic_irrelevant_le_map)
open CycleQ2WeightedChartTransition
open HodgeComputer.CechDeRham (Sec)
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (z : R) (hz : z^3=1)

private theorem gradedAction_coord (j : Fin 5) : gradedAction φ z hz (coord φ j) =
    quotient φ (C (coordinateScale z j)) * coord φ j := by
  change quotient φ (CycleQ2SeedCyclicAction.polynomialAction z (X j)) = _
  rw [action_X,map_mul]
  rfl

/-- The original order-three generator acts by the normalized coordinate character on each chart. -/
theorem normalized_coordinate_pullback (a : Fin 4) (j : Fin 5)
    (V W : (threefold φ).Opens) (hV : V ≤ coordinateOpen φ a) (hW : W ≤ coordinateOpen φ a)
    (hWV : W ≤ (modelIso φ z hz).hom ⁻¹ᵁ V) :
    (modelIso φ z hz).hom.appLE V W hWV (evaluateAlg φ a V hV (X j)) =
      algebraMap R (Sec (toBase φ) W)
          (coordinateScale z j * (coordinateScale z a.castSucc ^ 2) ^ geometricWeight j) *
        evaluateAlg φ a W hW (X j) := by
  apply CycleQ2OrbitProjectiveChart.evaluate_eigen φ (gradedAction φ z hz)
    (cyclic_irrelevant_le_map _ (graded_cube φ z hz)) a (X j)
    (isWeightedHomogeneous_X R geometricWeight j) (coordinateScale z a.castSucc) (coordinateScale z j)
    _ (gradedAction_coord φ z hz a.castSucc) (gradedAction_coord φ z hz j) _ V W hV hW hWV
  have hu : coordinateScale z a.castSucc ^ 2 * coordinateScale z a.castSucc = 1 :=
    by rw [← pow_succ]; exact coordinateScale_cube z hz a.castSucc
  rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]

end CycleQ2GenericOrbitAction
#print axioms CycleQ2GenericOrbitAction.normalized_coordinate_pullback

end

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
theorem action_partial (j : Fin 5) :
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

end CycleQ2GenericOrbitAction
end
