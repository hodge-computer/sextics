import Proposal.GeometricGenericOrbitAction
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
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
  apply HomogeneousLocalization.val_injective
  let t : x.1.1.toIdeal.primeCompl := ⟨s, hW x.2⟩
  change (localRingHom f _ x.1.1.toIdeal rfl _).val = Localization.mk (b*p) (t^n)
  rw [val_localRingHom]
  change Localization.localRingHom _ _ _ _ (Localization.mk p _) = _
  rw [Localization.localRingHom_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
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
