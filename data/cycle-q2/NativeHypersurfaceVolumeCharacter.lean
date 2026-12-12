import Proposal.GenericHypersurfaceVolume

/-!
# Diagonal covariance of the original regular hypersurface residue

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The volume is the original Bézout-normalized hypersurface residue. Its
covariance is derived from the actual defining polynomial and the actual
coordinate pullback. No gradient-character or volume-character assertion
is assumed. The actual projective chart application remains separate.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeHypersurfaceVolumeCharacter

open MvPolynomial Module
open CycleQ2HodgeEulerChartDerivations (Poly Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry dx)
open CycleQ2HodgeHypersurfaceVolume (volume bezout gradient_smul_volume)
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d exteriorPullback)
open CycleQ2GeometricExteriorSheaf (exteriorMap_wedge)
open CycleQ2LiteralThreefoldResidueMinors (signedOmitted)
open scoped KaehlerDifferential

variable {K : Type} [CommRing K]

def diagonal (a : Fin 4 → K) : Poly K →ₐ[K] Poly K :=
  aeval (fun j => C (a j) * X j)

@[simp] theorem diagonal_C (a : Fin 4 → K) (c : K) :
    diagonal a (C c) = C c := by simp [diagonal]

@[simp] theorem diagonal_X (a : Fin 4 → K) (j : Fin 4) :
    diagonal a (X j) = C (a j) * X j := by simp [diagonal]

/-- Differentiate the actual diagonal polynomial substitution. -/
theorem pderiv_diagonal (a : Fin 4 → K) (p : Poly K) (i : Fin 4) :
    pderiv i (diagonal a p) = C (a i) * diagonal a (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    simp only [map_mul, diagonal_X, pderiv_mul, pderiv_C, hp, map_add, zero_mul, zero_add]
    by_cases h : j = i
    · subst j
      simp only [pderiv_X_self, map_one, mul_one]
      ring
    · simp only [pderiv_X_of_ne h, map_zero, mul_zero, add_zero]
      ring

variable (q : Poly K)
  (hg : Ideal.span (Set.range (gradientEntry q)) = ⊤)
  {S : Type} [CommRing S] [Algebra K S]
  (f : Hyp q →ₐ[K] S) (τ : S →ₐ[K] S) (a : Fin 4 → K)
  (hq : diagonal a q = q)
  (hτ : ∀ j : Fin 4, τ (f (mk q (X j))) =
    algebraMap K S (a j) * f (mk q (X j)))

include hq hτ in
/-- The gradient transformation is a consequence of the invariant defining
polynomial and the given coordinate transformation. -/
theorem gradient_covariance (j : Fin 4) :
    f (gradientEntry q j) =
      algebraMap K S (a j) * τ (f (gradientEntry q j)) := by
  let G : Poly K →ₐ[K] S := f.comp (mk q)
  have hcomp : τ.comp G = G.comp (diagonal a) := by
    apply MvPolynomial.algHom_ext
    intro k
    change τ (f (mk q (X k))) = G (diagonal a (X k))
    rw [diagonal_X, map_mul, show G (C (a k)) = algebraMap K S (a k) from G.commutes (a k)]
    exact hτ k
  change G (pderiv j q) = algebraMap K S (a j) * τ (G (pderiv j q))
  calc
    _ = G (pderiv j (diagonal a q)) := by rw [hq]
    _ = G (C (a j)) * G (diagonal a (pderiv j q)) := by rw [pderiv_diagonal, map_mul]
    _ = _ := by
      rw [show G (C (a j)) = algebraMap K S (a j) from G.commutes (a j)]
      exact congrArg (fun s : S => algebraMap K S (a j) * s)
        (DFunLike.congr_fun hcomp (pderiv j q)).symm

include hτ in
theorem coordinate_differential_covariance (j : Fin 4) :
    onePullback τ (dx q f j) = algebraMap K S (a j) • dx q f j := by
  change onePullback τ (KaehlerDifferential.D K S (f (mk q (X j)))) = _
  rw [onePullback_d, hτ]
  change KaehlerDifferential.D K S
    (algebraMap K S (a j) * f (mk q (X j))) =
      algebraMap K S (a j) • KaehlerDifferential.D K S (f (mk q (X j)))
  calc
    _ = KaehlerDifferential.D K S (a j • f (mk q (X j))) := by rw [Algebra.smul_def]
    _ = a j • KaehlerDifferential.D K S (f (mk q (X j))) :=
      (KaehlerDifferential.D K S).map_smul (a j) _
    _ = _ := (IsScalarTower.algebraMap_smul S (a j) _).symm

include hτ in
theorem omitted_covariance (j : Fin 4) :
    exteriorPullback τ 3 (signedOmitted S (dx q f) j) =
      algebraMap K S (∏ k : Fin 3, a (j.succAbove k)) • signedOmitted S (dx q f) j := by
  have hw : exteriorPullback τ 3 (exteriorPower.ιMulti S 3 (dx q f ∘ j.succAbove)) =
      algebraMap K S (∏ k : Fin 3, a (j.succAbove k)) •
        exteriorPower.ιMulti S 3 (dx q f ∘ j.succAbove) := by
    rw [exteriorPullback, exteriorMap_wedge]
    have he : (fun k : Fin 3 => onePullback τ (dx q f (j.succAbove k))) =
        fun k => algebraMap K S (a (j.succAbove k)) • dx q f (j.succAbove k) := by
      funext k
      exact coordinate_differential_covariance q f τ a hτ (j.succAbove k)
    change exteriorPower.ιMulti S 3 (fun k => onePullback τ (dx q f (j.succAbove k))) = _
    rw [he, AlternatingMap.map_smul_univ, ← map_prod]
    rfl
  simp only [signedOmitted, map_smulₛₗ, map_pow, map_neg, map_one, hw]
  exact smul_comm _ _ _

include hg hq hτ in
/-- The original regular residue acquires the product of the four actual
coordinate characters. This statement remains valid before inverting any
individual partial derivative. -/
theorem volume_covariance :
    exteriorPullback τ 3 (exteriorPullback f 3 (volume q hg)) =
      algebraMap K S (∏ j : Fin 4, a j) • exteriorPullback f 3 (volume q hg) := by
  let V := exteriorPullback f 3 (volume q hg)
  let W := exteriorPullback τ 3 V
  let χ := algebraMap K S (∏ j : Fin 4, a j)
  have hW (j : Fin 4) : f (gradientEntry q j) • W = χ • signedOmitted S (dx q f) j := by
    have he := congrArg (exteriorPullback τ 3) (gradient_smul_volume q hg f j)
    rw [map_smulₛₗ, omitted_covariance q f τ a hτ] at he
    have hs := congrArg (fun ω : ⋀[S]^3 Ω[S⁄K] => algebraMap K S (a j) • ω) he
    simp only [smul_smul] at hs
    change (algebraMap K S (a j) * τ (f (gradientEntry q j))) • W =
      (algebraMap K S (a j) * algebraMap K S (∏ k : Fin 3, a (j.succAbove k))) •
        signedOmitted S (dx q f) j at hs
    rw [← gradient_covariance q f τ a hq hτ j, ← map_mul,
      ← Fin.prod_univ_succAbove a j] at hs
    exact hs
  have hz (j : Fin 4) : f (gradientEntry q j) • (W - χ • V) = 0 := by
    rw [smul_sub, smul_comm (f (gradientEntry q j)) χ V, hW]
    change χ • signedOmitted S (dx q f) j -
      χ • (f (gradientEntry q j) • exteriorPullback f 3 (volume q hg)) = 0
    rw [gradient_smul_volume, sub_self]
  obtain ⟨c, hc⟩ := bezout q hg
  have hsum : (∑ j : Fin 4, f (c j) * f (gradientEntry q j)) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg f hc
  have he := congrArg (fun b : S => b • (W - χ • V)) hsum
  simp only [Finset.sum_smul, mul_smul, hz, smul_zero, Finset.sum_const_zero, one_smul] at he
  exact sub_eq_zero.mp he.symm

end CycleQ2NativeHypersurfaceVolumeCharacter

#print axioms CycleQ2NativeHypersurfaceVolumeCharacter.pderiv_diagonal
#print axioms CycleQ2NativeHypersurfaceVolumeCharacter.gradient_covariance
#print axioms CycleQ2NativeHypersurfaceVolumeCharacter.volume_covariance
