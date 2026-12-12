import Proposal.NativeCanonicalContractionFaces
import Proposal.GenericLocalizedHypersurfaceVolume
import Proposal.NativeRelativeCarrier

/-!
# The actual canonical residue basis on every localized coordinate face

The original oriented residue identifies the original structure sections
with ordinary top differential forms. The identification uses the genuine
chart localization, ordinary relative Kaehler differentials, and the
published orientation; it is compatible with changing anchors and with
restriction. Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalTopFaces

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap)
open CycleQ2HodgeHypersurfaceVolume (volume localizedVolumeEquiv localizedVolumeEquiv_apply)
open CycleQ2NativeHypersurfaceCotangentProjective (cotangent_finite cotangent_projective)
open CycleQ2NativeRelativeCotangentFrames (Form)
open CycleQ2NativeRelativeConormalExact (chartAlgebra)
open CycleQ2NativeCanonicalContractionFaces
  (orientedVolume orientedVolume_restrict orientedVolume_change
    normalChartAlgebra normalChartTower normal_isLocalization)
open CycleQ2NativeRelativeCarrier (canonicalRingEquiv lift liftEquiv)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V))

/-- The original oriented residue remains a basis after actual chart localization. -/
def nativeEquiv : Γ(threefold φ,V) ≃ₗ[Γ(threefold φ,V)]
    (⋀[Γ(threefold φ,V)]^3 (Form φ V)) := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  letI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := Γ(threefold φ,V))
    (CycleQ2NativeCanonicalContractionFaces.normalSubmonoid φ i T)
  letI := cotangent_finite (polynomial φ i)
  letI := cotangent_projective (polynomial φ i) (hg i)
  exact (localizedVolumeEquiv (S := Γ(threefold φ,V)) (polynomial φ i) (hg i)).trans
    (LinearEquiv.smulOfUnit ((-1 : Γ(threefold φ,V)ˣ)^i.val))

theorem nativeEquiv_apply (a : Γ(threefold φ,V)) :
    nativeEquiv φ hg i V hi T hT a = a • orientedVolume φ hg i V hi := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  letI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := Γ(threefold φ,V))
    (CycleQ2NativeCanonicalContractionFaces.normalSubmonoid φ i T)
  letI := cotangent_finite (polynomial φ i)
  letI := cotangent_projective (polynomial φ i) (hg i)
  change (↑((-1 : Γ(threefold φ,V)ˣ)^i.val) : Γ(threefold φ,V)) •
    localizedVolumeEquiv (S := Γ(threefold φ,V)) (polynomial φ i) (hg i) a = _
  rw [localizedVolumeEquiv_apply]
  have hmap : IsScalarTower.toAlgHom K (Hyp (polynomial φ i)) Γ(threefold φ,V) =
      sectionMap φ i V hi := by
    ext b
    rfl
  rw [hmap]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, orientedVolume]
  exact smul_comm _ _ _

/-- The same basis in the public ordinary relative de Rham carrier. -/
def sharedEquiv : Sec (toBase φ) V ≃ₗ[K] deRhamSec (toBase φ) V 3 :=
  (canonicalRingEquiv (toBase φ) V).toLinearEquiv.trans
    (((nativeEquiv φ hg i V hi T hT).restrictScalars K).trans
      (liftEquiv (toBase φ) 3 V).symm)

theorem lift_sharedEquiv (a : Sec (toBase φ) V) :
    lift (toBase φ) 3 V (sharedEquiv φ hg i V hi T hT a) =
      canonicalRingEquiv (toBase φ) V a • orientedVolume φ hg i V hi := by
  change liftEquiv (toBase φ) 3 V
    ((liftEquiv (toBase φ) 3 V).symm
      (nativeEquiv φ hg i V hi T hT (canonicalRingEquiv (toBase φ) V a))) = _
  rw [LinearEquiv.apply_symm_apply, nativeEquiv_apply]

theorem sharedEquiv_change (j : Fin 4) (hj : V ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j V hj; IsLocalization U Γ(threefold φ,V))
    (a : Sec (toBase φ) V) :
    sharedEquiv φ hg i V hi T hT a = sharedEquiv φ hg j V hj U hU a := by
  apply (liftEquiv (toBase φ) 3 V).injective
  change lift (toBase φ) 3 V _ = lift (toBase φ) 3 V _
  rw [lift_sharedEquiv, lift_sharedEquiv, orientedVolume_change φ hg i j V hi hj]

theorem sharedEquiv_restrict {W : (threefold φ).Opens} (hW : W ≤ V)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hU : letI := chartAlgebra φ i W (hW.trans hi); IsLocalization U Γ(threefold φ,W))
    (a : Sec (toBase φ) V) :
    deRhamSecRes (toBase φ) hW 3 (sharedEquiv φ hg i V hi T hT a) =
      sharedEquiv φ hg i W (hW.trans hi) U hU (secRes (toBase φ) hW a) := by
  apply (liftEquiv (toBase φ) 3 W).injective
  change lift (toBase φ) 3 W _ = lift (toBase φ) 3 W _
  rw [← CycleQ2NativeRelativeCarrier.lift_restrict, lift_sharedEquiv,
    lift_sharedEquiv, LinearMap.map_smulₛₗ, orientedVolume_restrict]
  rfl

theorem sharedEquiv_restrict_change {W : (threefold φ).Opens} (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j W hj; IsLocalization U Γ(threefold φ,W))
    (a : Sec (toBase φ) V) :
    deRhamSecRes (toBase φ) hW 3 (sharedEquiv φ hg i V hi T hT a) =
      sharedEquiv φ hg j W hj U hU (secRes (toBase φ) hW a) := by
  apply (liftEquiv (toBase φ) 3 W).injective
  change lift (toBase φ) 3 W _ = lift (toBase φ) 3 W _
  rw [← CycleQ2NativeRelativeCarrier.lift_restrict, lift_sharedEquiv,
    lift_sharedEquiv, LinearMap.map_smulₛₗ, orientedVolume_restrict,
    orientedVolume_change φ hg i j W (hW.trans hi) hj]
  rfl

end CycleQ2NativeCanonicalTopFaces

#print axioms CycleQ2NativeCanonicalTopFaces.nativeEquiv
#print axioms CycleQ2NativeCanonicalTopFaces.sharedEquiv_change
#print axioms CycleQ2NativeCanonicalTopFaces.sharedEquiv_restrict_change
