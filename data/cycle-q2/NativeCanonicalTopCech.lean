import Proposal.NativeCanonicalContractionFaces
import Proposal.GenericLocalizedHypersurfaceVolume
import Proposal.NativeRelativeCarrier
import Proposal.NativeCanonicalTwoCech
import Proposal.NativeZeroTwistRow
import Proposal.NativeModuleGlobalSections

/-!
# The Čech comparison between top forms and the trivial twist

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The actual canonical residue basis on every localized coordinate face

The original oriented residue identifies the original structure sections
with ordinary top differential forms. The identification uses the genuine
chart localization, ordinary relative Kaehler differentials, and the
published orientation; it is compatible with changing anchors and with
restriction. Prepared with OpenAI ChatGPT assistance.
-/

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

end

/-!
## The original top-form Cech column is the original zero-twist row

The isomorphism multiplies by the original oriented residue on each
coordinate face. The original restriction maps, repeated tuples, and
alternating differential are retained. Prepared with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2NativeCanonicalTopCech

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeRelativeConormalExact (chartAlgebra)
open CycleQ2NativeCanonicalTopFaces (sharedEquiv sharedEquiv_restrict_change)
open CycleQ2NativeCanonicalTwoCech (tupleSubmonoid tuple_localization)
open CycleQ2NativeZeroTwistRow (frameToSec toZeroForm_change toZeroForm_restrict)
open CycleQ2DeRhamZeroCarrier (coefficientEquiv coefficient_pullback)
open CycleQ2NativeConormalCech
open CycleQ2SeedSectionSheafLocal (moduleRes)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

theorem frameToSec_restrict_change (i : Fin 4)
    {V W : (threefold φ).Opens} (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j) (v : Γ(twist φ 0,V)) :
    secRes (toBase φ) hW (frameToSec φ i V hi v) =
      frameToSec φ j W hj (moduleRes (twist φ 0) hW v) := by
  have he := congrArg (coefficientEquiv (K := K) (A := Sec (toBase φ) W))
    ((toZeroForm_restrict φ i hi hW v).trans
      (toZeroForm_change φ i j W (hW.trans hi) hj
        (moduleRes (twist φ 0) hW v)))
  simpa only [coefficient_pullback, CycleQ2NativeZeroTwistRow.coefficient_toZeroForm] using he

/-- Actual multiplication by the canonical residue on one localized face. -/
def toTopForm (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V)) :
    Γ(twist φ 0,V) ≃ₗ[K] deRhamSec (toBase φ) V 3 :=
  (frameToSec φ i V hi).trans (sharedEquiv φ hg i V hi T hT)

def tupleToTop {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    Γ(twist φ 0,opensInter (coordinateOpen φ) α) ≃ₗ[K]
      deRhamSec (toBase φ) (opensInter (coordinateOpen φ) α) 3 :=
  toTopForm φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)

theorem tupleToTop_face {q : ℕ} (α : Fin (q + 2) → Fin 4) (j : Fin (q + 2))
    (v : Γ(twist φ 0,opensInter (coordinateOpen φ) (α ∘ j.succAbove))) :
    deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 3
        (tupleToTop φ hg (α ∘ j.succAbove) v) =
      tupleToTop φ hg α
        (moduleRes (twist φ 0) (opensInter_le_face (coordinateOpen φ) α j) v) := by
  have he := sharedEquiv_restrict_change φ hg ((α ∘ j.succAbove) 0)
    (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
    (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
    (tupleSubmonoid φ (α ∘ j.succAbove)) (tuple_localization φ (α ∘ j.succAbove))
    (opensInter_le_face (coordinateOpen φ) α j) (α 0)
    (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α)
    (frameToSec φ ((α ∘ j.succAbove) 0)
      (opensInter (coordinateOpen φ) (α ∘ j.succAbove))
      (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0) v)
  exact he.trans (congrArg (sharedEquiv φ hg (α 0) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (tupleSubmonoid φ α) (tuple_localization φ α))
      (frameToSec_restrict_change φ ((α ∘ j.succAbove) 0)
        (opensInter_le (coordinateOpen φ) (α ∘ j.succAbove) 0)
        (opensInter_le_face (coordinateOpen φ) α j) (α 0)
        (opensInter_le (coordinateOpen φ) α 0) v))

abbrev topFormComplex := cechCohomComplex (toBase φ) (coordinateOpen φ) 3

def toTopCochain (q : ℕ) :
    moduleCochains φ (twist φ 0) q →ₗ[K] cechObj (toBase φ) (coordinateOpen φ) 3 q :=
  LinearMap.pi fun α => (tupleToTop φ hg α).toLinearMap.comp (LinearMap.proj α)

theorem toTopCochain_comm (q : ℕ) (c : moduleCochains φ (twist φ 0) q) :
    cechDiff (toBase φ) (coordinateOpen φ) 3 q (toTopCochain φ hg q c) =
      toTopCochain φ hg (q + 1) (moduleDiff φ (twist φ 0) q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
    deRhamSecRes (toBase φ) (opensInter_le_face (coordinateOpen φ) α j) 3
      (tupleToTop φ hg (α ∘ j.succAbove) (c (α ∘ j.succAbove)))) =
    tupleToTop φ hg α (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes (twist φ 0) (opensInter_le_face (coordinateOpen φ) α j)
        (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun x => (-1 : ℤ)^j.val • x) (tupleToTop_face φ hg α j _)

def toTopChain : KChainMap (moduleComplex φ (twist φ 0)) (topFormComplex φ) :=
  CycleQ2KComplexOfNatChainMap.ofNat
    (X := moduleCochains φ (twist φ 0))
    (Y := cechObj (toBase φ) (coordinateOpen φ) 3)
    (moduleDiff φ (twist φ 0)) (cechDiff (toBase φ) (coordinateOpen φ) 3)
    ((moduleData φ (twist φ 0)).faceDiff_comp_faceDiff (coordinateOpen φ) 0)
    (cechDiff_comp_cechDiff (toBase φ) (coordinateOpen φ) 3)
    (toTopCochain φ hg) (fun q => LinearMap.ext (toTopCochain_comm φ hg q))

theorem toTopChain_bijective (n : ℤ) : Function.Bijective ((toTopChain φ hg).f n) := by
  cases n with
  | ofNat q =>
    constructor
    · intro c d he
      funext α
      exact (tupleToTop φ hg α).injective (congrFun he α)
    · intro c
      refine ⟨fun α => (tupleToTop φ hg α).symm (c α), ?_⟩
      funext α
      exact (tupleToTop φ hg α).apply_symm_apply (c α)
  | negSucc q =>
    change Function.Bijective (0 : PUnit →ₗ[K] PUnit)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

def cohomologyEquiv (n : ℤ) :
    (moduleComplex φ (twist φ 0)).H n ≃ₗ[K] (topFormComplex φ).H n :=
  CycleQ2KComplexPointwiseEquiv.cohomologyEquiv (toTopChain φ hg)
    (toTopChain_bijective φ hg) n

end CycleQ2NativeCanonicalTopCech

end
