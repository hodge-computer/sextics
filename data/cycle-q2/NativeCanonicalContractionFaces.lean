import Proposal.NativePositiveCotangentDual
import Proposal.NativeHypersurfaceContraction
import Proposal.GenericNormalChartSectionMap
import Proposal.GenericCanonicalVolumeOverlap

/-!
# The actual normal kernel contracts to ordinary two-forms on chart faces

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original affine chart permutation transports the original localization
certificate. The original positive normal kernel then acts on the original
cotangent module, and contraction by the original regular residue gives
the ordinary two-form. The canonical projective orientation is retained.
The resulting section map is surjective and its kernel is exactly the
original radial image. No global free differential basis is assumed.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeCanonicalContractionFaces

open AlgebraicGeometry CategoryTheory Opposite
open scoped KaehlerDifferential
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial chartEquiv)
open CycleQ2HodgeCanonicalChartVolumes (sectionMap)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2NativeRelativeCotangentFrames (Form)
open CycleQ2NativeRelativeConormalExact (affineMap chartAlgebra)
open CycleQ2NativePositiveNormalExact (normalKernel radialToKernel)
open CycleQ2NativePositiveCotangentDual (cotangentDualLinear)
open CycleQ2NativeHypersurfaceContraction (contract localizedVolumeContractionEquiv)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

/-- The actual normal-first section map agrees with the original Euler
chart section map after precisely the published permutation. -/
theorem sectionMap_chartEquiv (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (a : CycleQ2HodgeEuler.chart φ i) :
    sectionMap φ i V hi (chartEquiv φ i a) = affineMap φ i V hi a := by
  change CycleQ2GeometricAffineChartSections.chartSection
      (CycleQ2HodgeNormalFirstChart.affineChart φ i) (Over.mk (homOfLE hi))
      (chartEquiv φ i a) = _
  rw [← CycleQ2HodgeMonicFaceTrace.normalSection_raw φ i]
  have he := CycleQ2HodgeCubicSectionComparison.affineChartSection φ i V hi
    ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm a)
  rw [AlgEquiv.apply_symm_apply] at he
  exact he

theorem sectionMap_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V) (a : Hyp (polynomial φ i)) :
    CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW (sectionMap φ i V hi a) =
      sectionMap φ i W (hW.trans hi) a :=
  CycleQ2GeometricAffineChartSections.chartSection_naturality
    (CycleQ2HodgeNormalFirstChart.affineChart φ i)
    (Over.homMk (homOfLE hW) : Over.mk (homOfLE (hW.trans hi)) ⟶ Over.mk (homOfLE hi)) a

@[instance_reducible] def normalChartAlgebra (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) : Algebra (Hyp (polynomial φ i)) Γ(threefold φ,V) :=
  (sectionMap φ i V hi).toRingHom.toAlgebra

theorem normalChartTower (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) :
    letI := normalChartAlgebra φ i V hi
    IsScalarTower K (Hyp (polynomial φ i)) Γ(threefold φ,V) :=
  IsScalarTower.of_algHom (sectionMap φ i V hi)

/-- The same denominators, expressed in the actual normal-first chart. -/
def normalSubmonoid (i : Fin 4) (T : Submonoid (CycleQ2HodgeEuler.chart φ i)) :
    Submonoid (Hyp (polynomial φ i)) :=
  T.comap (chartEquiv φ i).symm.toMonoidHom

/-- An original chart localization remains that localization after the
published coordinate permutation, with its actual section-algebra map. -/
theorem normal_isLocalization (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V)) :
    letI := normalChartAlgebra φ i V hi
    IsLocalization (normalSubmonoid φ i T) Γ(threefold φ,V) := by
  letI := chartAlgebra φ i V hi
  let : IsLocalization T Γ(threefold φ,V) := hT
  letI := normalChartAlgebra φ i V hi
  apply IsLocalization.of_ringEquiv_left (chartEquiv φ i).symm.toRingEquiv
    (M₁ := T) (M₂ := normalSubmonoid φ i T)
  · ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      refine ⟨chartEquiv φ i a, ?_, (chartEquiv φ i).symm_apply_apply a⟩
      change (chartEquiv φ i).symm (chartEquiv φ i a) ∈ T
      simpa only [AlgEquiv.symm_apply_apply] using ha
  · intro a
    change sectionMap φ i V hi a = affineMap φ i V hi ((chartEquiv φ i).symm a)
    rw [← sectionMap_chartEquiv, AlgEquiv.apply_symm_apply]

variable (hg : ∀ i : Fin 4,
    Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

/-- The original affine residue with its canonical projective orientation. -/
def orientedVolume (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    ⋀[Γ(threefold φ,V)]^3 (Form φ V) :=
  (-1 : Γ(threefold φ,V))^i.val •
    exteriorPullback (sectionMap φ i V hi) 3 (volume (polynomial φ i) (hg i))

theorem orientedVolume_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ coordinateOpen φ i) (hW : W ≤ V) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 3
        (orientedVolume φ hg i V hi) = orientedVolume φ hg i W (hW.trans hi) := by
  rw [orientedVolume, map_smulₛₗ, map_pow, map_neg, map_one,
    ← CycleQ2AffineDeRhamFunctorial.exteriorPullback_comp]
  have he : (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).comp
      (sectionMap φ i V hi) = sectionMap φ i W (hW.trans hi) := by
    ext a
    exact sectionMap_restrict φ i hi hW a
  rw [he]
  rfl

/-- The original projective orientation makes the actual ordinary residue
independent of the anchor on every common chart subopen. -/
theorem orientedVolume_change (i j : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ coordinateOpen φ i) (hj : V ≤ coordinateOpen φ j) :
    orientedVolume φ hg i V hi = orientedVolume φ hg j V hj := by
  obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
  · rfl
  · exact (CycleQ2HodgeCanonicalChartVolumes.volume_overlap
      φ i k V hi hj (hg i) (hg (i.succAbove k))).symm

variable (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i)
    (T : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hT : letI := chartAlgebra φ i V hi; IsLocalization T Γ(threefold φ,V))

/-- The actual ordinary cotangent dual is identified with actual ordinary
two-forms on the same genuine localized face. -/
def orientedContractionEquiv :
    (Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) ≃ₗ[Γ(threefold φ,V)]
      (⋀[Γ(threefold φ,V)]^2 (Form φ V)) := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  exact (localizedVolumeContractionEquiv (S := Γ(threefold φ,V))
    (polynomial φ i) (hg i) (normalSubmonoid φ i T)).trans
      (LinearEquiv.smulOfUnit ((-1 : Γ(threefold φ,V)ˣ)^i.val))

theorem orientedContractionEquiv_apply
    (v : Form φ V →ₗ[Γ(threefold φ,V)] Γ(threefold φ,V)) :
    orientedContractionEquiv φ hg i V hi T hT v = contract (orientedVolume φ hg i V hi) v := by
  letI := normalChartAlgebra φ i V hi
  letI := normalChartTower φ i V hi
  letI := normal_isLocalization φ i V hi T hT
  change (↑((-1 : Γ(threefold φ,V)ˣ)^i.val) : Γ(threefold φ,V)) •
    localizedVolumeContractionEquiv (S := Γ(threefold φ,V)) (polynomial φ i) (hg i)
      (normalSubmonoid φ i T) v = _
  rw [CycleQ2NativeHypersurfaceContraction.localizedVolumeContractionEquiv_apply]
  have hmap : IsScalarTower.toAlgHom K (Hyp (polynomial φ i)) Γ(threefold φ,V) =
      sectionMap φ i V hi := by
    ext a
    rfl
  rw [hmap]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    orientedVolume, CycleQ2NativeHypersurfaceContraction.contract_apply, map_smul]

/-- The actual positive normal-kernel section produces the ordinary two-form
by its original cotangent functional and the original oriented residue. -/
def toTwo : Γ(normalKernel φ,V) →ₗ[Γ(threefold φ,V)]
    (⋀[Γ(threefold φ,V)]^2 (Form φ V)) :=
  (orientedContractionEquiv φ hg i V hi T hT).toLinearMap.comp
    (cotangentDualLinear φ i V hi T hT)

theorem toTwo_apply (v : Γ(normalKernel φ,V)) :
    toTwo φ hg i V hi T hT v =
      CycleQ2LiteralThreefoldResidueContraction.interior 2
        (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
        (orientedVolume φ hg i V hi) :=
  orientedContractionEquiv_apply φ hg i V hi T hT _

/-- Both the ordinary cotangent functional and the oriented residue are
independent of anchor, so their contraction is the same actual two-form. -/
theorem toTwo_change (j : Fin 4) (hj : V ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j V hj; IsLocalization U Γ(threefold φ,V))
    (v : Γ(normalKernel φ,V)) :
    toTwo φ hg i V hi T hT v = toTwo φ hg j V hj U hU v := by
  rw [toTwo_apply, toTwo_apply,
    CycleQ2NativePositiveCotangentDual.toCotangentDual_change
      φ i V hi T hT j hj U hU v,
    orientedVolume_change φ hg i j V hi hj]

theorem toTwo_surjective : Function.Surjective (toTwo φ hg i V hi T hT) :=
  (orientedContractionEquiv φ hg i V hi T hT).surjective.comp
    (CycleQ2NativePositiveCotangentDual.toCotangentDual_surjective φ i V hi T hT)

/-- The full kernel on the actual face is precisely the original radial
image, after contracting with the actual ordinary residue. -/
theorem toTwo_exact : Function.Exact ((radialToKernel φ).app V) (toTwo φ hg i V hi T hT) := by
  intro v
  have he := CycleQ2NativePositiveCotangentDual.normalDual_exact φ i V hi T hT v
  constructor
  · intro hv
    apply he.mp
    apply (orientedContractionEquiv φ hg i V hi T hT).injective
    exact hv.trans (map_zero _).symm
  · intro hv
    change orientedContractionEquiv φ hg i V hi T hT (cotangentDualLinear φ i V hi T hT v) = 0
    rw [he.mpr hv, map_zero]

/-- The actual two-form map commutes with ordinary differential restriction
on every genuine pair of localized chart subopens. -/
theorem toTwo_restrict {W : (threefold φ).Opens} (hW : W ≤ V)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hU : letI := chartAlgebra φ i W (hW.trans hi); IsLocalization U Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 2
        (toTwo φ hg i V hi T hT v) =
      toTwo φ hg i W (hW.trans hi) U hU
        (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v) := by
  rw [toTwo_apply, toTwo_apply, ← orientedVolume_restrict φ hg i hi hW]
  exact (CycleQ2LiteralThreefoldResidueContraction.interior_natural
    (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).toRingHom
    (CycleQ2ExactFrameThreeDeRham.onePullback
      (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW))
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i W (hW.trans hi) U hU
      (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v))
    (fun ω => CycleQ2NativePositiveCotangentDual.toCotangentDual_restrict
      φ i V hi T hT hW U hU v ω) 2 (orientedVolume φ hg i V hi)).symm

/-- An actual face restriction may change its chosen coordinate anchor,
as happens when the first vertex is deleted in the ordered Čech complex.
Only the original source and target localization certificates are used. -/
theorem toTwo_restrict_change {W : (threefold φ).Opens} (hW : W ≤ V)
    (j : Fin 4) (hj : W ≤ coordinateOpen φ j)
    (U : Submonoid (CycleQ2HodgeEuler.chart φ j))
    (hU : letI := chartAlgebra φ j W hj; IsLocalization U Γ(threefold φ,W))
    (v : Γ(normalKernel φ,V)) :
    exteriorPullback (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) 2
        (toTwo φ hg i V hi T hT v) =
      toTwo φ hg j W hj U hU
        (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v) := by
  have hdual (ω : Form φ V) :
      CycleQ2NativePositiveCotangentDual.toCotangentDual φ j W hj U hU
          (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v)
          (CycleQ2ExactFrameThreeDeRham.onePullback
            (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW) ω) =
        (threefold φ).presheaf.map (homOfLE hW).op
          (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v ω) := by
    obtain ⟨a, rfl⟩ :=
      CycleQ2NativeRelativeConormalExact.nativeForm_surjective φ i V hi T hT ω
    rw [CycleQ2NativeRelativeCotangentFrames.nativeForm_restrict,
      CycleQ2NativeRelativeCotangentFrames.nativeForm_change
        φ i j W (hW.trans hi) hj,
      CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm,
      CycleQ2NativePositiveCotangentDual.toCotangentDual_nativeForm,
      CycleQ2NativePositiveCotangentDual.pair_change φ j i W hj (hW.trans hi)]
    exact CycleQ2NativePositiveCotangentDual.pair_restrict φ i hi hW v a
  rw [toTwo_apply, toTwo_apply,
    ← orientedVolume_change φ hg i j W (hW.trans hi) hj,
    ← orientedVolume_restrict φ hg i hi hW]
  exact (CycleQ2LiteralThreefoldResidueContraction.interior_natural
    (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW).toRingHom
    (CycleQ2ExactFrameThreeDeRham.onePullback
      (CycleQ2RelativeAffineOverlap.restrict (toBase φ) hW))
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ i V hi T hT v)
    (CycleQ2NativePositiveCotangentDual.toCotangentDual φ j W hj U hU
      (CycleQ2SeedSectionSheafLocal.moduleRes (normalKernel φ) hW v))
    hdual 2 (orientedVolume φ hg i V hi)).symm

end CycleQ2NativeCanonicalContractionFaces

#print axioms CycleQ2NativeCanonicalContractionFaces.normal_isLocalization
#print axioms CycleQ2NativeCanonicalContractionFaces.orientedContractionEquiv
#print axioms CycleQ2NativeCanonicalContractionFaces.orientedVolume_change
#print axioms CycleQ2NativeCanonicalContractionFaces.toTwo_change
#print axioms CycleQ2NativeCanonicalContractionFaces.toTwo_surjective
#print axioms CycleQ2NativeCanonicalContractionFaces.toTwo_exact
#print axioms CycleQ2NativeCanonicalContractionFaces.toTwo_restrict
#print axioms CycleQ2NativeCanonicalContractionFaces.toTwo_restrict_change
