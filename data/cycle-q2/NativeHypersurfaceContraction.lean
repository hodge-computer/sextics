import Proposal.GeometricHodgeCotangentChartPresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Proposal.GenericHypersurfaceVolume
import Proposal.GenericProjectiveExteriorBaseChange
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Volume contraction on a smooth affine hypersurface

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The actual hypersurface cotangent is a finite projective module

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original cotangent presentation has the single actual gradient relation.
A Bézout row for that gradient gives an explicit splitting of its quotient
map. Thus projectivity follows over the whole hypersurface, with no chosen
free basis for its cotangent module and no smoothness comparison premise.
-/

noncomputable section

namespace CycleQ2NativeHypersurfaceCotangentProjective

open Module
open scoped KaehlerDifferential
open CycleQ2HodgeEulerChartDerivations (Poly Hyp)
open CycleQ2HodgeCotangentChartPresentation
  (Tuple Presented gradientVector relation coordinateMap coordinateMap_surjective cotangentEquiv)

variable {K : Type} [CommRing K] (q : Poly K)
  (hg : Ideal.span (Set.range (gradientVector q)) = ⊤)

include hg in
private theorem bezout : ∃ c : Fin 4 → Hyp q, ∑ j, c j * gradientVector q j = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hg)

private def coefficient : Fin 4 → Hyp q := Classical.choose (bezout q hg)

private theorem coefficient_identity :
    ∑ j, coefficient q hg j * gradientVector q j = 1 :=
  Classical.choose_spec (bezout q hg)

private def row : Tuple q →ₗ[Hyp q] Hyp q :=
  ∑ j : Fin 4, coefficient q hg j • LinearMap.proj j

private theorem row_apply (v : Tuple q) :
    row q hg v = ∑ j, coefficient q hg j * v j := by
  simp [row]

private theorem row_gradient : row q hg (gradientVector q) = 1 := by
  rw [row_apply, coefficient_identity]

private def correction : Tuple q →ₗ[Hyp q] Tuple q :=
  LinearMap.id -
    (LinearMap.toSpanSingleton (Hyp q) (Tuple q) (gradientVector q)).comp (row q hg)

private theorem correction_apply (v : Tuple q) :
    correction q hg v = v - row q hg v • gradientVector q := rfl

private theorem correction_relation : relation q ≤ (correction q hg).ker := by
  rintro v ⟨a, rfl⟩
  change correction q hg (a • gradientVector q) = 0
  rw [correction_apply, map_smul, row_gradient, smul_eq_mul, mul_one, sub_self]

/-- A literal splitting of the published gradient quotient map. -/
def quotientSplitting : Presented q →ₗ[Hyp q] Tuple q :=
  (relation q).liftQ (correction q hg) (correction_relation q hg)

theorem quotientSplitting_rightInverse :
    (relation q).mkQ.comp (quotientSplitting q hg) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := (relation q).mkQ_surjective u
  change (relation q).mkQ (correction q hg v) = (relation q).mkQ v
  rw [correction_apply, map_sub]
  have hz : (relation q).mkQ (row q hg v • gradientVector q) = 0 :=
    (Submodule.Quotient.mk_eq_zero (relation q)).mpr ⟨row q hg v, rfl⟩
  rw [hz, sub_zero]

include hg in
theorem presented_projective : Module.Projective (Hyp q) (Presented q) :=
  Module.Projective.of_split (quotientSplitting q hg) (relation q).mkQ
    (quotientSplitting_rightInverse q hg)

/-- The original coordinate differentials generate the original Kähler
module, hence it is finite even before using the gradient-unit certificate. -/
theorem cotangent_finite : Module.Finite (Hyp q) Ω[Hyp q⁄K] :=
  Module.Finite.of_surjective (coordinateMap q) (coordinateMap_surjective q)

include hg in
/-- Projectivity is transported through the original proved cotangent
presentation, not through a replacement differential module. -/
theorem cotangent_projective : Module.Projective (Hyp q) Ω[Hyp q⁄K] := by
  let := presented_projective q hg
  exact Module.Projective.of_equiv (cotangentEquiv q)

end CycleQ2NativeHypersurfaceCotangentProjective

end

/-!
## Contraction on the whole ordinary affine hypersurface

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The published residue and the published gradient-patch bases are retained.
The map below contracts the actual ordinary one-form dual with that residue.
Localizing the dual uses finite presentation, not a nonexistent global free
basis of the cotangent module. The four genuine gradient localizations prove
that this map is bijective on the whole hypersurface. The same conclusion is
then transported to any actual localization of its coordinate ring.
-/

noncomputable section

namespace CycleQ2NativeHypersurfaceContraction

open Module
open scoped KaehlerDifferential
open CycleQ2LiteralThreefoldResidueContraction (interior interior_add interior_natural)
open CycleQ2ExactFrameThreeDeRham (onePullback exteriorPullback)
open CycleQ2ProjectiveExteriorBaseChange (raw raw_wedge)
open CycleQ2GeometricExteriorSheaf (exteriorMap_wedge)

attribute [local instance] Module.finitePresentation_of_projective

section Interior

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem interior_smul (n : ℕ) (a : R) (v : M →ₗ[R] R) :
    interior n (a • v) = a • interior n v := by
  have he : (a • v).smulRight (exteriorPower.ιMulti R n (M := M)) =
      a • v.smulRight (exteriorPower.ιMulti R n (M := M)) := by
    ext x w
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_apply, smul_smul, smul_eq_mul]
  unfold CycleQ2LiteralThreefoldResidueContraction.interior
  rw [he, AlternatingMap.alternatizeUncurryFin_smul, map_smul]

/-- Contraction is linear in the covector, with its original positive first
slot sign. -/
def contract (ω : ⋀[R]^3 M) : (M →ₗ[R] R) →ₗ[R] (⋀[R]^2 M) where
  toFun v := interior 2 v ω
  map_add' v w := LinearMap.congr_fun (interior_add 2 v w) ω
  map_smul' a v := LinearMap.congr_fun (interior_smul 2 a v) ω

theorem contract_apply (ω : ⋀[R]^3 M) (v : M →ₗ[R] R) :
    contract ω v = interior 2 v ω := rfl

theorem contract_smul (a : R) (ω : ⋀[R]^3 M) (v : M →ₗ[R] R) :
    contract (a • ω) v = a • contract ω v :=
  (interior 2 v).map_smul a ω

end Interior

section Localization

variable {K A S : Type} [CommRing K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S]
  (T : Submonoid A) [IsLocalization T S]

/-- This is the usual localization of the actual cotangent dual. -/
def dualLocalization : (Ω[A⁄K] →ₗ[A] A) →ₗ[A] (Ω[S⁄K] →ₗ[S] S) :=
  IsLocalizedModule.mapExtendScalars T (KaehlerDifferential.map K K A S)
    (Algebra.linearMap A S) S

theorem dualLocalization_apply (v : Ω[A⁄K] →ₗ[A] A) (ω : Ω[A⁄K]) :
    dualLocalization (K := K) (S := S) T v
      (KaehlerDifferential.map K K A S ω) = algebraMap A S (v ω) := by
  change IsLocalizedModule.map T (KaehlerDifferential.map K K A S)
      (Algebra.linearMap A S) v (KaehlerDifferential.map K K A S ω) = _
  exact IsLocalizedModule.map_apply T (KaehlerDifferential.map K K A S)
    (Algebra.linearMap A S) v ω

instance dualLocalization_isLocalized [Module.FinitePresentation A Ω[A⁄K]] :
    IsLocalizedModule T (dualLocalization (K := K) (S := S) T) := by
  unfold dualLocalization
  infer_instance

/-- The ordinary exterior localization map, with the unchanged scalar
action and the unchanged Kähler localization. -/
def formLocalization (n : ℕ) : (⋀[A]^n Ω[A⁄K]) →ₗ[A] (⋀[S]^n Ω[S⁄K]) :=
  raw (S := S) n (KaehlerDifferential.map K K A S)

theorem formLocalization_eq_pullback (n : ℕ) (ω : ⋀[A]^n Ω[A⁄K]) :
    formLocalization (K := K) (S := S) n ω =
      exteriorPullback (IsScalarTower.toAlgHom K A S) n ω := by
  have he : formLocalization (K := K) (S := S) n =
      { toFun := exteriorPullback (IsScalarTower.toAlgHom K A S) n
        map_add' := (exteriorPullback (IsScalarTower.toAlgHom K A S) n).map_add
        map_smul' := fun a w =>
          ((exteriorPullback (IsScalarTower.toAlgHom K A S) n).map_smulₛₗ a w).trans
            (IsScalarTower.algebraMap_smul S a _) } := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change raw (S := S) n _ (exteriorPower.ιMulti A n v) =
      exteriorPullback (IsScalarTower.toAlgHom K A S) n (exteriorPower.ιMulti A n v)
    rw [raw_wedge, exteriorPullback, exteriorMap_wedge]
    apply congrArg (exteriorPower.ιMulti S n)
    funext i
    exact (CycleQ2CotangentLocalizationTower.pullback_algebraMap (v i)).symm
  exact LinearMap.congr_fun he ω

instance formLocalization_isLocalized (n : ℕ)
    [Module.Finite A Ω[A⁄K]] [Module.Projective A Ω[A⁄K]] :
    IsLocalizedModule T (formLocalization (K := K) (S := S) n) := by
  apply (isLocalizedModule_iff_isBaseChange T S _).mpr
  exact CycleQ2ProjectiveExteriorBaseChange.isBaseChange n
    (IsLocalizedModule.isBaseChange T S (KaehlerDifferential.map K K A S))

theorem contract_localization (ω : ⋀[A]^3 Ω[A⁄K]) (v : Ω[A⁄K] →ₗ[A] A) :
    contract (exteriorPullback (IsScalarTower.toAlgHom K A S) 3 ω)
        (dualLocalization (K := K) (S := S) T v) =
      formLocalization (K := K) (S := S) 2 (contract ω v) := by
  rw [formLocalization_eq_pullback]
  apply interior_natural (IsScalarTower.toAlgHom K A S).toRingHom
    (onePullback (IsScalarTower.toAlgHom K A S)) v
    (dualLocalization (K := K) (S := S) T v)
  intro x
  rw [CycleQ2CotangentLocalizationTower.pullback_algebraMap]
  exact dualLocalization_apply T v x

/-- The actual contraction on localized forms is the localization of the
actual contraction on the original affine coordinate ring. -/
theorem localized_map_contract (ω : ⋀[A]^3 Ω[A⁄K])
    [Module.Finite A Ω[A⁄K]] [Module.Projective A Ω[A⁄K]] :
    IsLocalizedModule.map T (dualLocalization (K := K) (S := S) T)
      (formLocalization (K := K) (S := S) 2) (contract ω) =
      (contract (exteriorPullback (IsScalarTower.toAlgHom K A S) 3 ω)).restrictScalars A := by
  let : Module.FinitePresentation A Ω[A⁄K] :=
    Module.finitePresentation_of_projective A Ω[A⁄K]
  apply IsLocalizedModule.ext T (dualLocalization (K := K) (S := S) T)
    (IsLocalizedModule.map_units (formLocalization (K := K) (S := S) 2))
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
  exact (contract_localization T ω v).symm

end Localization

section Hypersurface

open CycleQ2HodgeEulerChartDerivations (Poly Hyp)
open CycleQ2HodgeEulerContractionCharts (gradientEntry Patch patchMap basis patchUnit
  patchResidue patchResidue_eq)
open CycleQ2HodgeEulerContraction (unitContractionEquiv unitContractionEquiv_apply)
open CycleQ2HodgeHypersurfaceVolume (volume volume_on_patch)

variable {K : Type} [CommRing K] (q : Poly K)
  (hg : Ideal.span (Set.range (gradientEntry q)) = ⊤)

/-- No free basis is asserted on the full hypersurface. The four actual
gradient localizations detect bijectivity, and each uses its published
three-element basis and its published signed residue. -/
theorem contract_volume_bijective :
    Function.Bijective (contract (volume q hg)) := by
  let := CycleQ2NativeHypersurfaceCotangentProjective.cotangent_finite q
  let := CycleQ2NativeHypersurfaceCotangentProjective.cotangent_projective q hg
  let : Module.FinitePresentation (Hyp q) Ω[Hyp q⁄K] :=
    Module.finitePresentation_of_projective (Hyp q) Ω[Hyp q⁄K]
  apply bijective_of_isLocalized_span (Set.range (gradientEntry q)) hg
    (fun r => Ω[Localization.Away r.val⁄K] →ₗ[Localization.Away r.val] Localization.Away r.val)
    (fun r => dualLocalization (K := K) (S := Localization.Away r.val)
      (Submonoid.powers r.val))
    (fun r => ⋀[Localization.Away r.val]^2 Ω[Localization.Away r.val⁄K])
    (fun r => formLocalization (K := K) (S := Localization.Away r.val) 2)
    (contract (volume q hg))
  rintro ⟨r, j, rfl⟩
  rw [localized_map_contract]
  have he : contract (exteriorPullback (patchMap q j) 3 (volume q hg)) =
      (unitContractionEquiv (basis q j)
        ((patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val)).toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [volume_on_patch, patchResidue_eq, contract_apply]
    exact (unitContractionEquiv_apply (basis q j)
      ((patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val) v).symm
  change Function.Bijective
    ((contract (exteriorPullback (patchMap q j) 3 (volume q hg))).restrictScalars (Hyp q))
  rw [he]
  exact (unitContractionEquiv (basis q j)
    ((patchUnit q j)⁻¹ * (-1 : (Patch q j)ˣ)^j.val)).bijective

/-- The original regular hypersurface residue identifies its actual
ordinary cotangent dual with its actual ordinary two-forms. -/
def volumeContractionEquiv :
    (Ω[Hyp q⁄K] →ₗ[Hyp q] Hyp q) ≃ₗ[Hyp q] (⋀[Hyp q]^2 Ω[Hyp q⁄K]) :=
  LinearEquiv.ofBijective (contract (volume q hg)) (contract_volume_bijective q hg)

theorem volumeContractionEquiv_apply (v : Ω[Hyp q⁄K] →ₗ[Hyp q] Hyp q) :
    volumeContractionEquiv q hg v = interior 2 v (volume q hg) := rfl

variable {S : Type} [CommRing S] [Algebra K S] [Algebra (Hyp q) S]
  [IsScalarTower K (Hyp q) S] (T : Submonoid (Hyp q)) [IsLocalization T S]

include T in
theorem localized_contract_volume_bijective :
    Function.Bijective
      (contract (exteriorPullback (IsScalarTower.toAlgHom K (Hyp q) S) 3 (volume q hg))) := by
  let := CycleQ2NativeHypersurfaceCotangentProjective.cotangent_finite q
  let := CycleQ2NativeHypersurfaceCotangentProjective.cotangent_projective q hg
  let : Module.FinitePresentation (Hyp q) Ω[Hyp q⁄K] :=
    Module.finitePresentation_of_projective (Hyp q) Ω[Hyp q⁄K]
  have hm := localized_map_contract (K := K) (S := S) T (volume q hg)
  have hi := IsLocalizedModule.map_injective T
    (dualLocalization (K := K) (S := S) T)
    (formLocalization (K := K) (S := S) 2)
    (contract (volume q hg)) (contract_volume_bijective q hg).injective
  have hs := IsLocalizedModule.map_surjective T
    (dualLocalization (K := K) (S := S) T)
    (formLocalization (K := K) (S := S) 2)
    (contract (volume q hg)) (contract_volume_bijective q hg).surjective
  rw [hm] at hi hs
  exact ⟨hi, hs⟩

/-- In particular, every original coordinate intersection has this same
contraction equivalence once its actual principal localization is supplied. -/
def localizedVolumeContractionEquiv :
    (Ω[S⁄K] →ₗ[S] S) ≃ₗ[S] (⋀[S]^2 Ω[S⁄K]) :=
  LinearEquiv.ofBijective
    (contract (exteriorPullback (IsScalarTower.toAlgHom K (Hyp q) S) 3 (volume q hg)))
    (localized_contract_volume_bijective q hg T)

theorem localizedVolumeContractionEquiv_apply (v : Ω[S⁄K] →ₗ[S] S) :
    localizedVolumeContractionEquiv (S := S) q hg T v =
      interior 2 v (exteriorPullback (IsScalarTower.toAlgHom K (Hyp q) S) 3 (volume q hg)) := rfl

end Hypersurface
end CycleQ2NativeHypersurfaceContraction

end
