import Proposal.IncidencePointTrace
import Proposal.IncidenceNativeIntegration

/-!
# A spatial generator compatible with the horizontal coordinates

On the ordered fourfold intersection the three horizontal units define
the product of their logarithmic differentials. Its trace is three,
the degree of the monic projection. Indeed, the coefficient of the
normal square in the normal derivative is three. This computation
requires no choice of a sheet and works after any field extension in
characteristic zero.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient coordinateOpen)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit localizedMap localizedMap_gradient_normal)
open CycleQ2HodgeEulerChartDerivations (mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry dx)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2SeedCechLocalization (localizationToLaurent)
open CycleQ2CubicCoefficientTrace (top_normal)
open CycleQ2TorusCubicTrace (Cubic Coefficients coefficients powerBasis root
  powerBasis_apply topCoefficient residueTrace)
open CycleQ2HodgeHypersurfaceVolume (coordinate_triple)
open CycleQ2HodgeMonicFaceTrace (nativeVolume sectionTrace sectionTrace_realize_volume)
open CycleQ2HodgeCubicIntrinsicForms (realize)
open CycleQ2SharedNativeTraceLinear (Torus torusTrace V I orderedSectionTrace)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {k : Type} [Field k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

local notation "h" => monicUnit φ hm
local notation "P" => polynomial φ 0

section Localized

variable (S : Finset (Fin 3))
local notation "A" => Coefficients (R := k) S
local notation "B" => Cubic φ 0 (h) S
local notation "C" => coefficients φ 0 (h) S
local notation "β" => algebraMap (A) (B)
local notation "f" => localizedMap φ hm 0 S

theorem residue_gradient (hS : S = Finset.univ) :
    residueTrace φ 0 (h) S ((β) (reciprocal k S) * (f) (gradientEntry (P) 0)) = 3 := by
  have ht : topCoefficient φ 0 (h) S ((f) (gradientEntry (P) 0)) = 3 := by
    rw [localizedMap_gradient_normal]
    exact top_normal (powerBasis φ 0 (h) S) (root φ 0 (h) S) (powerBasis_apply φ 0 (h) S)
      ![(C) 1, 2 * (C) 2, 3]
  change (localizationToLaurent k S (topCoefficient φ 0 (h) S
    (reciprocal k S • (f) (gradientEntry (P) 0)))).coeff (fun _ => -1) = 3
  rw [map_smul, ht, smul_eq_mul]
  simpa only [map_ofNat] using constant_residue S hS (3 : Base k)

end Localized

variable [CharZero k]
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

section Generator

local notation "S" => inverted 0 Finset.univ
local notation "A" => Coefficients (R := k) (S)
local notation "B" => Cubic φ 0 (h) (S)
local notation "β" => algebraMap (A) (B)
local notation "f" => localizedMap φ hm 0 (S)

omit [CharZero k] [SmoothOfRelativeDimension 3 (toBase φ)] in
private theorem log_volume :
    regularImmersionTheta (K := k) (units φ hm (S) all_inverted) =
      ((β) (reciprocal k (S)) * (f) (gradientEntry (P) 0)) •
        nativeVolume φ hm 0 Finset.univ (hg 0) := by
  have hc := coordinate_triple (P) (hg 0) (f) 0
  rw [Fin.val_zero, pow_zero, one_mul] at hc
  rw [regularImmersionTheta_eq, inverse_units, ← smul_smul]
  simp only [units_val]
  exact congrArg (fun w : deRhamModule k (B) 3 => (β) (reciprocal k (S)) • w) hc

theorem cubic_log_trace :
    sectionTrace φ hm 0 Finset.univ (Finset.mem_univ 0) (hg 0)
      (realize φ (h) 0 Finset.univ (Finset.mem_univ 0) 3
        (regularImmersionTheta (K := k) (units φ hm (S) all_inverted))) = 3 := by
  rw [log_volume φ hm hg, sectionTrace_realize_volume]
  exact residue_gradient φ hm (S) all_inverted

local notation "g" => sectionMapSec φ (Torus φ) (Finset.inf_le (Finset.mem_univ 0))

theorem torus_log_trace (u : Fin 3 → (Sec (toBase φ) (Torus φ))ˣ)
    (hu : ∀ i, (u i).val = (g) (mk (P) (MvPolynomial.X i.succ))) :
    torusTrace φ hg hm (regularImmersionTheta (K := k) u) = 3 := by
  have he (i : Fin 3) : (u i).val = toTorus φ hm (units φ hm (S) all_inverted i).val := by
    rw [units_val, baseCoordinate, toTorus_localizedMap, hu]
  have ht := torusTrace_symbol φ hm hg 1 _ u he
  rw [map_one, one_smul, one_smul] at ht
  exact ht.trans (cubic_log_trace φ hm hg)

private theorem log_trace_of_eq (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ 0)
    (h' : Torus φ ≤ W) (he : W = Torus φ) (u : Fin 3 → (Sec (toBase φ) W)ˣ)
    (hu : ∀ i, (u i).val = sectionMapSec φ W hW (mk (P) (MvPolynomial.X i.succ))) :
    torusTrace φ hg hm (deRhamSecRes (toBase φ) h' 3 (regularImmersionTheta (K := k) u)) = 3 := by
  subst W
  rw [deRhamSecRes_id, LinearMap.id_apply]
  exact torus_log_trace φ hm hg u hu

local notation "W" => FinAffineCover.inter (V φ hm) (I φ hm)
local notation "g₀" => sectionMapSec φ (W)
  (opensInter_le (FinAffineCover.open_ (V φ hm)) (I φ hm) 0)

/-- The ordered horizontal logarithmic symbol has trace three. -/
theorem ordered_log_trace (u : Fin 3 → (Sec (toBase φ) (W))ˣ)
    (hu : ∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ))) :
    orderedSectionTrace φ hg hm (regularImmersionTheta (K := k) u) = 3 := by
  have h₁ : Torus φ ≤ (W) := CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  have h₂ : (W) ≤ Torus φ :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  exact log_trace_of_eq φ hm hg (W) (opensInter_le (V φ hm).open_ (I φ hm) 0)
    h₁ (le_antisymm h₂ h₁) u hu

theorem exists_horizontal_units :
    ∃ u : Fin 3 → (Sec (toBase φ) (W))ˣ,
      ∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ)) := by
  have aux (O : (threefold φ).Opens) (ho : O ≤ coordinateOpen φ 0) (he : O = Torus φ) :
      ∃ u : Fin 3 → (Sec (toBase φ) O)ˣ,
        ∀ i, (u i).val = sectionMapSec φ O ho (mk (P) (MvPolynomial.X i.succ)) := by
    subst O
    refine ⟨fun i => Units.map (toTorus φ hm).toAlgHom.toMonoidHom (units φ hm (S) all_inverted i), ?_⟩
    intro i
    change toTorus φ hm (units φ hm (S) all_inverted i).val = _
    rw [units_val, baseCoordinate, toTorus_localizedMap]
  have h₁ : Torus φ ≤ (W) := CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  have h₂ : (W) ≤ Torus φ :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  exact aux (W) (opensInter_le (V φ hm).open_ (I φ hm) 0) (le_antisymm h₂ h₁)

/-- A closed spatial three-form row with the specified logarithmic value
on the ordered quadruple, normalized by the degree of the projection. -/
theorem exists_log_generator :
    ∃ u : Fin 3 → (Sec (toBase φ) (W))ˣ,
      (∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ))) ∧
      ∃ z : cechObj (toBase φ) (V φ hm).open_ 3 3,
        cechDiff (toBase φ) (V φ hm).open_ 3 3 z = 0 ∧
        z (I φ hm) = regularImmersionTheta (K := k) u ∧
        orderedSectionTrace φ hg hm (z (I φ hm)) = 3 := by
  obtain ⟨u, hu⟩ := exists_horizontal_units φ hm
  obtain ⟨z, hz, he⟩ := exists_last_cocycle (sY := toBase φ) (V φ hm) (I φ hm) Function.bijective_id
    (regularImmersionTheta (K := k) u)
  exact ⟨u, hu, z, hz, he, he.symm ▸ ordered_log_trace φ hm hg u hu⟩

end Generator

section ScalarExtension

open CategoryTheory
open CycleQ2RelativeRowSpecialization (changeForms onRow)
open CycleQ2RelativeCoefficientQuotient (section_scalars)
open CycleQ2MarkedRelativeResidue.OverRing (relative)
open CycleQ2NativeActualVolumeAction (sectionMapSec_coordinate homogeneousIndex)
open CycleQ2HodgeTwistCoefficientChange (morphism morphism_preimage_coordinate)
open CycleQ2GenericHodgeModel (morphism_overBase)

private theorem relative_theta {R L A : Type} [CommRing R] [CommRing L] [CommRing A]
    [Algebra R L] [Algebra R A] [Algebra L A] [IsScalarTower R L A]
    {n : ℕ} (u : Fin n → Aˣ) :
    relative R L n (regularImmersionTheta (K := R) u) = regularImmersionTheta (K := L) u := by
  rw [relative, regularImmersionTheta, regularImmersionTheta, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti A n)
  funext i
  simp only [Function.comp_apply, regularImmersionDLog, map_smul, KaehlerDifferential.map_D,
    Algebra.algebraMap_self_apply]

/-- Changing the coefficient ring preserves logarithmic symbols. -/
theorem changeForms_theta {R L : Type} [CommRing R] [CommRing L] (a : R →+* L)
    {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of L)) (O : X.Opens)
    {n : ℕ} (u : Fin n → (Sec s O)ˣ) :
    changeForms a s O n
      (regularImmersionTheta (A := Sec (s ≫ Spec.map (CommRingCat.ofHom a)) O) (K := R) u) =
        regularImmersionTheta (K := L) u := by
  let : Algebra R L := a.toAlgebra
  let : Algebra R (Sec s O) := Sec.algebra (s ≫ Spec.map (CommRingCat.ofHom a)) O
  let : IsScalarTower R L (Sec s O) := IsScalarTower.of_algebraMap_eq' (section_scalars a s O)
  exact relative_theta (R := R) (L := L) u

variable {E : Type} [Field E] [CharZero E] [Algebra k E]

local notation "W" => FinAffineCover.inter (V φ hm) (I φ hm)
local notation "g₀" => sectionMapSec φ (W)
  (opensInter_le (FinAffineCover.open_ (V φ hm)) (I φ hm) 0)
local notation "ρ" => algebraMap k E
local notation "φE" => RingHom.comp (algebraMap k E) φ
local notation "π" => morphism φ (ρ)

variable (hmE : ((algebraMap k E).comp φ) vertexCoefficient = 1)
  (hgE : ∀ i : Fin 4,
    Ideal.span (Set.range (gradientEntry (polynomial ((algebraMap k E).comp φ) i))) = ⊤)
  [smE : SmoothOfRelativeDimension 3 (toBase ((algebraMap k E).comp φ))]

local notation "WE" => FinAffineCover.inter (@V E _ _ (φE) smE hmE) (@I E _ _ (φE) smE hmE)
local notation "gE" => sectionMapSec (φE) (WE)
  (opensInter_le (FinAffineCover.open_ (@V E _ _ (φE) smE hmE)) (@I E _ _ (φE) smE hmE) 0)
local notation "hπ" => morphism_overBase (S := E) φ

theorem horizontal_corner_le : (WE) ≤ (π) ⁻¹ᵁ (W) :=
  CycleQ2RelativeHodgePullback.inter_le (coordinateOpen (φE)) (coordinateOpen φ) id
    (fun i => (morphism_preimage_coordinate φ (ρ) i).ge) (id : Fin 4 → Fin 4)

/-- The three pulled horizontal units are precisely the new horizontal
coordinates, even when the normal polynomial changes coefficients. -/
theorem horizontal_change (hle : (WE) ≤ (π) ⁻¹ᵁ (W))
    (u : Fin 3 → (Sec (toBase φ) (W))ˣ)
    (hu : ∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ))) (i : Fin 3) :
    secPullback (hπ) hle (u i).val =
      (gE) (mk (polynomial (φE) 0) (MvPolynomial.X i.succ)) := by
  have h₀ : (W) ≤ coordinateOpen φ 0 := opensInter_le (V φ hm).open_ (I φ hm) 0
  have h₁ : (WE) ≤ coordinateOpen (φE) 0 :=
    opensInter_le (@V E _ _ (φE) smE hmE).open_ (@I E _ _ (φE) smE hmE) 0
  have hx := (hu i).trans (sectionMapSec_coordinate φ (W) h₀ i.succ)
  refine (congrArg (secPullback (hπ) hle) hx).trans ?_
  refine Eq.trans ?_ (sectionMapSec_coordinate (φE) (WE) h₁ i.succ).symm
  exact CycleQ2IncidenceTimeTrace.pull_coordinate φ (ρ) 0 (W) (WE) h₀ h₁ hle
    (homogeneousIndex i.succ)

/-- Trace three on the new ordered corner for the actual image of the
original logarithmic symbol. -/
theorem ordered_log_trace_change (hle : (WE) ≤ (π) ⁻¹ᵁ (W))
    (u : Fin 3 → (Sec (toBase φ) (W))ˣ)
    (hu : ∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ))) :
    @orderedSectionTrace E _ _ (φE) hgE smE hmE
      (changeForms (ρ) (toBase (φE)) (WE) 3
        (deRhamMap (secPullback (hπ) hle) 3 (regularImmersionTheta (K := k) u))) = 3 := by
  let u' : Fin 3 → (Sec (toBase (φE)) (WE))ˣ :=
    fun i => Units.map (secPullback (hπ) hle).toMonoidHom (u i)
  rw [regularImmersionTheta_map]
  exact (congrArg (@orderedSectionTrace E _ _ (φE) hgE smE hmE)
    (changeForms_theta (ρ) (toBase (φE)) (WE) u')).trans
    (@ordered_log_trace E _ (φE) hmE _ hgE smE u' (horizontal_change φ hm hmE hle u hu))

/-- The coefficient extension of a row with the prescribed ordered value
has the same degree on the new coordinate cover. -/
theorem log_generator_onRow (u : Fin 3 → (Sec (toBase φ) (W))ˣ)
    (hu : ∀ i, (u i).val = (g₀) (mk (P) (MvPolynomial.X i.succ)))
    (z : cechObj (toBase φ) (V φ hm).open_ 3 3) (he : z (I φ hm) = regularImmersionTheta (K := k) u) :
    @orderedSectionTrace E _ _ (φE) hgE smE hmE
      (onRow (ρ) (toBase (φE)) (toBase φ) (hπ) (@V E _ _ (φE) smE hmE).open_ (V φ hm).open_ id
        (fun i => (morphism_preimage_coordinate φ (ρ) i).ge) 3 3 z (@I E _ _ (φE) smE hmE)) = 3 := by
  let hle := horizontal_corner_le φ hm hmE
  change @orderedSectionTrace E _ _ (φE) hgE smE hmE
    (changeForms (ρ) (toBase (φE)) (WE) 3
    (deRhamMap (secPullback (hπ) hle) 3 (z (I φ hm)))) = 3
  rw [he]
  exact ordered_log_trace_change φ hm hmE hgE hle u hu

end ScalarExtension

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.ordered_log_trace
#print axioms CycleQ2IncidencePointTrace.exists_log_generator
#print axioms CycleQ2IncidencePointTrace.log_generator_onRow
