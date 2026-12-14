import Proposal.IncidencePointTrace
import Proposal.IncidenceNativeIntegration
import Proposal.IncidenceCupHyperplaneSelected
import Proposal.MonicTopTrace
import Proposal.IncidenceCupTimeWedgeKernel

/-!
# The degree of a sum of point residues after wedging with the time differential

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## A spatial generator compatible with the horizontal coordinates

On the ordered fourfold intersection the three horizontal units define
the product of their logarithmic differentials. Its trace is three,
the degree of the monic projection. Indeed, the coefficient of the
normal square in the normal derivative is three. This computation
requires no choice of a sheet and works after any field extension in
characteristic zero.
-/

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

/-!
## Computing the spatial coherent class from its degree

The ordered trace detects a coherent class even after changing covers.
In particular, a finite sum of simple point classes is a prescribed
multiple of any class of ordered trace three. The equality is in
coherent cohomology before taking the wedge with the time form.
-/

noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)

variable {k : Type} [Field k]

private theorem rowH_surjective {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    (U : FinAffineCover X) (x : H_cech s U 3 3) :
    ∃ (w : cechObj s U.open_ 3 3) (hw : cechDiff s U.open_ 3 3 w = 0), rowH s U w hw = x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact ⟨x.val, x.property, rfl⟩

section General

variable [CharZero k] {X : Scheme.{0}} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of k))
  (T U : FinAffineCover X) (ρ : Refinement T U) (β : Fin 4 → Fin T.m)
  (hβ : Function.Bijective β) (τ : deRhamSec s (T.inter β) 3 →ₗ[k] k)
  (hf : ∀ a, τ a = 0 →
    ∃ t : ∀ j : Fin 4, deRhamSec s (T.inter (β ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes s (opensInter_le_face T.open_ β j) 3 (t j)) = a)
  (F : H_cech s U 3 3 →ₗ[k] k)
  (hF : ∀ (z : cechObj s T.open_ 3 3) (hz : cechDiff s T.open_ 3 3 z = 0),
    F (ρ.mapH (sX := s) 3 3 (rowH s T z hz)) = τ (z β))

include hβ hf hF in
private theorem trace_injective : Function.Injective F := by
  intro x y he
  obtain ⟨x', rfl⟩ := (ρ.formEquiv s 3 3).surjective x
  obtain ⟨y', rfl⟩ := (ρ.formEquiv s 3 3).surjective y
  obtain ⟨w, hw, rfl⟩ := rowH_surjective s T x'
  obtain ⟨v, hv, rfl⟩ := rowH_surjective s T y'
  have ht : τ (w β - v β) = 0 := by
    rw [map_sub, ← hF w hw, ← hF v hv]
    exact sub_eq_zero.mpr he
  obtain ⟨t, ht'⟩ := hf _ ht
  exact congrArg (ρ.formEquiv s 3 3) (class_eq_of_faces s T β hβ w v hw hv t ht'.symm)

omit [CharZero k] [X.IsSeparated] in
include hF in
private theorem degree_boundary (hi : Function.Injective F)
    (z : cechObj s U.open_ 3 3) (hz : cechDiff s U.open_ 3 3 z = 0)
    (w : cechObj s T.open_ 3 3) (hw : cechDiff s T.open_ 3 3 w = 0)
    (ht : τ (w β) = 3) (m : ℕ) (he : F (rowH s U z hz) = (m : k)) :
    ∃ b : cechObj s U.open_ 3 2, cechDiff s U.open_ 3 2 b =
      (3 : ℕ) • z - m • ρ.cochainMap 3 3 w := by
  let C := cechFormComplex s U 3
  have hz' : cechDiff s U.open_ 3 3 ((3 : ℕ) • z) = 0 := by
    rw [map_nsmul, hz, smul_zero]
  have hw' : cechDiff s U.open_ 3 3 (m • ρ.cochainMap 3 3 w) = 0 := by
    rw [map_nsmul, Refinement.cochainMap_diff, hw, map_zero, smul_zero]
  have e : (3 : ℕ) • rowH s U z hz = m • ρ.mapH (sX := s) 3 3 (rowH s T w hw) := by
    apply hi
    rw [map_nsmul, map_nsmul, hF, ht, he, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_ofNat, mul_comm]
  exact (C.mem_boundaries_succ_iff 2 _).mp ((C.mkH_eq_mkH_iff 3 _ _ hz' hw').mp e)

open CycleQ2IncidencePointSupport

omit [CharZero k] in
/-- Compare local residues on independent refinements, counting each
simple point with its trace on the common refinement. -/
theorem degree_of_local_residues {ι : Type} (J : Finset ι)
    (B : Charts X) (hs : B.Separating) (R : H_cech s B.U 3 3 →ₗ[k] k)
    {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle s B 3)
    (hy : ∀ i ∈ J, R ((σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) = 1)
    (h : ∀ j, B.residueMap s 3 j z.supported =
      ∑ i ∈ J, (B.localComplex s 3 j).mkH 2
        ((σ i).localize (y i) j) ((σ i).localize_closed (y i) j)) :
    R z.ambientClass = (J.card : k) := by
  rw [z.ambientClass_eq_sum hs J σ y h, map_sum]
  exact (Finset.sum_congr rfl hy).trans (by simp)

end General

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (U : FinAffineCover (threefold φ)) (ρ : Refinement (V φ hm) U)

local notation "s" => toBase φ
local notation "T" => V φ hm

/-- The four signed faces detect equality on any common refinement. -/
theorem spatialTrace_injective : Function.Injective (spatialTrace φ hm hg U ρ) := by
  exact trace_injective (s) (T) U ρ (I φ hm) Function.bijective_id
    (orderedSectionTrace φ hg hm) (CycleQ2MonicTopTrace.ordered_faces φ hm hg)
    _ (spatialTrace_apply φ hm hg U ρ)

/-- Convert a spatial degree to an equality of coherent classes. -/
theorem eq_trace_three_multiple (z : H_cech (s) U 3 3)
    (w : cechObj (s) (T).open_ 3 3) (hw : cechDiff (s) (T).open_ 3 3 w = 0)
    (ht : orderedSectionTrace φ hg hm (w (I φ hm)) = 3) (m : ℕ)
    (he : spatialTrace φ hm hg U ρ z = (m : k)) :
    z = ((m : k) / 3) • ρ.mapH (sX := (s)) 3 3 (rowH (s) (T) w hw) := by
  apply spatialTrace_injective φ hm hg U ρ
  rw [map_smul, spatialTrace_apply, ht, he, smul_eq_mul, div_mul_cancel₀ _ (by norm_num)]

/-- An integral comparison on cochains. Clearing the fixed denominator
lets us change the coefficient field using only additive maps. -/
theorem spatial_degree_boundary
    (z : cechObj (s) U.open_ 3 3) (hz : cechDiff (s) U.open_ 3 3 z = 0)
    (w : cechObj (s) (T).open_ 3 3) (hw : cechDiff (s) (T).open_ 3 3 w = 0)
    (ht : orderedSectionTrace φ hg hm (w (I φ hm)) = 3) (m : ℕ)
    (he : spatialTrace φ hm hg U ρ (rowH (s) U z hz) = (m : k)) :
    ∃ b : cechObj (s) U.open_ 3 2, cechDiff (s) U.open_ 3 2 b =
      (3 : ℕ) • z - m • ρ.cochainMap 3 3 w := by
  exact degree_boundary (s) (T) U ρ (I φ hm) (orderedSectionTrace φ hg hm) _
    (spatialTrace_apply φ hm hg U ρ) (spatialTrace_injective φ hm hg U ρ)
    z hz w hw ht m he

end CycleQ2IncidencePointTrace
end

/-!
## Comparing the absolute time wedges over a splitting field

Compare the spatial rows over the extension, where the cut can be
tested point by point. Clear the degree three of the coordinate
projection. Wedging with the time form kills the ambiguity in lifting
a relative primitive back to an absolute one.
-/

noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow prefix_boundary)
open CycleQ2RelativeRowSpecialization (changeForms_res)
open scoped KaehlerDifferential

variable (K : Type) [Field K] {E : Type} [Field E] [Algebra K E]

section General

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of E)) (τ : E)
  (hτ : ∀ ω : Ω[E⁄K], ∃ z : E, z • KaehlerDifferential.D K E τ = ω)
  (V U : FinAffineCover X) (ρ : Refinement V U)

local notation "r" => p ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))
local notation "dτ" => timeForm K p τ ⊤
local notation "C" => changeRow K p

private theorem change_refine (w : cechObj (r) V.open_ 3 3) :
    (C) U.open_ 3 3 (ρ.cochainMap 3 3 w) =
      ρ.cochainMap 3 3 ((C) V.open_ 3 3 w) :=
  funext fun α => changeForms_res (algebraMap K E) p (ρ.inter_le α) 3 _

include hτ in
theorem time_wedge_comparison (z : cechObj (r) U.open_ 3 3)
    (w : cechObj (r) V.open_ 3 3) (m : ℕ) (b : cechObj p U.open_ 3 2)
    (hb : cechDiff p U.open_ 3 2 b =
      (3 : ℕ) • (C) U.open_ 3 3 z - m • ρ.cochainMap 3 3 ((C) V.open_ 3 3 w)) :
    ∃ c : cechObj (r) U.open_ 4 2, cechDiff (r) U.open_ 4 2 c =
      (3 : ℕ) • prefixForm (dτ) (fun _ => le_top) z -
        m • prefixForm (dτ) (fun _ => le_top) (ρ.cochainMap 3 3 w) := by
  obtain ⟨c, hc⟩ := prefix_boundary K p τ hτ U.open_
    ((3 : ℕ) • z - m • ρ.cochainMap 3 3 w) b (by
      rw [map_sub, map_nsmul, map_nsmul, change_refine, hb])
  refine ⟨c, hc.trans ?_⟩
  funext α
  let a := deRhamSecRes (r) (le_top : opensInter U.open_ α ≤ ⊤) 1 (dτ)
  let g := deRhamWedge K (Sec (r) (opensInter U.open_ α)) 1 3 a
  change g ((3 : ℕ) • z α - m • ρ.cochainMap 3 3 w α) =
    (3 : ℕ) • g (z α) - m • g (ρ.cochainMap 3 3 w α)
  rw [map_sub, map_nsmul, map_nsmul]

end General

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable [CharZero E] (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]
  (U : FinAffineCover (threefold φ)) (ρ : Refinement (V φ hm) U) (τ : E)
  (hτ : ∀ ω : Ω[E⁄K], ∃ z : E, z • KaehlerDifferential.D K E τ = ω)

local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))
local notation "T" => V φ hm
local notation "C" => changeRow K (s)
local notation "dτ" => timeForm K (s) τ ⊤

include hτ in
/-- A spatial evaluation over the extension determines the coherent
four-form up to an explicit Čech boundary over the original base. -/
theorem time_wedge_degree (z : cechObj (r) U.open_ 3 3)
    (hz : cechDiff (s) U.open_ 3 3 ((C) U.open_ 3 3 z) = 0)
    (w : cechObj (r) (T).open_ 3 3)
    (hw : cechDiff (s) (T).open_ 3 3 ((C) (T).open_ 3 3 w) = 0)
    (ht : orderedSectionTrace φ hg hm ((C) (T).open_ 3 3 w (I φ hm)) = 3)
    (m : ℕ) (he : spatialTrace φ hm hg U ρ (rowH (s) U _ hz) = (m : E)) :
    ∃ c : cechObj (r) U.open_ 4 2, cechDiff (r) U.open_ 4 2 c =
      (3 : ℕ) • prefixForm (dτ) (fun _ => le_top) z -
        m • prefixForm (dτ) (fun _ => le_top) (ρ.cochainMap 3 3 w) := by
  obtain ⟨b, hb⟩ := spatial_degree_boundary φ hm hg U ρ _ hz _ hw ht m he
  exact time_wedge_comparison K (s) τ hτ (T) U ρ z w m b hb

end CycleQ2IncidencePointTrace
end

/-!
## Point classes with the time differential first

The local residue of the coordinate connecting cocycle is the negative
of the chosen symbol. We keep this sign when comparing an absolute cup
with the spatial classes of a finite set of points.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm prefixForm_differential)
open CycleQ2IncidenceSupported.TimeKernel
open CycleQ2RelativeRowSpecialization (changeForms changeForms_res)
open scoped KaehlerDifferential

namespace CycleQ2IncidencePointSupport

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of E)) (τ : E)
    (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)
    {m : ℕ} (U : Fin m → X.Opens)

local notation "r" => s ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "C" => changeRow k s
local notation "dτ" => timeForm k s τ ⊤

/-- Wedge a spatial cochain with the time form, using any lift to
absolute three-forms. -/
def timeRow (K : Type) [Field K] [Algebra K E] {q : ℕ} (x : cechObj s U 3 q) :
    cechObj (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) U 4 q :=
  prefixForm (timeForm K s τ ⊤) (fun _ => le_top) ((changeRow_surjective K s U 3 q x).choose)

include hτ in
theorem timeRow_change {q : ℕ} (v : cechObj (r) U 3 q) :
    timeRow s τ U k ((C) U 3 q v) = prefixForm (dτ) (fun _ => le_top) v := by
  let h := changeRow_surjective k s U 3 q ((C) U 3 q v)
  funext α
  change prefixForm (dτ) (fun _ => le_top) h.choose α = _
  unfold prefixForm
  rw [timeForm_res, ← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h.choose_spec α)

include hτ in
theorem timeRow_differential {q : ℕ} (x : cechObj s U 3 q) :
    cechDiff (r) U 4 q (timeRow s τ U k x) = timeRow s τ U k (cechDiff s U 3 q x) := by
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [changeRow_differential, timeRow_change s τ hτ, timeRow_change s τ hτ,
    prefixForm_differential]

include hτ in
theorem timeRow_zero (q : ℕ) : timeRow s τ U k (q := q) 0 = 0 := by
  have h := timeRow_change s τ hτ U (0 : cechObj (r) U 3 q)
  rw [map_zero] at h
  refine h.trans ?_
  funext α
  exact map_zero _

include hτ in
theorem timeRow_res {q : ℕ} (x : cechObj s U 3 q)
    (α : Fin (q + 1) → Fin m) {P : X.Opens} (h : P ≤ opensInter U α)
    (v : deRhamSec (r) P 3)
    (hv : changeForms (algebraMap k E) s P 3 v = deRhamSecRes s h 3 (x α)) :
    deRhamSecRes (r) h 4 (timeRow s τ U k x α) =
      deRhamWedge k _ 1 3 (timeForm k s τ P) v := by
  obtain ⟨w, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [timeRow_change s τ hτ]
  unfold prefixForm
  refine (deRhamMap_wedge (secRes (r) h) 1 3 _ _).trans ?_
  rw [deRhamSecRes_comp_apply, timeForm_res, ← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub, hv]
  exact sub_eq_zero.mpr (changeForms_res (algebraMap k E) s h 3 (w α))

variable {B : Charts X}

include hτ in
theorem timeRow_restrict (x : cechObj s B.U.open_ 3 3) :
    timeRow s τ B.V k (B.restrict x) = B.restrict (timeRow s τ B.U.open_ k x) := by
  obtain ⟨v, hv⟩ := changeRow_surjective k s B.V 3 3 (B.restrict x)
  rw [← hv, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res]
  have h : opensInter B.V α ≤ opensInter B.U.open_ (B.r ∘ α) :=
    le_iInf fun i => (opensInter_le B.V α i).trans (B.le _)
  exact (timeRow_res s τ hτ _ x (B.r ∘ α) h (v α) (congrFun hv α)).symm

/-- The primitive on the complementary opens is transported together
with the ambient cochain. -/
def Cocycle.timeLift (z : Cocycle s B 3)
    (hτ : ∀ ω : Ω[E⁄k], ∃ a : E, a • KaehlerDifferential.D k E τ = ω) :
    Cocycle (r) B 4 where
  w := timeRow s τ B.U.open_ k z.w
  v := timeRow s τ B.V k z.v
  hw := by rw [timeRow_differential s τ hτ, z.hw, timeRow_zero s τ hτ]
  hv := by rw [timeRow_differential s τ hτ, z.hv, timeRow_restrict s τ hτ]

private def timeSec (K : Type) [Field K] [Algebra K E] {O : X.Opens} (z : deRhamSec s O 3) :
    deRhamSec (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) O 4 :=
  deRhamWedge K _ 1 3 (timeForm K s τ O) (changeForms_surjective K s O 3 z).choose

include hτ in
private theorem timeSec_change (O : X.Opens) (v : deRhamSec (r) O 3) :
    timeSec s τ k (changeForms (algebraMap k E) s O 3 v) =
      deRhamWedge k _ 1 3 (timeForm k s τ O) v := by
  unfold timeSec
  rw [← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub]
  exact sub_eq_zero.mpr (changeForms_surjective k s O 3 (changeForms (algebraMap k E) s O 3 v)).choose_spec

include hτ in
private theorem timeSec_sub {O : X.Opens} (x y : deRhamSec s O 3) :
    timeSec s τ k (x - y) = timeSec s τ k x - timeSec s τ k y := by
  obtain ⟨u, rfl⟩ := changeForms_surjective k s O 3 x
  obtain ⟨v, rfl⟩ := changeForms_surjective k s O 3 y
  rw [← map_sub, timeSec_change s τ hτ, timeSec_change s τ hτ, timeSec_change s τ hτ, map_sub]

include hτ in
private theorem timeRow_eval {q : ℕ} (x : cechObj s U 3 q) (α : Fin (q + 1) → Fin m) :
    timeRow s τ U k x α = timeSec s τ k (x α) := by
  obtain ⟨u, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [timeRow_change s τ hτ]
  unfold prefixForm
  rw [timeForm_res]
  exact (timeSec_change s τ hτ _ (u α)).symm

include hτ in
private theorem timeRow_value {O : X.Opens} {q : ℕ}
    (x : cechObj s U 3 q) (α : Fin (q + 1) → Label U O) :
    value (timeRow s τ U k x) α = timeSec s τ k (value x α) := by
  let h : O ≤ opensInter U (Subtype.val ∘ α) := le_iInf fun i => (α i).property
  exact timeRow_res s τ hτ U x _ h _ (changeForms_surjective k s O 3 (value x α)).choose_spec

include hτ in
/-- Inserting time commutes with the residue in every ambient chart. -/
theorem timeLift_residue (z : Cocycle s B 3) (i : Fin B.U.m) :
    B.residue (z.timeLift s τ hτ).w (z.timeLift s τ hτ).v i =
      timeRow s τ (B.pieces (B.U.open_ i)) k (B.residue z.w z.v i) := by
  funext α
  rw [timeRow_eval s τ hτ]
  unfold Cocycle.timeLift Charts.residue
  simp only [timeRow_value s τ hτ, timeSec_sub s τ hτ]

open CycleQ2IncidenceSupported.Triple (Labels)
open CycleQ2IncidencePointTrace (changeForms_theta)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

private theorem change_smul (O : X.Opens) (c : Sec s O) (v : deRhamSec (r) O 3) :
    changeForms (algebraMap k E) s O 3 ((show Sec (r) O from c) • v) =
      c • changeForms (algebraMap k E) s O 3 v := by
  let : Algebra k (Sec s O) := Sec.algebra (r) O
  let : IsScalarTower k E (Sec s O) := IsScalarTower.of_algebraMap_eq'
    (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap k E) s O)
  exact (relative k E 3 (A := Sec s O)).map_smul c v

variable {O : X.Opens} {hU : ∀ i, U i ≤ O} {t : Fin 3 → Sec s O} (ρ : Labels hU t)

/-- The unit data and the labels of a logarithmic symbol are unchanged
when it is read over the ground field. -/
def overGround (K : Type) [Field K] [Algebra K E] :
    Labels (sX := s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) hU t where
  index := ρ.index
  unit := ρ.unit
  eq := ρ.eq

include hτ in
theorem timeRow_symbol (w : Sec s O) :
    timeRow s τ U k (ρ.symbol w) =
      prefixForm (timeForm k s τ O) hU ((overGround s U ρ k).symbol w) := by
  have h : changeRow k s U 3 2 ((overGround s U ρ k).symbol w) = ρ.symbol w := by
    funext α
    let c := secRes s (CycleQ2IncidenceSupported.Triple.Labels.inter_le hU α) w
    let v := regularImmersionTheta (A := Sec (r) _) (K := k) (ρ.units α)
    exact (change_smul (k := k) s _ c v).trans (congrArg (c • ·)
      (changeForms_theta (algebraMap k E) s _ (ρ.units α)))
  rw [← h, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res, timeForm_res]

include hτ in
theorem timeRow_neg {q : ℕ} (z : cechObj s U 3 q) :
    timeRow s τ U k (-z) = -timeRow s τ U k z := by
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q z
  rw [← map_neg, timeRow_change s τ hτ, timeRow_change s τ hτ]
  funext α
  exact map_neg _ _

section Coordinate

variable (W : Fin 4 → X.Opens) (ha : ∀ i, IsAffineOpen (W i)) (hc : ⨆ i, W i = ⊤)
  (z : cechObj s (coordinatePieces W) 3 2) (hz : cechDiff s (coordinatePieces W) 3 2 z = 0)

local notation "A" => coordinateCharts W ha hc

/-- Connecting class with the zero primitive on the three other opens. -/
def coordinateClass : Cocycle s (A) 3 where
  w := Coordinate.ambient z
  hw := Coordinate.ambient_closed z hz
  v := 0
  hv := (map_zero _).trans (Coordinate.restrict_zero z hz ha hc).symm

include hτ in
theorem time_coordinate_residue :
    let y := (coordinateClass s W ha hc z hz).timeLift s τ hτ
    (A).residue y.w y.v (0 : Fin 4) = -timeRow s τ (coordinatePieces W) k z := by
  dsimp only
  rw [timeLift_residue]
  exact (congrArg (timeRow s τ (coordinatePieces W) k)
    (Coordinate.residue_zero z hz ha hc)).trans (timeRow_neg s τ hτ _ z)

end Coordinate

section Cohomology

variable (T : FinAffineCover X)
local notation "S" => cechFormComplex s T 3
local notation "A" => cechFormComplex (r) T 4

include hτ in
private theorem timeRow_add {q : ℕ} (x y : cechObj s U 3 q) :
    timeRow s τ U k (x + y) = timeRow s τ U k x + timeRow s τ U k y := by
  obtain ⟨u, rfl⟩ := changeRow_surjective k s U 3 q x
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q y
  rw [← map_add, timeRow_change s τ hτ, timeRow_change s τ hτ, timeRow_change s τ hτ]
  funext α
  exact map_add _ _ _

include hτ in
theorem timeRow_closed {q : ℕ} (x : cechObj s U 3 q) (hx : cechDiff s U 3 q x = 0) :
    cechDiff (r) U 4 q (timeRow s τ U k x) = 0 := by
  rw [timeRow_differential s τ hτ, hx, timeRow_zero s τ hτ]

include hτ in
private def timeCycles : (S).cycles 3 →+ (A).cycles 3 where
  toFun x := ⟨timeRow s τ T.open_ k x.val, timeRow_closed s τ hτ _ _ x.property⟩
  map_zero' := Subtype.ext (timeRow_zero s τ hτ _ _)
  map_add' x y := Subtype.ext (timeRow_add s τ hτ _ x.val y.val)

include hτ in
/-- On coherent cohomology the time wedge is additive across the change of fields. -/
def timeClass : H_cech s T 3 3 →+ H_cech (r) T 4 3 :=
  QuotientAddGroup.map _ _ (timeCycles s τ hτ T) (by
    intro z hz
    obtain ⟨b, hb⟩ := ((S).mem_boundaries_succ_iff 2 z.val).mp hz
    apply ((A).mem_boundaries_succ_iff 2 _).mpr
    exact ⟨timeRow s τ T.open_ k (q := 2) b, (timeRow_differential s τ hτ _ _).trans
      (congrArg (timeRow s τ T.open_ k (q := 3)) hb)⟩)

include hτ in
theorem timeRow_refinement {T' : FinAffineCover X} (ρ : Refinement T T') {q : ℕ}
    (x : cechObj s T.open_ 3 q) :
    timeRow s τ T'.open_ k (ρ.cochainMap 3 q x) =
      ρ.cochainMap 4 q (timeRow s τ T.open_ k x) := by
  obtain ⟨v, hv⟩ := changeRow_surjective k s T'.open_ 3 q (ρ.cochainMap 3 q x)
  rw [← hv, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res]
  exact (timeRow_res s τ hτ _ x (ρ.index ∘ α) (ρ.inter_le α) (v α) (congrFun hv α)).symm

include hτ in
theorem timeClass_refinement {T' : FinAffineCover X} (ρ : Refinement T T')
    (x : H_cech s T 3 3) :
    timeClass s τ hτ T' (ρ.mapH (sX := s) 3 3 x) =
      ρ.mapH (sX := (r)) 4 3 (timeClass s τ hτ T x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply congrArg (Submodule.mkQ ((cechFormComplex (r) T' 4).boundariesInCycles 3))
    exact Subtype.ext (timeRow_refinement s τ hτ T ρ (q := 3) x.val)

include hτ in
theorem timeClass_change (w : cechObj (r) T.open_ 3 3)
    (hw : cechDiff s T.open_ 3 3 ((C) T.open_ 3 3 w) = 0)
    (hw' : cechDiff (r) T.open_ 4 3 (prefixForm (dτ) (fun _ => le_top) w) = 0) :
    timeClass s τ hτ T ((S).mkH 3 _ hw) =
      (A).mkH 3 (prefixForm (dτ) (fun _ => le_top) w) hw' := by
  apply congrArg (Submodule.mkQ ((A).boundariesInCycles 3))
  exact Subtype.ext (timeRow_change s τ hτ T.open_ w)

variable [X.IsSeparated]

include hτ in
/-- The equality is tested on the punctured charts for the absolute
four-form. Only the point classes are initially defined over the spatial
field. The minus sign is the sign of the connecting cocycle. -/
theorem timeClass_of_residues {ι : Type} (J : Finset ι)
    (hs : B.Separating) {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle (r) B 4)
    (h : ∀ j, -B.residueMap (r) 4 j z.supported =
      ∑ i ∈ J, (B.localComplex (r) 4 j).mkH 2
        ((σ i).localize ((y i).timeLift s τ hτ) j)
        ((σ i).localize_closed ((y i).timeLift s τ hτ) j)) :
    -z.ambientClass = timeClass s τ hτ B.U
      (∑ i ∈ J, (σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) := by
  have e := B.eq_sum_of_residueMap (r) 4 hs J (-z.supported)
    (fun i => ((σ i).transport ((y i).timeLift s τ hτ)).supported) (by
      intro j
      rw [map_neg, h]
      exact Finset.sum_congr rfl fun i _ =>
        ((σ i).residueMap_transport ((y i).timeLift s τ hτ) j).symm)
  let π := (KComplex.fibProj (CycleQ2IncidencePointRefinement.formComplexMap
    (r) B.U.open_ B.V B.r B.le 4)).mapH 3
  have he := congrArg π e
  rw [map_neg, map_sum] at he
  refine he.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (timeClass_refinement s τ hτ _ (σ i).ambient (y i).ambientClass).symm

include hτ in
/-- Compare an absolute cocycle to the time wedge on a common refinement,
without first assuming that this cocycle has a spatial lift. -/
theorem degree_of_time_residues {ι : Type} (J : Finset ι)
    (hs : B.Separating) {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle (r) B 4)
    (h : ∀ j, -B.residueMap (r) 4 j z.supported =
      ∑ i ∈ J, (B.localComplex (r) 4 j).mkH 2
        ((σ i).localize ((y i).timeLift s τ hτ) j)
        ((σ i).localize_closed ((y i).timeLift s τ hτ) j))
    (F : H_cech s B.U 3 3 →ₗ[E] E) (hF : Function.Injective F)
    (hy : ∀ i ∈ J, F ((σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) = 1)
    (ρ : Refinement T B.U) (w : cechObj (r) T.open_ 3 3)
    (hw : cechDiff s T.open_ 3 3 ((C) T.open_ 3 3 w) = 0)
    (ht : F (ρ.mapH (sX := s) 3 3 ((S).mkH 3 _ hw)) = 3)
    (hw' : cechDiff (r) T.open_ 4 3 (prefixForm (dτ) (fun _ => le_top) w) = 0) :
    (3 : ℕ) • (-z.ambientClass) = J.card • ρ.mapH (sX := (r)) 4 3
      ((A).mkH 3 (prefixForm (dτ) (fun _ => le_top) w) hw') := by
  rw [timeClass_of_residues s τ hτ J hs σ y z h, ← timeClass_change s τ hτ T w hw,
    ← timeClass_refinement s τ hτ, ← map_nsmul, ← map_nsmul]
  apply congrArg (timeClass s τ hτ B.U)
  apply hF
  rw [map_nsmul, map_sum, Finset.sum_congr rfl hy, map_nsmul, ht, Finset.sum_const,
    smul_comm, nsmul_eq_mul (3 : ℕ), Nat.cast_ofNat, mul_one]

end Cohomology

end CycleQ2IncidencePointSupport
end
