import Proposal.IncidencePointTrace
import Proposal.IncidencePointSupport
import Proposal.IncidenceCupHyperplanePoint

section

/-!
# From a selector on the normal chart to the ordinary torus trace

Localize the divided difference on the entire affine chart. Its image in
the cubic chart is the selector used in the Laurent calculation. The
ordered logarithmic symbol therefore has unit trace on the chosen sheet.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit localizedMap localizedMap_base
  localizedMap_normal baseCoefficients)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2TorusCubicTrace (Cubic Coefficients coefficients)
open CycleQ2SharedNativeTraceLinear (Torus torusTrace)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {k : Type} [Field k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

local notation "P" => polynomial φ 0
local notation "R₀" => Hyp (P)

/-- The three lower coefficients on the chart before localization. -/
def chartCoeff (j : Fin 3) : (R₀) := mk (P) (rename Fin.succ (baseCoefficients φ hm 0 j))

/-- The normalized selector is regular on the entire normal chart. -/
def chartSelector (r : k) : (R₀) :=
  algebraMap k (R₀) (projectionSlope φ hm r)⁻¹ *
    difference (chartCoeff φ hm) (mk (P) (X 0)) (algebraMap k (R₀) r)

section Localization

variable (S : Finset (Fin 3))
local notation "A" => Coefficients (R := k) S
local notation "B" => Cubic φ 0 (monicUnit φ hm) S
local notation "f" => localizedMap φ hm 0 S
local notation "α" => algebraMap (Base k) (A)
local notation "β" => algebraMap (A) (B)

private theorem localized_constant (a : k) :
    (f) (algebraMap k (R₀) a) = (β) ((α) (C a)) := by
  have h : algebraMap k (R₀) a = mk (P) (rename Fin.succ (C a : Base k)) := by
    rw [rename_C]
    exact ((mk (P)).commutes a).symm
  rw [h, localizedMap_base]

theorem localized_selector (r : k) :
    (f) (chartSelector φ hm r) = selector φ hm S r := by
  unfold chartSelector selector difference
  simp only [chartCoeff, map_mul, map_add, map_pow, localized_constant, localizedMap_base,
    localizedMap_normal, Function.comp_apply]
  rfl

end Localization

variable [CharZero k]
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

local notation "S" => inverted 0 Finset.univ
local notation "g" => sectionMapSec φ (Torus φ) (Finset.inf_le (Finset.mem_univ 0))

/-- The canonical torus trace of an ordered, sheet-weighted logarithmic symbol. -/
theorem torus_trace (r : k) (hr : projectionSlope φ hm r ≠ 0)
    (u : Fin 3 → (Sec (toBase φ) (Torus φ))ˣ)
    (hu : ∀ i, (u i).val = (g) (mk (P) (X i.succ))) :
    torusTrace φ hg hm ((g) (chartSelector φ hm r) • regularImmersionTheta (K := k) u) = 1 := by
  have he (i : Fin 3) : (u i).val = toTorus φ hm (units φ hm (S) all_inverted i).val := by
    rw [units_val, baseCoordinate, toTorus_localizedMap, hu]
  rw [← toTorus_localizedMap φ hm, localized_selector]
  exact (torusTrace_symbol φ hm hg _ _ u he).trans (cubic_trace φ hm hg r hr)

open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)

private theorem trace_of_eq (r : k) (hr : projectionSlope φ hm r ≠ 0)
    (W : (threefold φ).Opens) (hW : W ≤ coordinateOpen φ 0)
    (h : Torus φ ≤ W) (he : W = Torus φ)
    (u : Fin 3 → (Sec (toBase φ) W)ˣ)
    (hu : ∀ i, (u i).val = sectionMapSec φ W hW (mk (P) (X i.succ))) :
    torusTrace φ hg hm (deRhamSecRes (toBase φ) h 3
      (sectionMapSec φ W hW (chartSelector φ hm r) • regularImmersionTheta (K := k) u)) = 1 := by
  subst W
  rw [deRhamSecRes_id, LinearMap.id_apply]
  exact torus_trace φ hm hg r hr u hu

local notation "W" => FinAffineCover.inter (V φ hm) (I φ hm)
local notation "g₀" => sectionMapSec φ (W)
  (opensInter_le (FinAffineCover.open_ (V φ hm)) (I φ hm) 0)

/-- The same value on the ordered quadruple of weight-one affine charts. -/
theorem ordered_trace (r : k) (hr : projectionSlope φ hm r ≠ 0)
    (u : Fin 3 → (Sec (toBase φ) (W))ˣ)
    (hu : ∀ i, (u i).val = (g₀) (mk (P) (X i.succ))) :
    orderedSectionTrace φ hg hm ((g₀) (chartSelector φ hm r) • regularImmersionTheta (K := k) u) = 1 := by
  have h : Torus φ ≤ (W) := CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  have h' : (W) ≤ Torus φ :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  exact trace_of_eq φ hm hg r hr (W) (opensInter_le (V φ hm).open_ (I φ hm) 0)
    h (le_antisymm h' h) u hu

/-- The cubic coordinates themselves supply all three units. -/
theorem exists_torus_trace (r : k) (hr : projectionSlope φ hm r ≠ 0) :
    ∃ u : Fin 3 → (Sec (toBase φ) (Torus φ))ˣ,
      (∀ i, (u i).val = (g) (mk (P) (X i.succ))) ∧
        torusTrace φ hg hm ((g) (chartSelector φ hm r) • regularImmersionTheta (K := k) u) = 1 := by
  let u := fun i => Units.map (toTorus φ hm).toAlgHom.toMonoidHom (units φ hm (S) all_inverted i)
  have hu (i : Fin 3) : (u i).val = (g) (mk (P) (X i.succ)) := by
    change toTorus φ hm (units φ hm (S) all_inverted i).val = _
    rw [units_val, baseCoordinate, toTorus_localizedMap]
  exact ⟨u, hu, torus_trace φ hm hg r hr u hu⟩

/-- The ordinary form on the ordered four-chart intersection requires
only that the selected value of the normal derivative be nonzero. -/
theorem exists_ordered_trace (r : k) (hr : projectionSlope φ hm r ≠ 0) :
    ∃ u : Fin 3 → (Sec (toBase φ) (W))ˣ,
      (∀ i, (u i).val = (g₀) (mk (P) (X i.succ))) ∧
        orderedSectionTrace φ hg hm
          ((g₀) (chartSelector φ hm r) • regularImmersionTheta (K := k) u) = 1 := by
  have units_on (O : (threefold φ).Opens) (ho : O ≤ coordinateOpen φ 0) (he : O = Torus φ) :
      ∃ u : Fin 3 → (Sec (toBase φ) O)ˣ,
        ∀ i, (u i).val = sectionMapSec φ O ho (mk (P) (X i.succ)) := by
    subst O
    obtain ⟨u, hu, _⟩ := exists_torus_trace φ hm hg r hr
    exact ⟨u, hu⟩
  have h : Torus φ ≤ (W) := CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  have h' : (W) ≤ Torus φ :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  obtain ⟨u, hu⟩ := units_on (W) (opensInter_le (V φ hm).open_ (I φ hm) 0) (le_antisymm h' h)
  exact ⟨u, hu, ordered_trace φ hm hg r hr u hu⟩

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.torus_trace
#print axioms CycleQ2IncidencePointTrace.ordered_trace
#print axioms CycleQ2IncidencePointTrace.exists_ordered_trace

end

section

/-!
## Normalization for a quadratic numerator on the ordered torus

After reduction modulo three parameters a point numerator in the
normal coordinate can have arbitrary constant and linear terms.
The coefficient of its quadratic term alone determines the trace.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient coordinateOpen)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit localizedMap localizedMap_normal)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2SeedCechLocalization (localizationToLaurent)
open CycleQ2CubicCoefficientTrace (normal top top_normal)
open CycleQ2TorusCubicTrace (Cubic Coefficients powerBasis root powerBasis_apply topCoefficient residueTrace)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2HodgeMonicFaceTrace (nativeVolume sectionTrace_realize_volume)
open CycleQ2SharedNativeTraceLinear (Torus torusTrace V I orderedSectionTrace)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {k : Type} [Field k]

/-- A monic quadratic in the affine normal coordinate. -/
def quadratic {R : Type} [CommRing R] [Algebra k R] (a b : k) (y : R) : R :=
  y ^ 2 + algebraMap k R a * y + algebraMap k R b

theorem map_quadratic {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (a b : k) (y : A) :
    f (quadratic a b y) = quadratic a b (f y) := by
  simp only [quadratic, map_add, map_pow, map_mul, AlgHom.commutes]

private theorem top_quadratic {A B : Type} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] (e : Module.Basis (Fin 3) A B) (y : B)
    (he : ∀ j, e j = y ^ j.val) (a b : k) :
    top e (quadratic a b y) = 1 := by
  have h : quadratic a b y = normal y ![algebraMap k A b, algebraMap k A a, (1 : A)] := by
    simp [quadratic, normal, ← IsScalarTower.algebraMap_apply]
    ring
  rw [h, top_normal e y he]
  rfl

variable (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

local notation "h" => monicUnit φ hm
local notation "P" => polynomial φ 0

section Localized

variable (S : Finset (Fin 3))
local notation "A" => Coefficients (R := k) S
local notation "B" => Cubic φ 0 (h) S
local notation "β" => algebraMap (A) (B)

theorem residue_quadratic (hS : S = Finset.univ) (a b : k) :
    residueTrace φ 0 (h) S
      ((β) (reciprocal k S) * quadratic a b (root φ 0 (h) S)) = 1 := by
  have ht : topCoefficient φ 0 (h) S (quadratic a b (root φ 0 (h) S)) = 1 :=
    top_quadratic (powerBasis φ 0 (h) S) _ (powerBasis_apply φ 0 (h) S) a b
  change (localizationToLaurent k S (topCoefficient φ 0 (h) S
    (reciprocal k S • quadratic a b (root φ 0 (h) S)))).coeff (fun _ => -1) = 1
  rw [map_smul, ht, smul_eq_mul, mul_one]
  simpa only [map_one, mul_one] using constant_residue S hS (1 : Base k)

end Localized

local notation "S" => inverted 0 Finset.univ
local notation "A" => Coefficients (R := k) (S)
local notation "B" => Cubic φ 0 (h) (S)
local notation "β" => algebraMap (A) (B)
local notation "f" => localizedMap φ hm 0 (S)
local notation "y" => mk (P) (X 0)

variable [CharZero k]

local notation "g" => sectionMapSec φ (Torus φ) (Finset.inf_le (Finset.mem_univ 0))
local notation "e" => AlgEquiv.toAlgHom (toTorus φ hm)

private theorem toTorus_reciprocal (d : Sec (toBase φ) (Torus φ))
    (hd : d * ∏ j : Fin 3, (g) (mk (P) (X j.succ)) = 1) :
    (e) ((β) (reciprocal k (S))) = d := by
  have he : (e) ((β) (reciprocal k (S))) * ∏ j : Fin 3, (g) (mk (P) (X j.succ)) = 1 := by
    have t := congrArg (e) (inverse_product φ hm (S) all_inverted)
    rw [map_mul, map_prod, map_one] at t
    exact Eq.trans (congrArg ((e) ((β) (reciprocal k (S))) * ·)
      (Finset.prod_congr rfl fun j _ =>
        (toTorus_localizedMap φ hm (mk (P) (X j.succ))).symm)) t
  exact left_inv_eq_right_inv he ((mul_comm _ _).trans hd)

private theorem toTorus_volume
    (hg : Ideal.span (Set.range (gradientEntry (P))) = ⊤) :
    deRhamMap (e) 3 (nativeVolume φ hm 0 Finset.univ hg) = deRhamMap (g) 3 (volume (P) hg) := by
  have he : (e).comp (f) = (g) := AlgHom.ext (toTorus_localizedMap φ hm)
  unfold nativeVolume
  rw [CycleQ2SharedIntrinsic.exteriorPullback_eq]
  exact (LinearMap.congr_fun (deRhamMap_comp (e) (f) 3) _).symm.trans
    (congrArg (fun u : Hyp (P) →ₐ[k] Sec (toBase φ) (Torus φ) => deRhamMap u 3 (volume (P) hg)) he)

variable (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

theorem torus_quadratic (a b : k) (d : Sec (toBase φ) (Torus φ))
    (hd : d * ∏ j : Fin 3, (g) (mk (P) (X j.succ)) = 1) :
    torusTrace φ hg hm ((d * (g) (quadratic a b (y))) • deRhamMap (g) 3 (volume (P) (hg 0))) = 1 := by
  have hy : (e) (root φ 0 (h) (S)) = (g) (y) := by
    rw [← localizedMap_normal φ hm 0 (S)]
    exact toTorus_localizedMap φ hm (y)
  let C := (β) (reciprocal k (S)) * quadratic a b (root φ 0 (h) (S))
  have hc : (e) C = d * (g) (quadratic a b (y)) := by
    unfold C
    rw [map_mul, toTorus_reciprocal φ hm d hd, map_quadratic, hy, map_quadratic]
  have ht := torusTrace_toTorus φ hm hg (C • nativeVolume φ hm 0 Finset.univ (hg 0))
  rw [deRhamMap_smul, hc, toTorus_volume, sectionTrace_realize_volume] at ht
  exact ht.trans (residue_quadratic φ hm (S) all_inverted a b)

private theorem quadratic_of_eq (a b : k) (W : (threefold φ).Opens)
    (hW : W ≤ coordinateOpen φ 0) (hW' : Torus φ ≤ W) (he : W = Torus φ)
    (d : Sec (toBase φ) W)
    (hd : d * ∏ j : Fin 3, sectionMapSec φ W hW (mk (P) (X j.succ)) = 1) :
    torusTrace φ hg hm (deRhamSecRes (toBase φ) hW' 3
      ((d * sectionMapSec φ W hW (quadratic a b (y))) •
        deRhamMap (sectionMapSec φ W hW) 3 (volume (P) (hg 0)))) = 1 := by
  subst W
  rw [deRhamSecRes_id, LinearMap.id_apply]
  exact torus_quadratic φ hm hg a b d hd

local notation "W" => FinAffineCover.inter (V φ hm) (I φ hm)
local notation "g₀" => sectionMapSec φ (W)
  (opensInter_le (FinAffineCover.open_ (V φ hm)) (I φ hm) 0)

/-- Any monic quadratic numerator in the normal coordinate gives the
same normalization with three simple coordinate poles. -/
theorem ordered_quadratic (a b : k) (d : Sec (toBase φ) (W))
    (hd : d * ∏ j : Fin 3, (g₀) (mk (P) (X j.succ)) = 1) :
    orderedSectionTrace φ hg hm
      ((d * (g₀) (quadratic a b (y))) • deRhamMap (g₀) 3 (volume (P) (hg 0))) = 1 := by
  have h₁ : Torus φ ≤ (W) := CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  have h₂ : (W) ≤ Torus φ :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  exact quadratic_of_eq φ hm hg a b (W) (opensInter_le (V φ hm).open_ (I φ hm) 0)
    h₁ (le_antisymm h₂ h₁) d hd

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.torus_quadratic
#print axioms CycleQ2IncidencePointTrace.ordered_quadratic

end

section

/-!
## Selecting a simple point of a chart fiber

The three base coordinates cut out the full cubic fiber. On inverting the
divided difference at a simple point they cut out exactly that point,
and the selector restricts to one. On the open where the vertical
coordinate differs from the selected value, it restricts to zero.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial polynomial_cubic baseCoefficients)
open CycleQ2HodgeEulerChartDerivations (Hyp mk mk_equation)
open CycleQ2SeedQuotientFiniteFree (Base)

variable {k : Type} [Field k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)

local notation "P" => polynomial φ 0
local notation "R" => Hyp (P)
local notation "y" => mk (P) (X 0)
local notation "ι" => algebraMap k (R)

def horizontal (j : Fin 3) : (R) := mk (P) (X j.succ)

variable (v : Hyp (polynomial φ 0) →ₐ[k] k)

def shifted (i : Fin 3) : (R) := horizontal φ i - (ι) (v (horizontal φ i))

def fiberIdeal : Ideal (R) := Ideal.span (Set.range (shifted φ v))

theorem shifted_mem (i : Fin 3) : shifted φ v i ∈ fiberIdeal φ v :=
  Ideal.subset_span (Set.mem_range_self i)

private theorem move_last {A : Type} [AddCommGroup A] (a b c d : A) :
    a + b + c + d = d + a + b + c := by rw [add_comm _ d, ← add_assoc, ← add_assoc]

theorem chart_equation : equation (chartCoeff φ hm) (y) = 0 := by
  have he := mk_equation (P)
  have eq := congrArg (mk (P)) (polynomial_cubic φ hm 0)
  rw [he, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow] at eq
  unfold equation chartCoeff
  exact (move_last _ _ _ _).trans eq.symm

local notation "J" => fiberIdeal φ v
local notation "π" => Ideal.Quotient.mkₐ k (J)
local notation "c" => chartCoeff φ hm

def derivativeAt : k := slope (v ∘ (c)) (v (y))

def divisor : (R) := difference (c) (y) ((ι) (v (y)))

def weight : (R) := (ι) (derivativeAt φ hm v)⁻¹ * divisor φ hm v

theorem coeff_mod (b : Base k) :
    (π) (mk (P) (rename Fin.succ b)) =
      (π) ((ι) (v (mk (P) (rename Fin.succ b)))) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C]
    have he : mk (P) (C a) = (ι) a := (mk (P)).commutes a
    rw [he, v.commutes, Algebra.algebraMap_self_apply]
  | add a b ha hb =>
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  | mul_X a i ha =>
    simp only [map_mul, rename_X]
    exact congrArg₂ (· * ·) ha ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (shifted_mem φ v i))

theorem coeff_at (j : Fin 3) : (π) ((c) j) = (π) ((ι) (v ((c) j))) :=
  coeff_mod φ v (baseCoefficients φ hm 0 j)

theorem slope_mod :
    slope (c) ((ι) (v (y))) - (ι) (derivativeAt φ hm v) ∈ (J) := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (π) (_ - _) = 0
  rw [map_sub, sub_eq_zero]
  simp only [derivativeAt, slope, Function.comp_apply, map_add, map_mul, map_pow, map_ofNat, coeff_at]

theorem equation_mod : equation (c) ((ι) (v (y))) ∈ (J) := by
  have h := congrArg v (chart_equation φ hm)
  simp only [equation, map_add, map_mul, map_pow, map_zero] at h
  have he := congrArg ((π).toRingHom.comp (ι)) h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (π) (equation (c) ((ι) (v (y)))) = 0
  simpa only [equation, map_add, map_mul, map_pow, map_zero, coeff_at,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using he

theorem divisor_eval : v (divisor φ hm v) = derivativeAt φ hm v := by
  simp only [divisor, difference, derivativeAt, slope, Function.comp_apply, map_add,
    map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply]
  ring

theorem divisor_mem : ((y) - (ι) (v (y))) * divisor φ hm v ∈ (J) := by
  rw [divisor, factor, chart_equation, zero_sub]
  exact (J).neg_mem (equation_mod φ hm v)

private theorem quotient_kernel {Q : MvPolynomial (Fin 4) k} (e : Hyp Q →ₐ[k] k)
    (I : Ideal (Hyp Q))
    (h : ∀ i : Fin 4, mk Q (X i) - algebraMap k (Hyp Q) (e (mk Q (X i))) ∈ I) :
    RingHom.ker e.toRingHom ≤ I := by
  let f := Ideal.Quotient.mkₐ k I
  let g := f.comp ((Algebra.ofId k (Hyp Q)).comp e)
  have he : f.comp (mk Q) = g.comp (mk Q) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (h i)
  intro z hz
  change e z = 0 at hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span ({Q} : Set (MvPolynomial (Fin 4) k))) z
  change e (mk Q p) = 0 at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (f.comp (mk Q)) p = 0
  rw [he]
  change f (algebraMap k (Hyp Q) (e (mk Q p))) = 0
  rw [hz, map_zero, map_zero]

private theorem simple_mod_square {A : Type} [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    (I : Ideal A) (a b : A) (ha : e a = 0) (hb : e b ≠ 0) (hab : a * b ∈ I) :
    a ∈ I ⊔ (RingHom.ker e.toRingHom) ^ 2 := by
  let m := RingHom.ker e.toRingHom
  let J' := I ⊔ m ^ 2
  have hd : algebraMap k A (e b) - b ∈ m := by
    change e (_ - b) = 0
    rw [map_sub, e.commutes, Algebra.algebraMap_self_apply, sub_self]
  have h₁ : a * (algebraMap k A (e b) - b) ∈ J' :=
    (le_sup_right : m ^ 2 ≤ J') (by rw [pow_two]; exact Ideal.mul_mem_mul ha hd)
  have h₂ : a * algebraMap k A (e b) ∈ J' := by
    rw [mul_sub] at h₁
    simpa only [sub_add_cancel] using J'.add_mem h₁ ((le_sup_left : I ≤ J') hab)
  exact (J'.mul_unit_mem_iff_mem ((isUnit_iff_ne_zero.mpr hb).map (algebraMap k A))).mp h₂

local notation "m" => RingHom.ker (AlgHom.toRingHom v)

/-- At an unramified point of the projection the three horizontal
coordinates generate the maximal ideal modulo its square. -/
theorem horizontal_sup_sq (hr : derivativeAt φ hm v ≠ 0) :
    (J) ⊔ (m) ^ 2 = (m) := by
  have hJ : (J) ≤ (m) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change v (shifted φ v j) = 0
    rw [shifted, map_sub, v.commutes, Algebra.algebraMap_self_apply, sub_self]
  refine le_antisymm (sup_le hJ (Ideal.pow_le_self (by decide))) (quotient_kernel v _ ?_)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply simple_mod_square v (J) _ (divisor φ hm v)
    · rw [map_sub, v.commutes, Algebra.algebraMap_self_apply, sub_self]
    · rw [divisor_eval φ hm v]
      exact hr
    · exact divisor_mem φ hm v
  · change horizontal φ j - (ι) (v (horizontal φ j)) ∈ _
    exact (le_sup_left : (J) ≤ (J) ⊔ (m) ^ 2) (shifted_mem φ v j)

/-- On the neighborhood where a transverse triple and the horizontal
coordinates both generate the point ideal, the weight restricts to one. -/
theorem chart_point_near (hr : derivativeAt φ hm v ≠ 0) (I : Ideal (R)) (hI : I ⊔ (m) ^ 2 = (m)) :
    ∃ s : (R), s ∉ (m) ∧ ∀ {B : Type} [CommRing B] (f : (R) →+* B), IsUnit (f s) →
      I.map f = (J).map f ∧ f (weight φ hm v) - 1 ∈ I.map f := by
  have : (m).IsPrime := RingHom.ker_isPrime v.toRingHom
  obtain ⟨s, hs, he⟩ := map_eq_near (m) hI (horizontal_sup_sq φ hm v hr)
  refine ⟨s, hs, ?_⟩
  intro B _ f hf
  obtain ⟨e₁, e₂⟩ := he f hf
  refine ⟨e₁.trans e₂.symm, ?_⟩
  have hw : weight φ hm v - 1 ∈ (m) := by
    change v (weight φ hm v - 1) = 0
    rw [map_sub, weight, map_mul, v.commutes, Algebra.algebraMap_self_apply,
      divisor_eval, inv_mul_cancel₀ hr, map_one, sub_self]
  rw [e₁]
  simpa only [map_sub, map_one] using Ideal.mem_map_of_mem f hw

/-- Off the selected vertical value the same weight restricts to zero. -/
theorem chart_point_away {B : Type} [CommRing B] (f : (R) →+* B)
    (h : IsUnit (f ((y) - (ι) (v (y))))) :
    f (weight φ hm v) ∈ (J).map f := by
  rw [weight, map_mul]
  apply Ideal.mul_mem_left
  apply (((J).map f).unit_mul_mem_iff_mem h).mp
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (divisor_mem φ hm v)

private theorem reduce_slope {A : Type} [CommRing A] (a : Fin 3 → A) (z r d e : A)
    (he : e * d = 1) (I : Ideal A) (hs : slope a r - d ∈ I)
    (hf : (z - r) * difference a z r ∈ I) :
    e * difference a z r * slope a z - difference a z r ∈ I := by
  have hd : slope a z - slope a r = (z - r) * (2 * a 2 + 3 * (z + r)) := by
    unfold slope
    ring
  let w := difference a z r
  have h₁ : w * (slope a z - slope a r) ∈ I := by
    rw [hd, ← mul_assoc, mul_comm w]
    exact I.mul_mem_right _ hf
  have h₂ : w * (slope a z - d) ∈ I := by
    rw [← sub_add_sub_cancel (slope a z) (slope a r) d, mul_add]
    exact I.add_mem h₁ (I.mul_mem_left w hs)
  have h₃ := I.mul_mem_left e h₂
  rw [← mul_assoc, mul_sub, mul_right_comm e w d, he, one_mul] at h₃
  exact h₃

open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (pderiv_normal)

theorem chart_gradient : gradientEntry (P) 0 = slope (c) (y) := by
  change mk (P) (pderiv 0 (P)) = _
  rw [pderiv_normal φ hm, map_add, map_add, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, map_pow]
  rfl

private theorem rearrange {A : Type} [CommRing A] (a b r z : A) :
    a + b * r + r ^ 2 + (b + r) * z + z ^ 2 =
      z ^ 2 + (b + r) * z + (a + b * r + r ^ 2) := by ac_rfl

/-- Modulo the three translated coordinates the numerator of the point
symbol is a monic quadratic, with the leading coefficient exactly one. -/
theorem weight_gradient (hr : derivativeAt φ hm v ≠ 0) :
    ∃ a b : k, weight φ hm v * gradientEntry (P) 0 - quadratic a b (y) ∈ (J) := by
  let r := v (y)
  let a := v ((c) 2) + r
  let b := v ((c) 1) + v ((c) 2) * r + r ^ 2
  have he : (ι) (derivativeAt φ hm v)⁻¹ * (ι) (derivativeAt φ hm v) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hr, map_one]
  have hd : divisor φ hm v - quadratic a b (y) ∈ (J) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    change (π) (divisor φ hm v) = (π) (quadratic a b (y))
    simp only [divisor, difference, quadratic, a, b, r, map_add, map_mul, map_pow, coeff_at]
    exact rearrange (A := (R) ⧸ (J)) ((π) ((ι) (v ((c) 1)))) ((π) ((ι) (v ((c) 2))))
      ((π) ((ι) r)) ((π) (y))
  refine ⟨a, b, ?_⟩
  rw [chart_gradient φ hm, ← sub_add_sub_cancel _ (divisor φ hm v) _]
  exact (J).add_mem (reduce_slope (c) (y) ((ι) r) _ _ he (J)
    (slope_mod φ hm v) (divisor_mem φ hm v)) hd

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.chart_point_near
#print axioms CycleQ2IncidencePointTrace.chart_point_away
#print axioms CycleQ2IncidencePointTrace.weight_gradient

end

section

/-!
## A change of one translated affine parameter

The difference between the two simple-pole forms has four denominator
factors. The weighted quadratic numerator extends across the initial
face with these four factors, as does the canonical volume in the
chart of the coordinate whose pole is being moved.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeBoundaryPencil (linearOpen ratio)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeHypersurfaceVolume (volume)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2HodgeEulerChartDerivations (mk)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (l m : k) (a b : Fin 3 → k)

local notation "s" => toBase φ
local notation "P" => polynomial φ 0
local notation "A" => translatedCover φ hm a
local notation "B" => translatedCover φ hm b
local notation "D" => translatedIntersection φ hm a
local notation "E" => translatedIntersection φ hm b
local notation "tail" => (id : Fin 4 → Fin 4) ∘ Fin.succAbove (0 : Fin 4)
local notation "Z" => FinAffineCover.inter (A) (tail) ⊓ FinAffineCover.inter (B) (tail)

section Form

variable {W : (threefold φ).Opens} (h : W ≤ translatedIntersection φ hm a)

/-- A monic quadratic divided by the product of the three translated parameters. -/
def translatedFormValue : deRhamSec (s) (D) 3 :=
  ((∏ j, (↑(translatedUnits φ hm a j)⁻¹ : Sec (s) (D))) *
    quadratic l m (vertical φ (translated_le_zero φ hm a))) •
      deRhamMap (sectionMapSec φ (D) (translated_le_zero φ hm a)) 3 (volume (P) (hg 0))

def restrictedUnits (h : W ≤ translatedIntersection φ hm a) (i : Fin 3) : (Sec (s) W)ˣ :=
  translated_unit φ a i (h.trans (translated_le_zero φ hm a)) (h.trans (translated_le_succ φ hm a i))

private theorem restrict_inverses :
    secRes (s) h (∏ j, (↑(translatedUnits φ hm a j)⁻¹ : Sec (s) (D))) =
      ∏ j, (↑(restrictedUnits φ hm a h j)⁻¹ : Sec (s) W) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  change (Units.map (secRes (s) h).toMonoidHom (translatedUnits φ hm a j)⁻¹).val = _
  rw [map_inv, translated_units_res]
  rfl

theorem translatedFormValue_res :
    deRhamSecRes (s) h 3 (translatedFormValue φ hm hg l m a) =
      ((∏ j, (↑(restrictedUnits φ hm a h j)⁻¹ : Sec (s) W)) *
        quadratic l m (vertical φ (h.trans (translated_le_zero φ hm a)))) •
          deRhamMap (sectionMapSec φ W (h.trans (translated_le_zero φ hm a))) 3
            (volume (P) (hg 0)) := by
  rw [translatedFormValue, deRhamSecRes_smul, map_mul, restrict_inverses,
    map_quadratic, vertical, sectionMapSec_restrict]
  exact congrArg (fun ω => ((∏ j, (↑(restrictedUnits φ hm a h j)⁻¹ : Sec (s) W)) *
    quadratic l m (vertical φ (h.trans (translated_le_zero φ hm a)))) • ω)
    (chart_volume_restrict φ hg (translated_le_zero φ hm a) h)

end Form

abbrev tailCover : (threefold φ).Opens := (A).inter (tail)

theorem tail_le_linear (j : Fin 3) : tailCover φ hm a ≤ linearOpen φ (translated (a j) j) :=
  opensInter_le (A).open_ (tail) j

theorem translated_le_tail : (D) ≤ tailCover φ hm a :=
  opensInter_le_face (A).open_ (id : Fin 4 → Fin 4) 0

private theorem scaled_difference {T : Type} [CommRing T] (u w : Fin 3 → Tˣ) (i : Fin 3)
    (r z : T) (he : ∀ j, j ≠ i → u j = w j) (hd : (w i : T) = (u i : T) - r) :
    (∏ j, (↑(u j)⁻¹ : T)) * z - (∏ j, (↑(w j)⁻¹ : T)) * z =
      -r * (z * ∏ j : Fin 4, (↑(Fin.cons (α := fun _ : Fin 4 => Tˣ) (w i) u j)⁻¹ : T)) := by
  rw [← sub_mul, inverse_delta u w i r he hd, mul_assoc, mul_comm _ z]

section Difference

variable (i : Fin 3) (ha : a i = 0) (hab : ∀ j, j ≠ i → a j = b j)
  {W : (threefold φ).Opens} (p : W ≤ translatedIntersection φ hm a)
  (q : W ≤ translatedIntersection φ hm b)

local notation "u" => restrictedUnits φ hm a p
local notation "w" => restrictedUnits φ hm b q
local notation "r" => algebraMap k (Sec (s) W) (b i)
local notation "L" => Fin.cons (α := fun _ : Fin 4 => Fin 4 → k) (translated (b i) i) (fun j => translated (a j) j)

include ha hab in
private theorem delta (z : Sec (s) W) :
    (∏ j, (↑((u) j)⁻¹ : Sec (s) W)) * z - (∏ j, (↑((w) j)⁻¹ : Sec (s) W)) * z =
      -(r) * (z * ∏ j : Fin 4, (↑(Fin.cons (α := fun _ : Fin 4 => (Sec (s) W)ˣ) ((w) i) (u) j)⁻¹ : Sec (s) W)) := by
  apply scaled_difference
  · intro j hj
    apply Units.ext
    rw [restrictedUnits, restrictedUnits, translated_unit_val, translated_unit_val, hab j hj]
  · rw [restrictedUnits, restrictedUnits, translated_unit_val, translated_unit_val, ha, map_zero, sub_zero]

private theorem shifted_lines (j : Fin 4) :
    (Z) ≤ linearOpen φ ((L) j) := by
  induction j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact inf_le_right.trans (tail_le_linear φ hm b i)
  | succ j =>
    rw [Fin.cons_succ]
    exact inf_le_left.trans (tail_le_linear φ hm a j)

private theorem shifted_ratios (j : Fin 4) :
    (Fin.cons (α := fun _ : Fin 4 => (Sec (s) W)ˣ) ((w) i) (u) j : Sec (s) W) = ratio φ (Pi.single 0 1) ((L) j) W
      (base_le φ (p.trans (translated_le_zero φ hm a))) := by
  induction j using Fin.cases with
  | zero => rw [Fin.cons_zero, Fin.cons_zero]; rfl
  | succ j => rw [Fin.cons_succ, Fin.cons_succ]; rfl

include ha hab in
/-- The difference extends as an ordinary three-form on the common face
obtained by deleting chart zero. -/
theorem translated_difference (h : W ≤ (Z)) :
    ∃ ν : deRhamSec (s) (Z) 3, deRhamSecRes (s) p 3 (translatedFormValue φ hm hg l m a) -
      deRhamSecRes (s) q 3 (translatedFormValue φ hm hg l m b) = deRhamSecRes (s) h 3 ν := by
  have h₀ := p.trans (translated_le_zero φ hm a)
  have hi : (Z) ≤ coordinateOpen φ i.succ := by
    have h' := tail_le_linear φ hm a i
    rw [ha, translated_open_zero] at h'
    exact inf_le_left.trans h'
  obtain ⟨t, ht⟩ := extend_quadratic_units φ (L) (shifted_lines φ hm a b i) h h₀ l m
    (Fin.cons (α := fun _ : Fin 4 => (Sec (s) W)ˣ) ((w) i) (u)) (base_le φ h₀) (shifted_ratios φ hm a b i p q)
  obtain ⟨ν, hν⟩ := volume_extension φ hg i.succ hi h₀ h
  refine ⟨(-algebraMap k (Sec (s) (Z)) (b i) * t) • ν, ?_⟩
  rw [translatedFormValue_res, translatedFormValue_res,
    deRhamSecRes_smul, map_mul, map_neg, AlgHom.commutes, ht, hν]
  let ω : deRhamSec (s) W 3 := deRhamMap (sectionMapSec φ W h₀) 3 (volume (P) (hg 0))
  have e := congrArg (fun c : Sec (s) W => c • ω)
    (delta φ hm a b i ha hab p q (quadratic l m (vertical φ h₀)))
  exact (sub_smul _ _ ω).symm.trans e

end Difference

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.translated_difference

end

section

/-!
## Coherent comparison of translated point numerators

A monic quadratic over three translated linear denominators represents
the normalized ordered torus class. Move the three poles in sequence.
The common-face extension kills each difference in coherent cohomology
before passage to the de Rham quotient.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2NativeActualVolumeAction (sectionMapSec)
open CycleQ2HodgeEulerChartDerivations (mk)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (l m : k) (a b : Fin 3 → k)

local notation "s" => toBase φ
local notation "P" => polynomial φ 0
local notation "A" => translatedCover φ hm a
local notation "B" => translatedCover φ hm b
local notation "O" => translatedCover φ hm 0
local notation "D" => translatedIntersection φ hm a
local notation "E" => translatedIntersection φ hm b
local notation "U" => V φ hm
local notation "β" => (id : Fin 4 → Fin 4)

def rowH {X : Scheme.{0}} (d : X ⟶ Spec (CommRingCat.of k))
    (T : FinAffineCover X) (x : cechObj d T.open_ 3 3) (hx : cechDiff d T.open_ 3 3 x = 0) :
    H_cech d T 3 3 := (cechFormComplex d T 3).mkH 3 x hx

private theorem translated_exists :
    ∃ t : cechObj (s) (A).open_ 3 3,
      cechDiff (s) (A).open_ 3 3 t = 0 ∧ t (β) = translatedFormValue φ hm hg l m a :=
  exists_last_cocycle (A) (q := 3) (β) Function.bijective_id (translatedFormValue φ hm hg l m a)

def translatedRow : cechObj (s) (A).open_ 3 3 :=
  (translated_exists φ hm hg l m a).choose

theorem translatedRow_closed : cechDiff (s) (A).open_ 3 3 (translatedRow φ hm hg l m a) = 0 :=
  (translated_exists φ hm hg l m a).choose_spec.1

theorem translatedRow_value :
    translatedRow φ hm hg l m a (β) = translatedFormValue φ hm hg l m a :=
  (translated_exists φ hm hg l m a).choose_spec.2

def translatedClass : H_cech (s) (A) 3 3 :=
  rowH (s) (A) (translatedRow φ hm hg l m a)
    (translatedRow_closed φ hm hg l m a)

theorem move_one (i : Fin 3) (ha : a i = 0) (hab : ∀ j, j ≠ i → a j = b j) :
    SameClass (s) (A) (translatedClass φ hm hg l m a) (B) (translatedClass φ hm hg l m b) := by
  have hEq (j : Fin 4) (hj : j ≠ i.succ) : (A).open_ j = (B).open_ j := by
    induction j using Fin.cases with
    | zero => rw [translatedCover_zero, translatedCover_zero]
    | succ j =>
      rw [translatedCover_succ, translatedCover_succ, hab j (fun e => hj (congrArg Fin.succ e))]
  obtain ⟨z, hz⟩ := translated_difference φ hm hg l m a b i ha hab
    (W := (D) ⊓ (E)) inf_le_left inf_le_right
    (inf_le_inf (translated_le_tail φ hm a) (translated_le_tail φ hm b))
  intro C ρ σ
  exact change_denominator (s) (A) (β) Function.bijective_id (B) (β) Function.bijective_id
    i.succ (Fin.succ_ne_zero i) hEq (translatedRow φ hm hg l m a) (translatedRow φ hm hg l m b)
    (translatedRow_closed φ hm hg l m a)
    (translatedRow_closed φ hm hg l m b) z (by rw [translatedRow_value, translatedRow_value]; exact hz) ρ σ

theorem move_all :
    SameClass (s) (O) (translatedClass φ hm hg l m 0) (A) (translatedClass φ hm hg l m a) := by
  let a₁ : Fin 3 → k := ![a 0, 0, 0]
  let a₂ : Fin 3 → k := ![a 0, a 1, 0]
  have h₁ : ∀ j, j ≠ 0 → (0 : Fin 3 → k) j = a₁ j := by
    intro j h
    fin_cases j <;> first | rfl | contradiction
  have h₂ : ∀ j, j ≠ 1 → a₁ j = a₂ j := by
    intro j h
    fin_cases j <;> first | rfl | contradiction
  have h₃ : ∀ j, j ≠ 2 → a₂ j = a j := by
    intro j h
    fin_cases j <;> first | rfl | contradiction
  intro C ρ σ
  exact SameClass.trans (SameClass.trans (move_one φ hm hg l m 0 a₁ 0 rfl h₁)
    (move_one φ hm hg l m a₁ a₂ 1 rfl h₂)) (move_one φ hm hg l m a₂ a 2 rfl h₃) ρ σ

local notation "W" => FinAffineCover.inter (U) (I φ hm)

variable [SmoothOfRelativeDimension 3 (toBase φ)]

private theorem le_origin : (W) ≤ translatedIntersection φ hm 0 := by
  change opensInter (U).open_ (β) ≤ opensInter (O).open_ (β)
  rw [translatedCover_origin]
  exact le_rfl

private theorem origin_normalized :
    orderedSectionTrace φ hg hm
      (deRhamSecRes (s) (le_origin φ hm) 3 (translatedFormValue φ hm hg l m 0)) = 1 := by
  let d := restrictedUnits φ hm 0 (le_origin φ hm)
  have hd (j : Fin 3) : (d j).val = sectionMapSec φ (W) (opensInter_le (U).open_ (I φ hm) 0)
      (mk (P) (MvPolynomial.X j.succ)) := by
    dsimp only [d, restrictedUnits]
    rw [translated_unit_val, Pi.zero_apply, map_zero, sub_zero]
  have hh := inverse_prod_mul d
  simp only [hd] at hh
  rw [translatedFormValue_res, vertical, ← map_quadratic]
  exact ordered_quadratic φ hm hg l m _ hh

/-- Return to the original ordered trace, after transporting the coherent
class through all three changes of denominator. -/
theorem translated_normalized :
    ∃ (x : cechObj (s) (U).open_ 3 3) (hx : cechDiff (s) (U).open_ 3 3 x = 0),
      orderedSectionTrace φ hg hm (x (I φ hm)) = 1 ∧
      SameClass (s) (A) (translatedClass φ hm hg l m a)
        (U) (rowH (s) (U) x hx) := by
  obtain ⟨x, hx, he⟩ := exists_last_cocycle (U) (q := 3) (I φ hm) Function.bijective_id
    (deRhamSecRes (s) (le_origin φ hm) 3 (translatedFormValue φ hm hg l m 0))
  refine ⟨x, hx, ?_, ?_⟩
  · rw [he]
    exact origin_normalized φ hm hg l m
  refine SameClass.trans (SameClass.symm (move_all φ hm hg l m a)) (SameClass.symm ?_)
  have hEq (i : Fin 4) : (U).open_ (I φ hm i) = (O).open_ i :=
    (congrFun (translatedCover_origin φ hm) i).symm
  intro C ρ σ
  exact SameClass.of_open_eq (s) (U) (I φ hm) (O) (β) Function.bijective_id hEq
    x (translatedRow φ hm hg l m 0) hx (translatedRow_closed φ hm hg l m 0) (h := le_origin φ hm)
    (by rw [he, translatedRow_value]) ρ σ

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.translated_normalized

end

section

/-!
## Comparison of the point selector with the translated volume

Translating the three parameters by constants preserves their
differentials. The weighted logarithmic symbol therefore contributes
the normal derivative times the selector. Reduction modulo the three
parameters changes this numerator by a sum of face restrictions.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePointTrace

open AlgebraicGeometry HodgeComputer.CechDeRham MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerChartDerivations (Hyp mk)
open CycleQ2HodgeEulerContractionCharts (gradientEntry dx)
open CycleQ2HodgeHypersurfaceVolume (volume coordinate_triple)
open CycleQ2NativeActualVolumeAction (sectionMapSec)

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (v : Hyp (polynomial φ 0) →ₐ[k] k)

local notation "P" => polynomial φ 0
local notation "a" => v ∘ horizontal φ
local notation "U" => translatedCover φ hm (a)
local notation "T" => translatedIntersection φ hm (a)
local notation "s" => toBase φ
local notation "g" => sectionMapSec φ (T) (translated_le_zero φ hm (a))
local notation "u" => translatedUnits φ hm (a)
local notation "β" => (id : Fin 4 → Fin 4)

/-- The polynomial selecting the point, multiplied by the ordered
logarithmic symbol in the three translated coordinates. -/
def selectedSymbol : deRhamSec (s) (T) 3 :=
  (g) (weight φ hm v) • regularImmersionTheta (K := k) (u)

private theorem translated_differentials :
    (fun j => KaehlerDifferential.D k (Sec (s) (T)) ((u) j).val) =
      dx (P) (g) ∘ (0 : Fin 4).succAbove := by
  funext j
  rw [translated_units_val, map_sub, Derivation.map_algebraMap, sub_zero]
  rfl

private theorem selected_scale {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (x d c : A) (ω : M) : x • d • c • ω = (d * (x * c)) • ω := by
  rw [smul_smul, smul_smul, mul_comm x d, mul_assoc]

omit [CharZero k] in
private theorem weighted_log {A : Type} [CommRing A] [Algebra k A]
    (t : Fin 3 → Aˣ) (x c : A) (ω : deRhamModule k A 3)
    (he : exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (t j).val) = c • ω) :
    x • regularImmersionTheta (K := k) t = ((∏ j, (↑(t j)⁻¹ : A)) * (x * c)) • ω := by
  have ht := regularImmersionTheta_eq (K := k) t
  rw [he] at ht
  exact (congrArg (fun η : deRhamModule k A 3 => x • η) ht).trans (selected_scale x _ c ω)

theorem selected_volume :
    selectedSymbol φ hm v =
      ((∏ j, (↑((u) j)⁻¹ : Sec (s) (T))) * (g) (weight φ hm v * gradientEntry (P) 0)) •
      deRhamMap (g) 3 (volume (P) (hg 0)) := by
  have he := coordinate_triple (P) (hg 0) (g) 0
  rw [Fin.val_zero, pow_zero, one_mul, CycleQ2SharedIntrinsic.exteriorPullback_eq] at he
  have ht := (congrArg (fun w : Fin 3 → KaehlerDifferential k (Sec (s) (T)) =>
    exteriorPower.ιMulti (Sec (s) (T)) 3 w) (translated_differentials φ hm v)).trans he
  rw [map_mul]
  exact weighted_log (u) ((g) (weight φ hm v)) ((g) (gradientEntry (P) 0))
    (deRhamMap (g) 3 (volume (P) (hg 0))) ht

omit [CharZero k] in
private theorem form_diff {A R : Type} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (f : R →ₐ[k] A) (x y : R) (d : A) (ω : deRhamModule k A 3) :
    (d * f (x - y)) • ω = (d * f x) • ω - (d * f y) • ω := by
  rw [map_sub, mul_sub]
  exact sub_smul (d * f x) (d * f y) ω

/-- The selected logarithmic class and a monic quadratic numerator
differ by a signed sum of restrictions from the four faces. -/
theorem translated_symbol (hr : derivativeAt φ hm v ≠ 0) :
    ∃ l m : k, ∃ t : ∀ j : Fin 4, deRhamSec (s) ((U).inter (β ∘ j.succAbove)) 3,
      selectedSymbol φ hm v - translatedFormValue φ hm hg l m (a) =
        ∑ j : Fin 4, (-1 : ℤ) ^ j.val •
          deRhamSecRes (s) (opensInter_le_face (U).open_ β j) 3 (t j) := by
  obtain ⟨l, m, h⟩ := weight_gradient φ hm v hr
  obtain ⟨t, ht⟩ := ordered_faces φ hm hg (a)
    (weight φ hm v * gradientEntry (P) 0 - quadratic l m (mk (P) (X 0))) h
  refine ⟨l, m, t, ?_⟩
  rw [ht, form_diff, map_quadratic, selected_volume φ hm hg]
  rfl

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.translated_symbol

end

section

/-!
## The ordered trace of the selected point is one

The Čech class of the point symbol agrees with a class on the original
coordinate cover having ordered trace one. The class equality holds on
every common refinement.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2TopTraceInjective (extend_faces)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeEulerChartDerivations (Hyp)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace orderedSectionTrace_face)

variable {k : Type} [Field k] [CharZero k]

private theorem class_eq_of_faces {X : Scheme.{0}} [X.IsSeparated] (s : X ⟶ Spec (CommRingCat.of k))
    (U : FinAffineCover X) (β : Fin 4 → Fin U.m) (hβ : Function.Bijective β)
    (x y : cechObj s U.open_ 3 3)
    (hx : cechDiff s U.open_ 3 3 x = 0) (hy : cechDiff s U.open_ 3 3 y = 0)
    (t : ∀ j : Fin 4, deRhamSec s (U.inter (β ∘ j.succAbove)) 3)
    (ht : x β - y β = ∑ j : Fin 4, (-1 : ℤ) ^ j.val •
      deRhamSecRes s (opensInter_le_face U.open_ β j) 3 (t j)) :
    rowH s U x hx = rowH s U y hy := by
  obtain ⟨b, _, hb⟩ := extend_faces U (q := 2) β hβ.1 t
  let z := x - cechDiff s U.open_ 3 2 b
  have hz : cechDiff s U.open_ 3 3 z = 0 := by
    dsimp only [z]
    rw [map_sub, hx]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (cechDiff_comp_cechDiff s U.open_ 3 2) b).symm
  have he : z β = y β := by
    change x β - (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
      deRhamSecRes s (opensInter_le_face U.open_ β j) 3 (b (β ∘ j.succAbove))) = y β
    simp only [hb, ← ht, sub_sub_cancel]
  refine Eq.trans ?_ (class_eq_of_ordered s U β hβ z y hz hy he)
  let C := cechFormComplex s U 3
  apply (C.mkH_eq_mkH_iff 3 x z hx hz).mpr
  apply (C.mem_boundaries_succ_iff 2 _).mpr
  exact ⟨b, (sub_sub_cancel x (cechDiff s U.open_ 3 2 b)).symm⟩

omit [CharZero k] in
private theorem ordered_eq {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    (U : FinAffineCover X) (β : Fin 4 → Fin U.m)
    (F : deRhamSec s (U.inter β) 3 →ₗ[k] k)
    (hF : ∀ (j : Fin 4) (ω : deRhamSec s (U.inter (β ∘ j.succAbove)) 3),
      F (deRhamSecRes s (opensInter_le_face U.open_ β j) 3 ω) = 0)
    (z z' : cechObj s U.open_ 3 3)
    (hz : cechDiff s U.open_ 3 3 z = 0) (hz' : cechDiff s U.open_ 3 3 z' = 0)
    (h : rowH s U z hz = rowH s U z' hz') :
    F (z β) = F (z' β) := by
  let C := cechFormComplex s U 3
  obtain ⟨b, hb⟩ := (C.mem_boundaries_succ_iff 2 _).mp ((C.mkH_eq_mkH_iff 3 z z' hz hz').mp h)
  change cechObj s U.open_ 3 2 at b
  change cechDiff s U.open_ 3 2 b = z - z' at hb
  apply sub_eq_zero.mp
  rw [← map_sub]
  change F ((z - z') β) = 0
  rw [← hb]
  change F (∑ j : Fin 4, (-1 : ℤ) ^ j.val • deRhamSecRes s
      (opensInter_le_face U.open_ β j) 3 (b (β ∘ j.succAbove))) = 0
  rw [map_sum]
  simp only [map_zsmul, hF, smul_zero, Finset.sum_const_zero]

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

variable (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    [SmoothOfRelativeDimension 3 (toBase φ)]
    (v : Hyp (polynomial φ 0) →ₐ[k] k) (hr : derivativeAt φ hm v ≠ 0)

local notation "s" => toBase φ
local notation "a" => v ∘ horizontal φ
local notation "A" => translatedCover φ hm (a)
local notation "U" => V φ hm
local notation "β" => (id : Fin 4 → Fin 4)

include hr in
theorem selected_normalized (x : cechObj (s) (A).open_ 3 3)
    (hx : cechDiff (s) (A).open_ 3 3 x = 0) (he : x (β) = selectedSymbol φ hm v) :
    ∃ (z : cechObj (s) (U).open_ 3 3) (hz : cechDiff (s) (U).open_ 3 3 z = 0),
      orderedSectionTrace φ hg hm (z (I φ hm)) = 1 ∧
      SameClass (s) (A) (rowH (s) (A) x hx)
        (U) (rowH (s) (U) z hz) := by
  obtain ⟨l, m, t, ht⟩ := translated_symbol φ hm hg v hr
  have hc : rowH (s) (A) x hx = translatedClass φ hm hg l m (a) :=
    class_eq_of_faces (s) (A) (β) Function.bijective_id x (translatedRow φ hm hg l m (a)) hx
      (translatedRow_closed φ hm hg l m (a)) t (by rw [he, translatedRow_value]; exact ht)
  rw [hc]
  exact translated_normalized φ hm hg l m (a)

include hr in
/-- The trace normalization is independent of the representative chosen
on the original coordinate cover. -/
theorem selected_trace (x : cechObj (s) (A).open_ 3 3)
    (hx : cechDiff (s) (A).open_ 3 3 x = 0) (he : x (β) = selectedSymbol φ hm v)
    (z : cechObj (s) (U).open_ 3 3) (hz : cechDiff (s) (U).open_ 3 3 z = 0)
    (h : SameClass (s) (A) (rowH (s) (A) x hx)
      (U) (rowH (s) (U) z hz)) :
    orderedSectionTrace φ hg hm (z (I φ hm)) = 1 := by
  obtain ⟨z', hz', ht, h'⟩ := selected_normalized φ hm hg v hr x hx he
  have e := SameClass.trans (SameClass.symm h) h' (Refinement.id (U)) (Refinement.id (U))
  rw [Refinement.mapH_id, LinearMap.id_apply, LinearMap.id_apply] at e
  exact (ordered_eq (s) (U) (I φ hm) (orderedSectionTrace φ hg hm)
    (orderedSectionTrace_face φ hg hm) z z' hz hz' e).trans ht

end CycleQ2IncidencePointTrace
end

#print axioms CycleQ2IncidencePointTrace.selected_normalized
#print axioms CycleQ2IncidencePointTrace.selected_trace

end
