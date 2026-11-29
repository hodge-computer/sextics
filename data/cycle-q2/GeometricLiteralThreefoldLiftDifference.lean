import Proposal.GeometricLiteralThreefoldTangentCoordinates
import Proposal.GeometricLiteralThreefoldLiftTransition

/-!
# The differences of first-order coordinate lifts

Two normalized lifts of the same point of the fixed sextic differ by an
intrinsic tangent derivation. On three lifts in a common weight-one chart,
these derivations satisfy the additive overlap identity.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldLiftDifference

open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldKodairaSpencer CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldTangentCoordinates

variable {i : Fin 4} {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The first-order coordinates lie over the prescribed point of the fixed chart. -/
def LiesOver (x : Lift i S) (f : T i →ₐ[ℂ] S) : Prop :=
  ∀ a, (x.x a).fst = f (q i (X a))

theorem canonical_liesOver (i : Fin 4) (f : T i →ₐ[ℂ] S) : LiesOver (canonical i f) f :=
  canonical_fst i f

theorem eval_fst (x : Lift i S) (f : T i →ₐ[ℂ] S) (hx : LiesOver x f) (p : P) :
    (aeval x.x p).fst = f (q i p) := by
  have h : (TrivSqZeroExt.fstHom ℂ S S).comp (aeval x.x) = f.comp (q i) := by
    apply MvPolynomial.algHom_ext
    intro a
    simpa only [AlgHom.comp_apply, aeval_X, TrivSqZeroExt.fstHom_apply] using hx a
  exact AlgHom.congr_fun h p

/-- The second component of an algebra-valued jet is a derivation over its coefficient ring. -/
def jetDerivationOver {K A S : Type*} [CommRing K] [CommRing A] [CommRing S] [Algebra K A]
    [Algebra K S] [Algebra A S] (v : A →ₐ[K] Jet S) (hv : ∀ a, (v a).fst = algebraMap A S a) :
    Derivation K A S where
  toFun a := (v a).snd
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    change algebraMap K S c * (v a).snd + 0 * (v a).fst = c • (v a).snd
    rw [zero_mul, add_zero, Algebra.smul_def]
  map_one_eq_zero' := by
    change (v 1).snd = 0
    rw [map_one]
    rfl
  leibniz' a b := by
    change (v (a*b)).snd = a • (v b).snd + b • (v a).snd
    rw [map_mul v]
    change (v a).fst * (v b).snd + (v a).snd * (v b).fst = a • (v b).snd + b • (v a).snd
    rw [hv, hv, Algebra.smul_def, Algebra.smul_def]
    ring

/-- The infinitesimal coordinate of a dual point over a fixed complex algebra map. -/
def jetDerivation {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra A S]
    (v : A →ₐ[ℂ] Jet S) (hv : ∀ a, (v a).fst = algebraMap A S a) : Derivation ℂ A S :=
  jetDerivationOver v hv

section AlongPoint

variable [Algebra (T i) S] [IsScalarTower ℂ (T i) S]

abbrev point : T i →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ (T i) S

/-- The difference is a tangent vector along the map to the fixed threefold. -/
def tangent (x y : Lift i S) (hx : LiesOver x point) (hy : LiesOver y point) :
    Derivation ℂ (T i) S :=
  jetDerivation (tangentPoint x y (fun a => (hx a).trans (hy a).symm)) (by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change (tangentPoint x y _ (q i p)).fst = _
    rw [tangentPoint_mk]
    exact eval_fst x point hx p)

theorem tangent_mk (x y : Lift i S) (hx : LiesOver x point) (hy : LiesOver y point) (p : P) :
    tangent x y hx hy (q i p) = (aeval x.x p).snd - (aeval y.x p).snd :=
  congrArg TrivSqZeroExt.snd (tangentPoint_mk x y (fun a => (hx a).trans (hy a).symm) p)

theorem tangent_cocycle (x y z : Lift i S)
    (hx : LiesOver x point) (hy : LiesOver y point) (hz : LiesOver z point) :
    tangent x z hx hz = tangent x y hx hy + tangent y z hy hz := by
  ext a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change tangent x z hx hz (q i p) = tangent x y hx hy (q i p) + tangent y z hy hz (q i p)
  simp only [tangent_mk]
  abel

end AlongPoint

namespace CommonChart
open MvPolynomial
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
abbrev Poly (K : Type) [CommRing K] := MvPolynomial (Option (Fin 3)) K

/-- Evaluation of the polynomial algebra at first-order coordinates over its coefficient ring. -/
abbrev coordinateTaylor (x : Option (Fin 3) → Jet S) : Poly K →ₐ[K] Jet S := aeval x

theorem coordinateTaylor_X (x : Option (Fin 3) → Jet S) (a : Option (Fin 3)) :
    coordinateTaylor (K := K) x (X a) = x a := aeval_X _ _

abbrev Deforms (z : Poly K →ₐ[K] Jet S) (F B : Poly K) :=
  z F = TrivSqZeroExt.inr 1 * z B

theorem deforms_of_coordinates [Algebra ℂ K] [Algebra ℂ S] [IsScalarTower ℂ K S]
    (x : Option (Fin 3) → Jet S) (F : Poly K) (B : Poly ℂ)
    (h : aeval x F = (TrivSqZeroExt.inr 1 : Jet S) * aeval x B) :
    Deforms (coordinateTaylor x) F (MvPolynomial.map (algebraMap ℂ K) B) := by
  unfold Deforms coordinateTaylor
  rw [MvPolynomial.aeval_map_algebraMap]
  exact h

variable (F B d : Poly K) (z : Poly K →ₐ[K] Jet S)
abbrev base : Poly K →+* S := (TrivSqZeroExt.fstHom K S S).toRingHom.comp z.toRingHom
abbrev Common := Localization.Away (base z d)
abbrev Target := Localization.Away d ⧸ Ideal.span {algebraMap (Poly K) (Localization.Away d) F}
abbrev baseMap : Poly K →+* Common d z := (algebraMap S (Common d z)).comp (base z)

private theorem denom_unit : IsUnit (baseMap d z d) :=
  IsLocalization.Away.algebraMap_isUnit (base z d)

abbrev locMap : Localization.Away d →+* Common d z :=
  IsLocalization.Away.lift d (denom_unit d z)

private theorem locMap_base (p : Poly K) :
    locMap d z (algebraMap (Poly K) (Localization.Away d) p) = baseMap d z p :=
  IsLocalization.Away.lift_eq d (denom_unit d z) p

variable (hz : z F = TrivSqZeroExt.inr 1 * z B)

include hz in
private theorem locMap_F : locMap d z (algebraMap (Poly K) (Localization.Away d) F) = 0 := by
  rw [locMap_base]
  change algebraMap S (Common d z) (z F).fst = 0
  rw [hz]
  change algebraMap S (Common d z) (0 * _) = 0
  rw [zero_mul, map_zero]

def targetMap (hz : z F = TrivSqZeroExt.inr 1 * z B) : Target F d →+* Common d z :=
  Ideal.Quotient.lift _ (locMap d z) <|
    fun _ hp => (Ideal.span_singleton_le_iff_mem (RingHom.ker (locMap d z))).mpr
      (locMap_F F B d z hz) hp

abbrev targetBase (p : Poly K) : Target F d :=
  Ideal.Quotient.mk _ (algebraMap (Poly K) (Localization.Away d) p)

theorem targetMap_base (p : Poly K) : targetMap F B d z hz (targetBase F d p) = baseMap d z p :=
  locMap_base d z p

abbrev left : Poly K →+* Jet (Common d z) :=
  (dualMap (algebraMap S (Common d z))).comp z.toRingHom

/-- The common localization receives the target principal chart over the
original coefficient ring. -/
def targetMapAlg : Target F d →ₐ[K] Common d z where
  toRingHom := targetMap F B d z hz
  commutes' c := by
    change targetMap F B d z hz (targetBase F d (C c)) = _
    rw [targetMap_base]
    change algebraMap S (Common d z) (z (algebraMap K (Poly K) c)).fst = _
    rw [AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply K S (Common d z) c).symm

variable (τ : Poly K →ₐ[K] Jet (Target F d))
abbrev right : Poly K →+* Jet (Common d z) :=
  (dualMap (targetMap F B d z hz)).comp τ.toRingHom

variable (hτ : ∀ p, (τ p).fst = targetBase F d p)
include hτ in
theorem reduction (p : Poly K) : (left d z p).fst = (right F B d z hz τ p).fst := by
  change baseMap d z p = targetMap F B d z hz (τ p).fst
  rw [hτ, targetMap_base]

def difference (p : Poly K) : Common d z := (left d z p).snd - (right F B d z hz τ p).snd

include hτ in
theorem difference_equation (hτF : τ F = TrivSqZeroExt.inr 1 * τ B) :
    difference F B d z hz τ F = 0 := by
  change algebraMap S (Common d z) (z F).snd - targetMap F B d z hz (τ F).snd = 0
  rw [hz, hτF]
  change algebraMap S (Common d z) (0 * _ + 1 * _) - targetMap F B d z hz (0 * _ + 1 * _) = 0
  simp only [zero_mul, one_mul, zero_add, sub_eq_zero]
  exact reduction F B d z hz τ hτ B

include hτ in
theorem difference_mul (a b : Poly K) :
    difference F B d z hz τ (a*b) =
      baseMap d z a * difference F B d z hz τ b + baseMap d z b * difference F B d z hz τ a := by
  let l := left d z
  let r := right F B d z hz τ
  change (l (a*b)).snd - (r (a*b)).snd = _
  rw [map_mul, map_mul]
  change (baseMap d z a * (l b).snd + (l a).snd * baseMap d z b) -
    ((r a).fst * (r b).snd + (r a).snd * (r b).fst) =
      baseMap d z a * ((l b).snd - (r b).snd) + baseMap d z b * ((l a).snd - (r a).snd)
  have ha : baseMap d z a = (r a).fst := reduction F B d z hz τ hτ a
  have hb : baseMap d z b = (r b).fst := reduction F B d z hz τ hτ b
  rw [← ha, ← hb]
  ring

/-- The additive difference, taken over the common reduction, is an ordinary
dual point of the original varying hypersurface. -/
def tangentHom (hτ : ∀ p, (τ p).fst = targetBase F d p) : Poly K →+* Jet (Common d z) where
  toFun p := (baseMap d z p, difference F B d z hz τ p)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [difference]
  map_one' := by apply TrivSqZeroExt.ext <;> simp [difference]
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change difference F B d z hz τ (a+b) = difference F B d z hz τ a + difference F B d z hz τ b
      simp only [difference, map_add, TrivSqZeroExt.snd_add]
      abel
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change difference F B d z hz τ (a*b) = baseMap d z a * _ + _ * baseMap d z b
      rw [difference_mul F B d z hz τ hτ, mul_comm (baseMap d z b)]

def tangentPoint (hτ : ∀ p, (τ p).fst = targetBase F d p)
    (hτF : τ F = TrivSqZeroExt.inr 1 * τ B) :
    (Poly K ⧸ Ideal.span {F}) →+* Jet (Common d z) :=
  Ideal.Quotient.lift _ (tangentHom F B d z hz τ hτ) <| fun _ hp =>
    (Ideal.span_singleton_le_iff_mem (RingHom.ker (tangentHom F B d z hz τ hτ))).mpr (by
      change tangentHom F B d z hz τ hτ F = 0
      apply TrivSqZeroExt.ext
      · exact (locMap_base d z F).symm.trans (locMap_F F B d z hz)
      · exact difference_equation F B d z hz τ hτ hτF) hp


theorem difference_C (F B d : Poly K) (z : Poly K →ₐ[K] Jet S)
    (hz : z F = TrivSqZeroExt.inr 1 * z B) (τ : Poly K →ₐ[K] Jet (Target F d)) (c : K) :
    difference F B d z hz τ (C c) = 0 := by
  change algebraMap S (Common d z) (z (algebraMap K (Poly K) c)).snd -
    targetMap F B d z hz (τ (algebraMap K (Poly K) c)).snd = 0
  rw [AlgHom.commutes, AlgHom.commutes]
  change algebraMap S (Common d z) 0 - targetMap F B d z hz 0 = 0
  rw [map_zero, map_zero, sub_zero]

section

variable {K S V : Type} [CommRing K] [CommRing S] [CommRing V] [Algebra K S]
variable (F B d : Poly K) (z : Poly K →ₐ[K] Jet S)
variable (hz : z F = TrivSqZeroExt.inr 1 * z B)
variable (φ : S →+* V) (ψ : Target F d →+* V)
variable (hd : IsUnit (φ (base z d))) (hb : ∀ p, φ (base z p) = ψ (targetBase F d p))

def specialize : Common d z →+* V := IsLocalization.Away.lift _ hd

theorem specialize_base (p : Poly K) : specialize d z φ hd (baseMap d z p) = φ (base z p) :=
  IsLocalization.Away.lift_eq _ hd _

include hb in
theorem specialize_target (p : Target F d) : specialize d z φ hd (targetMap F B d z hz p) = ψ p := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective p
  let q := Ideal.Quotient.mk (Ideal.span {algebraMap (Poly K) (Localization.Away d) F})
  have h : ((specialize d z φ hd).comp (targetMap F B d z hz)).comp q = ψ.comp q := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro r
    change specialize d z φ hd (targetMap F B d z hz (targetBase F d r)) = _
    rw [targetMap_base, specialize_base]
    exact hb r
  exact DFunLike.congr_fun h x

include hb in
theorem difference_specialize (τ : Poly K →ₐ[K] Jet (Target F d)) (p : Poly K) :
    specialize d z φ hd (difference F B d z hz τ p) = φ (z p).snd - ψ (τ p).snd := by
  unfold difference
  rw [map_sub]
  change specialize d z φ hd (algebraMap S (Common d z) (z p).snd) -
    specialize d z φ hd (targetMap F B d z hz (τ p).snd) = _
  rw [specialize_target F B d z hz φ ψ hd hb, specialize, IsLocalization.Away.lift_eq]
end

section

variable {K S U : Type} [CommRing K] [CommRing S] [CommRing U] [Algebra K S] [Algebra ℂ U]
theorem specialize_eval (x : Index → Jet S) (φ : S →+* U) (σ : K →+* ℂ)
    (f : Poly ℂ →ₐ[ℂ] U) (hc : ∀ c, φ (algebraMap K S c) = algebraMap ℂ U (σ c))
    (hx : ∀ a, φ (x a).fst = f (X a)) (p : Poly K) :
    φ (base (aeval x) p) = f (map σ p) := by
  have h : φ.comp (base (aeval x)) = f.toRingHom.comp (map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (aeval x (C c : Poly K)).fst = f (map σ (C c))
      rw [aeval_C, MvPolynomial.map_C]
      exact (hc c).trans (f.commutes _).symm
    · intro a
      change φ (aeval x (X a : Poly K)).fst = f (map σ (X a))
      rw [aeval_X, MvPolynomial.map_X]
      exact hx a
  exact DFunLike.congr_fun h p
end

variable (hτF : τ F = TrivSqZeroExt.inr 1 * τ B)

/-- The relative infinitesimal point, retaining its coefficient-algebra structure. -/
def tangentPointAlg : (Poly K ⧸ Ideal.span {F}) →ₐ[K] Jet (Common d z) where
  __ := tangentPoint F B d z hz τ hτ hτF
  commutes' c := by
    apply TrivSqZeroExt.ext
    · change algebraMap S (Common d z) (z (algebraMap K (Poly K) c)).fst = algebraMap K (Common d z) c
      rw [AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply K S (Common d z) c).symm
    · exact difference_C F B d z hz τ c

def tangentDerivation :
    let v := tangentPointAlg F B d z hz τ hτ hτF
    letI := ((TrivSqZeroExt.fstHom K (Common d z) _).comp v).toRingHom.toAlgebra
    Derivation K (Poly K ⧸ Ideal.span {F}) (Common d z) :=
  let v := tangentPointAlg F B d z hz τ hτ hτF
  letI := ((TrivSqZeroExt.fstHom K (Common d z) _).comp v).toRingHom.toAlgebra
  jetDerivationOver v (fun _ => rfl)

namespace Moving
open MvPolynomial CycleQ2LiteralThreefoldChartLift
variable {K S U : Type} [CommRing K] [CommRing S] [CommRing U]
  [Algebra ℂ K] [Algebra ℂ U] [Algebra K S]
variable (s : K →ₐ[ℂ] U) (F B : Poly K) (f : RelativeLift.P)
  (c : Index → RelativeLift.T f) (g : RelativeLift.T f →ₐ[ℂ] U)
  (hF : map s.toRingHom F = map (algebraMap ℂ U) f)
  (hc : ∑ a, c a * RelativeLift.q f (pderiv a f) = 1)
variable (x : Index → Jet S) (φ : S →+* U)
variable (hφ : ∀ r, φ (algebraMap K S r) = s r)
  (hx : ∀ a, φ (x a).fst = g (RelativeLift.q f (X a)))

include hφ hx in
theorem evaluate_base (p : Poly K) :
    φ (base (aeval x) p) = RelativeTaylor.pointEvaluation s f g p := by
  have h : φ.comp (base (aeval x)) = RelativeTaylor.pointEvaluation s f g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change φ (aeval x (C r : Poly K)).fst = _
      rw [aeval_C, RelativeTaylor.pointEvaluation_constant]
      exact hφ r
    · intro a
      change φ (aeval x (X a : Poly K)).fst = _
      rw [aeval_X, RelativeTaylor.pointEvaluation_coordinate]
      exact hx a
  exact DFunLike.congr_fun h p

include hφ hx hF hc in
theorem denominator_unit :
    IsUnit (φ (base (aeval x) (RelativeLift.denominator F f c))) := by
  rw [evaluate_base s f g x φ hφ hx, RelativeTaylor.pointEvaluation_denominator s F f c g hF hc]
  exact isUnit_one

def lift : Common (RelativeLift.denominator F f c) (aeval x) →+* U :=
  specialize _ _ φ (denominator_unit s F f c g hF hc x φ hφ hx)

theorem lift_base (a : S) :
    lift s F f c g hF hc x φ hφ hx
      (algebraMap S (Common (RelativeLift.denominator F f c) (aeval x)) a) = φ a :=
  IsLocalization.Away.lift_eq _ (denominator_unit s F f c g hF hc x φ hφ hx) _

variable (hz : aeval x F = TrivSqZeroExt.inr 1 * aeval x B)

theorem lift_target (a : RelativeTaylor.ClosedChart F f c) :
    lift s F f c g hF hc x φ hφ hx
      (targetMap F B (RelativeLift.denominator F f c) (aeval x) hz a) =
      RelativeTaylor.movingPoint s F f c g hF hc a :=
  specialize_target F B _ _ hz φ _ _ (fun p =>
    (evaluate_base s f g x φ hφ hx p).trans
      (RelativeTaylor.movingPoint_base s F f c g hF hc p).symm) a

theorem lift_coefficient (T : Poly K →ₐ[K] Jet (RelativeTaylor.ClosedChart F f c)) (a : Index) :
    lift s F f c g hF hc x φ hφ hx
      (difference F B (RelativeLift.denominator F f c) (aeval x) hz T (X a)) =
      φ (x a).snd - RelativeTaylor.movingPoint s F f c g hF hc (T (X a)).snd := by
  have h := difference_specialize F B (RelativeLift.denominator F f c) (aeval x) hz φ _
    (denominator_unit s F f c g hF hc x φ hφ hx) (fun p =>
      (evaluate_base s f g x φ hφ hx p).trans
        (RelativeTaylor.movingPoint_base s F f c g hF hc p).symm) T (X a)
  simpa only [lift, aeval_X] using h

end Moving

end CommonChart

namespace MarkedDifference

open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftTransition
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceDehomogenizedChart
open MarkedSpread

abbrev targetIndex (i : Fin 4) (k : Fin 3) := i.succAbove k

abbrev localizedSource (i : Fin 4) (k : Fin 3) :=
  PivotOverlap (fun a : Index => familyTaylor i (X a)) k

abbrev sourceTaylor (i : Fin 4) (k : Fin 3) :=
  CommonChart.coordinateTaylor (K := ParameterAlgebra) (MarkedOverlap.coordinates i k)

abbrev testPolynomial (j : Fin 4) :=
  MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test j)

private theorem source_equation (i : Fin 4) (k : Fin 3) :
    CommonChart.Deforms (sourceTaylor i k) (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k)) :=
  CommonChart.deforms_of_coordinates (MarkedOverlap.coordinates i k) (familyEquation (targetIndex i k))
    (test (targetIndex i k)) (MarkedOverlap.coordinates_equation i k)

/-- Both marked lifts are defined on this further localization of the normalized overlap. -/
abbrev Ring (i : Fin 4) (k : Fin 3) :=
  CommonChart.Common (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k)

abbrev source (i : Fin 4) (k : Fin 3) :=
  CommonChart.left (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k)

abbrev target (i : Fin 4) (k : Fin 3) :=
  CommonChart.right (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k))
    (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k) (source_equation i k)
    (familyTaylor (targetIndex i k))

theorem reduction (i : Fin 4) (k : Fin 3) (p : ChartPolynomial ParameterAlgebra) :
    (source i k p).fst = (target i k p).fst :=
  CommonChart.reduction _ _ _ _ _ _ (fun _ => rfl) p

/-- Tangent coefficient obtained by subtracting the two relative lifts of a polynomial. -/
def coefficient (i : Fin 4) (k : Fin 3) (p : ChartPolynomial ParameterAlgebra) : Ring i k :=
  (source i k p).snd - (target i k p).snd

theorem coefficient_mul (i : Fin 4) (k : Fin 3) (a b : ChartPolynomial ParameterAlgebra) :
    coefficient i k (a*b) =
      (source i k a).fst * coefficient i k b + (source i k b).fst * coefficient i k a :=
  CommonChart.difference_mul _ _ _ _ _ _ (fun _ => rfl) a b

theorem coefficient_equation (i : Fin 4) (k : Fin 3) :
    coefficient i k (familyEquation (targetIndex i k)) = 0 :=
  CommonChart.difference_equation _ _ _ _ _ _ (fun _ => rfl) (familyTaylor_equation _)

/-- The relative difference defines a genuine dual point of the target sextic. -/
def tangentPoint (i : Fin 4) (k : Fin 3) :
    ChartPolynomial ParameterAlgebra ⧸ Ideal.span {familyEquation (targetIndex i k)} →+* Jet (Ring i k) :=
  CommonChart.tangentPoint (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k))
    (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k) (source_equation i k)
    (familyTaylor (targetIndex i k)) (fun _ => rfl) (familyTaylor_equation _)

/-- The relative tangent derivation along the common overlap, over the actual coefficient algebra. -/
abbrev tangent (i : Fin 4) (k : Fin 3) :=
  CommonChart.tangentDerivation (familyEquation (targetIndex i k)) (testPolynomial (targetIndex i k))
    (MarkedSpread.denominator (targetIndex i k)) (sourceTaylor i k) (source_equation i k)
    (familyTaylor (targetIndex i k)) (fun _ => rfl) (familyTaylor_equation _)

theorem tangent_mk (i : Fin 4) (k : Fin 3) (p : ChartPolynomial ParameterAlgebra) :
    tangent i k (Ideal.Quotient.mk _ p) = coefficient i k p := rfl

theorem coefficient_C (i : Fin 4) (k : Fin 3) (c : ParameterAlgebra) :
    coefficient i k (C c) = 0 :=
  CommonChart.difference_C _ _ _ _ _ _ c

open CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldResidueCoordinates (FixedOverlap)
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

variable {U : Type} [CommRing U] [Algebra ℂ U]

private abbrev seedTarget (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) :=
  (g.comp (fixedTargetMap i k)).toRingHom.comp (closedSeedMap (targetIndex i k))

private theorem specialize_basePoint (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (p : ChartPolynomial ParameterAlgebra) :
    MarkedOverlap.specialize i k g
      (algebraMap (FamilyChart i) (localizedSource i k) (familyBasePoint i p)) =
      (g.comp (sourceMap i k)) (q i (MvPolynomial.map seedMap p)) := by
  calc
    _ = (g.comp (sourceMap i k)) (closedSeedMap i (familyBasePoint i p)) :=
      IsLocalization.Away.lift_eq _ _ _
    _ = _ := congrArg (g.comp (sourceMap i k)) (closedSeedMap_basePoint i p)

private theorem specialize_scalar (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (r : ParameterAlgebra) :
    MarkedOverlap.specialize i k g (algebraMap ParameterAlgebra (localizedSource i k) r) =
      algebraMap ℂ U (seedMap r) := by
  have h := specialize_basePoint i k g (C r)
  have hc : familyBasePoint i (C r) = algebraMap _ _ r := (familyBasePointAlg i).commutes r
  rw [hc, ← IsScalarTower.algebraMap_apply, MvPolynomial.map_C] at h
  exact h.trans (((g.comp (sourceMap i k)).comp (q i)).commutes _)

private theorem seedTarget_base (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (p : ChartPolynomial ParameterAlgebra) :
    seedTarget i k g (familyBasePoint (targetIndex i k) p) =
      (g.comp (fixedTargetMap i k)) (q (targetIndex i k) (MvPolynomial.map seedMap p)) :=
  congrArg (g.comp (fixedTargetMap i k)) (closedSeedMap_basePoint _ p)

private theorem specialize_reduction (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (p : ChartPolynomial ParameterAlgebra) :
    MarkedOverlap.specialize i k g (CommonChart.base (sourceTaylor i k) p) =
      seedTarget i k g (familyBasePoint (targetIndex i k) p) := by
  rw [seedTarget_base]
  refine CommonChart.specialize_eval (MarkedOverlap.coordinates i k) (MarkedOverlap.specialize i k g)
    seedMap ((g.comp (fixedTargetMap i k)).comp (q (targetIndex i k))) (specialize_scalar i k g) ?_ p
  intro a
  exact (congrArg TrivSqZeroExt.fst (MarkedOverlap.coordinates_seed i k g a)).trans (normalizedLift_fst i k g a)


private theorem markedDenominator_unit (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) :
    IsUnit (MarkedOverlap.specialize i k g
      (CommonChart.base (sourceTaylor i k) (MarkedSpread.denominator (targetIndex i k)))) := by
  rw [specialize_reduction, seedTarget_base, MarkedSpread.denominator_seed, map_one]
  exact isUnit_one

/-- The new denominator has value one on the marked fiber, so the second
localization still restricts to every original fixed overlap. -/
abbrev specialize (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) : Ring i k →+* U :=
  CommonChart.specialize _ _ (MarkedOverlap.specialize i k g) (markedDenominator_unit i k g)

/-- The target principal chart embedded into the common overlap. -/
abbrev targetRestriction (i : Fin 4) (k : Fin 3) : FamilyChart (targetIndex i k) →+* Ring i k :=
  CommonChart.targetMap (familyEquation (targetIndex i k)) (testPolynomial _)
    (MarkedSpread.denominator _) (sourceTaylor i k) (source_equation i k)

/-- The two restrictions to the common principal open preserve the varying coefficients. -/
abbrev sourceRestrictionAlg (i : Fin 4) (k : Fin 3) : FamilyChart i →ₐ[ParameterAlgebra] Ring i k :=
  (IsScalarTower.toAlgHom ParameterAlgebra (localizedSource i k) (Ring i k)).comp
    (IsScalarTower.toAlgHom ParameterAlgebra (FamilyChart i) (localizedSource i k))

theorem targetRestriction_base (i : Fin 4) (k : Fin 3) (p : ChartPolynomial ParameterAlgebra) :
    targetRestriction i k (familyBasePoint (targetIndex i k) p) =
      algebraMap (localizedSource i k) (Ring i k) (sourceTaylor i k p).fst :=
  CommonChart.targetMap_base _ _ _ _ _ p

abbrev targetRestrictionAlg (i : Fin 4) (k : Fin 3) :
    FamilyChart (targetIndex i k) →ₐ[ParameterAlgebra] Ring i k :=
  CommonChart.targetMapAlg (familyEquation (targetIndex i k)) (testPolynomial _)
    (MarkedSpread.denominator _) (sourceTaylor i k) (source_equation i k)

/-- The reciprocal of the source pivot restricted to the common ring. -/
abbrev inversePivot (i : Fin 4) (k : Fin 3) : Ring i k :=
  algebraMap (localizedSource i k) (Ring i k)
    (IsLocalization.Away.invSelf (S := localizedSource i k) (familyTaylor i (X (some k))).fst)

theorem inversePivot_mul (i : Fin 4) (k : Fin 3) :
    inversePivot i k * sourceRestrictionAlg i k (familyBasePoint i (X (some k))) = 1 := by
  let p := (familyTaylor i (X (some k))).fst
  let g := algebraMap (localizedSource i k) (Ring i k)
  change g (IsLocalization.Away.invSelf p) * g (algebraMap (FamilyChart i) (localizedSource i k) p) = 1
  rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

private theorem overlap_fst {A S : Type} [CommRing A] [Algebra ℂ A] [CommRing S]
    (i : Fin 4) (k : Fin 3) (x : Index → Jet A) (g : PivotOverlap x k →+* S) (a : Index) :
    g (relativeOverlapJet i k x a).fst =
      CycleQ2LiteralThreefoldResidueCoordinates.changedCoordinate i (i.succAbove k)
        (fun b => g (algebraMap A (PivotOverlap x k) (x b).fst))
        (g (IsLocalization.Away.invSelf (S := PivotOverlap x k) (x (some k)).fst)) a := by
  let V := PivotOverlap x k
  let z := fun b => dualMap (algebraMap A V) (x b)
  let t := inverseJet (z (some k)) (IsLocalization.Away.invSelf (S := V) (x (some k)).fst)
  let φ := g.comp (TrivSqZeroExt.fstHom V V V).toRingHom
  exact map_changedCoordinate φ i (i.succAbove k) z t a

theorem targetRestriction_coordinate (i : Fin 4) (k : Fin 3) (a : Index) :
    targetRestrictionAlg i k (familyBasePoint (targetIndex i k) (X a)) =
      CycleQ2LiteralThreefoldResidueCoordinates.changedCoordinate i (targetIndex i k)
        (fun b => sourceRestrictionAlg i k (familyBasePoint i (X b))) (inversePivot i k) a := by
  change targetRestriction i k (familyBasePoint _ (X a)) = _
  rw [targetRestriction_base, CommonChart.coordinateTaylor_X]
  exact overlap_fst i k (fun b : Index => familyTaylor i (X b))
    (algebraMap (localizedSource i k) (Ring i k)) a

theorem specialize_targetRestriction (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (u : FamilyChart (targetIndex i k)) :
    specialize i k g (targetRestriction i k u) =
      (g.comp (fixedTargetMap i k)) (closedSeedMap (targetIndex i k) u) :=
  CommonChart.specialize_target (familyEquation (targetIndex i k)) (testPolynomial _)
    (MarkedSpread.denominator _) (sourceTaylor i k) (source_equation i k) (MarkedOverlap.specialize i k g)
    (seedTarget i k g) (markedDenominator_unit i k g) (specialize_reduction i k g) u

theorem specialize_coefficientScalar (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (r : ParameterAlgebra) :
    specialize i k g (algebraMap ParameterAlgebra (Ring i k) r) = algebraMap ℂ U (seedMap r) := by
  rw [IsScalarTower.algebraMap_apply ParameterAlgebra (localizedSource i k) (Ring i k)]
  exact (IsLocalization.Away.lift_eq _ (markedDenominator_unit i k g) _).trans
    (specialize_scalar i k g r)

theorem coefficient_seed (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U) (a : Index) :
    specialize i k g (coefficient i k (X a)) = ((normalizedLift i k g).x a).snd -
      ((canonical (targetIndex i k) (g.comp (fixedTargetMap i k))).x a).snd := by
  have h := CommonChart.difference_specialize (familyEquation (targetIndex i k)) (testPolynomial _)
    (MarkedSpread.denominator _) (sourceTaylor i k) (source_equation i k) (MarkedOverlap.specialize i k g)
    (seedTarget i k g) (markedDenominator_unit i k g) (specialize_reduction i k g)
    (familyTaylor (targetIndex i k)) (X a)
  have hs := congrArg TrivSqZeroExt.snd (MarkedOverlap.coordinates_seed i k g a)
  have ht := congrArg (fun v : Jet (T (targetIndex i k)) => (g.comp (fixedTargetMap i k)) v.snd)
    (familyTaylor_seed_coordinate (targetIndex i k) a)
  change _ = MarkedOverlap.specialize i k g (aeval (MarkedOverlap.coordinates i k)
    (X a : ChartPolynomial ParameterAlgebra)).snd - seedTarget i k g (familyTaylor _ (X a)).snd at h
  rw [aeval_X] at h
  exact h.trans (congrArg₂ (· - ·) hs ht)

section Time
open CycleQ2LiteralAbelJacobiEquations
variable (s : ParameterAlgebra →ₐ[ℂ] U) (hs : FixesSextic s)
variable (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)

private theorem time_coordinate (a : Index) :
    MarkedOverlap.timeMap s hs i k g (MarkedOverlap.coordinates i k a).fst =
      (g.comp (fixedTargetMap i k)) (q (targetIndex i k) (X a)) :=
  (congrArg TrivSqZeroExt.fst (MarkedOverlap.coordinates_time s hs i k g a)).trans (normalizedLift_fst i k g a)

/-- Evaluate the double localization on the fixed sextic with the moving
incidence coefficients. This map applies to the entire common chart ring. -/
abbrev timeMap : Ring i k →+* U :=
  CommonChart.Moving.lift s (familyEquation _) (seedF _) (seedWeights _) (g.comp (fixedTargetMap i k))
    (hs _) (seedWeights_identity _) (MarkedOverlap.coordinates i k) (MarkedOverlap.timeMap s hs i k g)
    (MarkedOverlap.timeMap_scalar s hs i k g) (time_coordinate s hs i k g)

theorem timeMap_scalar (r : ParameterAlgebra) :
    timeMap s hs i k g (algebraMap ParameterAlgebra (Ring i k) r) = s r := by
  apply (congrArg (timeMap s hs i k g)
    (IsScalarTower.algebraMap_apply ParameterAlgebra (localizedSource i k) (Ring i k) r)).trans
  exact (CommonChart.Moving.lift_base s _ _ _ _ (hs _) (seedWeights_identity _) _ _
    (MarkedOverlap.timeMap_scalar s hs i k g) (time_coordinate s hs i k g) _).trans
      (MarkedOverlap.timeMap_scalar s hs i k g r)

theorem timeMap_source (u : FamilyChart i) :
    timeMap s hs i k g (sourceRestrictionAlg i k u) = movingChart s hs i (g.comp (sourceMap i k)) u :=
  (CommonChart.Moving.lift_base s _ _ _ _ (hs _) (seedWeights_identity _) _ _
    (MarkedOverlap.timeMap_scalar s hs i k g) (time_coordinate s hs i k g) _).trans
      (MarkedOverlap.timeMap_base s hs i k g u)

theorem timeMap_target (u : FamilyChart (targetIndex i k)) :
    timeMap s hs i k g (targetRestriction i k u) = movingChart s hs _ (g.comp (fixedTargetMap i k)) u :=
  CommonChart.Moving.lift_target s _ _ _ _ _ (hs _) (seedWeights_identity _) _ _
    (MarkedOverlap.timeMap_scalar s hs i k g) (time_coordinate s hs i k g) (source_equation i k) u

theorem coefficient_time (a : Index) :
    timeMap s hs i k g (coefficient i k (X a)) =
      ((normalizedLift i k g).x a).snd - ((canonical (targetIndex i k) (g.comp (fixedTargetMap i k))).x a).snd := by
  let j := targetIndex i k
  let f := g.comp (fixedTargetMap i k)
  have h := CommonChart.Moving.lift_coefficient s (familyEquation j) (testPolynomial j)
    (seedF j) (seedWeights j) f (hs j) (seedWeights_identity j) _ _
    (MarkedOverlap.timeMap_scalar s hs i k g) (time_coordinate s hs i k g) (source_equation i k) (familyTaylor j) a
  have hv := congrArg TrivSqZeroExt.snd (MarkedOverlap.coordinates_time s hs i k g a)
  have ht := congrArg TrivSqZeroExt.snd (movingChart_jet s hs j f a)
  exact h.trans (congrArg₂ (· - ·) hv (ht.trans
    (congrArg (fun z : Jet (T j) => f z.snd) (familyTaylor_seed_coordinate j a))))

end Time

end MarkedDifference

end CycleQ2LiteralThreefoldLiftDifference
end

#print axioms CycleQ2LiteralThreefoldLiftDifference.tangent_mk
#print axioms CycleQ2LiteralThreefoldLiftDifference.tangent_cocycle

#print axioms CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.coefficient_equation
#print axioms CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.tangentPoint

#print axioms CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.coefficient_seed

#print axioms CycleQ2LiteralThreefoldLiftDifference.MarkedDifference.tangent_mk
