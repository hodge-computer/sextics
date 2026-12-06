import Proposal.GeometricOrientedChartEdge
import Proposal.GeometricFamilyDeformation

/-! The common localization of the two hypersurface lifts and its coordinate jets. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MvPolynomial CycleQ2LiteralThreefoldChartLift
open CycleQ2GeometricSurfaceFirstOrder (dualMap)
open CycleQ2LiteralThreefoldChartLift (Jet)
open CycleQ2LiteralThreefoldChartLift.RelativeLift (Index)
namespace CycleQ2LiteralThreefoldLiftTransition
open CycleQ2LiteralThreefoldResidueCoordinates
theorem map_linearValues {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin 4) (x : Index → R) (l : Fin 4) :
    f (linearValues i x l) = linearValues i (fun a => f (x a)) l := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l <;> simp [linearValues]

theorem map_changedCoordinate {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : Fin 4) (x : Index → R) (u : R) (a : Index) :
    f (changedCoordinate i j x u a) = changedCoordinate i j (fun a => f (x a)) (f u) a := by
  cases a with
  | none => simp [changedCoordinate]
  | some a =>
    change f (linearValues i x (j.succAbove a) * u) = _
    rw [map_mul, map_linearValues]
    rfl

variable {S U : Type*} [CommRing S] [CommRing U]
theorem normalizedCoordinates_map (i : Fin 4) (k : Fin 3)
    (x : Option (Fin 3) → Jet S) (t : S) (φ : S →+* U) (a : Option (Fin 3)) :
    dualMap φ (normalizedCoordinates i k x t a) =
      normalizedCoordinates i k (fun b => dualMap φ (x b)) (φ t) a := by
  unfold normalizedCoordinates
  rw [map_changedCoordinate]
  have h : dualMap φ (inverseJet (x (some k)) t) =
      inverseJet (dualMap φ (x (some k))) (φ t) := by
    apply TrivSqZeroExt.ext
    · rfl
    · change φ (-(t ^ 2 * _)) = -((φ t)^2 * φ _)
      rw [map_neg, map_mul, map_pow]
  rw [h]

theorem inverseJet_mul (z : Jet S) (t : S) (ht : t * z.fst = 1) :
    inverseJet z t * z = 1 := by
  apply TrivSqZeroExt.ext
  · exact ht
  · change t * z.snd + -(t^2 * z.snd) * z.fst = 0
    linear_combination -(t*z.snd)*ht

variable [Algebra ℂ S]
open CycleQ2IncidenceDehomogenizedChart CycleQ2GeometricIncidenceProj
/-- The marked deformation has the same equation in the normalized target
coordinates over the varying coefficient algebra. -/
theorem normalizedCoordinates_equation {K : Type} [CommRing K] [Algebra ℂ K]
    [Algebra K S] (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → Jet S) (t : S)
    (ht : t * (x (some k)).fst = 1)
    (F : MvPolynomial (Fin 5) K) (B : MvPolynomial (Fin 5) ℂ)
    (hF : F.IsWeightedHomogeneous geometricWeight 6)
    (hB : B.IsWeightedHomogeneous geometricWeight 6)
    (hx : aeval x (dehomogenize i F) = (TrivSqZeroExt.inr 1 : Jet S) *
      aeval x (dehomogenize i B)) :
    aeval (normalizedCoordinates i k x t) (dehomogenize (i.succAbove k) F) =
      (TrivSqZeroExt.inr 1 : Jet S) * aeval (normalizedCoordinates i k x t)
        (dehomogenize (i.succAbove k) B) := by
  let u := inverseJet (x (some k)) t
  have hu : u * linearValues i x (i.succAbove k) = 1 := by
    rw [linearValues, Fin.insertNth_apply_succAbove]
    exact inverseJet_mul _ _ ht
  unfold normalizedCoordinates
  rw [homogeneous_change_over i _ x u hu F hF, homogeneous_change_over i _ x u hu B hB, hx]
  ring

/-- Restriction of both parts of a relative jet along a coefficient-algebra map. -/
private def relativeJetMap {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra K L] [Algebra K M] (g : L →ₐ[K] M) : Jet L →ₐ[K] Jet M where
  __ := dualMap g.toRingHom
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact g.commutes c
    · exact map_zero g

private theorem relativeJetMap_eps {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra K L] [Algebra K M] (g : L →ₐ[K] M) :
    relativeJetMap g (TrivSqZeroExt.inr 1 : Jet L) = (TrivSqZeroExt.inr 1 : Jet M) := by
  apply TrivSqZeroExt.ext
  · exact map_zero g
  · exact map_one g

/-- Restriction of a varying chart Taylor map to a further algebra preserves
the marked deformation equation. -/
theorem relativeTaylor_equation {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    [Algebra ℂ K] [Algebra K L] [Algebra K M] [Algebra ℂ M] [IsScalarTower ℂ K M]
    (F : MvPolynomial Index K) (B : MvPolynomial Index ℂ)
    (τ : MvPolynomial Index K →ₐ[K] Jet L) (g : L →ₐ[K] M)
    (h : τ F = TrivSqZeroExt.inr 1 * τ (MvPolynomial.map (algebraMap ℂ K) B)) :
    let x := fun a : Index => dualMap g.toRingHom (τ (X a))
    aeval x F = (TrivSqZeroExt.inr 1 : Jet M) * aeval x B := by
  dsimp only
  let ρ := (relativeJetMap g).comp τ
  have hρ : aeval (fun a : Index => dualMap g.toRingHom (τ (X a))) = ρ := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [aeval_X]
    rfl
  rw [← MvPolynomial.aeval_map_algebraMap K _ B, hρ]
  change relativeJetMap g (τ F) = _ * relativeJetMap g (τ _)
  rw [h, map_mul, relativeJetMap_eps]

variable {L : Type} [CommRing L]
/-- Localization of a varying chart at the reduction of the new pivot. -/
abbrev PivotOverlap (x : Index → Jet L) (k : Fin 3) :=
  Localization.Away (x (some k)).fst

def relativeOverlapJet (i : Fin 4) (k : Fin 3) (x : Index → Jet L) :
    Index → Jet (PivotOverlap x k) :=
  normalizedCoordinates i k (fun b => dualMap (algebraMap L (PivotOverlap x k)) (x b))
    (IsLocalization.Away.invSelf (x (some k)).fst)

theorem relativeOverlapJet_specialize (i : Fin 4) (k : Fin 3) (x : Index → Jet L)
    (φ : L →+* U) (e : U) (he : e * φ (x (some k)).fst = 1) (a : Index) :
    let h : IsUnit (φ (x (some k)).fst) :=
      isUnit_iff_exists_inv.mpr ⟨e, (mul_comm _ _).trans he⟩
    let f := IsLocalization.Away.lift (S := PivotOverlap x k) (x (some k)).fst h
    dualMap f (relativeOverlapJet i k x a) =
      normalizedCoordinates i k (fun b => dualMap φ (x b)) e a := by
  intro h f
  unfold relativeOverlapJet
  rw [normalizedCoordinates_map]
  have hmap (b : L) : f (algebraMap L (PivotOverlap x k) b) = φ b :=
    IsLocalization.Away.lift_eq _ h b
  have hx (b : Index) : dualMap f (dualMap (algebraMap L (PivotOverlap x k)) (x b)) =
      dualMap φ (x b) := by
    apply TrivSqZeroExt.ext <;> exact hmap _
  rw [funext hx]
  have hi : f (IsLocalization.Away.invSelf (x (some k)).fst) = e := by
    apply h.mul_right_cancel
    have hm := congrArg f (IsLocalization.Away.mul_invSelf (S := PivotOverlap x k) (x (some k)).fst)
    rw [map_mul, map_one, hmap] at hm
    rw [mul_comm, hm, he]
  rw [hi]

end CycleQ2LiteralThreefoldLiftTransition

namespace CycleQ2LiteralThreefoldLiftDifference.CommonChart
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

/-- The coordinate formula used by both the incidence-relative and
fixed-sextic versions of the moving test. -/
def movingEdge (k : Type) [CommRing k] [Algebra k (Common d z)] (j : Fin 4)
    (c : Index → Target F d) : ⋀[Common d z]^2 (KaehlerDifferential k (Common d z)) :=
  let a := _root_.finSuccEquiv 3
  CycleQ2LiteralThreefoldTestEdges.orientedEdge k j
    (fun i => targetMap F B d z hz (targetBase F d (X (a i))))
    (fun i => targetMap F B d z hz (c (a i)))
    (fun i => difference F B d z hz τ (X (a i)))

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

end CycleQ2LiteralThreefoldLiftDifference.CommonChart
