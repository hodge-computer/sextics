import Proposal.GeometricLiteralThreefoldLiftDifference
import Proposal.GeometricLiteralThreefoldHodgeCech
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Comparing normalizations of a lifted point on three charts

Given two normalizations of the same first-order point, rescale the first
by the original source coordinate times the second inverse coordinate.
This gives the second normalization, including its square-zero part.
For the varying sextic, the three localized pair rings agree on their
endpoint charts. In their simultaneous intersection the transported tangent
of the first edge plus the tangent of the second edge equals the native
long-edge tangent. The construction specializes on each marked triple open.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldTriangleLifts

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition

variable {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The source point, written with target homogeneous coordinate equal to one,
is the given target point. The witness inverts the full first-order coordinate. -/
def Normalizes {i j : Fin 4} (x : Lift i S) (y : Lift j S) : Prop :=
  ∃ (u : Jet S) (hu : u * linearValues i x.x j = 1), change x j u hu = y

theorem normalizedLift_normalizes (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) :
    Normalizes (canonical i (g.comp (sourceMap i k))) (normalizedLift i k g) :=
  ⟨↑(sourceUnit i k g)⁻¹, sourceUnit_normalizes i k g, rfl⟩

theorem normalizedLift_normalizes_of_source (i : Fin 4) (k : Fin 3)
    (g : FixedOverlap i k →ₐ[ℂ] S) (f : T i →ₐ[ℂ] S) (hf : g.comp (sourceMap i k) = f) :
    Normalizes (canonical i f) (normalizedLift i k g) := by
  subst f
  exact normalizedLift_normalizes i k g

/-- Two changes from the same lifted point determine a change from the
first target chart to the second. This also applies when chart indices coincide. -/
theorem normalizes_common_source {i j l : Fin 4} {x : Lift i S} {y : Lift j S} {z : Lift l S}
    (hxy : Normalizes x y) (hxz : Normalizes x z) : Normalizes y z := by
  obtain ⟨u, hu, rfl⟩ := hxy
  obtain ⟨v, hv, rfl⟩ := hxz
  let d := linearValues i x.x j
  let w := v * d
  have hwu : w * u = v := by
    calc
      w * u = v * (u * d) := by dsimp [w]; ring
      _ = v := by rw [show u * d = 1 from hu, mul_one]
  have he : linearValues j (changedCoordinate i j x.x u) l = u * linearValues i x.x l := by
    simpa only [eval_linearCoordinate, linearValues] using changed_linear i j x.x u hu l
  have hw : w * linearValues j (change x j u hu).x l = 1 := by
    change w * linearValues j (changedCoordinate i j x.x u) l = 1
    rw [he, ← mul_assoc, hwu, hv]
  obtain ⟨hw', hchange⟩ := change_comp i j l x u w hu hw
  refine ⟨w, hw, lift_ext (hchange.trans ?_)⟩
  exact congrArg (changedCoordinate i l x.x) hwu

namespace RingPush
open CategoryTheory CategoryTheory.Limits
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : A →+* C)
abbrev Ring := ↑(pushout (CommRingCat.ofHom f) (CommRingCat.ofHom g))
abbrev left : B →+* Ring f g := (pushout.inl (CommRingCat.ofHom f) (CommRingCat.ofHom g)).hom
abbrev right : C →+* Ring f g := (pushout.inr (CommRingCat.ofHom f) (CommRingCat.ofHom g)).hom

theorem common (a : A) : left f g (f a) = right f g (g a) :=
  ConcreteCategory.congr_hom (pushout.condition (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)) a

variable {U : Type} [CommRing U] (p : B →+* U) (q : C →+* U) (h : p.comp f = q.comp g)
def restrict : Ring f g →+* U :=
  (pushout.desc (CommRingCat.ofHom p) (CommRingCat.ofHom q) (CommRingCat.hom_ext h)).hom

theorem restrict_left (b : B) : restrict f g p q h (left f g b) = p b :=
  ConcreteCategory.congr_hom (pushout.inl_desc (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)
    (CommRingCat.ofHom p) (CommRingCat.ofHom q) (CommRingCat.hom_ext h)) b

theorem restrict_right (c : C) : restrict f g p q h (right f g c) = q c :=
  ConcreteCategory.congr_hom (pushout.inr_desc (f := CommRingCat.ofHom f) (g := CommRingCat.ofHom g)
    (CommRingCat.ofHom p) (CommRingCat.ofHom q) (CommRingCat.hom_ext h)) c
end RingPush

/- The affine fiber product of two spans with both endpoint charts matched. -/
namespace Endpoints
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  (s : A →+* B) (t : A →+* C) (u : D →+* B) (v : D →+* C)

abbrev ideal := Ideal.span (Set.range fun d : D => RingPush.left s t (u d) - RingPush.right s t (v d))
abbrev Ring := RingPush.Ring s t ⧸ ideal s t u v
abbrev left : B →+* Ring s t u v := (Ideal.Quotient.mk _).comp (RingPush.left s t)
abbrev right : C →+* Ring s t u v := (Ideal.Quotient.mk _).comp (RingPush.right s t)

theorem source : (left s t u v).comp s = (right s t u v).comp t :=
  RingHom.ext fun a => congrArg (Ideal.Quotient.mk _) (RingPush.common s t a)

theorem target (d : D) : left s t u v (u d) = right s t u v (v d) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨d, rfl⟩)

variable {V : Type} [CommRing V] (p : B →+* V) (q : C →+* V)
  (hs : p.comp s = q.comp t) (ht : p.comp u = q.comp v)

def restrict : Ring s t u v →+* V := by
  have hker : ideal s t u v ≤ RingHom.ker (RingPush.restrict s t p q hs) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d,rfl⟩
    change RingPush.restrict s t p q hs (_ - _) = 0
    rw [map_sub, RingPush.restrict_left, RingPush.restrict_right]
    exact sub_eq_zero.mpr (RingHom.congr_fun ht d)
  exact Ideal.Quotient.lift _ (RingPush.restrict s t p q hs) (fun a ha => hker ha)

theorem restrict_left (b : B) : restrict s t u v p q hs ht (left s t u v b) = p b :=
  RingPush.restrict_left s t p q hs b

theorem restrict_right (c : C) : restrict s t u v p q hs ht (right s t u v c) = q c :=
  RingPush.restrict_right s t p q hs c
end Endpoints

namespace MarkedTriangle

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open MvPolynomial CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldChartLift.MarkedSpread
open CycleQ2LiteralThreefoldTangentCoordinates (difference difference_change)
open CycleQ2IncidenceEtaleParameter (ParameterAlgebra)
open CycleQ2IncidenceDehomogenizedChart (ChartPolynomial)
open CycleQ2LiteralThreefoldResidueChartMaps (fixedTargetMap)
open CycleQ2GeometricSurfaceFirstOrder (dualMap)

/-- Successive chart pivot normalizations have the product inverse pivot,
including its square-zero part and the shifted weight-two coordinate. -/
theorem normalized_comp {R : Type*} [CommRing R] (i : Fin 4) (k m : Fin 3)
    (x : Index → Jet R) (t s : R) (ht : t * (x (some k)).fst = 1)
    (hs : s * (normalizedCoordinates i k x t (some m)).fst = 1) :
    let j := i.succAbove k
    let l := j.succAbove m
    let y := normalizedCoordinates i k x t
    let u := inverseJet (x (some k)) t
    let v := inverseJet (y (some m)) s
    (v*u) * linearValues i x l = 1 ∧
      normalizedCoordinates j m y s = changedCoordinate i l x (v*u) := by
  dsimp only
  let u := inverseJet (x (some k)) t
  let y := normalizedCoordinates i k x t
  let v := inverseJet (y (some m)) s
  have hlinear (a : Fin 4) : linearValues (i.succAbove k) y a = u * linearValues i x a := by
    refine Fin.succAboveCases (i.succAbove k) ?_ (fun b => ?_) a
    · simp only [linearValues, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact (inverseJet_mul _ _ ht).symm
    · simp only [linearValues, Fin.insertNth_apply_succAbove]
      exact mul_comm _ _
  have hv : v * linearValues (i.succAbove k) y ((i.succAbove k).succAbove m) = 1 := by
    rw [linearValues, Fin.insertNth_apply_succAbove]
    exact inverseJet_mul _ _ hs
  constructor
  · change (v*u) * _ = 1
    rw [mul_assoc, ← hlinear]
    exact hv
  · funext a
    cases a with
    | none =>
      change x none * u^2 * v^2 = x none * (v*u)^2
      ring
    | some a =>
      change linearValues (i.succAbove k) y _ * v = linearValues i x _ * (v*u)
      rw [hlinear]
      ring

/-- Tangent normalization includes the derivative of the inverse pivot. -/
theorem normalized_difference {R : Type*} [CommRing R] (i : Fin 4) (k : Fin 3)
    (x y : Index → Jet R) (h : ∀ a, (x a).fst = (y a).fst) (t : R)
    (ht : t * (y (some k)).fst = 1) (a : Index) :
    difference (normalizedCoordinates i k x t a) (normalizedCoordinates i k y t a) =
      normalizedCoordinates i k (fun b => difference (x b) (y b)) t a := by
  let u := inverseJet (x (some k)) t
  let v := inverseJet (y (some k)) t
  have hx : u * linearValues i x (i.succAbove k) = 1 := by
    rw [linearValues, Fin.insertNth_apply_succAbove]
    exact inverseJet_mul _ _ ((congrArg (t * ·) (h (some k))).trans ht)
  have hy : v * linearValues i y (i.succAbove k) = 1 := by
    rw [linearValues, Fin.insertNth_apply_succAbove]
    exact inverseJet_mul _ _ ht
  have hd : difference u v = inverseJet (difference (x (some k)) (y (some k))) t := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(t^2 * _) - -(t^2 * _) = -(t^2 * (_ - _))
      ring
  have H := congrFun (difference_change i (i.succAbove k) x y u v h hx hy).2 a
  rw [hd] at H
  exact H

/-- Restriction from the first marked chart to its full common overlap. -/
abbrev sourceRestriction (i : Fin 4) (k : Fin 3) :
    FamilyChart i →+* MarkedDifference.Ring i k :=
  (algebraMap (MarkedDifference.localizedSource i k) (MarkedDifference.Ring i k)).comp
    (algebraMap (FamilyChart i) (MarkedDifference.localizedSource i k))

abbrev sourceInverse (i : Fin 4) (k : Fin 3) : MarkedDifference.Ring i k :=
  algebraMap (MarkedDifference.localizedSource i k) (MarkedDifference.Ring i k)
    (IsLocalization.Away.invSelf (familyTaylor i (X (some k))).fst)

theorem sourceInverse_mul (i : Fin 4) (k : Fin 3) :
    sourceInverse i k * sourceRestriction i k (familyTaylor i (X (some k))).fst = 1 := by
  let r := (familyTaylor i (X (some k))).fst
  let f := algebraMap (MarkedDifference.localizedSource i k) (MarkedDifference.Ring i k)
  have h := congrArg f (IsLocalization.Away.mul_invSelf (S := MarkedDifference.localizedSource i k) r)
  rw [map_mul, map_one] at h
  exact (mul_comm _ _).trans h

theorem source_X (i : Fin 4) (k : Fin 3) (a : Index) :
    MarkedDifference.source i k (X a) = normalizedCoordinates i k
      (fun b => dualMap (sourceRestriction i k) (familyTaylor i (X b))) (sourceInverse i k) a := by
  let g := algebraMap (MarkedDifference.localizedSource i k) (MarkedDifference.Ring i k)
  have h := congrArg (dualMap g)
    (CommonChart.coordinateTaylor_X (K := ParameterAlgebra) (MarkedOverlap.coordinates i k) a)
  exact h.trans (normalizedCoordinates_map i k _ _ g a)

/-- Both canonical overlap rings are restricted over the same middle chart.
Their affine pushout imposes agreement on that entire chart and retains the
inverted chart coordinates and denominators from each of the two overlaps. -/
abbrev Ring (i : Fin 4) (k m : Fin 3) :=
  RingPush.Ring (MarkedDifference.targetRestriction i k) (sourceRestriction (i.succAbove k) m)

abbrev left (i : Fin 4) (k m : Fin 3) : MarkedDifference.Ring i k →+* Ring i k m :=
  RingPush.left _ _
abbrev right (i : Fin 4) (k m : Fin 3) : MarkedDifference.Ring (i.succAbove k) m →+* Ring i k m :=
  RingPush.right _ _

abbrev first (i : Fin 4) (k m : Fin 3) (a : Index) : Jet (Ring i k m) :=
  dualMap (left i k m) (MarkedDifference.source i k (X a))
abbrev middle (i : Fin 4) (k m : Fin 3) (a : Index) : Jet (Ring i k m) :=
  dualMap (left i k m) (MarkedDifference.target i k (X a))
abbrev last (i : Fin 4) (k m : Fin 3) (a : Index) : Jet (Ring i k m) :=
  dualMap (right i k m) (MarkedDifference.target (i.succAbove k) m (X a))
abbrev nextInverse (i : Fin 4) (k m : Fin 3) : Ring i k m :=
  right i k m (sourceInverse (i.succAbove k) m)

private theorem middle_eq (i : Fin 4) (k m : Fin 3) (a : Index) :
    middle i k m a = dualMap ((right i k m).comp (sourceRestriction (i.succAbove k) m))
      (familyTaylor (i.succAbove k) (X a)) := by
  apply TrivSqZeroExt.ext <;> exact RingPush.common _ _ _

private theorem middle_inv (i : Fin 4) (k m : Fin 3) :
    nextInverse i k m * (middle i k m (some m)).fst = 1 := by
  rw [middle_eq]
  change right i k m _ * right i k m _ = 1
  rw [← map_mul, sourceInverse_mul, map_one]

private theorem first_reduction (i : Fin 4) (k m : Fin 3) (a : Index) :
    (first i k m a).fst = (middle i k m a).fst :=
  congrArg (left i k m) (MarkedDifference.reduction i k (X a))

/-- The canonical middle jet, normalized on the left of the pushout, is
the restriction of the original source of the second edge on the right. -/
theorem middle_change (i : Fin 4) (k m : Fin 3) (a : Index) :
    normalizedCoordinates (i.succAbove k) m (middle i k m) (nextInverse i k m) a =
      dualMap (right i k m) (MarkedDifference.source (i.succAbove k) m (X a)) := by
  rw [source_X, normalizedCoordinates_map, funext (middle_eq i k m)]
  rfl

def finalFirst (i : Fin 4) (k m : Fin 3) : Index → Jet (Ring i k m) :=
  normalizedCoordinates (i.succAbove k) m (first i k m) (nextInverse i k m)

def firstTangent (i : Fin 4) (k m : Fin 3) : Index → Jet (Ring i k m) :=
  fun b => difference (first i k m b) (middle i k m b)

theorem firstTangent_snd (i : Fin 4) (k m : Fin 3) (a : Index) :
    (firstTangent i k m a).snd = left i k m (MarkedDifference.coefficient i k (X a)) :=
  (map_sub (left i k m) _ _).symm

/-- Three original marked jets in the last chart. The first edge is the
normalized first-chart tangent, and the second is the restricted native
middle-to-last tangent. -/
theorem face (i : Fin 4) (k m : Fin 3) (a : Index) :
    (finalFirst i k m a).snd - (last i k m a).snd =
      (normalizedCoordinates (i.succAbove k) m (firstTangent i k m) (nextInverse i k m) a).snd +
      right i k m (MarkedDifference.coefficient (i.succAbove k) m (X a)) := by
  have hd := congrArg TrivSqZeroExt.snd (normalized_difference (i.succAbove k) m
    (first i k m) (middle i k m) (first_reduction i k m) (nextInverse i k m) (middle_inv i k m) a)
  rw [middle_change] at hd
  change (finalFirst i k m a).snd - right i k m _ =
    (normalizedCoordinates (i.succAbove k) m (firstTangent i k m) (nextInverse i k m) a).snd at hd
  rw [← hd]
  change _ = _ + right i k m (_ - _)
  rw [map_sub]
  change _ - right i k m _ = _ - right i k m _ + (right i k m _ - right i k m _)
  abel

abbrev original (i : Fin 4) (k m : Fin 3) (a : Index) : Jet (Ring i k m) :=
  dualMap ((left i k m).comp (sourceRestriction i k)) (familyTaylor i (X a))

private theorem first_eq (i : Fin 4) (k m : Fin 3) (a : Index) :
    first i k m a = normalizedCoordinates i k (original i k m) (left i k m (sourceInverse i k)) a := by
  unfold first
  rw [source_X, normalizedCoordinates_map]
  rfl

/-- The first jet in the last chart is a single direct normalization of
the original varying jet by a genuine inverse of its last coordinate. -/
theorem finalFirst_direct (i : Fin 4) (k m : Fin 3) :
    ∃ u : Jet (Ring i k m), u * linearValues i (original i k m) ((i.succAbove k).succAbove m) = 1 ∧
      finalFirst i k m = changedCoordinate i ((i.succAbove k).succAbove m) (original i k m) u := by
  have h1 : left i k m (sourceInverse i k) * (original i k m (some k)).fst = 1 := by
    change left i k m _ * left i k m _ = 1
    rw [← map_mul, sourceInverse_mul, map_one]
  have h2 : nextInverse i k m * (first i k m (some m)).fst = 1 :=
    (congrArg (nextInverse i k m * ·) (first_reduction i k m (some m))).trans (middle_inv i k m)
  rw [funext (first_eq i k m)] at h2
  unfold finalFirst
  rw [funext (first_eq i k m)]
  exact ⟨_, normalized_comp i k m (original i k m) (left i k m (sourceInverse i k))
    (nextInverse i k m) h1 h2⟩

/-- Any restriction compatible with the first chart sends the iterated
normalization to the native source on the long edge, in both jet components. -/
theorem long_source {V : Type} [CommRing V] (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (p : Ring i k m →+* V) (q : MarkedDifference.Ring i n →+* V)
    (hp : p.comp ((left i k m).comp (sourceRestriction i k)) = q.comp (sourceRestriction i n))
    (a : Index) :
    dualMap p (finalFirst i k m a) = dualMap q (MarkedDifference.source i n (X a)) := by
  obtain ⟨u, hu, he⟩ := finalFirst_direct i k m
  let x := fun b : Index => dualMap (q.comp (sourceRestriction i n)) (familyTaylor i (X b))
  let w := inverseJet (x (some n)) (q (sourceInverse i n))
  have hx (b : Index) : dualMap p (original i k m b) = x b := by
    apply TrivSqZeroExt.ext <;> exact RingHom.congr_fun hp _
  rw [hl, linearValues, Fin.insertNth_apply_succAbove] at hu
  have hpu := congrArg (dualMap p) hu
  rw [map_mul, map_one, hx] at hpu
  have hw : w * x (some n) = 1 := by
    apply inverseJet_mul
    change q _ * q _ = 1
    rw [← map_mul, sourceInverse_mul, map_one]
  have heq : dualMap p u = w := by
    calc
      dualMap p u = dualMap p u * (w * x (some n)) := by rw [hw, mul_one]
      _ = w * (dualMap p u * x (some n)) := by ring
      _ = w := by rw [hpu, mul_one]
  let z := fun b : Index => dualMap (sourceRestriction i n) (familyTaylor i (X b))
  calc
    _ = dualMap p (changedCoordinate i ((i.succAbove k).succAbove m) (original i k m) u a) :=
      congrArg (dualMap p) (congrFun he a)
    _ = changedCoordinate i ((i.succAbove k).succAbove m)
        (fun b => dualMap p (original i k m b)) (dualMap p u) a :=
      map_changedCoordinate (dualMap p) i _ _ _ a
    _ = changedCoordinate i ((i.succAbove k).succAbove m) x (dualMap p u) a :=
      congrArg (fun y => changedCoordinate i ((i.succAbove k).succAbove m) y (dualMap p u) a) (funext hx)
    _ = changedCoordinate i ((i.succAbove k).succAbove m) x w a :=
      congrArg (fun t => changedCoordinate i ((i.succAbove k).succAbove m) x t a) heq
    _ = changedCoordinate i (i.succAbove n) x w a :=
      congrArg (fun j => changedCoordinate i j x w a) hl
    _ = dualMap q (normalizedCoordinates i n z (sourceInverse i n) a) :=
      (normalizedCoordinates_map i n z (sourceInverse i n) q a).symm
    _ = _ := congrArg (dualMap q) (source_X i n a).symm


/-- After matching the two endpoint chart restrictions, all three terms
are the original pairwise relative tangent coefficients in the last chart. -/
theorem native_face {V : Type} [CommRing V] (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (p : Ring i k m →+* V) (q : MarkedDifference.Ring i n →+* V)
    (hp : p.comp ((left i k m).comp (sourceRestriction i k)) = q.comp (sourceRestriction i n))
    (ht : ∀ a : Index, dualMap p (last i k m a) = dualMap q (MarkedDifference.target i n (X a)))
    (a : Index) :
    q (MarkedDifference.coefficient i n (X a)) =
      p (normalizedCoordinates (i.succAbove k) m (firstTangent i k m) (nextInverse i k m) a).snd +
      (p.comp (right i k m)) (MarkedDifference.coefficient (i.succAbove k) m (X a)) := by
  have hs := congrArg TrivSqZeroExt.snd (long_source i k m n hl p q hp a)
  have hlast := congrArg TrivSqZeroExt.snd (ht a)
  have hface := congrArg p (face i k m a)
  rw [map_sub, map_add] at hface
  change p _ = q _ at hs hlast
  change q (_ - _) = _ + p _
  rw [map_sub, ← hs, ← hlast]
  exact hface

def castChart {i j : Fin 4} (e : i = j) : FamilyChart i →+* FamilyChart j := by
  subst j
  exact RingHom.id _

private theorem cast_jet {i j : Fin 4} (e : i = j) (a : Index) :
    dualMap (castChart e) (familyTaylor i (X a)) = familyTaylor j (X a) := by
  subst j
  rfl

abbrev firstChart (i : Fin 4) (k m : Fin 3) := (left i k m).comp (sourceRestriction i k)

abbrev lastChart (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :=
  ((right i k m).comp (MarkedDifference.targetRestriction (i.succAbove k) m)).comp (castChart hl.symm)

/-- All three native localized pair rings with their three endpoint charts
matched, representing the simultaneous intersection. -/
def FullRing (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :=
  Endpoints.Ring (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl) (MarkedDifference.targetRestriction i n)

instance fullRingCommRing (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    CommRing (FullRing i k m n hl) := by
  unfold FullRing
  infer_instance

abbrev shortEdges (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    Ring i k m →+* FullRing i k m n hl :=
  Endpoints.left (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl) (MarkedDifference.targetRestriction i n)

abbrev longEdge (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    MarkedDifference.Ring i n →+* FullRing i k m n hl :=
  Endpoints.right (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl) (MarkedDifference.targetRestriction i n)

theorem full_target (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n) (a : Index) :
    dualMap (shortEdges i k m n hl) (last i k m a) =
      dualMap (longEdge i k m n hl) (MarkedDifference.target i n (X a)) := by
  let f := (right i k m).comp (MarkedDifference.targetRestriction (i.succAbove k) m)
  have h := congrArg (dualMap ((shortEdges i k m n hl).comp f)) (cast_jet hl.symm a).symm
  refine h.trans ?_
  apply TrivSqZeroExt.ext
  · exact Endpoints.target (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl)
      (MarkedDifference.targetRestriction i n) (familyTaylor (i.succAbove n) (X a)).fst
  · exact Endpoints.target (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl)
      (MarkedDifference.targetRestriction i n) (familyTaylor (i.succAbove n) (X a)).snd

/-- Coordinate-wise triangle identity for the three native relative
derivations in their simultaneous overlap ring, after transport to the last chart. -/
theorem full_face (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (a : Index) :
    longEdge i k m n hl (MarkedDifference.coefficient i n (X a)) =
      shortEdges i k m n hl (normalizedCoordinates (i.succAbove k) m
        (firstTangent i k m) (nextInverse i k m) a).snd +
      ((shortEdges i k m n hl).comp (right i k m)) (MarkedDifference.coefficient (i.succAbove k) m (X a)) :=
  native_face i k m n hl _ _ (Endpoints.source (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl) (MarkedDifference.targetRestriction i n)) (full_target i k m n hl) a

/-- Coefficients on the two-edge pushout restrict from its first edge. -/
scoped instance ringCoefficients (i : Fin 4) (k m : Fin 3) : Algebra ParameterAlgebra (Ring i k m) :=
  ((left i k m).comp (algebraMap ParameterAlgebra (MarkedDifference.Ring i k))).toAlgebra

def leftAlg (i : Fin 4) (k m : Fin 3) : MarkedDifference.Ring i k →ₐ[ParameterAlgebra] Ring i k m where
  toRingHom := left i k m
  commutes' _ := rfl

def rightAlg (i : Fin 4) (k m : Fin 3) : MarkedDifference.Ring (i.succAbove k) m →ₐ[ParameterAlgebra] Ring i k m where
  toRingHom := right i k m
  commutes' c := by
    let t := algebraMap ParameterAlgebra (FamilyChart (i.succAbove k)) c
    calc
      _ = right i k m (sourceRestriction (i.succAbove k) m t) :=
        congrArg (right i k m) ((MarkedDifference.sourceRestrictionAlg (i.succAbove k) m).commutes c).symm
      _ = left i k m (MarkedDifference.targetRestriction i k t) := (RingPush.common _ _ t).symm
      _ = _ := congrArg (left i k m) ((MarkedDifference.targetRestrictionAlg i k).commutes c)

/-- The simultaneous overlap has the same coefficient algebra on all three edges. -/
scoped instance fullCoefficients (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    Algebra ParameterAlgebra (FullRing i k m n hl) :=
  ((shortEdges i k m n hl).comp (algebraMap ParameterAlgebra (Ring i k m))).toAlgebra

def shortEdgesAlg (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    Ring i k m →ₐ[ParameterAlgebra] FullRing i k m n hl where
  toRingHom := shortEdges i k m n hl
  commutes' _ := rfl

theorem source_agreement (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    (shortEdges i k m n hl).comp (firstChart i k m) = (longEdge i k m n hl).comp (sourceRestriction i n) :=
  Endpoints.source (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl) (MarkedDifference.targetRestriction i n)

private theorem sourceAlg_apply (i : Fin 4) (k : Fin 3) (a : FamilyChart i) :
    MarkedDifference.sourceRestrictionAlg i k a = sourceRestriction i k a := rfl

private theorem targetAlg_apply (i : Fin 4) (k : Fin 3) (a : FamilyChart (i.succAbove k)) :
    MarkedDifference.targetRestrictionAlg i k a = MarkedDifference.targetRestriction i k a := rfl

private theorem source_scalar (i : Fin 4) (k : Fin 3) (c : ParameterAlgebra) :
    sourceRestriction i k (algebraMap ParameterAlgebra (FamilyChart i) c) =
      algebraMap ParameterAlgebra (MarkedDifference.Ring i k) c :=
  (sourceAlg_apply i k _).symm.trans ((MarkedDifference.sourceRestrictionAlg i k).commutes c)

private theorem scalar_full (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) (c : ParameterAlgebra) :
    algebraMap ParameterAlgebra (FullRing i k m n hl) c =
      shortEdges i k m n hl (left i k m (algebraMap ParameterAlgebra (MarkedDifference.Ring i k) c)) := rfl

def longEdgeAlg (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    MarkedDifference.Ring i n →ₐ[ParameterAlgebra] FullRing i k m n hl where
  toRingHom := longEdge i k m n hl
  commutes' c := by
    rw [scalar_full, ← source_scalar i n, ← source_scalar i k]
    exact (RingHom.congr_fun (source_agreement i k m n hl) (algebraMap ParameterAlgebra (FamilyChart i) c)).symm

theorem middle_agreement (i : Fin 4) (k m : Fin 3) :
    (left i k m).comp (MarkedDifference.targetRestriction i k) = (right i k m).comp (sourceRestriction (i.succAbove k) m) :=
  RingHom.ext (RingPush.common _ _)

theorem target_agreement (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    (shortEdges i k m n hl).comp (lastChart i k m n hl) =
      (longEdge i k m n hl).comp (MarkedDifference.targetRestriction i n) :=
  RingHom.ext (Endpoints.target (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl)
    (MarkedDifference.targetRestriction i n))

abbrev firstEdgeAlg (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    MarkedDifference.Ring i k →ₐ[ParameterAlgebra] FullRing i k m n hl :=
  (shortEdgesAlg i k m n hl).comp (leftAlg i k m)

abbrev middleEdgeAlg (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n) :
    MarkedDifference.Ring (i.succAbove k) m →ₐ[ParameterAlgebra] FullRing i k m n hl :=
  (shortEdgesAlg i k m n hl).comp (rightAlg i k m)

theorem full_middle (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (a : FamilyChart (i.succAbove k)) :
    firstEdgeAlg i k m n hl (MarkedDifference.targetRestrictionAlg i k a) =
      middleEdgeAlg i k m n hl (MarkedDifference.sourceRestrictionAlg (i.succAbove k) m a) :=
  by
    simp only [firstEdgeAlg, middleEdgeAlg, AlgHom.comp_apply, sourceAlg_apply, targetAlg_apply]
    exact congrArg (shortEdges i k m n hl) (RingHom.congr_fun (middle_agreement i k m) a)

theorem full_last (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (a : FamilyChart (i.succAbove n)) :
    middleEdgeAlg i k m n hl (MarkedDifference.targetRestrictionAlg (i.succAbove k) m (castChart hl.symm a)) =
      longEdgeAlg i k m n hl (MarkedDifference.targetRestrictionAlg i n a) :=
  RingHom.congr_fun (target_agreement i k m n hl) a

private theorem specialize_sourceRestriction (i : Fin 4) (k : Fin 3) {U : Type}
    [CommRing U] [Algebra ℂ U] (g : FixedOverlap i k →ₐ[ℂ] U) (u : FamilyChart i) :
    MarkedDifference.specialize i k g (sourceRestriction i k u) =
      (g.comp (sourceMap i k)) (closedSeedMap i u) := by
  calc
    _ = MarkedOverlap.specialize i k g (algebraMap (FamilyChart i) (MarkedDifference.localizedSource i k) u) :=
      IsLocalization.Away.lift_eq _ _ _
    _ = _ := IsLocalization.Away.lift_eq _ _ _

variable {U : Type} [CommRing U] [Algebra ℂ U]

/-- Every pair of fixed overlap restrictions agreeing on the middle chart
specializes the entire relative triple overlap. -/
def specialize (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U)
    (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) :
    Ring i k m →+* U :=
  RingPush.restrict _ _ (MarkedDifference.specialize i k g) (MarkedDifference.specialize _ m h)
    (RingHom.ext fun a => (MarkedDifference.specialize_targetRestriction i k g a).trans <|
      (AlgHom.congr_fun hc (closedSeedMap _ a)).trans (specialize_sourceRestriction _ m h a).symm)

theorem specialize_left (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : MarkedDifference.Ring i k) :
    specialize i k m g h hc (left i k m a) = MarkedDifference.specialize i k g a :=
  RingPush.restrict_left _ _ _ _ _ a

theorem specialize_right (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : MarkedDifference.Ring (i.succAbove k) m) :
    specialize i k m g h hc (right i k m a) = MarkedDifference.specialize _ m h a :=
  RingPush.restrict_right _ _ _ _ _ a

private theorem marked_source_X (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (a : Index) : dualMap (MarkedDifference.specialize i k g) (MarkedDifference.source i k (X a)) =
      (normalizedLift i k g).x a := by
  apply Eq.trans _ (MarkedOverlap.coordinates_seed i k g a)
  change dualMap (MarkedDifference.specialize i k g) (dualMap (algebraMap (MarkedDifference.localizedSource i k) (MarkedDifference.Ring i k)) (aeval (MarkedOverlap.coordinates i k)
    (X a : ChartPolynomial ParameterAlgebra))) = _
  rw [aeval_X]
  apply TrivSqZeroExt.ext <;> exact IsLocalization.Away.lift_eq _ _ _

private theorem marked_target_X (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (a : Index) : dualMap (MarkedDifference.specialize i k g) (MarkedDifference.target i k (X a)) =
      (canonical _ (g.comp (fixedTargetMap i k))).x a := by
  have h := congrArg (dualMap (g.comp (fixedTargetMap i k)).toRingHom)
    (familyTaylor_seed_coordinate (i.succAbove k) a)
  apply Eq.trans _ h
  apply TrivSqZeroExt.ext <;> exact MarkedDifference.specialize_targetRestriction i k g _

theorem specialize_first (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : Index) :
    dualMap (specialize i k m g h hc) (first i k m a) = (normalizedLift i k g).x a := by
  apply Eq.trans _ (marked_source_X i k g a)
  apply TrivSqZeroExt.ext <;> exact specialize_left i k m g h hc _

theorem specialize_middle (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : Index) :
    dualMap (specialize i k m g h hc) (middle i k m a) = (canonical _ (g.comp (fixedTargetMap i k))).x a := by
  apply Eq.trans _ (marked_target_X i k g a)
  apply TrivSqZeroExt.ext <;> exact specialize_left i k m g h hc _

theorem specialize_last (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : Index) :
    dualMap (specialize i k m g h hc) (last i k m a) = (canonical _ (h.comp (fixedTargetMap _ m))).x a := by
  apply Eq.trans _ (marked_target_X _ m h a)
  apply TrivSqZeroExt.ext <;> exact specialize_right i k m g h hc _

theorem specialize_finalFirst (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) (a : Index) :
    dualMap (specialize i k m g h hc) (finalFirst i k m a) =
      normalizedCoordinates (i.succAbove k) m (normalizedLift i k g).x
        (specialize i k m g h hc (nextInverse i k m)) a := by
  unfold finalFirst
  exact (normalizedCoordinates_map _ _ (first i k m) (nextInverse i k m) (specialize i k m g h hc) a).trans
    (congrArg (fun x : Index → Jet U => normalizedCoordinates (i.succAbove k) m x
      (specialize i k m g h hc (nextInverse i k m)) a) (funext (specialize_first i k m g h hc)))

/-- The specialization of the second inverse still inverts the actual
middle coordinate of the original marked lift. -/
theorem specialize_nextInverse_mul (i : Fin 4) (k m : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] U)
    (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U) (hc : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m)) :
    specialize i k m g h hc (nextInverse i k m) * ((canonical _ (g.comp (fixedTargetMap i k))).x (some m)).fst = 1 := by
  have hm := congrArg TrivSqZeroExt.fst (specialize_middle i k m g h hc (some m))
  have hinv := congrArg (specialize i k m g h hc) (middle_inv i k m)
  rw [map_mul, map_one] at hinv
  exact (congrArg (specialize i k m g h hc (nextInverse i k m) * ·) hm).symm.trans hinv

def castFixed {i j : Fin 4} (e : i = j) : T i →ₐ[ℂ] T j := by
  subst j
  exact AlgHom.id _ _

private theorem cast_seed {i j : Fin 4} (e : i = j) (a : FamilyChart i) :
    closedSeedMap j (castChart e a) = castFixed e (closedSeedMap i a) := by
  subst j
  rfl

/-- Three restrictions of the fixed native pair rings, agreeing on all
three fixed charts, specialize the full relative intersection. -/
def specializeFull (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n)
    (g : FixedOverlap i k →ₐ[ℂ] U) (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U)
    (r : FixedOverlap i n →ₐ[ℂ] U)
    (hm : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m))
    (hs : g.comp (sourceMap i k) = r.comp (sourceMap i n))
    (ht : (h.comp (fixedTargetMap (i.succAbove k) m)).comp (castFixed hl.symm) = r.comp (fixedTargetMap i n)) :
    FullRing i k m n hl →+* U := by
  refine Endpoints.restrict _ _ _ _ (specialize i k m g h hm) (MarkedDifference.specialize i n r) ?_ ?_
  · apply RingHom.ext
    intro a
    change specialize i k m g h hm (left i k m (sourceRestriction i k a)) = _
    rw [specialize_left, specialize_sourceRestriction]
    exact (AlgHom.congr_fun hs _).trans (specialize_sourceRestriction i n r a).symm
  · apply RingHom.ext
    intro a
    change specialize i k m g h hm (right i k m (MarkedDifference.targetRestriction _ m (castChart hl.symm a))) = _
    rw [specialize_right, MarkedDifference.specialize_targetRestriction, cast_seed]
    exact (AlgHom.congr_fun ht _).trans (MarkedDifference.specialize_targetRestriction i n r a).symm

section FixedEdges
variable (i : Fin 4) (k m n : Fin 3) (hl : (i.succAbove k).succAbove m = i.succAbove n)
  (g : FixedOverlap i k →ₐ[ℂ] U) (h : FixedOverlap (i.succAbove k) m →ₐ[ℂ] U)
  (r : FixedOverlap i n →ₐ[ℂ] U)
  (hm : g.comp (fixedTargetMap i k) = h.comp (sourceMap (i.succAbove k) m))
  (hs : g.comp (sourceMap i k) = r.comp (sourceMap i n))
  (ht : (h.comp (fixedTargetMap (i.succAbove k) m)).comp (castFixed hl.symm) = r.comp (fixedTargetMap i n))

theorem specializeFull_short (a : Ring i k m) :
    specializeFull i k m n hl g h r hm hs ht (shortEdges i k m n hl a) = specialize i k m g h hm a :=
  Endpoints.restrict_left (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl)
    (MarkedDifference.targetRestriction i n) (specialize i k m g h hm) (MarkedDifference.specialize i n r) _ _ a

theorem specializeFull_long (a : MarkedDifference.Ring i n) :
    specializeFull i k m n hl g h r hm hs ht (longEdge i k m n hl a) = MarkedDifference.specialize i n r a :=
  Endpoints.restrict_right (firstChart i k m) (sourceRestriction i n) (lastChart i k m n hl)
    (MarkedDifference.targetRestriction i n) (specialize i k m g h hm) (MarkedDifference.specialize i n r) _ _ a

/-- On the marked fiber, the long term is the actual first-to-last
difference between the normalized fixed source and canonical fixed target. -/
theorem specializeFull_long_coefficient (a : Index) :
    specializeFull i k m n hl g h r hm hs ht (longEdge i k m n hl (MarkedDifference.coefficient i n (X a))) =
      ((normalizedLift i n r).x a).snd - ((canonical (i.succAbove n) (r.comp (fixedTargetMap i n))).x a).snd :=
  (specializeFull_long i k m n hl g h r hm hs ht _).trans (MarkedDifference.coefficient_seed i n r a)
end FixedEdges

section NativeTriple
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn

private theorem chartAlgebraMap_castFixed (W : Threefold.Opens) (i j : Fin 4)
    (hi : W ≤ fixedOpen i) (hj : W ≤ fixedOpen j) (e : i = j) :
    (chartAlgebraMap j W hj).comp (castFixed e) = chartAlgebraMap i W hi := by
  subst j
  rfl

/-- The marked specialization exists on the actual triple-open section ring. -/
def nativeSpecialization (i : Fin 4) (k m n : Fin 3)
    (hl : (i.succAbove k).succAbove m = i.succAbove n) (W : Threefold.Opens)
    (hi : W ≤ fixedOpen i) (hj : W ≤ fixedOpen (i.succAbove k))
    (hlast : W ≤ fixedOpen ((i.succAbove k).succAbove m)) : FullRing i k m n hl →+* RingOn W := by
  have hn : W ≤ fixedOpen (i.succAbove n) := hl ▸ hlast
  refine specializeFull i k m n hl (overlapAlgebraMap i k W (le_inf hi hj))
    (overlapAlgebraMap (i.succAbove k) m W (le_inf hj hlast))
    (overlapAlgebraMap i n W (le_inf hi hn)) ?_ ?_ ?_
  · exact (overlapAlgebraMap_target i k W _).trans (overlapAlgebraMap_source _ m W _).symm
  · exact (overlapAlgebraMap_source i k W _).trans (overlapAlgebraMap_source i n W _).symm
  · rw [overlapAlgebraMap_target, overlapAlgebraMap_target]
    exact chartAlgebraMap_castFixed W _ _ _ _ hl.symm
end NativeTriple

end MarkedTriangle

end CycleQ2LiteralThreefoldTriangleLifts
end

#print axioms CycleQ2LiteralThreefoldTriangleLifts.normalizedLift_normalizes_of_source
#print axioms CycleQ2LiteralThreefoldTriangleLifts.normalizes_common_source

#print axioms CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle.face
#print axioms CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle.finalFirst_direct
#print axioms CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle.specialize_finalFirst

#print axioms CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle.full_face
#print axioms CycleQ2LiteralThreefoldTriangleLifts.MarkedTriangle.nativeSpecialization
