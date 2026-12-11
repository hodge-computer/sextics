import Proposal.GeometricLiteralThreefoldVolumeVariationEvaluation
import Proposal.GeometricLiteralThreefoldDeformedFrame

/-! Restriction of the canonical lift's first variation to a further exact chart.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldVolumeVariationRestriction

open Module CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldResidueMinors
  CycleQ2LiteralThreefoldLiftDifference CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldDeformedVolume CycleQ2LiteralThreefoldDeformedFrame
  CycleQ2LiteralThreefoldCartan CycleQ2LiteralThreefoldVolumeVariationPatch
  CycleQ2LiteralThreefoldVolumeVariationEvaluation CycleQ2ExteriorSectionNaturality
  CycleQ2GeometricAffineOverlap CycleQ2GeometricExteriorSheaf

private theorem exterior_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] C)
    (w : CycleQ2LiteralThreefoldCartan.Forms A 3) :
    exteriorDifferentialMap g 3 (exteriorDifferentialMap f 3 w) =
      exteriorDifferentialMap (g.comp f) 3 w :=
  (exteriorMap_composition f.toRingHom g.toRingHom (g.comp f).toRingHom
    (differentialSemilinearMap f) (differentialSemilinearMap g)
    (differentialSemilinearMap (g.comp f)) (fun _ => rfl)
    (fun z => (differentialMap_comp f g z).symm) 3 w).symm

/-- The pulled-back residue coefficient gives the first variation in every
further exact differential frame. The map can in particular be any localization
of the pivot chart. -/
theorem canonical_variation_restrict {S : Type} [CommRing S] [Algebra ℂ S]
    (i j : Fin 4) (g : Patch i j →ₐ[ℂ] S)
    (b : Basis (Fin 3) S (OneForms S)) (u : Fin 3 → S)
    (hu : ∀ k, b k = KaehlerDifferential.D ℂ S (u k)) :
    firstVariation b (volume (canonical i (g.comp (patchMap i j))) (g.comp (patchMap i j))
      (canonical_liesOver i _)) =
    (g.comp (patchMap i j)) (chartCoefficient i) •
      exteriorDifferentialMap (g.comp (patchMap i j)) 3
        (CycleQ2LiteralThreefoldChartVolume.chartVolume i) := by
  let w := volume (canonical i (patchMap i j)) (patchMap i j) (canonical_liesOver i _)
  have hw : mapForms g 3 w =
      volume (canonical i (g.comp (patchMap i j))) (g.comp (patchMap i j))
        (canonical_liesOver i _) := by
    simpa only [mapLift_canonical] using
      map_volume g (canonical i (patchMap i j)) (patchMap i j) (canonical_liesOver i _)
  have hc : firstVariation (basis i j) w = _ := canonical_chart_variation i j
  rw [← hw, firstVariation_map (basis i j) _ (basis_apply i j) g b u hu, hc,
    map_smulₛₗ, exterior_comp]
  rfl

/-- Equivalently one may start with a map from the full chart on which a
chosen partial is a unit. Its factorization through the pivot chart is canonical. -/
theorem canonical_variation_of_unit {S : Type} [CommRing S] [Algebra ℂ S]
    (i j : Fin 4) (f : T i →ₐ[ℂ] S)
    (h : IsUnit (f (CycleQ2LiteralThreefoldResidueFrame.gradient i j)))
    (b : Basis (Fin 3) S (OneForms S)) (u : Fin 3 → S)
    (hu : ∀ k, b k = KaehlerDifferential.D ℂ S (u k)) :
    firstVariation b (volume (canonical i f) f (canonical_liesOver i _)) =
    f (chartCoefficient i) • exteriorDifferentialMap f 3
      (CycleQ2LiteralThreefoldChartVolume.chartVolume i) := by
  let g : Patch i j →ₐ[ℂ] S :=
    IsLocalization.Away.liftAlgHom (CycleQ2LiteralThreefoldResidueFrame.gradient i j) (f := f) h
  have hg : g.comp (patchMap i j) = f := by
    apply AlgHom.ext
    intro a
    exact IsLocalization.Away.lift_eq _ (g := f.toRingHom) h a
  let Q (a : T i →ₐ[ℂ] S) : Prop :=
    firstVariation b (volume (canonical i a) a (canonical_liesOver i _)) =
      a (chartCoefficient i) • exteriorDifferentialMap a 3
        (CycleQ2LiteralThreefoldChartVolume.chartVolume i)
  have hQ : Q (g.comp (patchMap i j)) := canonical_variation_restrict i j g b u hu
  exact Eq.mp (congrArg Q hg) hQ

end CycleQ2LiteralThreefoldVolumeVariationRestriction

namespace CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient

open CycleQ2LiteralThreefoldResidueCoordinates (changedCoordinate linearValues)
open CycleQ2LiteralThreefoldLiftTransition (map_changedCoordinate normalizedCoordinates inverseJet)
open CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open MvPolynomial

namespace UnitLocalization
variable {K P S : Type} [CommRing K] [CommRing P] [Algebra K P] [CommRing S] [Algebra K S]
variable (f : P →ₐ[K] S)

/-- Ambient denominators that are already units on the common hypersurface patch. -/
abbrev denominators : Submonoid P := (IsUnit.submonoid S).comap f.toRingHom
abbrev Ambient := Localization (denominators f)

def project : Ambient f →ₐ[K] S where
  toRingHom := IsLocalization.lift (S := Ambient f) (g := f.toRingHom)
    (fun p : denominators f => p.property)
  commutes' u := by
    rw [IsScalarTower.algebraMap_apply K P (Ambient f)]
    exact (IsLocalization.lift_eq (fun p : denominators f => p.property) _).trans (f.commutes u)

theorem project_base (p : P) : project f (algebraMap P (Ambient f) p) = f p :=
  IsLocalization.lift_eq (fun a : denominators f => a.property) p

theorem reflect_unit {v : Ambient f} (hv : IsUnit (project f v)) : IsUnit v := by
  obtain ⟨⟨p,d⟩,rfl⟩ := IsLocalization.mk'_surjective (denominators f) v
  have he := IsLocalization.mk'_spec (Ambient f) p d
  have h := congrArg (project f) he
  rw [map_mul, project_base, project_base] at h
  have hp : p ∈ denominators f := by
    change IsUnit (f p)
    rw [← h]
    exact hv.mul d.property
  have hvd : IsUnit (IsLocalization.mk' (Ambient f) p d * algebraMap P (Ambient f) d) := by
    rw [he]
    exact IsLocalization.map_units (Ambient f) ⟨p,hp⟩
  exact isUnit_of_mul_isUnit_left hvd
end UnitLocalization

namespace PivotChange
open MvPolynomial
local notation "I" => Option (Fin 3)
variable {R : Type} [CommRing R]

private theorem linear_change (i j : Fin 4) (x : I → R) (u : R) (hu : u * linearValues i x j = 1) (l : Fin 4) :
    linearValues j (changedCoordinate i j x u) l = u * linearValues i x l := by
  refine Fin.succAboveCases j ?_ (fun a => ?_) l
  · rw [linearValues, Fin.insertNth_apply_same, hu]
  · change Fin.insertNth j 1 _ (j.succAbove a) = _
    rw [Fin.insertNth_apply_succAbove]
    exact mul_comm _ _

theorem reverse (i j : Fin 4) (x : I → R) (u : R) (hu : u * linearValues i x j = 1) :
    changedCoordinate j i (changedCoordinate i j x u) (linearValues i x j) = x := by
  funext a
  cases a with
  | none =>
    change x none * u^2 * (linearValues i x j)^2 = x none
    rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  | some a =>
    change linearValues j (changedCoordinate i j x u) (i.succAbove a) * linearValues i x j = x (some a)
    rw [linear_change i j x u hu, mul_right_comm, hu, one_mul, linearValues, Fin.insertNth_apply_succAbove]

theorem reversePivot (i j : Fin 4) (x : I → R) (u : R) (hu : u * linearValues i x j = 1) :
    linearValues j (changedCoordinate i j x u) i = u := by
  rw [linear_change i j x u hu, linearValues, Fin.insertNth_apply_same, mul_one]

theorem map_linear {S : Type} [CommRing S] (f : R →+* S) (i : Fin 4) (x : I → R) (l : Fin 4) :
    f (linearValues i x l) = linearValues i (fun a => f (x a)) l := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) l <;> simp [linearValues]

end PivotChange

open MvPolynomial
local notation "I" => Option (Fin 3)
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
abbrev Pol (K : Type) [CommRing K] := MvPolynomial (Option (Fin 3)) K

/-- Coordinates of a pair of weighted charts in their common hypersurface ring. -/
structure ChartPair (K R : Type) [CommRing K] [CommRing R] [Algebra K R] where
  i : Fin 4
  k : Fin 3
  x : I → R
  t : R
  ht : t * x (some k) = 1
  f : Pol K →ₐ[K] R
  hy : ∀ b, f (X b) = changedCoordinate i (i.succAbove k) x t b

namespace ChartPair
variable (C : ChartPair K R)
abbrev L := UnitLocalization.Ambient C.f
abbrev π := UnitLocalization.project C.f
abbrev j := C.i.succAbove C.k
abbrev y (a : I) : C.L := algebraMap (Pol K) C.L (X a)
abbrev reversePivot : C.L := linearValues C.j C.y C.i

private theorem forward_identity : C.t * linearValues C.i C.x C.j = 1 := by
  simpa only [j, linearValues, Fin.insertNth_apply_succAbove] using C.ht

theorem project_reversePivot : C.π C.reversePivot = C.t := by
  change C.π.toRingHom (linearValues C.j C.y C.i) = C.t
  rw [PivotChange.map_linear C.π.toRingHom]
  change linearValues C.j (fun a => C.π (C.y a)) C.i = _
  have h (a : I) : C.π (C.y a) = changedCoordinate C.i C.j C.x C.t a :=
    (UnitLocalization.project_base C.f _).trans (C.hy a)
  rw [funext h]
  exact PivotChange.reversePivot C.i C.j C.x C.t C.forward_identity

private theorem pivot_unit : IsUnit C.reversePivot :=
  UnitLocalization.reflect_unit C.f <| C.project_reversePivot ▸
    (isUnit_iff_exists_inv.mpr ⟨C.x (some C.k),C.ht⟩ : IsUnit C.t)

def scale : C.L := ↑C.pivot_unit.unit⁻¹

theorem scale_reversePivot : C.scale * C.reversePivot = 1 := by
  calc
    _ = C.scale * (C.pivot_unit.unit : C.L) := congrArg (C.scale * ·) C.pivot_unit.unit_spec.symm
    _ = 1 := C.pivot_unit.unit.inv_mul

theorem project_scale : C.π C.scale = C.x (some C.k) := by
  apply (isUnit_iff_exists_inv.mpr ⟨C.x (some C.k),C.ht⟩ : IsUnit C.t).mul_right_cancel
  rw [mul_comm (C.x (some C.k)), C.ht, ← C.project_reversePivot, ← map_mul, C.scale_reversePivot, map_one]

def sourceCoordinate : I → C.L := changedCoordinate C.j C.i C.y C.scale

theorem project_sourceCoordinate (a : I) : C.π (C.sourceCoordinate a) = C.x a := by
  change C.π.toRingHom (changedCoordinate C.j C.i C.y C.scale a) = C.x a
  rw [map_changedCoordinate C.π.toRingHom]
  change changedCoordinate C.j C.i (fun b => C.π (C.y b)) (C.π C.scale) a = C.x a
  rw [C.project_scale]
  have h (b : I) : C.π (C.y b) = changedCoordinate C.i C.j C.x C.t b :=
    (UnitLocalization.project_base C.f _).trans (C.hy b)
  change changedCoordinate C.j C.i (fun b => C.π (C.y b)) (C.x (some C.k)) a = _
  rw [funext h]
  have e := PivotChange.reverse C.i C.j C.x C.t C.forward_identity
  simpa only [j, linearValues, Fin.insertNth_apply_succAbove] using congrFun e a

theorem coordinate_pivot : C.reversePivot * C.sourceCoordinate (some C.k) = 1 := by
  have h := PivotChange.reversePivot C.j C.i C.y C.scale C.scale_reversePivot
  change linearValues C.i C.sourceCoordinate C.j = C.scale at h
  rw [j, linearValues, Fin.insertNth_apply_succAbove] at h
  rw [h, mul_comm, C.scale_reversePivot]

theorem forwardCoordinate : changedCoordinate C.i C.j C.sourceCoordinate C.reversePivot = C.y :=
  PivotChange.reverse C.j C.i C.y C.scale C.scale_reversePivot

abbrev sourceEval : Pol K →ₐ[K] C.L := aeval C.sourceCoordinate
abbrev targetEval : Pol K →ₐ[K] C.L := IsScalarTower.toAlgHom K (Pol K) C.L

theorem project_sourceEval (p : Pol K) : C.π (C.sourceEval p) = aeval C.x p := by
  have h : C.π.comp C.sourceEval = aeval C.x := by
    apply MvPolynomial.algHom_ext
    intro a
    change C.π (aeval C.sourceCoordinate (X a : Pol K)) = aeval C.x (X a)
    rw [aeval_X, aeval_X, C.project_sourceCoordinate]
  exact AlgHom.congr_fun h p

section ChartMap
variable (e : Pol K →ₐ[K] C.L) (d : Pol K)
variable (ξ : Localization.Away d →+* R)
variable (he : ∀ p : Pol K, C.π (e p) = ξ (algebraMap (Pol K) (Localization.Away d) p))
include he in
private theorem denominator_unit : IsUnit (e d) := UnitLocalization.reflect_unit C.f <|
  (he d) ▸ (IsLocalization.Away.algebraMap_isUnit d).map ξ

/-- Lift an ambient chart along the target polynomial algebra before taking the hypersurface quotient. -/
def chartMap : Localization.Away d →+* C.L :=
  IsLocalization.Away.lift d (C.denominator_unit e d ξ he)

theorem chartMap_base (p : Pol K) : C.chartMap e d ξ he (algebraMap _ (Localization.Away d) p) = e p :=
  IsLocalization.Away.lift_eq d _ p

theorem project_chartMap (p : Localization.Away d) : C.π (C.chartMap e d ξ he p) = ξ p := by
  have H : C.π.toRingHom.comp (C.chartMap e d ξ he) = ξ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro v
    change C.π (C.chartMap e d ξ he (algebraMap _ _ v)) = _
    rw [C.chartMap_base, he]
    rfl
  exact DFunLike.congr_fun H p
end ChartMap
end ChartPair

/-- Subtract infinitesimal lifts of the same ordinary map in target affine coordinates. -/
theorem jetDifference_equation {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    [Algebra (Pol K) A] (l r : Pol K →ₐ[K] DualNumber A)
    (hl : ∀ p, (l p).fst = algebraMap (Pol K) A p) (hr : ∀ p, (r p).fst = algebraMap (Pol K) A p)
    (F B : Pol K) (H : A) (h₁ : (l F).snd = algebraMap _ A B + H * algebraMap _ A F)
    (h₂ : (r F).snd = algebraMap _ A B) :
    (∑ n : Fin 4, ((l (X (coordIndex n))).snd - (r (X (coordIndex n))).snd) *
      algebraMap (Pol K) A (pderiv (coordIndex n) F)) = H * algebraMap (Pol K) A F := by
  have chain (z : Pol K →ₐ[K] DualNumber A) (hz : ∀ p, (z p).fst = algebraMap _ A p) :
      (∑ n : Fin 4, (z (X (coordIndex n))).snd * algebraMap _ A (pderiv (coordIndex n) F)) =
        (z F).snd := by
    rw [Equiv.sum_comp coordIndex (fun a => (z (X a)).snd * algebraMap _ A (pderiv a F))]
    have e := CycleQ2PolynomialChainRule.apply (AlgHom.id K (Pol K)) (jetDerivationOver z hz) F
    have hval (p : Pol K) : jetDerivationOver z hz p = (z p).snd := rfl
    simpa only [AlgHom.id_apply, Algebra.smul_def, hval, mul_comm] using e.symm
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, chain l hl, chain r hr, h₁, h₂]
  abel

private theorem normalizedCoordinates_reduction {A : Type} [CommRing A] (i : Fin 4) (k : Fin 3)
    (v : Option (Fin 3) → DualNumber A) (t : A) (a : Option (Fin 3)) :
    (normalizedCoordinates i k v t a).fst =
      changedCoordinate i (i.succAbove k) (fun b => (v b).fst) t a := by
  let π₁ := (TrivSqZeroExt.fstHom A A A).toRingHom
  exact map_changedCoordinate π₁ i (i.succAbove k) v (inverseJet (v (some k)) t) a

private theorem coordinateTaylor_reduction {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (v : Option (Fin 3) → DualNumber A) (f : Pol K →ₐ[K] A) (hv : ∀ a, (v a).fst = f (X a)) (p : Pol K) :
    (CommonChart.coordinateTaylor v p).fst = f p := by
  have h : (TrivSqZeroExt.fstHom K A A).comp (CommonChart.coordinateTaylor v) = f := by
    apply MvPolynomial.algHom_ext
    intro a
    change (CommonChart.coordinateTaylor v (X a : Pol K)).fst = _
    rw [CommonChart.coordinateTaylor_X]
    exact hv a
  exact AlgHom.congr_fun h p

open MvPolynomial
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2IncidenceEtaleParameter
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open MarkedSpread MarkedDifference

def pair (i : Fin 4) (k : Fin 3) : ChartPair ParameterAlgebra (MarkedDifference.Ring i k) where
  i := i
  k := k
  x a := sourceRestrictionAlg i k (familyBasePoint i (X a))
  t := inversePivot i k
  ht := inversePivot_mul i k
  f := (targetRestrictionAlg i k).comp (familyBasePointAlg (targetIndex i k))
  hy := targetRestriction_coordinate i k

abbrev N (i : Fin 4) (k : Fin 3) := UnitLocalization.denominators (pair i k).f
abbrev L (i : Fin 4) (k : Fin 3) := (pair i k).L
abbrev project (i : Fin 4) (k : Fin 3) := (pair i k).π

theorem project_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    project i k (algebraMap _ (L i k) p) = targetRestriction i k (familyBasePoint (targetIndex i k) p) :=
  UnitLocalization.project_base _ p

abbrev raw (m : Fin 4) := RelativeTaylor.quotientMap (familyEquation m) (seedF m) (seedWeights m)

private abbrev closedSource (i : Fin 4) (k : Fin 3) :=
  (sourceRestrictionAlg i k).toRingHom.comp (raw i)
private abbrev closedTarget (i : Fin 4) (k : Fin 3) :=
  (targetRestrictionAlg i k).toRingHom.comp (raw (targetIndex i k))

private theorem source_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    project i k ((pair i k).sourceEval p) =
      closedSource i k (algebraMap _ (Localization.Away (denominator i)) p) := by
  rw [ChartPair.project_sourceEval]
  have e : aeval (pair i k).x = (sourceRestrictionAlg i k).comp (familyBasePointAlg i) := by
    apply MvPolynomial.algHom_ext
    intro b
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun e p

private theorem target_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    project i k ((pair i k).targetEval p) = closedTarget i k
      (algebraMap _ (Localization.Away (denominator (targetIndex i k))) p) :=
  project_base i k p

/-- The reverse chart and the target chart evaluated in one ambient target localization. -/
abbrev sourceAmbient (i : Fin 4) (k : Fin 3) :=
  (pair i k).chartMap (pair i k).sourceEval (denominator i) (closedSource i k) (source_base i k)
abbrev targetAmbient (i : Fin 4) (k : Fin 3) :=
  (pair i k).chartMap (pair i k).targetEval (denominator (targetIndex i k)) (closedTarget i k) (target_base i k)

theorem sourceAmbient_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    sourceAmbient i k (algebraMap _ _ p) = (pair i k).sourceEval p :=
  ChartPair.chartMap_base _ _ _ _ _ p
theorem targetAmbient_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    targetAmbient i k (algebraMap _ _ p) = algebraMap _ _ p :=
  ChartPair.chartMap_base _ _ _ _ _ p

theorem project_sourceAmbient (i : Fin 4) (k : Fin 3) (p : Localization.Away (denominator i)) :
    project i k (sourceAmbient i k p) = sourceRestrictionAlg i k (raw i p) :=
  ChartPair.project_chartMap _ _ _ _ _ p
theorem project_targetAmbient (i : Fin 4) (k : Fin 3) (p : Localization.Away (denominator (targetIndex i k))) :
    project i k (targetAmbient i k p) = targetRestrictionAlg i k (raw (targetIndex i k) p) :=
  ChartPair.project_chartMap _ _ _ _ _ p

theorem sourceAmbient_scalar (i : Fin 4) (k : Fin 3) (u : ParameterAlgebra) :
    sourceAmbient i k (algebraMap _ _ (C u : Pol ParameterAlgebra)) = algebraMap _ _ u :=
  (sourceAmbient_base i k _).trans ((pair i k).sourceEval.commutes u)
theorem targetAmbient_scalar (i : Fin 4) (k : Fin 3) (u : ParameterAlgebra) :
    targetAmbient i k (algebraMap _ _ (C u : Pol ParameterAlgebra)) = algebraMap _ _ u :=
  (targetAmbient_base i k _).trans ((pair i k).targetEval.commutes u)

open CycleQ2LiteralThreefoldVolumeVariation (familyNormalizedEquationVelocity)
open CycleQ2LiteralThreefoldVolumeVariation.WeightedTransition (ambientTaylor weightCorrection)
open CycleQ2LiteralThreefoldLiftTransition
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2LiteralThreefoldKodairaSpencer (test)

/-- Evaluate the normalized equation against its full ordinary target point
over an arbitrary receiving algebra before choosing the ambient localization. -/
private theorem equationOver {S : Type} [CommRing S] [Algebra ParameterAlgebra S]
    (i : Fin 4) (k : Fin 3) (φ : Localization.Away (denominator i) →+* S)
    (hφ : ∀ u : ParameterAlgebra, φ (algebraMap _ _ (C u : Pol ParameterAlgebra)) = algebraMap _ _ u)
    (t : S) (f : Pol ParameterAlgebra →+* S) :
    let x := fun a : I => ambientTaylor (familyEquation i) (seedF i) (test i) (seedWeights i) φ hφ (X a)
    let y := CommonChart.coordinateTaylor (K := ParameterAlgebra) (normalizedCoordinates i k x t)
    t * (x (some k)).fst = 1 →
    (∀ p, (y p).fst = f p) →
    (y (familyEquation (targetIndex i k))).snd = f (testPolynomial (targetIndex i k)) +
      weightCorrection (x (some k)) t * f (familyEquation (targetIndex i k)) := by
  intro x y ht hf
  have h := familyNormalizedEquationVelocity i k φ hφ t ht
  change (y (familyEquation (targetIndex i k))).snd = (y (testPolynomial (targetIndex i k))).fst +
    weightCorrection (x (some k)) t * (y (familyEquation (targetIndex i k))).fst at h
  exact h.trans (congrArg₂ (· + ·) (hf _) (congrArg (weightCorrection (x (some k)) t * ·) (hf _)))

abbrev sourceJet (i : Fin 4) (k : Fin 3) :=
  ambientTaylor (familyEquation i) (seedF i) (test i) (seedWeights i) (sourceAmbient i k) (sourceAmbient_scalar i k)
abbrev targetJet (i : Fin 4) (k : Fin 3) :=
  let j := targetIndex i k
  ambientTaylor (familyEquation j) (seedF j) (test j) (seedWeights j) (targetAmbient i k) (targetAmbient_scalar i k)

def normalizedJet (i : Fin 4) (k : Fin 3) :=
  normalizedCoordinates i k (fun a : I => sourceJet i k (X a)) (pair i k).reversePivot

theorem sourceJet_fst (i : Fin 4) (k : Fin 3) (a : I) :
    (sourceJet i k (X a)).fst = (pair i k).sourceCoordinate a :=
  (sourceAmbient_base i k _).trans (aeval_X _ _)
theorem targetJet_base (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    (targetJet i k p).fst = algebraMap _ (L i k) p := targetAmbient_base i k p

theorem normalized_fst (i : Fin 4) (k : Fin 3) (a : I) :
    (normalizedJet i k a).fst = (pair i k).y a := by
  rw [normalizedJet, normalizedCoordinates_reduction, funext (sourceJet_fst i k)]
  exact congrFun (pair i k).forwardCoordinate a

abbrev normMap (i : Fin 4) (k : Fin 3) := CommonChart.coordinateTaylor (K := ParameterAlgebra) (normalizedJet i k)
theorem normMap_fst (i : Fin 4) (k : Fin 3) (p : Pol ParameterAlgebra) :
    (normMap i k p).fst = algebraMap _ (L i k) p := by
  exact coordinateTaylor_reduction _ (pair i k).targetEval (normalized_fst i k) p

/-- The normalized source velocity minus the canonical target velocity in the
ambient target polynomial localization; its reduction is the marked tangent. -/
def vector (i : Fin 4) (k : Fin 3) (n : Fin 4) : L i k :=
  (normMap i k (X (coordIndex n))).snd - (targetJet i k (X (coordIndex n))).snd

def multiplier (i : Fin 4) (k : Fin 3) : L i k :=
  weightCorrection (sourceJet i k (X (some k))) (pair i k).reversePivot

private theorem normalized_equation (i : Fin 4) (k : Fin 3) :
    let j := targetIndex i k
    (normMap i k (familyEquation j)).snd = algebraMap _ (L i k) (testPolynomial j) +
      multiplier i k * algebraMap _ (L i k) (familyEquation j) := by
  apply equationOver i k (sourceAmbient i k) (sourceAmbient_scalar i k) (pair i k).reversePivot
    (algebraMap _ (L i k))
  · change (pair i k).reversePivot * (sourceJet i k (X (some k))).fst = 1
    rw [sourceJet_fst]
    exact (pair i k).coordinate_pivot
  · exact normMap_fst i k

private theorem target_equation (i : Fin 4) (k : Fin 3) :
    let j := targetIndex i k
    (targetJet i k (familyEquation j)).snd = algebraMap _ (L i k) (testPolynomial j) := by
  let j := targetIndex i k
  change targetAmbient i k (RelativeLift.liftD (familyEquation j) (seedF j) (test j) (seedWeights j) (familyEquation j)) = _
  rw [RelativeLift.liftD_on_F]
  exact targetAmbient_base i k _

theorem tangent_equation (i : Fin 4) (k : Fin 3) :
    (∑ n : Fin 4, vector i k n *
      algebraMap _ (L i k) (pderiv (coordIndex n) (familyEquation (targetIndex i k)))) =
        multiplier i k * algebraMap _ (L i k) (familyEquation (targetIndex i k)) := by
  exact jetDifference_equation (normMap i k) (targetJet i k) (normMap_fst i k) (targetJet_base i k)
    _ _ _ (normalized_equation i k) (target_equation i k)

open CycleQ2GeometricSurfaceFirstOrder (dualMap)

private theorem source_coordinate (i : Fin 4) (k : Fin 3) (a : I) :
    MarkedDifference.source i k (X a) =
      normalizedCoordinates i k (fun b => dualMap (sourceRestrictionAlg i k).toRingHom (familyTaylor i (X b)))
        (inversePivot i k) a := by
  let g := algebraMap (localizedSource i k) (MarkedDifference.Ring i k)
  change dualMap g (sourceTaylor i k (X a)) = _
  rw [CommonChart.coordinateTaylor_X]
  change dualMap g (relativeOverlapJet i k (fun b : I => familyTaylor i (X b)) a) = _
  rw [relativeOverlapJet, normalizedCoordinates_map]
  rfl

private theorem project_sourceJet (i : Fin 4) (k : Fin 3) (a : I) :
    dualMap (project i k).toRingHom (sourceJet i k (X a)) =
      dualMap (sourceRestrictionAlg i k).toRingHom (familyTaylor i (X a)) := by
  apply TrivSqZeroExt.ext
  · exact project_sourceAmbient i k _
  · exact project_sourceAmbient i k _

private theorem normalized_map_congr {A S : Type} [CommRing A] [CommRing S]
    (i : Fin 4) (k : Fin 3) (v : I → DualNumber A) (v' : I → DualNumber S)
    (t : A) (s : S) (g : A →+* S) (hv : ∀ b, dualMap g (v b) = v' b) (ht : g t = s) (a : I) :
    dualMap g (normalizedCoordinates i k v t a) = normalizedCoordinates i k v' s a := by
  rw [normalizedCoordinates_map, funext hv, ht]

theorem project_normalizedJet (i : Fin 4) (k : Fin 3) (a : I) :
    dualMap (project i k).toRingHom (normalizedJet i k a) = MarkedDifference.source i k (X a) :=
  (normalized_map_congr i k (fun b => sourceJet i k (X b))
    (fun b => dualMap (sourceRestrictionAlg i k).toRingHom (familyTaylor i (X b)))
    (pair i k).reversePivot (inversePivot i k) (project i k).toRingHom
    (project_sourceJet i k) (pair i k).project_reversePivot a).trans (source_coordinate i k a).symm

/-- Projection commutes with the infinitesimal component, stated for an opaque jet
so that unification never unfolds a concrete jet. -/
private theorem project_snd (i : Fin 4) (k : Fin 3) (z : DualNumber (L i k)) :
    project i k z.snd = (dualMap (project i k).toRingHom z).snd := rfl

theorem project_vector (i : Fin 4) (k : Fin 3) (n : Fin 4) :
    project i k (vector i k n) = MarkedDifference.coefficient i k (X (coordIndex n)) := by
  have e : normMap i k (X (coordIndex n)) = normalizedJet i k (coordIndex n) :=
    CommonChart.coordinateTaylor_X _ _
  have h0 : project i k (normMap i k (X (coordIndex n))).snd =
      project i k (normalizedJet i k (coordIndex n)).snd :=
    congrArg (fun z => project i k (TrivSqZeroExt.snd z)) e
  have h1 : project i k (normalizedJet i k (coordIndex n)).snd =
      (MarkedDifference.source i k (X (coordIndex n))).snd :=
    (project_snd i k (normalizedJet i k (coordIndex n))).trans
      (congrArg TrivSqZeroExt.snd (project_normalizedJet i k (coordIndex n)))
  have h2 : project i k (targetJet i k (X (coordIndex n))).snd =
      (MarkedDifference.target i k (X (coordIndex n))).snd :=
    project_targetAmbient i k (RelativeLift.liftD (familyEquation (targetIndex i k))
      (seedF (targetIndex i k)) (test (targetIndex i k)) (seedWeights (targetIndex i k))
      (X (coordIndex n)))
  exact (map_sub (project i k) _ _).trans (congrArg₂ (· - ·) (h0.trans h1) h2)

abbrev targetPartial (i : Fin 4) (k : Fin 3) (n : Fin 4) :=
  CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation (N i k) (L i k) (pderiv (coordIndex n))

theorem tangent_localized (i : Fin 4) (k : Fin 3) :
    (∑ n : Fin 4, vector i k n * targetPartial i k n
      (algebraMap _ (L i k) (familyEquation (targetIndex i k)))) =
        multiplier i k * algebraMap _ (L i k) (familyEquation (targetIndex i k)) := by
  simpa only [targetPartial, CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation_algebraMap]
    using tangent_equation i k

end CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient

end

#print axioms CycleQ2LiteralThreefoldVolumeVariationEvaluation.canonical_chart_variation
#print axioms CycleQ2LiteralThreefoldVolumeVariationRestriction.canonical_variation_restrict
#print axioms CycleQ2LiteralThreefoldVolumeVariationRestriction.canonical_variation_of_unit
#print axioms CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient.tangent_localized
#print axioms CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient.project_vector

/-! Divergence of the actual marked ambient tangent difference. -/
noncomputable section
namespace CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient
open MvPolynomial CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldVolumeVariation
open CycleQ2LiteralThreefoldVolumeVariation.WeightedTransition
open CycleQ2LiteralThreefoldVolumeVariation.WeightedCoordinateTrace
open CycleQ2LiteralThreefoldVolumeVariation.PrincipalVariation
open CycleQ2IncidenceEtaleParameter
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2LiteralThreefoldKodairaSpencer (test)
open CycleQ2LiteralThreefoldResidueMinors (coordIndex)
open CycleQ2LiteralThreefoldLiftDifference
open MarkedSpread MarkedDifference
section
variable {K S : Type} [CommRing K] [Algebra ℂ K] [CommRing S] [Algebra K S]

omit [Algebra ℂ K] in
private theorem partial_coordinate (N : Submonoid (Pol K)) [Algebra (Pol K) S] [IsLocalization N S]
    [IsScalarTower K (Pol K) S] (r l : Fin 4) :
    CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation N S (pderiv (finSuccEquiv 3 r))
      (algebraMap (Pol K) S (X (finSuccEquiv 3 l))) = (1 : Matrix (Fin 4) (Fin 4) S) r l := by
  rw [CycleQ2GeometricLocalizedDerivations.localizedBaseDerivation_algebraMap]
  by_cases h : r = l
  · subst l
    simp
  · rw [pderiv_X_of_ne (fun he => h ((finSuccEquiv 3).injective he).symm), map_zero, Matrix.one_apply_ne h]

/-- For the canonical target lift in its own coordinates the divergence is
the trace of its original polynomial-localization Jacobian. -/
theorem ambient_coordinate_divergence (F : Pol K) (f B : Pol ℂ) (c : I → RelativeLift.T f)
    (φ : RelativeLift.Loc F f c →+* S)
    (hφ : ∀ u : K, φ (algebraMap (Pol K) (RelativeLift.Loc F f c) (C u)) = algebraMap K S u)
    (D : Fin 4 → Derivation K S S) :
    let x := fun a => ambientTaylor F f B c φ hφ (X a)
    (∀ r l : Fin 4, D r (x (finSuccEquiv 3 l)).fst = (1 : Matrix (Fin 4) (Fin 4) S) r l) →
    (∑ l : Fin 4, D l (x (finSuccEquiv 3 l)).snd) =
      φ (PrincipalVariation.divergence (RelativeLift.denominator F f c) (RelativeLift.numerator (R := K) f B c)) := by
  intro x hx
  rw [← trace_velocityJacobian F f B c φ]
  apply Finset.sum_congr rfl
  intro l _
  have hh := ambientTaylor_spatial F f B c φ hφ D l l
  change D l (x (finSuccEquiv 3 l)).snd = ∑ a, D l (x (finSuccEquiv 3 a)).fst *
    velocityJacobian F f B c φ a l at hh
  simpa only [hx, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.diag_apply] using hh
end

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
private theorem velocity_difference {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (x : Option (Fin 3) → Jet A) (z : A) (a : Option (Fin 3)) :
    (CommonChart.coordinateTaylor (K := K) x (X a)).snd - z = (x a).snd - z :=
  congrArg (fun u : Jet A => u.snd - z) (CommonChart.coordinateTaylor_X (K := K) x a)

private theorem subtract_traces {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (δ : Fin 4 → Derivation K S S) (w x y : Fin 4 → S) (h : ∀ n, w n = x n - y n)
    (H s t : S) (hs : (∑ n, δ n (x n)) - H = s) (ht : ∑ n, δ n (y n) = t) :
    (∑ n, δ n (w n)) - H = s - t := by
  simp only [h, map_sub, Finset.sum_sub_distrib]
  rw [← hs, ← ht]
  abel

theorem corrected_vector (i : Fin 4) (k : Fin 3) :
    (∑ n : Fin 4, targetPartial i k n (vector i k n)) - multiplier i k =
      sourceAmbient i k (familyDivergence i) - targetAmbient i k (familyDivergence (targetIndex i k)) := by
  let j := targetIndex i k
  let δ := targetPartial i k
  have hcoord (r l : Fin 4) : δ r ((pair i k).y (coordIndex l)) =
      (1 : Matrix (Fin 4) (Fin 4) (L i k)) r l :=
    partial_coordinate (N i k) r l
  have ht : (pair i k).reversePivot * (sourceJet i k (X (some k))).fst = 1 :=
    (congrArg (fun u => (pair i k).reversePivot * u) (sourceJet_fst i k (some k))).trans
      (pair i k).coordinate_pivot
  have hs : (∑ n : Fin 4, δ n (normalizedJet i k (coordIndex n)).snd) - multiplier i k =
      sourceAmbient i k (familyDivergence i) := by
    apply ambient_corrected_divergence (familyEquation i) (seedF i) (test i) (seedWeights i)
      (sourceAmbient i k) (sourceAmbient_scalar i k) δ i k (pair i k).reversePivot ht
    intro r l
    exact (congrArg (δ r) (normalized_fst i k (coordIndex l))).trans (hcoord r l)
  have hd : (∑ n : Fin 4, δ n (targetJet i k (X (coordIndex n))).snd) =
      targetAmbient i k (familyDivergence j) := by
    apply ambient_coordinate_divergence (familyEquation j) (seedF j) (test j) (seedWeights j)
      (targetAmbient i k) (targetAmbient_scalar i k) δ
    intro r l
    exact (congrArg (δ r) (targetJet_base i k (X (coordIndex l)))).trans (hcoord r l)
  have hv (n : Fin 4) : vector i k n = (normalizedJet i k (coordIndex n)).snd -
      (targetJet i k (X (coordIndex n))).snd := by
    exact velocity_difference (K := ParameterAlgebra) (A := L i k) (normalizedJet i k) _ (coordIndex n)
  exact subtract_traces δ (vector i k) (fun n => (normalizedJet i k (coordIndex n)).snd)
    (fun n => (targetJet i k (X (coordIndex n))).snd) hv (multiplier i k) _ _ hs hd

theorem project_corrected_vector (i : Fin 4) (k : Fin 3) :
    project i k ((∑ n : Fin 4, targetPartial i k n (vector i k n)) - multiplier i k) =
      sourceRestrictionAlg i k (raw i (familyDivergence i)) -
      targetRestrictionAlg i k (raw (targetIndex i k) (familyDivergence (targetIndex i k))) := by
  exact (congrArg (project i k) (corrected_vector i k)).trans
    ((map_sub (project i k) _ _).trans
      (congrArg₂ (· - ·) (project_sourceAmbient i k _) (project_targetAmbient i k _)))
end CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient
end

#print axioms CycleQ2LiteralThreefoldVolumeVariationRestriction.MarkedAmbient.project_corrected_vector
