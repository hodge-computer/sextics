import Proposal.GeometricLiteralThreefoldTangentCoordinates
import Proposal.GeometricLiteralThreefoldLiftTransition
import Proposal.GeometricFixedLiftDerivation
import Proposal.GeometricLiteralThreefoldLiftDifference
import Proposal.GeometricFixedTestEdge
import Proposal.GeometricLiteralThreefoldResidueGluing
import Proposal.GeometricOrientedChartEdge

/-!
# Evaluation of threefold test edges at tangent points

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## An intrinsic tangent point on the two-chart intersection

The tangent extracted from a pair of normalized deformation lifts factors
through the affine intersection. Its restriction to the second chart is the
tangent extracted after changing both lifted coordinate systems.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldTangentOverlap

open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTangentCoordinates

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem chart_ext {R : Type} [CommRing R] [Algebra ℂ R] (i : Fin 4)
    {f g : T i →ₐ[ℂ] R} (h : ∀ a : Index, f (q i (X a)) = g (q i (X a))) : f = g := by
  have he : f.comp (q i) = g.comp (q i) := MvPolynomial.algHom_ext h
  ext z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun he p

private theorem fst_change {i : Fin 4} (x y : Lift i S) (j : Fin 4) (u v : Jet S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst)
    (hu : u * linearValues i x.x j = 1) (hv : v * linearValues i y.x j = 1) (a : Index) :
    ((change x j u hu).x a).fst = ((change y j v hv).x a).fst := by
  let π := (TrivSqZeroExt.fstHom ℂ S S).toRingHom
  have he : π (linearValues i x.x j) = π (linearValues i y.x j) := by
    refine Fin.succAboveCases i ?_ (fun b => ?_) j <;> simp [linearValues, π, h]
  have huv := inverse_fst_eq _ _ _ _ he hu hv
  change π (changedCoordinate i j x.x u a) = π (changedCoordinate i j y.x v a)
  rw [map_changedCoordinate, map_changedCoordinate]
  exact congrArg₂ (fun z b => changedCoordinate i j z b a) (funext h) huv

private theorem tangentPoint_coordinate {i : Fin 4} (x y : Lift i S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (a : Index) :
    tangentPoint x y h (q i (X a)) = difference (x.x a) (y.x a) := by
  rw [tangentPoint_mk, aeval_X, aeval_X]

/-- One common tangent point of the affine intersection has the two original
affine tangent representatives as its restrictions. -/
theorem exists_overlap_jet (i : Fin 4) (k : Fin 3) (x y : Lift i S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (u v : Jet S)
    (hu : u * linearValues i x.x (i.succAbove k) = 1)
    (hv : v * linearValues i y.x (i.succAbove k) = 1) :
    ∃ (jet : FixedOverlap i k →ₐ[ℂ] Jet S)
      (h' : ∀ a, ((change x (i.succAbove k) u hu).x a).fst =
        ((change y (i.succAbove k) v hv).x a).fst),
      jet.comp (sourceMap i k) = tangentPoint x y h ∧
      jet.comp (fixedTargetMap i k) =
        tangentPoint (change x (i.succAbove k) u hu) (change y (i.succAbove k) v hv) h' := by
  let τ := tangentPoint x y h
  obtain ⟨hinv, hcoord⟩ := difference_change i (i.succAbove k) x.x y.x u v h hu hv
  have ha : difference u v * τ (q i (X (some k))) = 1 := by
    rw [show τ (q i (X (some k))) = difference (x.x (some k)) (y.x (some k)) from
      tangentPoint_coordinate _ _ _ _]
    simpa only [linearValues, Fin.insertNth_apply_succAbove] using hinv
  have hunit : IsUnit (τ (q i (X (some k)))) :=
    isUnit_of_dvd_one ⟨difference u v, (mul_comm _ _).trans ha |>.symm⟩
  let jet := overlapLift i k τ hunit
  let h' := fst_change x y (i.succAbove k) u v h hu hv
  refine ⟨jet, h', AlgHom.ext (fun a => overlapLift_source i k τ hunit a), ?_⟩
  apply chart_ext
  intro a
  change jet (fixedTargetMap i k (q _ (X a))) = _
  rw [show jet (fixedTargetMap i k (q _ (X a))) =
      changedCoordinate i (i.succAbove k) (fun b => τ (q i (X b))) (difference u v) a from
      overlapLift_target_of_inverse i k τ hunit _ ha a, tangentPoint_coordinate]
  have ht : (fun b => τ (q i (X b))) = fun b => difference (x.x b) (y.x b) :=
    funext (tangentPoint_coordinate _ _ _)
  rw [ht]
  exact (congrFun hcoord a).symm

end CycleQ2LiteralThreefoldTangentOverlap
end

/-!
## Evaluation of the oriented threefold residue at an infinitesimal point

The infinitesimal component of a point over the dual numbers contracts the
oriented regular three-form of the fixed sextic to a two-form. The evaluation
agrees on the two ends of the actual projective coordinate change.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldChartEvaluation

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldChartVolume
  CycleQ2LiteralThreefoldResidueGluing CycleQ2TangentPointDifferential
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality

attribute [local instance] fixedAmbientAlgebra fixedAmbientTower sourceFixedAlgebra sourceFixedTower

variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S']
  [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ S']

theorem evaluate_precomp (i : Fin 4) (a : T i →ₐ[ℂ] R)
    (f : R →ₐ[ℂ] S) (v : R →ₐ[ℂ] Jet S) (hv : ∀ r, (v r).fst = f r) :
    evaluate i (f.comp a) (v.comp a) (fun r => hv (a r)) =
      along 2 f (covector f v hv)
        (exteriorDifferentialMap a 3 ((-1 : T i)^i.val • chartVolume i)) := by
  apply along_precomp
  intro r
  rw [covector_D, covector_D]
  rfl

theorem evaluate_map (i : Fin 4) (f : T i →ₐ[ℂ] S) (v : T i →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) (b : S →ₐ[ℂ] S') :
    exteriorDifferentialMap b 2 (evaluate i f v hv) =
      evaluate i (b.comp f) ((jetMap b).comp v) (fun r => congrArg b (hv r)) := by
  apply along_postcomp
  intro r
  rw [covector_D, covector_D]
  rfl

theorem evaluate_add (i : Fin 4) (f : T i →ₐ[ℂ] S) (v w z : T i →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) (hw : ∀ r, (w r).fst = f r) (hz : ∀ r, (z r).fst = f r)
    (hadd : ∀ r, (z r).snd = (v r).snd + (w r).snd) :
    evaluate i f z hz = evaluate i f v hv + evaluate i f w hw := by
  unfold evaluate
  rw [covector_add f v w z hv hw hz hadd, along_add, LinearMap.add_apply]

private theorem exterior_map_sign (f : R →ₐ[ℂ] S) (a : ℕ) (ω : Forms R 3) :
    exteriorDifferentialMap f 3 ((-1 : R)^a • ω) = (-1 : S)^a • exteriorDifferentialMap f 3 ω := by
  rw [(exteriorDifferentialMap f 3).map_smulₛₗ]
  simp only [map_pow, map_neg, map_one]

/-- The orientation signs on the two chart volumes already occur in the genuine
overlap theorem before contraction by the tangent point. -/
private theorem oriented_change (i : Fin 4) (k : Fin 3) :
    exteriorDifferentialMap (fixedTargetMap i k) 3
        ((-1 : T (i.succAbove k))^(i.succAbove k).val • chartVolume (i.succAbove k)) =
      exteriorDifferentialMap (sourceMap i k) 3 ((-1 : T i)^i.val • chartVolume i) := by
  exact (exterior_map_sign (fixedTargetMap i k) _ _).trans
    ((fixedChartVolume_overlap i k).trans (exterior_map_sign (sourceMap i k) _ _).symm)

/-- The evaluated regular two-form is independent of either weight-one chart on
the true overlap. No gradient pivot has to be inverted for this equality. -/
theorem evaluate_overlap (i : Fin 4) (k : Fin 3)
    (f : FixedOverlap i k →ₐ[ℂ] S) (v : FixedOverlap i k →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) :
    evaluate (i.succAbove k) (f.comp (fixedTargetMap i k)) (v.comp (fixedTargetMap i k))
        (fun r => hv (fixedTargetMap i k r)) =
      evaluate i (f.comp (sourceMap i k)) (v.comp (sourceMap i k))
        (fun r => hv (sourceMap i k r)) := by
  exact (evaluate_precomp (i.succAbove k) (fixedTargetMap i k) f v hv).trans
    ((congrArg (along 2 f (covector f v hv)) (oriented_change i k)).trans
      (evaluate_precomp i (sourceMap i k) f v hv).symm)

end CycleQ2LiteralThreefoldChartEvaluation
end

/-!
## The actual two-forms of the ambient test on native overlap rings

The section for an ordered pair is the oriented threefold volume evaluated
at the difference between the first chart lift, written in the second chart,
and the second chart lift. The construction commutes with restriction and
with choosing a different reference chart for both lifts.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldTestEdges

open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTangentCoordinates CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTangentOverlap CycleQ2LiteralThreefoldChartEvaluation
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality

variable {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

private theorem jetValue_map (i : Fin 4) (v : T i →ₐ[ℂ] Jet S) (b : S →ₐ[ℂ] S') :
    exteriorDifferentialMap b 2 (jetValue i v) = jetValue i ((jetMap b).comp v) := by
  rw [jetValue, evaluate_map]
  exact (jetValue_eq _ _ (fun _ => rfl)).symm

theorem value_cocycle {i : Fin 4} (x y z : Lift i S)
    (hxy : ∀ a, (x.x a).fst = (y.x a).fst) (hyz : ∀ a, (y.x a).fst = (z.x a).fst) :
    value x z (fun a => (hxy a).trans (hyz a)) = value x y hxy + value y z hyz := by
  let π := (TrivSqZeroExt.fstHom ℂ S S)
  let v := tangentPoint x y hxy
  let w := tangentPoint y z hyz
  let t := tangentPoint x z (fun a => (hxy a).trans (hyz a))
  let f := π.comp v
  have hw (a : T i) : (w a).fst = f a := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    change (tangentPoint y z hyz (q i p)).fst = (tangentPoint x y hxy (q i p)).fst
    rw [tangentPoint_mk, tangentPoint_mk]
    exact (aeval_fst_eq _ _ hxy p).symm
  have ht (a : T i) : (t a).fst = f a := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    change (tangentPoint x z (fun a => (hxy a).trans (hyz a)) (q i p)).fst =
      (tangentPoint x y hxy (q i p)).fst
    rw [tangentPoint_mk, tangentPoint_mk]
    rfl
  change jetValue i t = jetValue i v + jetValue i w
  rw [jetValue_eq t f ht, jetValue_eq v f (fun _ => rfl), jetValue_eq w f hw]
  apply evaluate_add
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change (tangentPoint x z (fun a => (hxy a).trans (hyz a)) (q i p)).snd =
    (tangentPoint x y hxy (q i p)).snd + (tangentPoint y z hyz (q i p)).snd
  simp only [tangentPoint_mk, difference, TrivSqZeroExt.snd_mk]
  abel

theorem value_map {i : Fin 4} (x y : Lift i S) (h : ∀ a, (x.x a).fst = (y.x a).fst)
    (b : S →ₐ[ℂ] S') : exteriorDifferentialMap b 2 (value x y h) =
      value (mapLift b x) (mapLift b y) (fun a => congrArg b (h a)) := by
  rw [value, jetValue_map]
  apply congrArg (jetValue i)
  apply chart_ext
  intro a
  change jetMap b (tangentPoint x y h (q i (X a))) = _
  simp only [tangentPoint_mk, aeval_X]
  apply TrivSqZeroExt.ext
  · rfl
  · exact map_sub b _ _

/-- Choosing the other weight-one chart gives the same two-form on the
coefficient algebra, even for two independently normalized lifted points. -/
theorem value_change (i : Fin 4) (k : Fin 3) (x y : Lift i S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (u v : Jet S)
    (hu : u * linearValues i x.x (i.succAbove k) = 1)
    (hv : v * linearValues i y.x (i.succAbove k) = 1)
    (h' : ∀ a, ((change x (i.succAbove k) u hu).x a).fst =
      ((change y (i.succAbove k) v hv).x a).fst) :
    value (change x _ u hu) (change y _ v hv) h' = value x y h := by
  obtain ⟨jet, hh, hs, ht⟩ := exists_overlap_jet i k x y h u v hu hv
  let f := (TrivSqZeroExt.fstHom ℂ S S).comp jet
  have H := evaluate_overlap i k f jet (fun _ => rfl)
  change jetValue _ (jet.comp (fixedTargetMap i k)) = jetValue i (jet.comp (sourceMap i k)) at H
  rw [hs, ht] at H
  exact H

theorem edgeAt_map (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) (b : S →ₐ[ℂ] S') :
    exteriorDifferentialMap b 2 (edgeAt i k g) = edgeAt i k (b.comp g) := by
  unfold edgeAt
  rw [value_map]
  simp only [mapLift_normalized, mapLift_canonical]
  rfl

theorem nativeEdge_restrict (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) :
    exteriorDifferentialMap g 2 (nativeEdge i k) = edgeAt i k g :=
  edgeAt_map i k (AlgHom.id ℂ _) g

end CycleQ2LiteralThreefoldTestEdges
end
