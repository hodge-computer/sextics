import Proposal.GeometricContractionAlongMorphism
import Proposal.GeometricLiteralThreefoldChartVolume
import Proposal.GeometricFixedLiftDerivation
import Proposal.GeometricLiteralThreefoldTangentCoordinates
import Proposal.GeometricLiteralThreefoldLiftTransition

/-! The original oriented two-form of an ordered pair of fixed charts and
its coordinate expansion. Gluing different pairs is proved in TestEdges. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldChartEvaluation
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldChartLift
  CycleQ2TangentPointDifferential CycleQ2ThreefoldContractionAlongMap
  CycleQ2LiteralThreefoldChartVolume
variable {S : Type} [CommRing S] [Algebra ℂ S]
/-- The two-form obtained from the actual chart volume and the given tangent point. -/
def evaluate (i : Fin 4) (f : T i →ₐ[ℂ] S) (v : T i →ₐ[ℂ] Jet S)
    (hv : ∀ r, (v r).fst = f r) : Forms S 2 :=
  along 2 f (covector f v hv) ((-1 : T i)^i.val • chartVolume i)

end CycleQ2LiteralThreefoldChartEvaluation
end

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldTestEdges

open MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftTransition
  CycleQ2LiteralThreefoldTangentCoordinates CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldChartEvaluation
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality

variable {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

/-- Evaluate the oriented volume at the infinitesimal component of a point. -/
def jetValue (i : Fin 4) (v : T i →ₐ[ℂ] Jet S) : Forms S 2 :=
  evaluate i ((TrivSqZeroExt.fstHom ℂ S S).comp v) v (fun _ => rfl)

theorem jetValue_eq {i : Fin 4} (v : T i →ₐ[ℂ] Jet S) (f : T i →ₐ[ℂ] S)
    (h : ∀ a, (v a).fst = f a) : jetValue i v = evaluate i f v h := by
  have hf : (TrivSqZeroExt.fstHom ℂ S S).comp v = f := AlgHom.ext h
  subst f
  rfl

def value {i : Fin 4} (x y : Lift i S) (h : ∀ a, (x.x a).fst = (y.x a).fst) : Forms S 2 :=
  jetValue i (tangentPoint x y h)

/-- A native overlap edge after arbitrary further restriction. -/
def edgeAt (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) : Forms S 2 :=
  value (normalizedLift i k g) (canonical (i.succAbove k) (g.comp (fixedTargetMap i k)))
    (normalizedLift_fst i k g)

open CycleQ2LiteralThreefoldResidueMinors (coordIndex signedOmitted)
open CycleQ2TangentPointDifferential (covector covector_D)
open CycleQ2GeometricAffineOverlap (differentialMap_D)

private theorem along_coordinate_sum {R : Type} [CommRing R] [Algebra ℂ R]
    (f : R →ₐ[ℂ] S) (v : R →ₐ[ℂ] Jet S) (hv : ∀ r, (v r).fst = f r)
    (c x : Fin 4 → R) (orientation : ℕ) :
    along 2 f (covector f v hv) ((-1 : R) ^ orientation •
      ∑ j, c j • signedOmitted R (fun a => KaehlerDifferential.D ℂ R (x a)) j) =
      (-1 : S) ^ orientation • ∑ j, f (c j) • contractedOmitted
        (fun a => KaehlerDifferential.D ℂ S (f (x a))) (fun a => (v (x a)).snd) j := by
  simp only [signedOmitted, contractedOmitted, map_smulₛₗ, map_sum, map_pow, map_neg,
    map_one, along_wedge, Function.comp_apply, Fin.removeNth_apply, covector_D, differentialMap_D]
  rfl

open CycleQ2LiteralThreefoldChartLift.MarkedSpread (seedWeights seedWeights_identity)
open CycleQ2LiteralThreefoldChartVolume (chartVolume familyChartVolume_seed)

private theorem chartVolume_seedWeights (t : Fin 4) :
    chartVolume t = ∑ j, seedWeights t (coordIndex j) • signedOmitted (T t)
      (fun a => KaehlerDifferential.D ℂ (T t) (q t (X (coordIndex a)))) j := by
  rw [← familyChartVolume_seed]
  apply CycleQ2LiteralThreefoldChartVolume.Relative.volume_seed
  exact (Equiv.sum_comp coordIndex _).trans (seedWeights_identity t)

private theorem value_coordinate_sum {t : Fin 4} (x y : Lift t S)
    (h : ∀ a, (x.x a).fst = (y.x a).fst) (f : T t →ₐ[ℂ] S) (hx : LiesOver x f) :
    value x y h = (-1 : S) ^ t.val • ∑ j, f (seedWeights t (coordIndex j)) • contractedOmitted
      (fun a => KaehlerDifferential.D ℂ S (f (q t (X (coordIndex a)))))
      (fun a => (x.x (coordIndex a)).snd - (y.x (coordIndex a)).snd) j := by
  let v := CycleQ2LiteralThreefoldTangentCoordinates.tangentPoint x y h
  have hv (r : T t) : (v r).fst = f r := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change (CycleQ2LiteralThreefoldTangentCoordinates.tangentPoint x y h (q t p)).fst = _
    rw [tangentPoint_mk]
    exact eval_fst x f hx p
  have hvel (a : Fin 4) :
      (v (q t (X (coordIndex a)))).snd = (x.x (coordIndex a)).snd - (y.x (coordIndex a)).snd := by
    change (CycleQ2LiteralThreefoldTangentCoordinates.tangentPoint x y h (q t (X (coordIndex a)))).snd = _
    simp only [tangentPoint_mk, aeval_X, difference, TrivSqZeroExt.snd_mk]
  change jetValue t v = _
  rw [jetValue_eq v f hv, evaluate, chartVolume_seedWeights, along_coordinate_sum]
  simp only [hvel]

/-- The original overlap test in the target chart's ordinary coordinates. Its velocity
is the normalized source lift minus the canonical target lift in each coordinate. -/
theorem edgeAt_expansion (i : Fin 4) (k : Fin 3) (g : FixedOverlap i k →ₐ[ℂ] S) :
    edgeAt i k g =
      let t := i.succAbove k
      let f := g.comp (fixedTargetMap i k)
      (-1 : S) ^ t.val • ∑ j, f (seedWeights t (coordIndex j)) • contractedOmitted
        (fun a => KaehlerDifferential.D ℂ S (f (q t (X (coordIndex a)))))
        (fun a => ((normalizedLift i k g).x (coordIndex a)).snd -
          ((canonical t f).x (coordIndex a)).snd) j :=
  value_coordinate_sum (normalizedLift i k g) (canonical (i.succAbove k) (g.comp (fixedTargetMap i k)))
    (normalizedLift_fst i k g) (g.comp (fixedTargetMap i k)) (normalizedLift_fst i k g)

def nativeEdge (i : Fin 4) (k : Fin 3) : Forms (FixedOverlap i k) 2 :=
  edgeAt i k (AlgHom.id ℂ (FixedOverlap i k))

end CycleQ2LiteralThreefoldTestEdges
end
#print axioms CycleQ2LiteralThreefoldTestEdges.edgeAt_expansion
