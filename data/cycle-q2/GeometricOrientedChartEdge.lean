import Proposal.GeometricIncidenceAffineCurveAlgebra
import Proposal.GeometricRelativeChartTaylor
import Proposal.GeometricLiteralAbelJacobiSurfaceWedge

/-! Coordinate operations shared by the varying test and its two-pencil restriction. -/
noncomputable section
open MvPolynomial
namespace CycleQ2LiteralThreefoldChartLift
abbrev Jet (S : Type*) := TrivSqZeroExt S S

open CycleQ2GeometricLiteralDirection CycleQ2GeometricIncidenceProj
theorem test_homogeneous : ambientTest.IsWeightedHomogeneous geometricWeight 6 := by
  exact ((isWeightedHomogeneous_X ℂ geometricWeight (2 : Fin 5)).mul
    ((isWeightedHomogeneous_X ℂ geometricWeight (3 : Fin 5)).pow 3)).mul
      (isWeightedHomogeneous_X ℂ geometricWeight (4 : Fin 5))

end CycleQ2LiteralThreefoldChartLift

namespace CycleQ2LiteralThreefoldResidueCoordinates
variable {R : Type*} [CommRing R]
/-- The target chart values expressed in the source chart. -/
def linearValues (i : Fin 4) (x : Option (Fin 3) → R) : Fin 4 → R :=
  Fin.insertNth i 1 (fun a => x (some a))

def changedCoordinate (i j : Fin 4) (x : Option (Fin 3) → R) (t : R) :
    Option (Fin 3) → R
  | none => x none * t ^ 2
  | some a => Fin.insertNth (α := fun _ => R) i 1 (fun h => x (some h)) (j.succAbove a) * t

variable [Algebra ℂ R]
open CycleQ2IncidenceDehomogenizedChart CycleQ2GeometricIncidenceProj
section

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra K R]
theorem eval_linearCoordinate_over (i : Fin 4) (x : Option (Fin 3) → R) (k : Fin 4) :
    aeval x (linearCoordinate (S := K) i k) = Fin.insertNth (α := fun _ => R) i 1 (fun h => x (some h)) k := by
  refine Fin.succAboveCases i ?_ (fun a => ?_) k <;> simp

theorem changed_linear_over (i j : Fin 4) (x : Option (Fin 3) → R) (t : R)
    (ht : t * Fin.insertNth (α := fun _ => R) i 1 (fun h => x (some h)) j = 1) (k : Fin 4) :
    aeval (changedCoordinate i j x t) (linearCoordinate (S := K) j k) =
      t * aeval x (linearCoordinate (S := K) i k) := by
  refine Fin.succAboveCases j ?_ (fun a => ?_) k
  · rw [linearCoordinate_self, map_one, eval_linearCoordinate_over, ht]
  · rw [linearCoordinate_succAbove, aeval_X, eval_linearCoordinate_over]
    exact mul_comm _ _

/-- Restriction of a weighted-homogeneous equation to any two weight-one
charts, including the shifted weight-two coordinate. -/
theorem homogeneous_change_over (i j : Fin 4) (x : Option (Fin 3) → R) (t : R)
    (ht : t * Fin.insertNth (α := fun _ => R) i 1 (fun h => x (some h)) j = 1)
    (p : MvPolynomial (Fin 5) K) {n : ℕ} (hp : p.IsWeightedHomogeneous geometricWeight n) :
    aeval (changedCoordinate i j x t) (dehomogenize j p) =
      t^n * aeval x (dehomogenize i p) := by
  let f : MvPolynomial (Fin 5) K →ₐ[K] R := (aeval x).comp (dehomogenize i)
  let y : Fin 5 → R := fun l => f (X l)
  have hf : aeval y = f := by ext k; exact aeval_X y k
  have hg : (aeval (changedCoordinate i j x t)).comp (dehomogenize (S := K) j) =
      aeval (fun l => t ^ geometricWeight l * y l) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [aeval_X]
    change aeval (changedCoordinate i j x t) (dehomogenize (S := K) j (X l)) =
        t ^ geometricWeight l * aeval x (dehomogenize (S := K) i (X l))
    refine Fin.lastCases ?_ (fun k => ?_) l
    · rw [dehomogenize_last, dehomogenize_last, map_sub, map_sub, map_pow, map_pow,
        aeval_X, aeval_X, weight_last, changed_linear_over i j x t ht]
      change x none * t ^ 2 - _ = _
      ring
    · rw [dehomogenize_castSucc, dehomogenize_castSucc, weight_castSucc, pow_one,
        changed_linear_over i j x t ht]
  change ((aeval (changedCoordinate i j x t)).comp (dehomogenize (S := K) j)) p =
      t ^ n * f p
  rw [hg, ← hf]
  exact weighted_homogeneous_eval_scale (algebraMap K R) y t p n hp

end

end CycleQ2LiteralThreefoldResidueCoordinates

namespace CycleQ2LiteralThreefoldLiftTransition
open CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
variable {S : Type*} [CommRing S]
/-- Inverse of a first-order unit, computed from the inverse of its reduction. -/
def inverseJet (z : Jet S) (t : S) : Jet S := (t, -(t^2 * z.snd))

/-- Normalize in the lifted target coordinate using the inverse of
its reduction on the overlap. -/
def normalizedCoordinates (i : Fin 4) (k : Fin 3) (x : Option (Fin 3) → Jet S) (t : S) :
    Option (Fin 3) → Jet S :=
  changedCoordinate i (i.succAbove k) x (inverseJet (x (some k)) t)

end CycleQ2LiteralThreefoldLiftTransition

namespace CycleQ2LiteralThreefoldTestEdges
/-- Inserting four coordinate velocities in the signed threefold wedge which omits row `j`. -/
def contractedOmitted {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Fin 4 → M) (v : Fin 4 → R) (j : Fin 4) : ⋀[R]^2 M :=
  (-1 : R) ^ j.val • ∑ l : Fin 3, (-1 : ℤ) ^ l.val •
    (v (j.succAbove l) • exteriorPower.ιMulti R 2 (fun h => e (j.succAbove (l.succAbove h))))

/-- The signed overlap edge in target coordinates. The coefficient base
determines which ordinary differentials the edge retains. -/
def orientedEdge (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (j : Fin 4) (x c v : Fin 4 → R) : ⋀[R]^2 (KaehlerDifferential k R) :=
  (-1 : R)^j.val • ∑ a, c a • contractedOmitted (fun b => KaehlerDifferential.D k R (x b)) v a

end CycleQ2LiteralThreefoldTestEdges
