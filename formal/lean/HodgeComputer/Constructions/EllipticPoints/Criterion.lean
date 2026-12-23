import HodgeComputer.Constructions.EllipticPoints.SupportedReduction
import HodgeComputer.Constructions.EllipticPoints.Parity
import HodgeComputer.Constructions.EllipticPoints.Descent
import HodgeComputer.Constructions.EllipticPoints.FiniteData
import HodgeComputer.Constructions.EllipticPoints.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A moving-point criterion for the elliptic product

Theorem 5 of Diamond and Burns in the divergence coordinates of (16) and
(19). No restrictions on the pole orders of a primitive are imposed.
All poles of the base components are reduced over the algebraic closure.
Uniqueness then gives closedness at each distinct pole. The concluding
theorem quantifies over *finite* extensions of the original base field.
-/

noncomputable section
namespace EllipticPoints
open RatFunc (X C)
variable {K : Type} [Field K] [CharZero K] {I : Type} [Fintype I]
  {d : I → Derivation ℚ K K} {dx : Derivation ℚ (RatFunc K) (RatFunc K)}
  {B : I → Derivation ℚ (RatFunc K) (RatFunc K)}

section Closed
variable [IsAlgClosed K] (F : Frame d dx B)
include F

/-- Forgetting the poles gives the unrestricted moving criterion. -/
theorem Frame.necessary {f : K} (ex : EvenExact dx B f) : Moving d f := by
  obtain ⟨H, g, eq⟩ := ex
  obtain ⟨_, _, hm, _⟩ := F.necessary_at H g eq
  exact hm.moving

end Closed

/-- Differentiate in x, holding the coefficients fixed. -/
def coord (K : Type) [Field K] [CharZero K] : Derivation ℚ (RatFunc K) (RatFunc K) :=
  liftD (0 : Derivation ℚ K K) 1

/-- Differentiate coefficients, holding x fixed. -/
def base (d : I → Derivation ℚ K K) (i : I) := liftD (d i) 0

omit [Fintype I] in
theorem canonical (d : I → Derivation ℚ K K) : Frame d (coord K) (base d) :=
  ⟨liftD_X _ _, fun a => by simp [coord], fun _ => liftD_X _ _,
    fun _ => liftD_C _ _, fun i => commute_dx (d i)⟩

/-- The left hand side of Theorem 5, expressed by (16) on the concrete
quadratic function field of y² = x³ + 1. -/
def Exact (d : I → Derivation ℚ K K) (f : K) :=
  EllipticExact (coord K) (base d) (canonical d).x (canonical d).bx f

/-- Theorem 5, in contraction coordinates for any finite family of base
derivations. The finite field is selected inside a fixed algebraic closure. -/
theorem moving_point_criterion (d : I → Derivation ℚ K K) (f : K) :
    Exact d f ↔
    ∃ (M : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K M)
      (D : I → Derivation ℚ M M),
      (∀ i a, D i (algebraMap K M a) = algebraMap K M (d i a)) ∧
      Moving D (algebraMap K M f) := by
  choose D hD using fun i => extend_derivation (K := AlgebraicClosure K) (d i)
  rw [Exact, ellipticExact_iff, evenExact_iff (canonical d) (canonical D) hD,
    ← moving_iff_finite d D hD f]
  exact ⟨(canonical D).necessary, (canonical D).sufficient⟩

end EllipticPoints
