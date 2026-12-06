import Proposal.GeometricMarkedGysinNumerator

/-! Specialization of the ordered double residue after contraction by a time tangent. -/
set_option autoImplicit false

noncomputable section
namespace CycleQ2MarkedFiberAdjunction

open Module CycleQ2LiteralThreefoldResidueContraction CycleQ2GeometricExteriorSheaf

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- After restricting back to the marked fibre, only the time-covector term of
the contraction survives. The two normal velocities and that of the lifted
curve covector can be arbitrary. -/
theorem normal_time_restrict (e : M →ₗ[R] N) (v : M →ₗ[R] R)
    (f g dt α : M) (ht : e dt = 0) :
    exteriorMap (RingHom.id R) e 3
      (interior 3 v (exteriorPower.ιMulti R 4 ![f,g,dt,α])) =
      v dt • exteriorPower.ιMulti R 3 ![e f,e g,e α] := by
  rw [interior_wedge, Fin.sum_univ_four]
  simp only [map_add, map_zsmul, map_smulₛₗ, RingHom.id_apply, exteriorMap_wedge]
  have h0 : (fun j => e ((0 : Fin 4).removeNth ![f,g,dt,α] j)) = ![e g,0,e α] := by
    funext i
    fin_cases i <;> first | rfl | exact ht
  have h1 : (fun j => e ((1 : Fin 4).removeNth ![f,g,dt,α] j)) = ![e f,0,e α] := by
    funext i
    fin_cases i <;> first | rfl | exact ht
  have h2 : (fun j => e ((2 : Fin 4).removeNth ![f,g,dt,α] j)) = ![e f,e g,e α] := by
    funext i
    fin_cases i <;> rfl
  have h3 : (fun j => e ((3 : Fin 4).removeNth ![f,g,dt,α] j)) = ![e f,e g,0] := by
    funext i
    fin_cases i <;> first | rfl | exact ht
  have z (a b : N) : exteriorPower.ιMulti R 3 ![a,0,b] = 0 :=
    (exteriorPower.ιMulti R 3).map_coord_zero (i := 1) rfl
  have z' (a b : N) : exteriorPower.ιMulti R 3 ![a,b,0] = 0 :=
    (exteriorPower.ιMulti R 3).map_coord_zero (i := 2) rfl
  rw [h0,h1,h2,h3,z,z,z']
  simp

/-- Moving the time slot past the two ordered normals leaves the sign unchanged. -/
theorem time_first_restrict (e : M →ₗ[R] N) (v : M →ₗ[R] R)
    (dt f g α : M) (ht : e dt = 0) :
    exteriorMap (RingHom.id R) e 3
      (interior 3 v (exteriorPower.ιMulti R 4 ![dt,f,g,α])) =
      v dt • exteriorPower.ιMulti R 3 ![e f,e g,e α] := by
  let w := exteriorPower.ιMulti (M := M) R 4
  have s₁ : ![dt,f,g,α] = ![f,dt,g,α] ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext j
    fin_cases j <;> rfl
  have s₂ : ![f,dt,g,α] = ![f,g,dt,α] ∘ Equiv.swap (1 : Fin 4) 2 := by
    funext j
    fin_cases j <;> rfl
  have he : w ![dt,f,g,α] = w ![f,g,dt,α] := by
    rw [s₁, AlternatingMap.map_swap _ _ (by decide), s₂, AlternatingMap.map_swap _ _ (by decide), neg_neg]
  exact (congrArg (fun x => exteriorMap (RingHom.id R) e 3 (interior 3 v x)) he).trans
    (normal_time_restrict e v f g dt α ht)

end CycleQ2MarkedFiberAdjunction
#print axioms CycleQ2MarkedFiberAdjunction.normal_time_restrict
namespace CycleQ2MarkedFiberAdjunction

open Module KaehlerDifferential CycleQ2MarkedGysinNumerator
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LiteralThreefoldResidueContraction (interior)
open CycleQ2LiteralAbelJacobiContraction (T)
open CycleQ2LiteralAbelJacobiMovingNormal (A)
open CycleQ2MarkedLogarithmicVelocity (cubicJet rowJet)
open scoped TensorProduct DualNumber

attribute [local instance] TrivSqZeroExt.algebraBase CycleQ2IncidenceSeedFiber.seedAlgebra
  CycleQ2LiteralAbelJacobiContraction.fixedAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2LiteralCylinderEvaluation.familyRing CycleQ2LiteralCylinderEvaluation.reductionAlgebra
  CycleQ2CurveParameterTangent.chartComplexAlgebra
local instance dualTower (R : Type) [CommRing R] [Algebra ℂ R] : IsScalarTower ℂ (DualNumber R) R :=
  ⟨fun a x y => smul_mul_assoc a x.fst y⟩

local instance dualComm (R : Type) [CommRing R] [Algebra ℂ R] : SMulCommClass ℂ (DualNumber R) R :=
  ⟨fun a x y => smul_comm a x.fst y⟩

local instance fixedRing (i : Fin 4) : CommRing (T i) := inferInstance
local instance seedRing (t : Fin 3 → ℂ) (i : Fin 4) : CommRing (A t i) := inferInstance

variable (t : Fin 3 → ℂ) (i : Fin 4)

/-- Restriction to the first-order fibre keeps the ambient spatial cotangent
module with coefficients on the curve, including its two normal covectors. -/
def specializeSpatial : SeedMixed t i →ₗ[A t i] A t i ⊗[T i] Ω[T i⁄ℂ] :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id
    (LinearMap.snd (T i) (T i) Ω[T i⁄ℂ])

private theorem specialize_dt : specializeSpatial t i (dt t i) = 0 := by
  change (1 : A t i) ⊗ₜ[T i] (0 : Ω[T i⁄ℂ]) = _
  exact TensorProduct.tmul_zero _ (1 : A t i)

private theorem specialize_D (f : P i) :
    specializeSpatial t i (mixedRestriction t i (D ℂ (P i) f)) =
      1 ⊗ₜ[T i] D ℂ (T i) f.fst := by
  unfold mixedRestriction restrictMixed specializeSpatial
  change (1 : A t i) ⊗ₜ[T i] KaehlerDifferential.map ℂ ℂ (P i) (T i) (D ℂ (P i) f) = _
  rw [KaehlerDifferential.map_D]
  rfl

/-- Canonical time velocity on the marked thickening in the source splitting. -/
def markedTimeVelocity : SeedMixed t i →ₗ[A t i] A t i :=
  ((Algebra.linearMap (T i) (A t i)).comp (LinearMap.fst (T i) (T i) Ω[T i⁄ℂ])).liftBaseChange (A t i)

private theorem markedTimeVelocity_dt : markedTimeVelocity t i (dt t i) = 1 := by
  unfold markedTimeVelocity dt restrictMixed
  change LinearMap.liftBaseChange (A t i) _ ((1 : A t i) ⊗ₜ[T i] ((1,0) : T i × Ω[T i⁄ℂ])) = 1
  rw [LinearMap.liftBaseChange_one_tmul]
  exact map_one (algebraMap (T i) (A t i))

/-- For the original moving cubic and row, restricting the contraction of
df ∧ dg ∧ dt ∧ α gives the ordered spatial numerator for every lifted one-form. -/
theorem marked_cubic_row_contraction (p : CycleQ2SegreCech.Chart) (α : Ω[P i⁄ℂ]) :
    let F := cubicJet i
    let G := rowJet t i p
    let j := mixedRestriction t i
    let e := specializeSpatial t i
    exteriorMap (RingHom.id (A t i)) e 3 (interior 3 (markedTimeVelocity t i)
      (exteriorPower.ιMulti (A t i) 4 ![j (D ℂ (P i) F),j (D ℂ (P i) G),dt t i,j α])) =
      exteriorPower.ιMulti (A t i) 3
        ![1 ⊗ₜ[T i] D ℂ (T i) F.fst,1 ⊗ₜ[T i] D ℂ (T i) G.fst,e (j α)] := by
  dsimp only
  rw [normal_time_restrict _ _ _ _ _ _ (specialize_dt t i), markedTimeVelocity_dt, one_smul,
    specialize_D, specialize_D]

open CycleQ2LiteralAbelJacobiContraction (cubicOnT)
open CycleQ2LiteralAbelJacobiMovingNormal (B)
open CycleQ2LiteralCylinderEvaluation (toFamily)
open CycleQ2ExactFrameThreeDeRham (exteriorPullback)
open CycleQ2LocalGysinProjection (cup22)
open CycleQ2WeightedCoordinateExterior (Form)

private theorem specialize_vertical (a : T i) :
    specializeSpatial t i (vertical t i a) = (1 : A t i) ⊗ₜ[T i] D ℂ (T i) a := rfl

/-- The very numerator that clears both poles of the marked logarithmic cup
restricts after time contraction to its spatial residue numerator, with the
cubic velocity and both ordered conormals on the entire marked chart. -/
theorem marked_cleared_cup_spatial (p : CycleQ2SegreCech.Chart)
    (v : Derivation ℂ (B t i) (A t i))
    (hv : v (algebraMap ℂ[ε] (B t i) ε) = 1) (β : Ω[P i⁄ℂ]) :
    let l := IsScalarTower.toAlgHom ℂ (P i) (overlap t i p)
    let e := specializeSpatial t i
    let α := e (mixedRestriction t i β)
    ∃ ν : Form ℂ (P i) 4,
      exteriorPullback l 4 ν = l (cubicJet i * rowJet t i p) •
        cup22 (markedSymbol t i p) (exteriorPullback l 2 (cubicConormalTest i β)) ∧
      exteriorMap (RingHom.id (A t i)) e 3
        (interior 3 (markedTimeVelocity t i) (exteriorMap (ρ t i) (mixedRestriction t i) 4 ν)) =
        v (toFamily t i (cubicOnT i)) • exteriorPower.ιMulti (A t i) 3
          ![(1 : A t i) ⊗ₜ[T i] D ℂ (T i) (cubicJet i).fst,
            (1 : A t i) ⊗ₜ[T i] D ℂ (T i) (rowJet t i p).fst,α] := by
  dsimp only
  obtain ⟨ν, hclear, hmarked⟩ := marked_seed_pairing t i p v hv β
  refine ⟨ν, hclear, ?_⟩
  rw [hmarked, map_smul, map_smulₛₗ, RingHom.id_apply,
    time_first_restrict _ _ _ _ _ _ (specialize_dt t i), markedTimeVelocity_dt, one_smul,
    specialize_vertical, specialize_vertical]

end CycleQ2MarkedFiberAdjunction

#print axioms CycleQ2MarkedFiberAdjunction.marked_cubic_row_contraction
#print axioms CycleQ2MarkedFiberAdjunction.marked_cleared_cup_spatial
