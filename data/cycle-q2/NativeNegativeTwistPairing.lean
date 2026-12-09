import Proposal.NativeTwistCoordinatesLinear
import Proposal.GenericTwistTorusChart
import Proposal.GeometricHodgeTwistMultiplication
import Proposal.GeometricWeightedChartSectionAlgebra

/-!
# Pair the actual negative-twist top Čech quotient with homogeneous polynomials

Verification status and exact-source receipts are recorded in the checkpoint manifest.

A polynomial acts through the existing genuine morphism of twist sheaves.
The original four-open boundary is preserved by naturality, so the original
top trace descends to the native negative-twist quotient. No boundary-killing
premise or comparison hypothesis is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeNegativeTwistPairing

open AlgebraicGeometry CategoryTheory
open CycleQ2HodgeTwistCech (Vertex Top TopFaces topCoefficient)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces nativeTopBoundary nativeTopSectionTrace)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)
open CycleQ2HodgeTwistLinear
open CycleQ2NativeTwistCoordinatesLinear

private theorem boundaryLe {X : Scheme} (U : Vertex → X.Opens) (i : Vertex) :
    Finset.univ.inf U ≤ (Finset.univ.erase i).inf U :=
  Finset.le_inf (fun j _ => Finset.inf_le (Finset.mem_univ j))

/-- A genuine morphism of module sheaves preserves the literal ordered
four-open top boundary. -/
theorem moduleHom_nativeTopBoundary {X : Scheme} {M N : X.Modules}
    (f : M ⟶ N) (U : Vertex → X.Opens)
    (c : NativeTopFaces (F := addSheaf M) (U := U)) :
    f.app (Finset.univ.inf U) (nativeTopBoundary c) =
      nativeTopBoundary (F := addSheaf N) (U := U)
        (fun i => f.app ((Finset.univ.erase i).inf U) (c i)) := by
  change f.app _
      (moduleRes M (boundaryLe U 0) (c 0) -
        moduleRes M (boundaryLe U 1) (c 1) +
        moduleRes M (boundaryLe U 2) (c 2) -
        moduleRes M (boundaryLe U 3) (c 3)) =
    moduleRes N (boundaryLe U 0) (f.app _ (c 0)) -
      moduleRes N (boundaryLe U 1) (f.app _ (c 1)) +
      moduleRes N (boundaryLe U 2) (f.app _ (c 2)) -
      moduleRes N (boundaryLe U 3) (f.app _ (c 3))
  rw [map_sub, map_add, map_sub]
  rw [← moduleRes_app f (boundaryLe U 0) (c 0),
    ← moduleRes_app f (boundaryLe U 1) (c 1),
    ← moduleRes_app f (boundaryLe U 2) (c 2),
    ← moduleRes_app f (boundaryLe U 3) (c 3)]

variable {R : Type} [CommRing R] [Nontrivial R]

def topCoefficientLinear : Top R 0 →ₗ[R] R where
  toFun := topCoefficient
  map_add' := topCoefficient.map_add
  map_smul' := by intros; rfl

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen cone grade)
open CycleQ2HodgeThreefoldTwist (twist multiply)
open CycleQ2HodgeTwistAnchor (torus commonCoefficient)
open CycleQ2HodgeTwistTorusChart (nativeLaurentSections)

variable (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

/-- The existing native degree-zero trace with its proved coefficient
linearity, on the same original torus sections. -/
def nativeTraceLinear : Γ(twist φ 0, torus φ) →ₗ[R] R :=
  topCoefficientLinear.comp (nativeTopCoordinatesLinearEquiv φ h 0).toLinearMap

@[simp] theorem nativeTraceLinear_eq (s : Γ(twist φ 0, torus φ)) :
    nativeTraceLinear φ h s =
      nativeTopSectionTrace (nativeLaurentSections φ h 0) s := rfl

/-- Multiplication by the same homogeneous coordinate-ring element as the
genuine twist sheaf morphism. -/
def polynomialMultiplyLinear {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    Γ(twist φ (-(n : ℤ)), torus φ) →ₗ[R] Γ(twist φ 0, torus φ) where
  toFun := (multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ)
  map_add' := ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ)).hom.map_add
  map_smul' := by
    intro a s
    change (multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ)
        (commonCoefficient φ a • s) =
      commonCoefficient φ a •
        (multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ) s
    exact Scheme.Modules.Hom.app_smul
      (multiply φ p hp (-(n : ℤ)) 0 (by omega)) _ _

def pairedNativeSection {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    Γ(twist φ (-(n : ℤ)), torus φ) →ₗ[R] R :=
  (nativeTraceLinear φ h).comp (polynomialMultiplyLinear φ p hp)

/-- Boundaries are killed because polynomial multiplication is an actual
sheaf morphism, and the original trace kills original top boundaries. -/
theorem pairedNativeSection_boundary {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n)
    (s : Γ(twist φ (-(n : ℤ)), torus φ))
    (hs : s ∈ nativeBoundarySubmodule φ h (-(n : ℤ))) :
    pairedNativeSection φ h p hp s = 0 := by
  have hs' :
      s ∈ (nativeTopBoundary
        (F := CycleQ2HodgeTwistTorusChart.F φ (-(n : ℤ)))
        (U := coordinateOpen φ)).range := by
    change s ∈ (nativeBoundarySubmodule φ h (-(n : ℤ))).toAddSubgroup at hs
    rw [nativeBoundarySubmodule_toAddSubgroup] at hs
    exact hs
  obtain ⟨c, rfl⟩ := hs'
  change nativeTopSectionTrace (nativeLaurentSections φ h 0)
    ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ)
      (nativeTopBoundary c)) = 0
  rw [moduleHom_nativeTopBoundary]
  exact (CycleQ2HodgeTwistCoordinates.native_top_mem_boundary_iff_trace_zero
    (nativeLaurentSections φ h 0) _).mp ⟨_, rfl⟩

/-- The homogeneous polynomial defines a genuine scalar-linear functional
on the actual negative-twist top Čech quotient. -/
def nativeNegativeTwistPairing {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    NativeTopLinearQuotient φ h (-(n : ℤ)) →ₗ[R] R :=
  (nativeBoundarySubmodule φ h (-(n : ℤ))).liftQ
    (pairedNativeSection φ h p hp)
    (by
      intro s hs
      exact pairedNativeSection_boundary φ h p hp s hs)

@[simp] theorem nativeNegativeTwistPairing_mk {n : ℕ}
    (p : cone φ) (hp : p ∈ grade φ n)
    (s : Γ(twist φ (-(n : ℤ)), torus φ)) :
    nativeNegativeTwistPairing φ h p hp
        ((nativeBoundarySubmodule φ h (-(n : ℤ))).mkQ s) =
      nativeTopSectionTrace (nativeLaurentSections φ h 0)
        ((multiply φ p hp (-(n : ℤ)) 0 (by omega)).app (torus φ) s) := rfl

/-- In the actual chart-zero frame, polynomial multiplication is ordinary
evaluation followed by the original structure-section trace. -/
theorem pairedNativeSection_polynomial_frame {n : ℕ}
    (p : MvPolynomial (Fin 5) R)
    (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n)
    (s : Γ(twist φ (-(n : ℤ)), torus φ)) :
    pairedNativeSection φ h (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) s =
      CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ h
        (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
            (CycleQ2HodgeTwistAnchor.torus_le φ 0) p *
          CycleQ2HodgeThreefoldTwist.chartFrame φ (-(n : ℤ)) 0 (torus φ)
            (CycleQ2HodgeTwistAnchor.torus_le φ 0) s) := by
  change nativeTopSectionTrace (nativeLaurentSections φ h 0)
    ((multiply φ (CycleQ2GeometricHodgeThreefold.quotient φ p)
      (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp)
      (-(n : ℤ)) 0 (by omega)).app (torus φ) s) = _
  rw [CycleQ2HodgeTwistTorusChart.twistTopSectionTrace_frame,
    CycleQ2HodgeThreefoldTwist.multiply_frame]
  rw [← CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) p hp]

abbrev Homogeneous (n : ℕ) :=
  MvPolynomial.weightedHomogeneousSubmodule R
    CycleQ2GeometricIncidenceProj.geometricWeight n

/-- Linearity in the original homogeneous polynomial is proved using its
actual projective evaluation. Together with the existing quotient linearity,
this is the genuine bilinear product/residue pairing. -/
def homogeneousPairing (n : ℕ) :
    Homogeneous (R := R) n →ₗ[R]
      Module.Dual R (NativeTopLinearQuotient φ h (-(n : ℤ))) where
  toFun p := nativeNegativeTwistPairing φ h
    (CycleQ2GeometricHodgeThreefold.quotient φ p.val)
    (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p.val p.property)
  map_add' p q := by
    apply LinearMap.ext
    intro c
    obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-(n : ℤ))).mkQ_surjective c
    change pairedNativeSection φ h _ _ s =
      pairedNativeSection φ h _ _ s + pairedNativeSection φ h _ _ s
    rw [pairedNativeSection_polynomial_frame φ h (p + q).val (p + q).property s,
      pairedNativeSection_polynomial_frame φ h p.val p.property s,
      pairedNativeSection_polynomial_frame φ h q.val q.property s]
    change CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ h
        (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
          (CycleQ2HodgeTwistAnchor.torus_le φ 0) (p.val + q.val) * _) = _
    rw [map_add, add_mul, map_add]
  map_smul' a p := by
    apply LinearMap.ext
    intro c
    obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-(n : ℤ))).mkQ_surjective c
    change pairedNativeSection φ h _ _ s = a * pairedNativeSection φ h _ _ s
    rw [pairedNativeSection_polynomial_frame φ h (a • p).val (a • p).property s,
      pairedNativeSection_polynomial_frame φ h p.val p.property s]
    change CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ h
        (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
            (CycleQ2HodgeTwistAnchor.torus_le φ 0) (a • p.val) *
          CycleQ2HodgeThreefoldTwist.chartFrame φ (-(n : ℤ)) 0 (torus φ)
            (CycleQ2HodgeTwistAnchor.torus_le φ 0) s) = _
    have he := (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0)).map_mul (MvPolynomial.C a) p.val
    rw [MvPolynomial.smul_eq_C_mul, he, CycleQ2WeightedChartTransition.evaluate_C, mul_assoc]
    change CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ h
      (commonCoefficient φ a * _) = _
    exact CycleQ2HodgeTwistTorusChart.structureTopSectionTrace_mul_constant φ h a _

/-- The class-to-functional map uses the original homogeneous polynomial
space and the actual negative-twist quotient. -/
def pairingIntoHomogeneousDual (n : ℕ) :
    NativeTopLinearQuotient φ h (-(n : ℤ)) →ₗ[R]
      Module.Dual R (Homogeneous (R := R) n) :=
  (homogeneousPairing φ h n).flip

@[simp] theorem pairingIntoHomogeneousDual_apply (n : ℕ)
    (c : NativeTopLinearQuotient φ h (-(n : ℤ))) (p : Homogeneous (R := R) n) :
    pairingIntoHomogeneousDual φ h n c p =
      nativeNegativeTwistPairing φ h (CycleQ2GeometricHodgeThreefold.quotient φ p.val)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p.val p.property) c := rfl

end CycleQ2NativeNegativeTwistPairing

#print axioms CycleQ2NativeNegativeTwistPairing.homogeneousPairing

