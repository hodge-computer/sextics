import Proposal.LaurentTopLinear
import Proposal.GenericTwistLaurentSections

/-!
# Coefficient linearity of the original torus coordinates in every twist

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The scalar action on native sections is restriction of scalars along the
original commonCoefficient map. Its compatibility with Laurent coordinates is
proved from actual chart-frame evaluation and monomial evaluation, rather than
declared by transporting an arbitrary vector-space structure.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeTwistCoordinatesLinear

open AlgebraicGeometry CategoryTheory
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient coordinateOpen)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient face_frame_evaluation)
open CycleQ2HodgeTwistCubicFaces (twistCoordinates)
open CycleQ2HodgeTwistMonomials (evaluate evaluate_smul)
open CycleQ2HodgeTwistCech (Top scalarSection)
open CycleQ2HodgeTwistTorusChart (nativeLaurentSections)
open CycleQ2HodgeTwistCoordinates (nativeTopCoordinates)
open CycleQ2GeometricSheafLocalIso (res res_self)
open CycleQ2HodgeTwistLinear

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

/-- This is the original face-coordinate equivalence on the full intersection. -/
def torusCoordinates (k : ℤ) :
    Γ(twist φ k, torus φ) ≃+ Top R k :=
  twistCoordinates φ 0 h Finset.univ (Finset.mem_univ 0) k

theorem torusCoordinates_frame (k : ℤ) (s : Γ(twist φ k, torus φ)) :
    chartFrame φ k 0 (torus φ) (torus_le φ 0) s =
      evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0
        ((torusCoordinates φ h k s).val) := by
  have he := face_frame_evaluation φ 0 h Finset.univ (Finset.mem_univ 0) k s
  have hs : res (CycleQ2GeometricModuleLocalIso.addSheaf (twist φ k))
      (show torus φ ≤ torus φ from le_rfl) s = s :=
    CycleQ2SeedSectionSheafLocal.moduleRes_refl (twist φ k) (torus φ) s
  exact (congrArg (chartFrame φ k 0 (torus φ) (torus_le φ 0)) hs).symm.trans he

/-- Actual coefficient scalars multiply every Laurent coefficient by the
same scalar, for arbitrary positive or negative twist. -/
theorem torusCoordinates_smul (k : ℤ) (a : R) (s : Γ(twist φ k, torus φ)) :
    torusCoordinates φ h k (commonCoefficient φ a • s) =
      scalarSection a (torusCoordinates φ h k s) := by
  let E := torusCoordinates φ h k
  let p := scalarSection a (E s)
  let v := E.symm p
  have hv : v = commonCoefficient φ a • s := by
    apply (chartFrame φ k 0 (torus φ) (torus_le φ 0)).injective
    rw [torusCoordinates_frame φ h k v]
    change evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0
        ((E (E.symm p)).val) =
      chartFrame φ k 0 (torus φ) (torus_le φ 0) (commonCoefficient φ a • s)
    rw [AddEquiv.apply_symm_apply]
    change evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0
        (a • (E s).val) =
      chartFrame φ k 0 (torus φ) (torus_le φ 0) (commonCoefficient φ a • s)
    rw [evaluate_smul, (chartFrame φ k 0 (torus φ) (torus_le φ 0)).map_smul]
    change commonCoefficient φ a *
        evaluate φ (torus φ) (torus_le φ) (commonCoefficient φ) 0 (E s).val =
      commonCoefficient φ a * chartFrame φ k 0 (torus φ) (torus_le φ 0) s
    exact congrArg (fun z => commonCoefficient φ a * z)
      (torusCoordinates_frame φ h k s).symm
  change E (commonCoefficient φ a • s) = p
  rw [← hv]
  exact E.apply_symm_apply p

/-- The actual structural coefficient action, not an action transported from
the coordinate target. -/
instance nativeTorusModule (k : ℤ) :
    Module R Γ(twist φ k, torus φ) :=
  Module.compHom _ (commonCoefficient φ)

def torusCoordinatesLinear (k : ℤ) :
    Γ(twist φ k, torus φ) →ₗ[R] Top R k where
  toFun := torusCoordinates φ h k
  map_add' := (torusCoordinates φ h k).map_add
  map_smul' a s := torusCoordinates_smul φ h k a s

def torusCoordinatesLinearEquiv (k : ℤ) :
    Γ(twist φ k, torus φ) ≃ₗ[R] Top R k where
  toFun := torusCoordinates φ h k
  invFun := (torusCoordinates φ h k).symm
  left_inv := (torusCoordinates φ h k).symm_apply_apply
  right_inv := (torusCoordinates φ h k).apply_symm_apply
  map_add' := (torusCoordinates φ h k).map_add
  map_smul' a s := torusCoordinates_smul φ h k a s

/-- Identify the same map with the native coordinate map used by the
four-open top Čech quotient. -/
theorem torusCoordinates_eq_nativeTopCoordinates (k : ℤ)
    (s : Γ(twist φ k, torus φ)) :
    torusCoordinates φ h k s =
      nativeTopCoordinates (nativeLaurentSections φ h k) s := by
  apply Subtype.ext
  change (torusCoordinates φ h k s).val =
    (torusCoordinates φ h k
      (res (CycleQ2HodgeTwistTorusChart.F φ k) le_rfl s)).val
  have hs : res (CycleQ2HodgeTwistTorusChart.F φ k) le_rfl s = s :=
    CycleQ2SeedSectionSheafLocal.moduleRes_refl (twist φ k) (torus φ) s
  exact (congrArg (fun t => (torusCoordinates φ h k t).val) hs).symm

theorem nativeTopCoordinates_smul (k : ℤ) (a : R)
    (s : Γ(twist φ k, torus φ)) :
    nativeTopCoordinates (nativeLaurentSections φ h k) (a • s) =
      a • nativeTopCoordinates (nativeLaurentSections φ h k) s := by
  rw [← torusCoordinates_eq_nativeTopCoordinates,
    ← torusCoordinates_eq_nativeTopCoordinates]
  exact torusCoordinates_smul φ h k a s

/-- The original native map is now a scalar-linear equivalence. -/
def nativeTopCoordinatesLinearEquiv (k : ℤ) :
    Γ(twist φ k, torus φ) ≃ₗ[R] Top R k where
  toFun := nativeTopCoordinates (nativeLaurentSections φ h k)
  invFun := (nativeTopCoordinates (nativeLaurentSections φ h k)).symm
  left_inv := (nativeTopCoordinates (nativeLaurentSections φ h k)).symm_apply_apply
  right_inv := (nativeTopCoordinates (nativeLaurentSections φ h k)).apply_symm_apply
  map_add' := (nativeTopCoordinates (nativeLaurentSections φ h k)).map_add
  map_smul' := nativeTopCoordinates_smul φ h k

/-- Read the part of an actual native top cocycle which cannot extend to a
triple intersection. -/
def nativeNegativeMap (k : ℤ) :
    Γ(twist φ k, torus φ) →ₗ[R] Top R k :=
  (negativePartLinear k).comp (nativeTopCoordinatesLinearEquiv φ h k).toLinearMap

def nativeBoundarySubmodule (k : ℤ) :
    Submodule R Γ(twist φ k, torus φ) :=
  LinearMap.ker (nativeNegativeMap φ h k)

/-- The linear kernel is exactly the original native Čech boundary subgroup.
No scalar structure on face sections is assumed to establish this identity. -/
theorem nativeBoundarySubmodule_toAddSubgroup (k : ℤ) :
    (nativeBoundarySubmodule φ h k).toAddSubgroup =
      (CycleQ2HodgeTwistCoordinates.nativeTopBoundary
        (F := CycleQ2HodgeTwistTorusChart.F φ k) (U := coordinateOpen φ)).range := by
  ext s
  change CycleQ2HodgeTwistCech.negativePart
      (nativeTopCoordinates (nativeLaurentSections φ h k) s) = 0 ↔ _
  exact (CycleQ2HodgeTwistCoordinates.native_top_mem_boundary_iff
    (nativeLaurentSections φ h k) s).symm

abbrev NativeTopLinearQuotient (k : ℤ) :=
  Γ(twist φ k, torus φ) ⧸ nativeBoundarySubmodule φ h k

theorem nativeNegativeMap_range (k : ℤ) :
    LinearMap.range (nativeNegativeMap φ h k) = Negative R k := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨nativeTopCoordinates (nativeLaurentSections φ h k) s, rfl⟩
  · rintro ⟨q, hq⟩
    refine ⟨(nativeTopCoordinatesLinearEquiv φ h k).symm q, ?_⟩
    change negativePartLinear k
        (nativeTopCoordinatesLinearEquiv φ h k
          ((nativeTopCoordinatesLinearEquiv φ h k).symm q)) = p
    rw [LinearEquiv.apply_symm_apply]
    exact hq

/-- The original native top Čech quotient is linearly identified with the
finite all-negative Laurent space for the same coefficient ring. -/
def nativeTopQuotientEquivNegative (k : ℤ) :
    NativeTopLinearQuotient φ h k ≃ₗ[R] Negative R k := by
  have e := (nativeNegativeMap φ h k).quotKerEquivRange
  rw [nativeNegativeMap_range] at e
  exact e

end CycleQ2NativeTwistCoordinatesLinear

#print axioms CycleQ2NativeTwistCoordinatesLinear.nativeTopQuotientEquivNegative

namespace CycleQ2NativeTwistCoordinatesLinear

open AlgebraicGeometry
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2HodgeTwistLinear

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))

theorem nativeTopLinearQuotient_finite (n : ℕ) :
    Module.Finite K (NativeTopLinearQuotient φ h (-(n : ℤ))) := by
  let _ := negative_finite (K := K) n
  exact Module.Finite.of_injective
    (nativeTopQuotientEquivNegative φ h (-(n : ℤ))).toLinearMap
    (nativeTopQuotientEquivNegative φ h (-(n : ℤ))).injective

end CycleQ2NativeTwistCoordinatesLinear

