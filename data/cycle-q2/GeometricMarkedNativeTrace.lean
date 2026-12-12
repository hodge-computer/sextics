import Proposal.GeometricIntrinsicOrdinaryComparison
import Proposal.GeometricMarkedTopClass

/-! Detecting the ordinary spatial top class using the intrinsic sheaf trace.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedTopClass
open CategoryTheory AlgebraicGeometry Opposite HodgeComputer.CechDeRham
open CycleQ2NativeCarrierTransport CycleQ2IntrinsicDeRhamSheaves
open CycleQ2GeometricSheafLocalIso (res)
variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 3 s]
variable (V : FinAffineCover X) (I : Fin 4 → Fin V.m) {G : Type} [AddCommGroup G]

/-- An intrinsic additive Serre trace on the genuine top-form sheaf pulls back to the shared
Čech complex. Only its values on exact sections and the four restrictions enter the proof. -/
theorem detect_native_top (cov : Nonempty (FinAffineCover X))
    (ρ : (sheafForms s 3 3).obj.obj (op (V.inter I)) →+ G)
    (he : ∀ z, ρ ((differential s 3 2).hom.app (op (V.inter I)) z) = 0)
    (hf : ∀ (a : Fin 4) z, ρ (res (sheafForms s 3 3) (opensInter_le_face V.open_ I a) z) = 0)
    (z : (cechDeRhamBicomplex s V).totObj 6) (hz : (cechDeRhamComplex s V).d 6 z = 0)
    (hn : ρ (sectionMap s 3 3 (V.inter I) ((z 3 3 ⟨rfl⟩) I)) ≠ 0) :
    ∃ tr : H_dR s cov 6 →ₗ[K] K, tr (H_dR_equiv s cov V 6 ((cechDeRhamComplex s V).mkH 6 z hz)) = 1 := by
  apply exists_detector s V I cov (ρ.comp (sectionMap s 3 3 (V.inter I))) _ _ z hz hn
  · intro w
    change ρ (sectionMap s 3 3 (V.inter I) _) = 0
    rw [← sectionMap_diff s 3 2]
    apply he
  · intro a w
    change ρ (sectionMap s 3 3 (V.inter I) _) = 0
    exact (congrArg ρ (sectionMap_restrict s 3 (opensInter_le_face V.open_ I a) 3 w)).symm.trans (hf a _)

end CycleQ2MarkedTopClass
#print axioms CycleQ2MarkedTopClass.detect_native_top

namespace CycleQ2MarkedTopClass
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Opposite
open CycleQ2NativeCarrierTransport CycleQ2IntrinsicDeRhamSheaves
open CycleQ2GeometricSheafLocalIso CycleQ2HodgeTwistCoordinates CycleQ2InjectiveCech
variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 3 s]
variable (V : FinAffineCover X) (I : Fin 4 → Fin V.m) {G : Type} [AddCommGroup G]

/-- The computable native trace only needs its two original annihilation properties. A single
nonzero coefficient of the specified cocycle then selects a linear detector on spatial H⁶. -/
theorem detect_from_native_boundary (cov : Nonempty (FinAffineCover X))
    (ρ : Sections (sheafForms s 3 3) (Finset.univ.inf (V.open_ ∘ I)) →+ G)
    (hd : ∀ w, ρ ((differential s 3 2).hom.app (op (Finset.univ.inf (V.open_ ∘ I))) w) = 0)
    (hc : ∀ w : NativeTopFaces (F := sheafForms s 3 3) (U := V.open_ ∘ I), ρ (nativeTopBoundary w) = 0)
    (z : (cechDeRhamBicomplex s V).totObj 6) (hz : (cechDeRhamComplex s V).d 6 z = 0)
    (hn : orderedTrace V.open_ I ρ (sectionMap s 3 3 (V.inter I) (z 3 3 ⟨rfl⟩ I)) ≠ 0) :
    ∃ tr : H_dR s cov 6 →ₗ[K] K, tr (H_dR_equiv s cov V 6 ((cechDeRhamComplex s V).mkH 6 z hz)) = 1 := by
  apply detect_native_top s V I cov (orderedTrace V.open_ I ρ) _ (orderedTrace_restrict V.open_ I ρ hc) z hz hn
  intro w
  have e := (differential s 3 2).hom.naturality_apply (homOfLE (top_le_ordered V.open_ I)).op w
  exact (congrArg ρ e.symm).trans (hd _)

end CycleQ2MarkedTopClass
#print axioms CycleQ2MarkedTopClass.detect_from_native_boundary
