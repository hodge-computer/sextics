import Proposal.GeometricHodgeTwistCoordinates
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Detecting the spatial top class from an ordered intersection of four opens.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2MarkedTopClass
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X) (I : Fin 4 → Fin V.m)
variable {G : Type} [AddCommGroup G]

/-- Exact forms and restrictions from the four triple faces account for every possible
total-degree-five boundary at the ordered top spatial slot. -/
theorem trace_top_boundary (ρ : deRhamSec s (V.inter I) 3 →+ G)
    (he : ∀ z, ρ (deRhamDiff K (Sec s (V.inter I)) 2 z) = 0)
    (hf : ∀ (a : Fin 4) z, ρ (deRhamSecRes s (opensInter_le_face V.open_ I a) 3 z) = 0)
    (y : (cechDeRhamBicomplex s V).totObj 5) :
    ρ (((cechDeRhamBicomplex s V).totD 5 y 3 3 ⟨rfl⟩) I) = 0 := by
  rw [KBicomplex.totD_succ_succ]
  change ρ (deRhamDiff K (Sec s (V.inter I)) 2 _ + (-1 : ℤ)^3 •
    (∑ a : Fin 4, (-1 : ℤ)^a.val • deRhamSecRes s (opensInter_le_face V.open_ I a) 3 _)) = 0
  simp only [map_add,he,map_zsmul,map_sum,hf,zsmul_zero,Finset.sum_const_zero,add_zero]

/-- A single nonzero ordered coefficient produces a spatial K-linear functional detecting
the represented de Rham class even when the computable trace is only an additive homomorphism. -/
theorem exists_detector (cov : Nonempty (FinAffineCover X)) (ρ : deRhamSec s (V.inter I) 3 →+ G)
    (he : ∀ z, ρ (deRhamDiff K (Sec s (V.inter I)) 2 z) = 0)
    (hf : ∀ (a : Fin 4) z, ρ (deRhamSecRes s (opensInter_le_face V.open_ I a) 3 z) = 0)
    (z : (cechDeRhamBicomplex s V).totObj 6) (hz : (cechDeRhamComplex s V).d 6 z = 0)
    (hn : ρ ((z 3 3 ⟨rfl⟩) I) ≠ 0) :
    ∃ tr : H_dR s cov 6 →ₗ[K] K, tr (H_dR_equiv s cov V 6 ((cechDeRhamComplex s V).mkH 6 z hz)) = 1 := by
  apply Module.Projective.exists_dual_eq_one K
  apply (H_dR_equiv s cov V 6).map_ne_zero_iff.mpr
  intro h
  obtain ⟨y,hy⟩ := ((cechDeRhamComplex s V).mkH_eq_zero_iff 6 z hz).mp h
  change (cechDeRhamBicomplex s V).totD 5 y = z at hy
  apply hn
  rw [←hy]
  exact trace_top_boundary s V I ρ he hf y

end CycleQ2MarkedTopClass
#print axioms CycleQ2MarkedTopClass.exists_detector

namespace CycleQ2MarkedTopClass
open CategoryTheory TopologicalSpace
open CycleQ2InjectiveCech CycleQ2HodgeTwistCoordinates CycleQ2GeometricSheafLocalIso
variable {X : TopCat.{0}} {F : AbSheaf X} {U : Fin 4 → Opens X}
variable {G : Type*} [AddCommGroup G]

/-- Each face restriction is annihilated by an additive trace annihilating the top Čech differential. -/
theorem face_of_boundary (ρ : Sections F (Finset.univ.inf U) →+ G)
    (h : ∀ c : NativeTopFaces (F := F) (U := U), ρ (nativeTopBoundary c) = 0)
    (i : Fin 4) (z : Sections F ((Finset.univ.erase i).inf U)) :
    ρ (res F (Finset.le_inf (fun j _ => Finset.inf_le (Finset.mem_univ j))) z) = 0 := by
  classical
  have e := h (Function.update 0 i z)
  fin_cases i <;> simpa [nativeTopBoundary, Function.update, Fin.reduceFinMk, Pi.zero_apply] using e

end CycleQ2MarkedTopClass
#print axioms CycleQ2MarkedTopClass.face_of_boundary

namespace CycleQ2MarkedTopClass
open CategoryTheory TopologicalSpace AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2InjectiveCech CycleQ2HodgeTwistCoordinates CycleQ2GeometricSheafLocalIso
variable {X : Scheme.{0}} {m : ℕ} (U : Fin m → X.Opens) (I : Fin 4 → Fin m)

theorem top_le_ordered : Finset.univ.inf (U ∘ I) ≤ opensInter U I :=
  le_iInf (fun a => Finset.inf_le (Finset.mem_univ a))

theorem face_le_ordered (a : Fin 4) :
    (Finset.univ.erase a).inf (U ∘ I) ≤ opensInter U (I ∘ a.succAbove) :=
  le_iInf (fun j => Finset.inf_le (Finset.mem_erase.mpr ⟨Fin.succAbove_ne a j, Finset.mem_univ _⟩))

variable {F : AbSheaf (show TopCat from X)} {G : Type*} [AddCommGroup G]
/-- Transport a native top trace to the (possibly repeated) ordered quadruple of the shared complex. -/
def orderedTrace (ρ : Sections F (Finset.univ.inf (U ∘ I)) →+ G) :
    Sections F (opensInter U I) →+ G := ρ.comp (res F (top_le_ordered U I))

theorem orderedTrace_restrict (ρ : Sections F (Finset.univ.inf (U ∘ I)) →+ G)
    (h : ∀ c : NativeTopFaces (F := F) (U := U ∘ I), ρ (nativeTopBoundary c) = 0)
    (a : Fin 4) (z : Sections F (opensInter U (I ∘ a.succAbove))) :
    orderedTrace U I ρ (res F (opensInter_le_face U I a) z) = 0 := by
  have e := face_of_boundary ρ h a (res F (face_le_ordered U I a) z)
  change ρ (res F _ (res F _ z)) = 0
  simpa only [res_comp] using e

end CycleQ2MarkedTopClass
#print axioms CycleQ2MarkedTopClass.orderedTrace_restrict
