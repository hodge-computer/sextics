import Proposal.GeometricDoublePoleCech

/-! Comparing the actual double-pole cocycles by a single Čech family of two-forms.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2DoublePoleCech
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)

theorem gauge_boundary (G : cechObj s V.open_ 2 0) :
    (cechDeRhamBicomplex s V).totD 2 ((cechDeRhamBicomplex s V).totSingle (rfl : 2+0=2) G) =
      cochain s V (cechDeRhamDH s V 2 0 G) (cechDiff s V.open_ 2 0 G) := by
  funext p k h
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]; change cechDiff s V.open_ 0 2 0 = 0+0; simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 0 2 0 + (-1 : ℤ)^1 • cechDiff s V.open_ 1 1 0 = 0+0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 1 1 0 + (-1 : ℤ)^2 • cechDiff s V.open_ 2 0 G = 0+cechDiff s V.open_ 2 0 G
    simp
  · rw [KBicomplex.totD_succ_zero]; change cechDeRhamDH s V 2 0 G = cechDeRhamDH s V 2 0 G + 0; simp

theorem classes_eq_of_gauge [X.IsSeparated] (cov : Nonempty (FinAffineCover X))
    (r r' : cechObj s V.open_ 3 0) (q q' : cechObj s V.open_ 2 1)
    (G : cechObj s V.open_ 2 0)
    (hr : r - r' = cechDeRhamDH s V 2 0 G) (hq : q - q' = cechDiff s V.open_ 2 0 G)
    (hr₁ hr₂ hr₃ hs₁ hs₂ hs₃) :
    globalClass s V cov r q hr₁ hr₂ hr₃ = globalClass s V cov r' q' hs₁ hs₂ hs₃ := by
  apply congrArg (H_dR_equiv s cov V 3)
  apply ((cechDeRhamComplex s V).mkH_eq_mkH_iff 3 _ _ _ _).mpr
  refine ⟨(cechDeRhamBicomplex s V).totSingle (rfl : 2+0=2) G, ?_⟩
  change (cechDeRhamBicomplex s V).totD 2 _ = _
  rw [gauge_boundary,←hr,←hq]
  funext p k h
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change (0 : cechObj s V.open_ 0 3)+0 = (0+0) - (0+0); simp
  · change (0 : cechObj s V.open_ 1 2)+0 = (0+0) - (0+0); simp
  · change 0+(q-q') = (0+q) - (0+q'); simp
  · change (r-r')+0 = (r+0) - (r'+0); simp

end CycleQ2DoublePoleCech
#print axioms CycleQ2DoublePoleCech.classes_eq_of_gauge
