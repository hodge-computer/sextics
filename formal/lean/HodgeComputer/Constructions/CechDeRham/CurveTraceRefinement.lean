import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.CechRefinement

/-!
# Independence of the two-open residue under refinement

A refinement reindexes the two local primitives and restricts each to the
smaller open. Their difference is still the augmentation of the original
overlap form. The residue thus respects the canonical change of affine cover
in coherent Čech cohomology, in either direction.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {U₀ Uinf : X.Opens} {p : ℕ}
  {V W : FinAffineCover X}

namespace TwoOpenLift

/-- Select a subfamily, allowing repeated indices. No covering hypothesis
is needed for the two local primitives to satisfy their equations. -/
def reindex {m n : ℕ} {A : Fin m → X.Opens} {c : cechObj sX A p 1}
    (L : TwoOpenLift sX U₀ Uinf A p c) (ι : Fin n → Fin m) :
    TwoOpenLift sX U₀ Uinf (A ∘ ι) p (fun α ↦ c (ι ∘ α)) where
  b₀ α := L.b₀ (ι ∘ α)
  binf α := L.binf (ι ∘ α)
  θ₀inf := L.θ₀inf
  hb₀ := by funext α; exact congrFun L.hb₀ (ι ∘ α)
  hbinf := by funext α; exact congrFun L.hbinf (ι ∘ α)
  hθ := by funext α; exact congrFun L.hθ (ι ∘ α)

/-- Shrink each member of an open family and restrict the two primitives.
The ambient opens and the differential on their overlap stay fixed. -/
def restrict {m : ℕ} {A B : Fin m → X.Opens} {c : cechObj sX A p 1}
    (L : TwoOpenLift sX U₀ Uinf A p c) (h : ∀ i, B i ≤ A i) :
    TwoOpenLift sX U₀ Uinf B p (cechRes sX h p 1 c) where
  b₀ := cechRes sX (fun i ↦ inf_le_inf_right U₀ (h i)) p 0 L.b₀
  binf := cechRes sX (fun i ↦ inf_le_inf_right Uinf (h i)) p 0 L.binf
  θ₀inf := L.θ₀inf
  hb₀ := by rw [cechDiff_cechRes, L.hb₀, cechRes_comp_apply, cechRes_comp_apply]
  hbinf := by rw [cechDiff_cechRes, L.hbinf, cechRes_comp_apply, cechRes_comp_apply]
  hθ := by
    have he := cechRes_cechAug sX (fun i ↦ inf_le_inf_right (U₀ ⊓ Uinf) (h i))
      (le_refl (U₀ ⊓ Uinf)) (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right) p L.θ₀inf
    rw [L.hθ, map_sub, cechRes_comp_apply, cechRes_comp_apply, deRhamSecRes_id,
      LinearMap.id_apply] at he
    rw [cechRes_comp_apply, cechRes_comp_apply]
    exact he.symm

/-- Refine a lift along any refinement of finite affine covers. -/
def refine {c : cechObj sX V.open_ p 1}
    (L : TwoOpenLift sX U₀ Uinf V.open_ p c) (ρ : Refinement V W) :
    TwoOpenLift sX U₀ Uinf W.open_ p (ρ.cochainMap p 1 c) :=
  (L.reindex ρ.index).restrict ρ.le_open

@[simp] lemma refine_θ₀inf {c : cechObj sX V.open_ p 1}
    (L : TwoOpenLift sX U₀ Uinf V.open_ p c) (ρ : Refinement V W) :
    (L.refine ρ).θ₀inf = L.θ₀inf := rfl

end TwoOpenLift

namespace TwoOpenResidue

variable [X.IsSeparated] {T : Type u} [AddCommGroup T] [Module K T]
  (R : TwoOpenResidue sX U₀ Uinf p T) (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
  (ρ : Refinement V W)

/-- Refining the auxiliary affine cover preserves the residue of every
coherent Čech class of degree one. -/
lemma mapH_refine (z : H_cech sX V p 1) :
    R.mapH hU₀ hUinf W (ρ.mapH p 1 z) = R.mapH hU₀ hUinf V z := by
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  obtain ⟨c, hc⟩ := z
  change cechObj sX V.open_ p 1 at c
  change cechDiff sX V.open_ p 1 c = 0 at hc
  obtain ⟨L⟩ := exists_twoOpen_overlap_form sX hU₀ hUinf V.open_ V.isAffine V.covers p c hc
  have hρ : cechDiff sX W.open_ p 1 (ρ.cochainMap p 1 c) = 0 := by
    rw [ρ.cochainMap_diff, hc, map_zero]
  exact (R.mapH_mkH hU₀ hUinf W _ hρ (L.refine ρ)).trans
    (R.mapH_mkH hU₀ hUinf V c hc L).symm

/-- The same compatibility for the coherent change-of-cover isomorphism. -/
lemma mapH_formEquiv (z : H_cech sX V p 1) :
    R.mapH hU₀ hUinf W (ρ.formEquiv sX p 1 z) = R.mapH hU₀ hUinf V z :=
  R.mapH_refine hU₀ hUinf ρ z

/-- Computing on a coarser affine cover via the inverse refinement
isomorphism gives the same residue. -/
lemma mapH_formEquiv_symm (z : H_cech sX W p 1) :
    R.mapH hU₀ hUinf V ((ρ.formEquiv sX p 1).symm z) = R.mapH hU₀ hUinf W z := by
  rw [← R.mapH_formEquiv hU₀ hUinf ρ, LinearEquiv.apply_symm_apply]

end TwoOpenResidue

end HodgeComputer.CechDeRham
