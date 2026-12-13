import HodgeComputer.Constructions.CechDeRham.Complex

/-! # Double-pole classes on the finite affine Čech cover -/
noncomputable section
namespace CycleQ2DoublePoleCech

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

universe u
variable {K : Type u} [CommRing K] {T : Scheme.{u}}
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)

private abbrev B := cechDeRhamBicomplex s V

/-- A residue cocycle for a double pole has a vertex three-form and an edge two-form. -/
def cochain (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1) :
    (cechDeRhamBicomplex s V).totObj 3 :=
  (B s V).totSingle (rfl : 3 + 0 = 3) r + (B s V).totSingle (rfl : 2 + 1 = 3) q

theorem closed (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hface : cechDiff s V.open_ 2 1 q = 0) :
    (cechDeRhamComplex s V).d 3 (cochain s V r q) = 0 := by
  change (B s V).totD 3 (cochain s V r q) = 0
  funext p k h
  have hh : p + k = 4 := h.down
  have cases : (p = 0 ∧ k = 4) ∨ (p = 1 ∧ k = 3) ∨ (p = 2 ∧ k = 2) ∨
      (p = 3 ∧ k = 1) ∨ (p = 4 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    change cechDiff s V.open_ 0 3 (0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 0 3 (0+0) + (-1 : ℤ)^1 • cechDiff s V.open_ 1 2 (0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 1 2 (0+0) + (-1 : ℤ)^2 • cechDiff s V.open_ 2 1 (0+q) = 0
    simp [hface]
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 2 1 (0+q) + (-1 : ℤ)^3 • cechDiff s V.open_ 3 0 (r+0) = 0
    simp [hrq]
  · rw [KBicomplex.totD_succ_zero]
    change cechDeRhamDH s V 3 0 (r+0) = 0
    simpa using hdr

def globalClass [T.IsSeparated] (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hface : cechDiff s V.open_ 2 1 q = 0) : H_dR s hT 3 :=
  H_dR_equiv s hT V 3 ((cechDeRhamComplex s V).mkH 3 (cochain s V r q)
    (closed s V r q hdr hrq hface))

variable {X : Scheme.{u}} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
  (hf : f ≫ s = sx) (U : FinAffineCover X) (i : Fin V.m)
  (hi : ∀ j, U.open_ j ≤ f ⁻¹ᵁ V.open_ i)

include hi in
theorem vertex_le (α : Fin 1 → Fin U.m) :
    U.inter α ≤ f ⁻¹ᵁ V.inter (fun _ : Fin 1 => i) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun _ => hi (α 0) (hx 0)

/-- If all source opens map to one chart, a normalized edge vanishes under
pullback. The restriction is represented by that chart's vertex alone. -/
theorem pullback_cochain (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (hdiag : q (fun _ => i) = 0) (a : deRhamSec sx ⊤ 3)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 3 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 3 a) :
    (pullbackChainMap hf U V (fun _ => i) hi).f 3 (cochain s V r q) =
      (cechDeRhamAug sx U).f 3 a := by
  funext p k h α
  have hh : p + k = 3 := h.down
  have cases : (p = 0 ∧ k = 3) ∨ (p = 1 ∧ k = 2) ∨ (p = 2 ∧ k = 1) ∨
      (p = 3 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change deRhamMap _ 0 (0 + 0) = 0
    simp
  · change deRhamMap _ 1 (0 + 0) = 0
    simp
  · change deRhamMap _ 2 (0 + q (fun _ => i)) = 0
    simp [hdiag]
  · change deRhamMap _ 3 (r (fun _ => i) + 0) = _
    rw [add_zero]
    exact ha α

/-- The same chart evaluation in the cover-independent cohomology used by
the supported-kernel proof. -/
theorem pullback_globalClass [X.IsSeparated] [T.IsSeparated]
    (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hface : cechDiff s V.open_ 2 1 q = 0)
    (hdiag : q (fun _ => i) = 0) (a : deRhamSec sx ⊤ 3)
    (hda : deRhamDiff K (Sec sx ⊤) 3 a = 0)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 3 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 3 a) :
    H_dR_pullback hf hX hT 3 (globalClass s V hT r q hdr hrq hface) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3 a hda)) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hT U V (fun _ => i) hi]
  simp only [globalClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {x y : (cechDeRhamComplex sx U).obj 3}
      (hx : (cechDeRhamComplex sx U).d 3 x = 0) (hy : (cechDeRhamComplex sx U).d 3 y = 0)
      (h : x = y) : (cechDeRhamComplex sx U).mkH 3 x hx = (cechDeRhamComplex sx U).mkH 3 y hy := by
    subst y
    rfl
  exact eqClass _ _ (pullback_cochain s V hf U i hi r q hdiag a ha)

end CycleQ2DoublePoleCech

#print axioms CycleQ2DoublePoleCech.pullback_globalClass
