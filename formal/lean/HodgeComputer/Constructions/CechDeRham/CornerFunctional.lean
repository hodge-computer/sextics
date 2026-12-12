import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Linear functionals on a corner of the Čech–de Rham complex

Fix a finite affine cover, a form degree `p + 1` and one ordered intersection of `q + 2`
charts. A linear map on the `(p + 1)`-forms of that intersection which kills exact forms and
the forms restricted from each of its `q + 2` faces vanishes on total coboundaries. It
therefore defines a linear map on the cohomology of the total complex in degree
`(p + 1) + (q + 1)`, and on `H_dR` by cover independence.

Residue and trace functionals on top cohomology are of this form: on a scheme of dimension
`d` covered by `d + 1` charts one takes `p + 1 = d`, `q + 1 = d` and a residue on the full
intersection. No vanishing of forms above the dimension is used, because only the two
components of a coboundary that land in the chosen corner enter.

Prepared for `fqlx` with AI assistance (Claude).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u w

variable {K : Type u} [CommRing K] {X : Scheme.{u}}

/-- A linear map on the `(p + 1)`-forms of one ordered intersection of `q + 2` charts that
kills exact forms and all forms restricted from the faces of the intersection. -/
structure CornerFunctional (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (p q : ℕ) (N : Type w) [AddCommGroup N] [Module K N] where
  /-- The charts whose intersection carries the functional. -/
  index : Fin (q + 2) → Fin U.m
  /-- The functional on the forms of the intersection. -/
  toLinearMap : deRhamSec sX (U.inter index) (p + 1) →ₗ[K] N
  /-- Exact forms are killed. -/
  exact : ∀ η : deRhamSec sX (U.inter index) p,
    toLinearMap (deRhamDiff K (Sec sX (U.inter index)) p η) = 0
  /-- Forms restricted from a face of the intersection are killed. -/
  face : ∀ (k : Fin (q + 2)) (θ : deRhamSec sX (U.inter (index ∘ k.succAbove)) (p + 1)),
    toLinearMap (deRhamSecRes sX (opensInter_le_face U.open_ index k) (p + 1) θ) = 0

namespace CornerFunctional

variable {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X} {p q : ℕ}
variable {N : Type w} [AddCommGroup N] [Module K N] (F : CornerFunctional sX U p q N)

/-- Evaluation of the functional on the corner component of a total cochain. -/
def onCochains (n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    (cechDeRhamBicomplex sX U).totObj (n + 1) →ₗ[K] N where
  toFun x := F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index)
  map_add' _ _ := map_add F.toLinearMap _ _
  map_smul' r _ := map_smul F.toLinearMap r _

theorem onCochains_apply (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : (cechDeRhamBicomplex sX U).totObj (n + 1)) :
    F.onCochains n h x = F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index) :=
  rfl

/-- The functional vanishes on total coboundaries. -/
theorem onCochains_totD (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (y : (cechDeRhamBicomplex sX U).totObj n) :
    F.onCochains n h ((cechDeRhamBicomplex sX U).totD n y) = 0 := by
  change F.toLinearMap
    (deRhamDiff K (Sec sX (U.inter F.index)) p
        (y p (q + 1) ⟨by omega⟩ F.index) +
      (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ F.index k) (p + 1)
          (y (p + 1) q ⟨by omega⟩ (F.index ∘ k.succAbove))) = 0
  rw [map_add, F.exact, zero_add, map_zsmul, map_sum]
  simp only [map_zsmul, F.face, smul_zero, Finset.sum_const_zero]

/-- The induced linear map on the cohomology of the total complex of the cover. -/
def onH (n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    (cechDeRhamComplex sX U).H (Int.ofNat (n + 1)) →ₗ[K] N :=
  Submodule.liftQ _
    ((F.onCochains n h).comp ((cechDeRhamComplex sX U).cycles (Int.ofNat (n + 1))).subtype)
    (by
      rintro ⟨x, hx⟩ hb
      obtain ⟨y, rfl⟩ :=
        ((cechDeRhamComplex sX U).mem_boundaries_succ_iff (Int.ofNat n) x).mp hb
      exact F.onCochains_totD n h y)

theorem onH_mkH (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : (cechDeRhamBicomplex sX U).totObj (n + 1))
    (hx : (cechDeRhamComplex sX U).d (Int.ofNat (n + 1)) x = 0) :
    F.onH n h ((cechDeRhamComplex sX U).mkH (Int.ofNat (n + 1)) x hx) =
      F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index) :=
  rfl

/-- The induced linear map on the cover-independent de Rham cohomology. -/
def onH_dR [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) : H_dR sX hX (Int.ofNat (n + 1)) →ₗ[K] N :=
  (F.onH n h).comp (H_dR_equiv sX hX U (Int.ofNat (n + 1))).symm.toLinearMap

theorem onH_dR_equiv [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) (z : (cechDeRhamComplex sX U).H (Int.ofNat (n + 1))) :
    F.onH_dR hX n h (H_dR_equiv sX hX U (Int.ofNat (n + 1)) z) = F.onH n h z := by
  change F.onH n h ((H_dR_equiv sX hX U (Int.ofNat (n + 1))).symm
    (H_dR_equiv sX hX U (Int.ofNat (n + 1)) z)) = F.onH n h z
  rw [LinearEquiv.symm_apply_apply]

end CornerFunctional

end HodgeComputer.CechDeRham
