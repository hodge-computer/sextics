import HodgeComputer.Constructions.EllipticPoints.Spread

/-!
# Vanishing of an affine de Rham class at the generic point

This uses the actual degree-p cohomology of the algebraic de Rham complex.
It does not assume that differentiation is linear over the coordinate ring.
-/

noncomputable section
namespace EllipticPoints.Forms
open HodgeComputer.CechDeRham

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {p : ℕ}

/-- The de Rham class of a closed algebraic form. -/
def classOf (ω : deRhamModule k A p) (hω : deRhamDiff k A p ω = 0) :
    (deRhamComplex k A).H p := (deRhamComplex k A).mkH p ω hω

theorem map_classOf (φ : A →ₐ[k] B) (ω : deRhamModule k A p) (hω : deRhamDiff k A p ω = 0) :
    (deRhamComplexMap φ).mapH p (classOf ω hω) =
      classOf (deRhamMap φ p ω) (by rw [← deRhamMap_diff, hω, map_zero]) := rfl

theorem classOf_zero_iff (ω : deRhamModule k A (p+1)) (hω : deRhamDiff k A (p+1) ω = 0) :
    classOf ω hω = 0 ↔ HasPrimitive ω :=
  ((deRhamComplex k A).mkH_eq_zero_iff (Int.ofNat (p + 1)) ω hω).trans
    ((deRhamComplex k A).mem_boundaries_succ_iff (Int.ofNat p) _)

theorem map_zero_iff (φ : A →ₐ[k] B) (ω : deRhamModule k A (p+1))
    (hω : deRhamDiff k A (p+1) ω = 0) :
    (deRhamComplexMap φ).mapH (↑p+1) (classOf ω hω) = 0 ↔
      HasPrimitive (deRhamMap φ (p+1) ω) :=
  classOf_zero_iff (deRhamMap φ (p+1) ω) (by rw [← deRhamMap_diff, hω, map_zero])

theorem generic_class_iff_away [IsDomain A] (L : Type) [Field L] [Algebra k L] [Algebra A L]
    [IsScalarTower k A L] [IsFractionRing A L] (c : (deRhamComplex k A).H (↑p+1)) :
    (deRhamComplexMap (IsScalarTower.toAlgHom k A L)).mapH (↑p+1) c = 0 ↔
      ∃ r : A, r ≠ 0 ∧ (deRhamComplexMap (away k r)).mapH (↑p+1) c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H c =>
    obtain ⟨ω,hω⟩ := c
    change deRhamModule k A (p+1) at ω
    change deRhamDiff k A (p+1) ω = 0 at hω
    exact (map_zero_iff _ ω hω).trans ((generic_iff_away L ω).trans
      (exists_congr fun r => and_congr_right fun _ => (map_zero_iff (away k r) ω hω).symm))

end EllipticPoints.Forms
