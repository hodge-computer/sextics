import HodgeComputer.Constructions.EllipticPoints.OpenRing
import HodgeComputer.Constructions.EllipticPoints.GenericResidue
import HodgeComputer.Constructions.EllipticPoints.Wedge

/-!
# The regular four-form on the branch-free chart

The normal derivative 6 w^5 is a unit. This lets us check closedness
in the ring of regular functions, before passage to the generic point.
-/

noncomputable section
namespace EllipticPoints.Affine
open CyclicCover.Skew Change.Skew Forms HodgeComputer.CechDeRham

variable {B M : Type} [CommRing B] [Algebra ℂ B] [AddCommGroup M] [Module B M] [Module ℂ M]

theorem kills_poly (φ : Poly →ₐ[ℂ] B) (D₀ : Derivation ℂ B M)
    (hx : ∀ i, D₀ (φ (MvPolynomial.X i)) = 0) (p : Poly) : D₀ (φ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change D₀ (φ (algebraMap ℂ Poly a)) = 0
    rw [φ.commutes, D₀.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, D₀.leibniz, hp, hx, smul_zero, smul_zero, add_zero]

def coord : Fin 4 → U := j ∘ y

def polyMap : Poly →ₐ[ℂ] U := j.comp (IsScalarTower.toAlgHom ℂ Poly R)

theorem kills_coord [Module U M] (D₀ : Derivation ℂ U M) (hx : ∀ i, D₀ (coord i) = 0) (t : U) :
    D₀ t = 0 := by
  have hp (p : Poly) : D₀ (j (AdjoinRoot.of J p)) = 0 := kills_poly polyMap D₀ hx p
  have hwu : IsUnit (6 : U) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (6 : ℂ) ≠ 0)).map (algebraMap ℂ U)
  have hw : D₀ (j W) = 0 := by
    have e : D₀ ((j W)^6) = 0 := by rw [← map_pow, W_six, hp]
    rw [D₀.leibniz_pow, ← Nat.cast_smul_eq_nsmul U, Nat.cast_ofNat,
      hwu.smul_eq_zero, (unit_W.pow _).smul_eq_zero] at e
    exact e
  have hr (b : R) : D₀ (j b) = 0 := by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective b
    induction p using Polynomial.induction_on with
    | C a => rw [AdjoinRoot.mk_C]; exact hp a
    | add p q he hf => rw [map_add, map_add, map_add, he, hf, add_zero]
    | monomial n a he =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, D₀.leibniz, he, AdjoinRoot.mk_X,
        show D₀ (j (AdjoinRoot.root J)) = 0 from hw, smul_zero, smul_zero, add_zero]
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj W t
  change t * (j W)^n = j b at hb
  have he := congrArg D₀ hb
  rw [hr, D₀.leibniz, D₀.leibniz_pow, hw, smul_zero, smul_zero, smul_zero, zero_add,
    (unit_W.pow _).smul_eq_zero] at he
  exact he

theorem closed (f : U) : deRhamDiff ℂ U 4 (f • volume ℂ coord) = 0 := by
  rw [diff_normal]
  exact kills_coord _ (normal_coord ℂ coord) f

def invW : U := IsLocalization.Away.invSelf W

theorem mul_invW : j W * invW = 1 := IsLocalization.Away.mul_invSelf W

theorem toField_invW : toField invW = w⁻¹ := by
  have h := congrArg toField mul_invW
  rw [map_mul, toField_j, embed_W, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

def scalar (χ : ℂ) : U := algebraMap ℂ U (-5/36 * χ) * (coord 2)^3 * invW^11

def form (χ : ℂ) : deRhamModule ℂ U 4 := scalar χ • volume ℂ coord

theorem closed_form (χ : ℂ) : deRhamDiff ℂ U 4 (form χ) = 0 := closed _

theorem toField_coord (i : Fin 4) : toField (coord i) = x i := by
  rw [coord, Function.comp_apply, toField_j, embed_y]

theorem toField_scalar (χ : ℂ) : toField (scalar χ) = Skew.residueScalar χ := by
  rw [scalar, map_mul, map_mul, toField.commutes, map_pow, map_pow,
    toField_coord, toField_invW, Skew.residueScalar, Residue.coefficient]
  simp only [map_mul, map_div₀, map_neg, map_ofNat]
  ring

theorem toField_form (χ : ℂ) : deRhamMap toField 4 (form χ) = Skew.residueForm χ := by
  rw [form, deRhamMap_smul, map_volume, toField_scalar, show toField ∘ coord = x from
    funext toField_coord]
  rfl

end EllipticPoints.Affine
