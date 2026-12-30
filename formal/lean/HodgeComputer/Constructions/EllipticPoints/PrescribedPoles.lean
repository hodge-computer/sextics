import HodgeComputer.Constructions.EllipticPoints.RegularPair

/-!
# Rational functions with a prescribed polar locus

To retain pole information through equation (8), we work in the
subring of the base field obtained by inverting one polynomial. The
derivative of a relation Sᵐx = p again gives a polynomial numerator.
-/

noncomputable section
namespace EllipticPoints.Explicit
open CyclicCover CyclicCover.Skew ResidueCalculus EllipticPoints.Affine

local instance : Algebra ℤ Base := Ring.toIntAlgebra Base

abbrev σ := algebraMap Poly Base

def Allowed (S : Poly) (x : Base) : Prop := ∃ n : ℕ, ∃ a : Poly, σ S ^ n * x = σ a

theorem g_ne : g ≠ 0 := fun h => G_ne (g_eq.symm.trans (by rw [h,map_zero]))

namespace Allowed
variable {S : Poly} {x y : Base}

theorem poly (S a : Poly) : Allowed S (σ a) := ⟨0,a,by rw [pow_zero,one_mul]⟩

theorem coord (S : Poly) (i : Fin 4) : Allowed S (z i) := poly _ _

theorem G_mem (S : Poly) : Allowed S G := g_eq ▸ poly S g

theorem invG (S : Poly) : Allowed (g*S) G⁻¹ := by
  refine ⟨1,S,?_⟩
  rw [pow_one,map_mul,show σ g = G from g_eq,mul_right_comm,mul_inv_cancel₀ G_ne,one_mul]

theorem scalar (S : Poly) (c : ℂ) : Allowed S (algebraMap ℂ Base c) := by
  rw [IsScalarTower.algebraMap_apply ℂ Poly Base]
  exact poly _ _

theorem mul (hx : Allowed S x) (hy : Allowed S y) : Allowed S (x*y) := by
  obtain ⟨m,a,ha⟩ := hx
  obtain ⟨n,b,hb⟩ := hy
  exact ⟨m+n,a*b,by rw [pow_add,mul_mul_mul_comm,ha,hb,map_mul]⟩

theorem neg (hx : Allowed S x) : Allowed S (-x) := by
  obtain ⟨m,a,ha⟩ := hx
  exact ⟨m,-a,by rw [mul_neg,ha,map_neg]⟩

theorem add (hx : Allowed S x) (hy : Allowed S y) : Allowed S (x+y) := by
  obtain ⟨m,a,ha⟩ := hx
  obtain ⟨n,b,hb⟩ := hy
  refine ⟨m+n,S^n*a + S^m*b,?_⟩
  rw [pow_add,mul_add,mul_comm (σ S ^ m),mul_assoc,ha,mul_comm (σ S ^ n) (σ S ^ m),
    mul_assoc,hb,map_add,map_mul,map_mul,map_pow,map_pow]

theorem sub (hx : Allowed S x) (hy : Allowed S y) : Allowed S (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem differentiate (hx : Allowed S x) (i : Fin 4) : Allowed S (deriv i x) := by
  obtain ⟨m,a,ha⟩ := hx
  let D := integerPartial (R := ℂ) i
  have hD (p : Poly) : deriv i (σ p) = σ (D p) :=
    extendRingDerivation_apply (L := Base) D p
  rw [← map_pow] at ha
  have he := congrArg (deriv i) ha
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hD,hD] at he
  refine ⟨m+m,S^m*D a - a*D (S^m),?_⟩
  rw [pow_add,← map_pow,mul_assoc,eq_sub_of_add_eq he,mul_sub,← mul_assoc _ x,ha,
    map_sub,map_mul,map_mul]

theorem contactD (hx : Allowed S x) : Allowed S (T x) :=
  ((hx.differentiate 1).add ((coord _ 0).mul (hx.differentiate 2))).add
    ((coord _ 2).mul (hx.differentiate 3))

theorem twisted {D' : Derivation ℤ Base Base} (hx : Allowed (g*S) x)
    (hd : ∀ {a}, Allowed (g*S) a → Allowed (g*S) (D' a)) :
    Allowed (g*S) (twist G D' x) := by
  have c : Allowed (g*S) (5/6) := by
    have h := scalar (g*S) (5/6)
    rwa [map_div₀,map_ofNat,map_ofNat] at h
  rw [twist_apply,div_eq_mul_inv (D' G)]
  exact (hd hx).add (hx.mul (c.mul ((hd (G_mem _)).mul (invG S))).neg)

theorem coordinate_twist (hx : Allowed (g*S) x) (i : Fin 4) :
    Allowed (g*S) (twist G (deriv i) x) := hx.twisted (fun h => h.differentiate i)

theorem contact_twist (hx : Allowed (g*S) x) :
    Allowed (g*S) (twist G T x) := hx.twisted (fun h => h.contactD)

theorem joint (hs : S ≠ 0) (hx : Allowed S x) (hy : Allowed S y) :
    ∃ m : ℕ, ∃ a b : Poly, x = frac S m a ∧ y = frac S m b := by
  obtain ⟨m,a,ha⟩ := hx
  obtain ⟨n,b,hb⟩ := hy
  have hne := (map_ne_zero_iff σ (IsFractionRing.injective Poly Base)).mpr hs
  refine ⟨m+n,S^n * a,S^m * b,?_,?_⟩
  · apply (eq_div_iff (pow_ne_zero _ hne)).mpr
    rw [map_mul,map_pow,← ha,pow_add]
    ring
  · apply (eq_div_iff (pow_ne_zero _ hne)).mpr
    rw [map_mul,map_pow,← hb,pow_add]
    ring

end Allowed
end EllipticPoints.Explicit
