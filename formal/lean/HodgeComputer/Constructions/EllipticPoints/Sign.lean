import HodgeComputer.Constructions.EllipticPoints.CyclicCover
import HodgeComputer.CoordinateChanges

/-!
# Sign involution of the affine function field

The involution of §2 takes (b,c,d,e) to (b,c,−d,−e). Its action on rational
derivatives follows from the coordinate-change identities on polynomials.
-/

noncomputable section
namespace EllipticPoints.CyclicCover.Skew
open HodgeComputer ResidueCalculus

def signs : Fin 4 → ℂ := ![1,1,-1,-1]

private theorem unit_signs (i : Fin 4) : signs i * signs i = 1 := by
  fin_cases i <;> simp [signs]

def ε (i : Fin 4) : Base := ![1,1,-1,-1] i

private theorem sign_coeff (i : Fin 4) :
    algebraMap Poly Base (MvPolynomial.C (signs i)) = ε i := by
  fin_cases i <;> simp [signs, ε]

theorem ε_mul (i : Fin 4) : ε i * ε i = 1 := by
  fin_cases i <;> simp [ε]

private theorem sign_inj : Function.Injective (signChange (n := 3) signs) :=
  Function.LeftInverse.injective (signChange_twice signs unit_signs)

/-- Change both signs in the numerator and denominator. -/
def σ : Base →+* Base :=
  IsFractionRing.lift (g := (algebraMap Poly Base).comp (signChange signs))
    ((IsFractionRing.injective Poly Base).comp sign_inj)

theorem σ_poly (p : Poly) :
    σ (algebraMap Poly Base p) = algebraMap Poly Base (signChange signs p) :=
  IsFractionRing.lift_algebraMap _ p

theorem σ_const (a : ℂ) : σ (algebraMap ℂ Base a) = algebraMap ℂ Base a := by
  rw [IsScalarTower.algebraMap_apply ℂ Poly Base, MvPolynomial.algebraMap_eq, σ_poly,
    signChange_C]

theorem σ_z (i : Fin 4) : σ (z i) = ε i * z i := by
  rw [z, σ_poly, signChange_X, map_mul, sign_coeff]

theorem σ_twice (x : Base) : σ (σ x) = x := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective Poly x
  simp only [map_div₀, σ_poly, signChange_twice signs unit_signs]

theorem σ_G : σ G = G := by
  simp [G, σ_z, ε, map_ofNat]
  ring

private theorem deriv_σ_poly (i : Fin 4) (p : Poly) :
    deriv i (σ (algebraMap Poly Base p)) = ε i * σ (deriv i (algebraMap Poly Base p)) := by
  have der (q : Poly) : deriv i (algebraMap Poly Base q) =
      algebraMap Poly Base (MvPolynomial.pderiv i q) :=
    extendRingDerivation_apply (P := Poly) (L := Base) (integerPartial (R := ℂ) i) q
  rw [σ_poly, der, der, σ_poly, pderiv_signChange, map_mul, sign_coeff]

/-- The b and c derivatives commute with σ. The d and e derivatives
anticommute with σ. -/
theorem σ_deriv (i : Fin 4) (a : Base) :
    σ (deriv i a) = ε i * deriv i (σ a) := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective Poly a
  simp only [map_div₀, Derivation.leibniz_div, deriv_σ_poly, smul_eq_mul, map_mul, map_sub,
    map_pow, map_inv₀]
  fin_cases i <;> simp [ε] <;> ring

end EllipticPoints.CyclicCover.Skew
