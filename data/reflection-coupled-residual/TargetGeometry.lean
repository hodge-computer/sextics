import HodgeTarget
import HodgeComputer.Sextic
import HodgeComputer.CoordinateChanges
import HodgeComputer.Constructions.HoldoutCover.HypersurfaceDomain
import Mathlib.RingTheory.Localization.FractionRing

/-!
Exact target geometry, coordinate domains, and Klein symmetry classification
for `reflection-coupled-residual`.

This module binds `HodgeSubmission.F`, `HodgeSubmission.A`, and `HodgeSubmission.q`
verbatim, proves homogeneity, irreducibility, domainhood, and normal-chart legality
for both the physical sextic `F(x, Y2)` and its weighted reflection quotient
`H(x, u)` (`u = Y2^2`), and proves the complete classification of diagonal sign
involutions preserving `F` together with the exact character contrast between
`A = X0^3 * Y0^3` and the companion Fano target `X0^3 * Y2^3`.
-/

set_option autoImplicit false
noncomputable section

namespace ReflectionCoupledResidual

open MvPolynomial Polynomial
open scoped BigOperators

section HypersurfaceAndSources

variable {R : Type*} [CommRing R]

/-- The reflection-coupled family viewed as a monic degree-6 polynomial in `X0`,
with coefficient variables `(X1, X2, Y0, Y1, z)`. Setting `n = 6, m = 2` gives
the physical sextic; setting `n = 3, m = 1` gives the weighted reflection
quotient in `u = Y2^2`. -/
def univariatePoly (k : R) (n m : ℕ) : (MvPolynomial (Fin 5) R)[X] :=
  Polynomial.X ^ 6 +
    (Polynomial.C (MvPolynomial.C k * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3) *
        Polynomial.X ^ 3 +
      Polynomial.C (MvPolynomial.C k *
        (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 +
          MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 4 ^ m +
          2 * MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ^ m +
          3 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 3)) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 +
        MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ n +
        MvPolynomial.C k *
          (2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 3)))

theorem univariatePoly_monic (k : R) (n m : ℕ) : (univariatePoly k n m).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

/-- Eisenstein specialization `(X1, X2, Y0, Y1, z) ↦ (0, 0, T + 1, 0, eta)`. -/
def eisensteinSpec (eta : R) : MvPolynomial (Fin 5) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, 0, Polynomial.X + 1, 0, Polynomial.C eta]

theorem univariatePoly_eisensteinSpec (k eta : R) (n m : ℕ) (heta : eta ^ n = -1) :
    (univariatePoly k n m).map (eisensteinSpec eta) =
      (Polynomial.X : (R[X])[X]) ^ 6 + Polynomial.C ((Polynomial.X + 1) ^ 6 - 1) := by
  simp [univariatePoly, eisensteinSpec, ← map_pow, heta, sub_eq_add_neg]

theorem univariatePoly_irreducible [IsDomain R] [CharZero R]
    (k eta : R) (n m : ℕ) (heta : eta ^ n = -1) :
    Irreducible (univariatePoly k n m) := by
  apply (univariatePoly_monic k n m).irreducible_of_irreducible_map (eisensteinSpec eta)
  rw [univariatePoly_eisensteinSpec k eta n m heta]
  exact HoldoutConstruction.irreducible_power_add_constant ((Polynomial.X + 1) ^ 6 - 1 : R[X])
    (by simp [coeff_X_add_one_pow]) (by norm_num [coeff_X_add_one_pow, Polynomial.coeff_one])
    6 (by decide)

/-- The six-variable reflection-coupled equation in coordinate order
`(X0, X1, X2, Y0, Y1, z)`. For `(n, m) = (6, 2)` this is the physical sextic
`F`; for `(n, m) = (3, 1)` this is the weighted quotient `H(x, u)`. -/
def hypersurface (k : R) (n m : ℕ) : MvPolynomial (Fin 6) R :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 +
  MvPolynomial.X 3 ^ 6 + MvPolynomial.X 4 ^ 6 + MvPolynomial.X 5 ^ n +
  MvPolynomial.C k *
    (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 5 ^ m +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 ^ 2 * MvPolynomial.X 5 ^ m +
      3 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      2 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 ^ 3)

theorem hypersurface_univariate (k : R) (n m : ℕ) :
    MvPolynomial.finSuccEquiv R 5 (hypersurface k n m) = univariatePoly k n m := by
  have he : (Fin.cases (Polynomial.X : (MvPolynomial (Fin 5) R)[X])
      (fun j => Polynomial.C (MvPolynomial.X j))) =
      ![Polynomial.X, Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3),
        Polynomial.C (MvPolynomial.X 4)] := by
    funext i
    fin_cases i <;> rfl
  simp [hypersurface, univariatePoly, MvPolynomial.finSuccEquiv_apply, he, Polynomial.C_ofNat]
  ring

theorem hypersurface_irreducible [IsDomain R] [CharZero R]
    (k eta : R) (n m : ℕ) (heta : eta ^ n = -1) :
    Irreducible (hypersurface k n m) := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv R 5)).mp
  rw [hypersurface_univariate]
  exact univariatePoly_irreducible k eta n m heta

theorem weighted_quotient_irreducible [IsDomain R] [CharZero R] (k : R) :
    Irreducible (hypersurface k 3 1) :=
  hypersurface_irreducible k (-1) 3 1 (by norm_num)

theorem physical_irreducible (k : ℂ) : Irreducible (hypersurface k 6 2) := by
  apply hypersurface_irreducible k Complex.I 6 2
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
  norm_num

/-- Restriction to the `X0`-axis, certifying that `∂_0 F` is not divisible by `F`. -/
def axisEval : MvPolynomial (Fin 6) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0, 0, 0]

theorem axisEval_hypersurface (k : R) (n m : ℕ) (hn : 0 < n) :
    axisEval (hypersurface k n m) = Polynomial.X ^ 6 := by
  simp [axisEval, hypersurface, Nat.ne_of_gt hn]

theorem axisEval_pderiv_zero (k : R) (n m : ℕ) :
    axisEval (MvPolynomial.pderiv 0 (hypersurface k n m)) = 6 * Polynomial.X ^ 5 := by
  norm_num [Derivation.map_natCast, axisEval, hypersurface, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_mul, Polynomial.C_ofNat, Pi.single_apply,
    show (1 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 0 by decide,
    show (3 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 0 by decide,
    show (5 : Fin 6) ≠ 0 by decide]

theorem hypersurface_not_dvd_pderiv_zero [CharZero R]
    (k : R) (n m : ℕ) (hn : 0 < n) :
    ¬ hypersurface k n m ∣ MvPolynomial.pderiv 0 (hypersurface k n m) := by
  intro hd
  have hm := map_dvd (axisEval (R := R)) hd
  rw [axisEval_hypersurface k n m hn, axisEval_pderiv_zero] at hm
  have hc := (Polynomial.X_pow_dvd_iff.mp hm) 5 (by decide)
  norm_num at hc

theorem physical_isHomogeneous (k : R) : (hypersurface k 6 2).IsHomogeneous 6 := by
  have hx (i : Fin 6) := MvPolynomial.isHomogeneous_X R i
  have hp (i : Fin 6) (a : ℕ) := MvPolynomial.isHomogeneous_X_pow (R := R) i a
  have h2 : (2 : MvPolynomial (Fin 6) R).IsHomogeneous 0 := by
    simpa only [map_ofNat] using MvPolynomial.isHomogeneous_C (Fin 6) (2 : R)
  have h3 : (3 : MvPolynomial (Fin 6) R).IsHomogeneous 0 := by
    simpa only [map_ofNat] using MvPolynomial.isHomogeneous_C (Fin 6) (3 : R)
  have hA := (((hp 0 3).mul (hx 1)).mul (hx 3)).mul (hx 4)
  have hB := (((hx 0).mul (hx 1)).mul (hp 3 3)).mul (hx 4)
  have hC := (((hx 0).mul (hx 1)).mul (hp 3 2)).mul (hp 5 2)
  have hD := ((((h2.mul (hx 0)).mul (hx 1)).mul (hp 4 2)).mul (hp 5 2))
  have hE := ((((h3.mul (hx 0)).mul (hp 2 3)).mul (hx 3)).mul (hx 4))
  have hF := ((((h2.mul (hp 1 3)).mul (hx 2)).mul (hx 3)).mul (hx 4))
  have hG := (((hx 1).mul (hx 2)).mul (hx 3)).mul (hp 4 3)
  exact ((((((hp 0 6).add (hp 1 6)).add (hp 2 6)).add (hp 3 6)).add
    (hp 4 6)).add (hp 5 6)).add
      (((((((hA.add hB).add hC).add hD).add hE).add hF).add hG).C_mul k)

/-- The protected target numerator `A = X0^3 * Y0^3` (`Y2`-even, complementary character). -/
def residualSource : MvPolynomial (Fin 6) R := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 3 ^ 3

/-- The companion solved Fano-quotient numerator `X0^3 * Y2^3` (`Y2`-odd). -/
def fanoSource : MvPolynomial (Fin 6) R := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 5 ^ 3

theorem residualSource_isHomogeneous : (residualSource (R := R)).IsHomogeneous 6 :=
  (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3).mul
    (MvPolynomial.isHomogeneous_X_pow (3 : Fin 6) 3)

theorem fanoSource_isHomogeneous : (fanoSource (R := R)).IsHomogeneous 6 :=
  (MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 3).mul
    (MvPolynomial.isHomogeneous_X_pow (5 : Fin 6) 3)

end HypersurfaceAndSources

section ProtectedBinding

/-- The exact coupling constant `5/7` of `reflection-coupled-residual`. -/
abbrev coupling : ℂ := 5 / 7

/-- The exact physical sextic `F` of `reflection-coupled-residual`. -/
abbrev physicalF : HodgeComputer.Sextic.Poly := hypersurface coupling 6 2

/-- The exact weighted reflection quotient `H(x, u)` (`u = Y2^2`). -/
abbrev quotientH : HodgeComputer.Sextic.Poly := hypersurface coupling 3 1

theorem protected_F : HodgeSubmission.F = physicalF := by
  have hc : (MvPolynomial.C (5 / 7 : ℂ) : HodgeComputer.Sextic.Poly) =
      5 * MvPolynomial.C (1 / 7 : ℂ) := by
    rw [show (5 / 7 : ℂ) = 5 * (1 / 7) by ring, map_mul, map_ofNat]
  simp only [HodgeSubmission.F, physicalF, coupling, hypersurface, hc]
  ring

theorem protected_A : HodgeSubmission.A = residualSource (R := ℂ) := rfl

theorem protected_q : HodgeSubmission.q = 1 := rfl

theorem protected_F_irreducible : Irreducible HodgeSubmission.F := by
  rw [protected_F]
  exact physical_irreducible coupling

theorem protected_F_ne_zero : HodgeSubmission.F ≠ 0 :=
  protected_F_irreducible.ne_zero

theorem protected_F_isHomogeneous : HodgeSubmission.F.IsHomogeneous 6 := by
  rw [protected_F]
  exact physical_isHomogeneous coupling

theorem protected_F_totalDegree : HodgeSubmission.F.totalDegree = 6 :=
  protected_F_isHomogeneous.totalDegree protected_F_ne_zero

theorem protected_A_isHomogeneous : HodgeSubmission.A.IsHomogeneous 6 := by
  rw [protected_A]
  exact residualSource_isHomogeneous

theorem protected_A_ne_zero : HodgeSubmission.A ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval ![1, 0, 0, 1, 0, 0]) h
  simp [protected_A, residualSource] at he

theorem protected_F_not_dvd_pderiv_zero :
    ¬ HodgeSubmission.F ∣ MvPolynomial.pderiv 0 HodgeSubmission.F := by
  rw [protected_F]
  exact hypersurface_not_dvd_pderiv_zero coupling 6 2 (by decide)

end ProtectedBinding

section CoordinateDomains

/-- Coordinate ring of the physical sextic fourfold `X = {F = 0}`. -/
abbrev PhysicalRing : Type :=
  HodgeComputer.Sextic.Poly ⧸ Ideal.span ({physicalF} : Set HodgeComputer.Sextic.Poly)

/-- Canonical quotient projection `ℂ[X0, ..., Y2] → ℂ[X]`. -/
def physicalProj : HodgeComputer.Sextic.Poly →+* PhysicalRing :=
  Ideal.Quotient.mk _

theorem physicalProj_surjective : Function.Surjective physicalProj :=
  Ideal.Quotient.mk_surjective

theorem physicalProj_kernel (p : HodgeComputer.Sextic.Poly) :
    physicalProj p = 0 ↔ physicalF ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

instance physicalRing_isDomain : IsDomain PhysicalRing := by
  have hp : (Ideal.span ({physicalF} : Set HodgeComputer.Sextic.Poly)).IsPrime :=
    (Ideal.span_singleton_prime (physical_irreducible coupling).ne_zero).mpr
      (physical_irreducible coupling).prime
  exact Ideal.Quotient.isDomain _

/-- Function field `ℂ(X)` of the physical sextic fourfold `X = {F = 0}`. -/
abbrev PhysicalField : Type := FractionRing PhysicalRing

instance physicalField_charZero : CharZero PhysicalField := by
  have hinj : Function.Injective (algebraMap ℂ PhysicalField) := by
    intro a b hab
    have h0 : algebraMap ℂ PhysicalField (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have h1 : physicalProj (MvPolynomial.C (a - b)) = 0 := by
      apply IsFractionRing.injective PhysicalRing PhysicalField
      rw [map_zero]
      have htower :
          algebraMap ℂ PhysicalField (a - b) =
            algebraMap PhysicalRing PhysicalField (algebraMap ℂ PhysicalRing (a - b)) :=
        IsScalarTower.algebraMap_apply ℂ PhysicalRing PhysicalField (a - b)
      have halg : algebraMap ℂ PhysicalRing (a - b) = physicalProj (MvPolynomial.C (a - b)) := rfl
      rw [← halg, ← htower]
      exact h0
    have hdvd : physicalF ∣ MvPolynomial.C (a - b) := (physicalProj_kernel _).mp h1
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hu : IsUnit (MvPolynomial.C (a - b) : HodgeComputer.Sextic.Poly) :=
      (isUnit_iff_ne_zero.mpr hsub).map MvPolynomial.C
    exact (physical_irreducible coupling).not_isUnit (isUnit_of_dvd_unit hdvd hu)
  exact charZero_of_injective_algebraMap hinj

theorem physical_normal_ne_zero :
    algebraMap PhysicalRing PhysicalField
      (physicalProj (MvPolynomial.pderiv 0 physicalF)) ≠ 0 := by
  intro h
  have h0 : physicalProj (MvPolynomial.pderiv 0 physicalF) = 0 :=
    IsFractionRing.injective PhysicalRing PhysicalField (by simpa using h)
  exact hypersurface_not_dvd_pderiv_zero coupling 6 2 (by decide)
    ((physicalProj_kernel _).mp h0)

/-- Coordinate ring of the weighted reflection quotient `H(x, u) = 0`. -/
abbrev QuotientRing : Type :=
  HodgeComputer.Sextic.Poly ⧸ Ideal.span ({quotientH} : Set HodgeComputer.Sextic.Poly)

instance quotientRing_isDomain : IsDomain QuotientRing := by
  have hp : (Ideal.span ({quotientH} : Set HodgeComputer.Sextic.Poly)).IsPrime :=
    (Ideal.span_singleton_prime (weighted_quotient_irreducible coupling).ne_zero).mpr
      (weighted_quotient_irreducible coupling).prime
  exact Ideal.Quotient.isDomain _

end CoordinateDomains

section KleinSymmetry

/-- Global `Y`-involution `τ : (X0, X1, X2, Y0, Y1, Y2) ↦ (X0, X1, X2, -Y0, -Y1, -Y2)`. -/
def tauSign : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]

/-- Coordinate reflection `r : Y2 ↦ -Y2`. -/
def reflSign : Fin 6 → ℂ := ![1, 1, 1, 1, 1, -1]

/-- Product involution `τ ∘ r : (Y0, Y1) ↦ (-Y0, -Y1)`. -/
def blockY01Sign : Fin 6 → ℂ := ![1, 1, 1, -1, -1, 1]

/-- Projective identity `-I : z_i ↦ -z_i`. -/
def negIdSign : Fin 6 → ℂ := ![-1, -1, -1, -1, -1, -1]

theorem tauSign_sq (i : Fin 6) : tauSign i * tauSign i = 1 := by
  fin_cases i <;> norm_num [tauSign]

theorem reflSign_sq (i : Fin 6) : reflSign i * reflSign i = 1 := by
  fin_cases i <;> norm_num [reflSign]

theorem blockY01Sign_sq (i : Fin 6) : blockY01Sign i * blockY01Sign i = 1 := by
  fin_cases i <;> norm_num [blockY01Sign]

theorem negIdSign_sq (i : Fin 6) : negIdSign i * negIdSign i = 1 := by
  fin_cases i <;> norm_num [negIdSign]

theorem tau_mul_refl (i : Fin 6) : tauSign i * reflSign i = blockY01Sign i := by
  fin_cases i <;> norm_num [tauSign, reflSign, blockY01Sign]

/-- Evaluation of a diagonal sign change at a point scales the coordinates. -/
theorem eval_signChange (s : Fin 6 → ℂ) (v : Fin 6 → ℂ) (p : HodgeComputer.Sextic.Poly) :
    MvPolynomial.eval v (HodgeComputer.signChange s p) =
      MvPolynomial.eval (fun i => s i * v i) p := by
  have h : (MvPolynomial.eval₂Hom (RingHom.id ℂ) v).comp (HodgeComputer.signChange s) =
      MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => s i * v i) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [HodgeComputer.signChange]
    · intro i; simp [HodgeComputer.signChange]
  exact congrArg (fun f : HodgeComputer.Sextic.Poly →+* ℂ => f p) h

/-- Complete classification of diagonal sign involutions preserving `HodgeSubmission.F`:
the subgroup of `GL_6` fixing `F` has order `8`, generated by `{-I, τ, r}`, so the
projective diagonal sign-symmetry group is exactly the Klein four-group `G_4 = ⟨τ, r⟩`. -/
theorem sign_symmetry_classification (s : Fin 6 → ℂ) (hs : ∀ i, s i * s i = 1) :
    HodgeComputer.signChange s HodgeSubmission.F = HodgeSubmission.F ↔
      (s 1 = s 0 ∧ s 2 = s 0 ∧ s 4 = s 3) := by
  have hsq (i : Fin 6) : s i ^ 2 = 1 := by rw [sq, hs i]
  have hpow3 (i : Fin 6) : s i ^ 3 = s i := by
    calc
      s i ^ 3 = s i ^ 2 * s i := by ring
      _ = s i := by rw [hsq i, one_mul]
  have hpow6 (i : Fin 6) : s i ^ 6 = 1 := by
    calc
      s i ^ 6 = (s i ^ 2) ^ 3 := by ring
      _ = 1 := by rw [hsq i, one_pow]
  constructor
  · intro hF
    have h01 : s 1 = s 0 := by
      have he := congrArg (MvPolynomial.eval ![1, 1, 0, 1, 0, 1]) hF
      rw [eval_signChange, protected_F] at he
      simp [physicalF, coupling, hypersurface, hsq 3, hsq 5,
        hpow6 0, hpow6 1, hpow6 3, hpow6 5] at he
      calc
        s 1 = (s 0 * s 0) * s 1 := by rw [hs 0, one_mul]
        _ = s 0 * (s 0 * s 1) := by ring
        _ = s 0 := by rw [he, mul_one]
    have h34 : s 4 = s 3 := by
      have he := congrArg (MvPolynomial.eval ![1, 1, 0, 1, 1, 0]) hF
      rw [eval_signChange, protected_F] at he
      simp [physicalF, coupling, hypersurface, h01, hpow3 0, hpow3 3,
        hpow6 0, hpow6 3, hpow6 4] at he
      have hprod : s 3 * s 4 = 1 := by
        linear_combination (1 / 2 : ℂ) * he - s 3 * s 4 * hsq 0
      calc
        s 4 = (s 3 * s 3) * s 4 := by rw [hs 3, one_mul]
        _ = s 3 * (s 3 * s 4) := by ring
        _ = s 3 := by rw [hprod, mul_one]
    have h02 : s 2 = s 0 := by
      have he := congrArg (MvPolynomial.eval ![1, 0, 1, 1, 1, 0]) hF
      rw [eval_signChange, protected_F] at he
      simp [physicalF, coupling, hypersurface, h34, hpow3 2,
        hpow6 0, hpow6 2, hpow6 3] at he
      have hprod : s 0 * s 2 = 1 := by
        linear_combination (1 / 3 : ℂ) * he - s 0 * s 2 * hsq 3
      calc
        s 2 = (s 0 * s 0) * s 2 := by rw [hs 0, one_mul]
        _ = s 0 * (s 0 * s 2) := by ring
        _ = s 0 := by rw [hprod, mul_one]
    exact ⟨h01, h02, h34⟩
  · rintro ⟨h01, h02, h34⟩
    apply MvPolynomial.funext
    intro x
    rw [eval_signChange, protected_F]
    have hpm (i : Fin 6) : s i = 1 ∨ s i = -1 := sq_eq_one_iff.mp (hsq i)
    rcases hpm 0 with h0 | h0 <;> rcases hpm 3 with h3 | h3 <;> rcases hpm 5 with h5 | h5 <;>
      simp [physicalF, hypersurface, h01, h02, h34, h0, h3, h5]
    all_goals ring

theorem signChange_tau_F :
    HodgeComputer.signChange tauSign HodgeSubmission.F = HodgeSubmission.F :=
  (sign_symmetry_classification tauSign tauSign_sq).mpr (by norm_num [tauSign])

theorem signChange_refl_F :
    HodgeComputer.signChange reflSign HodgeSubmission.F = HodgeSubmission.F :=
  (sign_symmetry_classification reflSign reflSign_sq).mpr (by norm_num [reflSign])

theorem signChange_blockY01_F :
    HodgeComputer.signChange blockY01Sign HodgeSubmission.F = HodgeSubmission.F :=
  (sign_symmetry_classification blockY01Sign blockY01Sign_sq).mpr (by norm_num [blockY01Sign])

theorem signChange_negId_F :
    HodgeComputer.signChange negIdSign HodgeSubmission.F = HodgeSubmission.F :=
  (sign_symmetry_classification negIdSign negIdSign_sq).mpr (by norm_num [negIdSign])

/-- Volume-form determinant character `det(s) = ∏ i, s i` on `ℂ^6`. -/
def volChar (s : Fin 6 → ℂ) : ℂ := ∏ i : Fin 6, s i

theorem volChar_tau : volChar tauSign = -1 := by
  simp [volChar, Fin.prod_univ_six, tauSign]

theorem volChar_refl : volChar reflSign = -1 := by
  simp [volChar, Fin.prod_univ_six, reflSign]

theorem volChar_blockY01 : volChar blockY01Sign = 1 := by
  simp [volChar, Fin.prod_univ_six, blockY01Sign]

/-- `HodgeSubmission.A = X0^3 * Y0^3` is odd under `τ` (so its residue `A Ω / F^2` is
`τ`-invariant, `(-1) * (-1) = +1`). -/
theorem signChange_tau_A :
    HodgeComputer.signChange tauSign HodgeSubmission.A = -HodgeSubmission.A := by
  simp [protected_A, residualSource, tauSign]
  ring

/-- `HodgeSubmission.A = X0^3 * Y0^3` is EVEN under `r : Y2 ↦ -Y2`, placing its residue
in the complementary `r`-anti-invariant sector `(+1) * (-1) = -1`. -/
theorem signChange_refl_A :
    HodgeComputer.signChange reflSign HodgeSubmission.A = HodgeSubmission.A := by
  simp [protected_A, residualSource, reflSign]

theorem signChange_blockY01_A :
    HodgeComputer.signChange blockY01Sign HodgeSubmission.A = -HodgeSubmission.A := by
  simp [protected_A, residualSource, blockY01Sign]
  ring

/-- Contrast with the companion solved target `X0^3 * Y2^3`: it is ODD under both `τ`
and `r`, so its residue is `r`-invariant (`(-1) * (-1) = +1`) and descends to the Fano quotient. -/
theorem signChange_tau_fano :
    HodgeComputer.signChange tauSign (fanoSource (R := ℂ)) = -(fanoSource (R := ℂ)) := by
  simp [fanoSource, tauSign]
  ring

theorem signChange_refl_fano :
    HodgeComputer.signChange reflSign (fanoSource (R := ℂ)) = -(fanoSource (R := ℂ)) := by
  simp [fanoSource, reflSign]
  ring

theorem signChange_blockY01_fano :
    HodgeComputer.signChange blockY01Sign (fanoSource (R := ℂ)) = fanoSource (R := ℂ) := by
  simp [fanoSource, blockY01Sign]

end KleinSymmetry

end ReflectionCoupledResidual
