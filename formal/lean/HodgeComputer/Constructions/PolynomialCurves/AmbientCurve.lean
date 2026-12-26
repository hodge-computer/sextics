import HodgeComputer.Constructions.ResidueCalculus.AlgebraicFields
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFamilyBridge
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace

/-!
# Tangent fields from polynomial curves on variable levels

A single polynomial antiderivative followed by normalized trace gives a
field with prescribed divergence, tangent to every level constant on the curve.

Extracted and generalized to simultaneous levels from the `cycle-q2`
proof of `fqlx`, as reworked by `benediamond` with OpenAI Codex assistance.
The construction uses the shared Piola, polynomial-family and finite-trace
lemmas developed for the Hodge Computer project. Prepared with OpenAI Codex.
-/

noncomputable section
namespace AmbientCurve
open ResidueCalculus

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  [Algebra K L] [FiniteDimensional K L]
variable {B : Type*} [CommRing B]

omit [DecidableEq ι] [CharZero L] in
/-- A tangent field giving the requested divergence upstairs descends preserving all
tangencies. The trace is normalized by the extension degree. -/
theorem descend (d : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (hE : ∀ i x, E i (algebraMap K L x) = algebraMap K L (d i x))
    (f : σ → K) (A : K) (Z : ι → L)
    (htan : ∀ l, ∑ i, Z i * E i (algebraMap K L (f l)) = 0)
    (hdiv : fieldDivergence E Z = algebraMap K L A) :
    ∃ T : ι → K, (∀ l, ∑ i, T i * d i (f l) = 0) ∧ fieldDivergence d T = A := by
  let tr := Algebra.normalizedTrace K L
  refine ⟨fun i => tr (Z i), fun l => ?_, ?_⟩
  · have hmul (x : L) (b : K) : tr (x * algebraMap K L b) = tr x * b := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have h := congrArg tr (htan l)
    rw [map_sum, map_zero] at h
    simpa only [hE, hmul] using h
  · have h := congrArg (Algebra.normalizedTrace K L) hdiv
    rw [fieldDivergence, map_sum, Algebra.normalizedTrace_algebraMap_apply_eq_self] at h
    simp_rw [fun i => finiteNormalizedTrace_derivation (d i) (E i) (hE i)] at h
    exact h

/-- Integrate a polynomial density in the distinguished direction and push
forward through an invertible coordinate matrix. Each level can depend on
every parameter except the integration coordinate. -/
theorem tangent (d : ι → Derivation ℤ K K) (D E : ι → Derivation ℤ L L)
    (M : Matrix ι ι L) (φ : B →+* L) (r : L) (t : ι) (f : σ → K) (A : K)
    (hE : ∀ i x, E i (algebraMap K L x) = algebraMap K L (d i x))
    (hdet : M.det ≠ 0)
    (hchain : ∀ j x, E j x = ∑ i, M⁻¹ i j * D i x)
    (hmixed : ∀ i j k, D k (M j i) = D i (M j k))
    (hconst : ∀ a, D t (φ a) = 0) (hr : D t r = 1)
    (hlevel : ∀ l, D t (algebraMap K L (f l)) = 0)
    (hpolyM : ∀ i j, M i j ∈ (Polynomial.eval₂RingHom φ r).range)
    (hpolyA : algebraMap K L A ∈ (Polynomial.eval₂RingHom φ r).range) :
    ∃ T : ι → K, (∀ l, ∑ i, T i * d i (f l) = 0) ∧ fieldDivergence d T = A := by
  let S := (Polynomial.eval₂RingHom φ r).range
  have hp : algebraMap K L A * M.det ∈ S :=
    S.mul_mem hpolyA (determinant_mem_subring S M hpolyM)
  obtain ⟨P, hP⟩ := hp
  change P.eval₂ φ r = algebraMap K L A * M.det at hP
  obtain ⟨I, hI⟩ := exists_polynomial_antiderivative (D t) φ hconst r hr P
  rw [hP] at hI
  let v : ι → L := fun i => if i = t then I else 0
  have hv : fieldDivergence D v = algebraMap K L A * M.det := by
    simp [fieldDivergence, v, apply_ite, hI]
  have hz (l : σ) : ∑ i, v i * D i (algebraMap K L (f l)) = 0 := by
    simp [v, ite_mul, hlevel]
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hMN := Matrix.mul_nonsing_inv M hu
  have hNM := Matrix.nonsing_inv_mul M hu
  refine descend d E hE f A (fun j => ∑ i, (v i / M.det) * M j i) (fun l => ?_) ?_
  · rw [piola_contraction D E M M⁻¹ hNM hchain v, hz, zero_div]
  · rw [piola_divergence D E M M⁻¹ hMN hNM hdet hchain hmixed v, hv,
      mul_div_cancel_right₀ _ hdet]

omit [DecidableEq ι] [CharZero K] in
/-- A single tangent solution supplies all powers of the level. -/
theorem pole (d : ι → Derivation ℤ K K) (f A : K)
    (h : ∃ T : ι → K, (∑ i, T i * d i f) = 0 ∧ fieldDivergence d T = A)
    (j : ℕ) :
    ∃ V : ι → K, fieldDivergence d V = A / f ^ j := by
  obtain ⟨T, htan, hdiv⟩ := h
  refine ⟨fun i => (f ^ j)⁻¹ * T i, ?_⟩
  rw [fieldDivergence_smul, hdiv]
  have hz : ∑ i, T i * d i ((f ^ j)⁻¹) = 0 := by
    calc
      _ = (-(f ^ j)⁻¹ ^ 2 * ((j : K) * f ^ (j - 1))) * (∑ i, T i * d i f) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Derivation.leibniz_inv, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
          nsmul_eq_mul]
        ring
      _ = 0 := by rw [htan, mul_zero]
  rw [hz, zero_add, div_eq_mul_inv, mul_comm]

section PolynomialCoordinates
variable {R : Type*} [CommRing R] [IsDomain R]
variable [Algebra (MvPolynomial ι R) K] [IsFractionRing (MvPolynomial ι R) K]

/-- The ambient spatial derivative, extended to the fraction field. -/
def spatial (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra (MvPolynomial ι R) K] [IsFractionRing (MvPolynomial ι R) K] (i : ι) :
    Derivation ℤ K K := extendRingDerivation (integerPartial (R := R) i)

/-- The ambient evaluation into the finite parameter extension. -/
abbrev ev (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial ι R) K] : MvPolynomial ι R →+* L :=
  (algebraMap K L).comp (algebraMap (MvPolynomial ι R) K)

omit [CharZero L] in
/-- The inverse Jacobian defines the lifted spatial derivative. It suffices
to check the coefficient constants and coordinate columns. -/
theorem chain
    (D : ι → Derivation ℤ L L) (M : Matrix ι ι L) (hdet : M.det ≠ 0)
    (hMX : ∀ j i, M j i = D i (ev K L (MvPolynomial.X j : MvPolynomial ι R)))
    (hDC : ∀ i a, D i (ev K L (MvPolynomial.C a : MvPolynomial ι R)) = 0)
    (j : ι) (x : L) :
    extendFiniteDerivation (spatial R K j) x = ∑ i, M⁻¹ i j * D i x := by
  let ρ : MvPolynomial ι R →+* L := ev K L
  let V := derivationLinearCombination D (fun i => M⁻¹ i j)
  let E : Derivation ℤ L L := extendFiniteDerivation (spatial R K j)
  have hE (p : MvPolynomial ι R) :
      E (ρ p) = ρ (MvPolynomial.pderiv j p) := by
    simp only [E, ρ, ev, spatial, RingHom.comp_apply, extendFiniteDerivation_apply]
    exact congrArg (algebraMap K L)
      (extendRingDerivation_apply (L := K) (integerPartial (R := R) j) p)
  have hconstant (a : R) : E (ρ (MvPolynomial.C a)) = V (ρ (MvPolynomial.C a)) := by
    rw [hE, MvPolynomial.pderiv_C, map_zero, derivationLinearCombination_apply]
    simp only [ρ, hDC, mul_zero, Finset.sum_const_zero]
  have hcoordinate (k : ι) : E (ρ (MvPolynomial.X k)) = V (ρ (MvPolynomial.X k)) := by
    have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    have hk := congrArg (fun U : Matrix ι ι L => U k j) hMN
    rw [hE, MvPolynomial.pderiv_X, Pi.single_apply, derivationLinearCombination_apply]
    simp only [Matrix.mul_apply, Matrix.one_apply] at hk
    simp only [apply_ite, map_one, map_zero, ← hk]
    apply Finset.sum_congr rfl
    intro i _
    rw [hMX, mul_comm]
  have heq : E = V := derivations_ext_finite_quotient_fraction (K := K)
    (RingHom.id (MvPolynomial ι R)) (fun a => ⟨a,rfl⟩) E V hconstant hcoordinate
  change E x = _
  rw [heq, derivationLinearCombination_apply]

/-- A dominant polynomial family on variable levels gives a single tangent
field on the rational ambient space for every polynomial right side. -/
theorem from_family
    (D : ι → Derivation ℤ L L) (M : Matrix ι ι L) (φ : B →+* L)
    (r : L) (t : ι) (f : σ → MvPolynomial ι R)
    (hconst : ∀ a, D t (φ a) = 0) (hr : D t r = 1)
    (hdet : M.det ≠ 0)
    (hMX : ∀ j i, M j i = D i (ev K L (MvPolynomial.X j : MvPolynomial ι R)))
    (hDC : ∀ i a, D i (ev K L (MvPolynomial.C a : MvPolynomial ι R)) = 0)
    (hcommute : ∀ i j, Function.Commute (D i) (D j))
    (hlevel : ∀ l, D t (ev K L (f l)) = 0)
    (hpolyC : ∀ a, ev K L (MvPolynomial.C a : MvPolynomial ι R) ∈
      (Polynomial.eval₂RingHom φ r).range)
    (hpolyX : ∀ i, ev K L (MvPolynomial.X i : MvPolynomial ι R) ∈
      (Polynomial.eval₂RingHom φ r).range)
    (hDpoly : ∀ i x, x ∈ (Polynomial.eval₂RingHom φ r).range →
      D i x ∈ (Polynomial.eval₂RingHom φ r).range) (A : MvPolynomial ι R) :
    ∃ T : ι → K, (∀ l, ∑ i, T i * spatial R K i (algebraMap (MvPolynomial ι R) K (f l)) = 0) ∧
      fieldDivergence (spatial R K) T = algebraMap (MvPolynomial ι R) K A := by
  let E : ι → Derivation ℤ L L := fun i => extendFiniteDerivation (spatial R K i)
  apply tangent (spatial R K) D E M φ r t (fun l => algebraMap _ K (f l)) _
    (fun i => extendFiniteDerivation_apply (spatial R K i)) hdet
    (chain (R := R) (K := K) D M hdet hMX hDC) _ hconst hr hlevel
  · intro i j
    rw [hMX]
    exact hDpoly j _ (hpolyX i)
  · exact polynomial_image_mem_subring (ev K L) _ hpolyC hpolyX A
  · intro i j k
    rw [hMX, hMX]
    exact hcommute k i _

omit [CharZero L] [IsDomain R] in
/-- Finiteness over the spatial rational field implies the determinant test.
A vanishing column combination is a derivation that kills the spatial
coordinates, hence vanishes on the finite extension. -/
theorem det_of_dual
    (D : ι → Derivation ℤ L L) (M : Matrix ι ι L)
    (hMX : ∀ j i, M j i = D i (ev K L (MvPolynomial.X j : MvPolynomial ι R)))
    (hDC : ∀ i a, D i (ev K L (MvPolynomial.C a : MvPolynomial ι R)) = 0)
    (u : ι → L) (hu : ∀ i j, D i (u j) = if i = j then 1 else 0) :
    M.det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let V := derivationLinearCombination D v
  have hzero : V = 0 := by
    apply derivations_ext_finite_quotient_fraction (K := K) (RingHom.id (MvPolynomial ι R))
      (fun a => ⟨a,rfl⟩)
    · intro a
      change V (ev K L (MvPolynomial.C a : MvPolynomial ι R)) = 0
      rw [derivationLinearCombination_apply]
      simp only [hDC, mul_zero, Finset.sum_const_zero]
    · intro j
      change V (ev K L (MvPolynomial.X j : MvPolynomial ι R)) = 0
      rw [derivationLinearCombination_apply]
      have hsum : ∑ i, M j i * v i = 0 := congrFun hMv j
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hMX, mul_comm]
  apply hv
  ext j
  have heq := congrArg (fun A : Derivation ℤ L L => A (u j)) hzero
  simpa [V, derivationLinearCombination_apply, hu] using heq

end PolynomialCoordinates

section RationalTime
variable {E : Type*} [Field E] [CharZero E] {n : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R]
variable [Algebra (MvPolynomial (Fin (n+1)) R) K]
  [IsFractionRing (MvPolynomial (Fin (n+1)) R) K]
variable [Algebra K (CurveFunctionField E)] [FiniteDimensional K (CurveFunctionField E)]

local instance : Algebra ℤ (CurveFunctionField E) := Ring.toIntAlgebra _

def directions (d : Fin n → Derivation ℤ E E) :
    Fin (n+1) → Derivation ℤ (CurveFunctionField E) (CurveFunctionField E) :=
  Fin.cases curveTimeDerivation (fun i => curveCoefficientDerivation (d i))

omit [CharZero E] in
theorem directions_commute (d : Fin n → Derivation ℤ E E)
    (hd : ∀ i j, Function.Commute (d i) (d j)) :
    ∀ i j, Function.Commute (directions d i) (directions d j) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact fun _ => rfl
  · exact curveTime_coefficient_commute _
  · exact (curveTime_coefficient_commute _).symm
  · exact curveCoefficientDerivation_commute _ _ (hd _ _)

omit [CharZero E] in
theorem directions_dual (d : Fin n → Derivation ℤ E E) (u : Fin n → E)
    (hu : ∀ i j, d i (u j) = if i = j then 1 else 0) :
    ∀ i j, directions d i (Fin.cases curveTime
      (fun j => algebraMap E (CurveFunctionField E) (u j)) j) =
      if i = j then 1 else 0 := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [directions, hu, apply_ite, Ne.symm (Fin.succ_ne_zero _)]

omit [CharZero E] in
theorem directions_preserve (d : Fin n → Derivation ℤ E E) (i : Fin (n+1))
    (x : CurveFunctionField E) (hx : x ∈ (algebraMap (Polynomial E) (CurveFunctionField E)).range) :
    directions d i x ∈ (algebraMap (Polynomial E) (CurveFunctionField E)).range := by
  induction i using Fin.cases with
  | zero => exact extendRingDerivation_mem_range timePolynomialDerivation x hx
  | succ j => exact extendRingDerivation_mem_range (coefficientPolynomialDerivation (d j)) x hx

/-- If the spatial field embeds finitely into a rational curve field, the
coordinates are polynomial there and the levels are constant on the curve,
then all polynomial numerators have a common tangent construction. -/
theorem variable_level
    (d : Fin n → Derivation ℤ E E) (u : Fin n → E)
    (hd : ∀ i j, Function.Commute (d i) (d j))
    (hu : ∀ i j, d i (u j) = if i = j then 1 else 0)
    (f : σ → MvPolynomial (Fin (n+1)) R)
    (hlevel : ∀ l, ∃ b : E, ev K (CurveFunctionField E) (f l) =
      algebraMap E (CurveFunctionField E) b)
    (hc : ∀ a, ∃ b : E,
      ev K (CurveFunctionField E) (MvPolynomial.C a : MvPolynomial (Fin (n+1)) R) =
        algebraMap E (CurveFunctionField E) b ∧ ∀ i, d i b = 0)
    (hx : ∀ i, ev K (CurveFunctionField E) (MvPolynomial.X i : MvPolynomial (Fin (n+1)) R) ∈
      (algebraMap (Polynomial E) (CurveFunctionField E)).range)
    (A : MvPolynomial (Fin (n+1)) R) :
    ∃ T : Fin (n+1) → K, (∀ l, ∑ i, T i * spatial R K i
        (algebraMap (MvPolynomial (Fin (n+1)) R) K (f l)) = 0) ∧
      fieldDivergence (spatial R K) T = algebraMap (MvPolynomial (Fin (n+1)) R) K A := by
  let ρ : MvPolynomial (Fin (n+1)) R →+* CurveFunctionField E := ev K (CurveFunctionField E)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) (CurveFunctionField E) :=
    fun j i => directions d i (ρ (MvPolynomial.X j))
  have hDC : ∀ i a, directions d i (ρ (MvPolynomial.C a)) = 0 := by
    intro i a
    obtain ⟨b, hb, hd'⟩ := hc a
    change ρ (MvPolynomial.C a) = _ at hb
    rw [hb]
    induction i using Fin.cases <;> simp [directions, hd']
  have hdet : M.det ≠ 0 :=
    det_of_dual (K := K) (R := R) (directions d) M (fun _ _ => rfl) hDC _
      (directions_dual d u hu)
  apply from_family (directions d) M (algebraMap E (CurveFunctionField E)) curveTime 0 f
    curveTimeDerivation_coefficient curveTimeDerivation_time hdet (fun _ _ => rfl) hDC
    (directions_commute d hd) _ _ _ _ A
  · intro l
    obtain ⟨b,hb⟩ := hlevel l
    rw [hb]
    exact curveTimeDerivation_coefficient b
  · intro a
    obtain ⟨b,hb,_⟩ := hc a
    rw [hb, curvePolynomial_eval₂]
    exact ⟨Polynomial.C b, rfl⟩
  · rw [curvePolynomial_eval₂]
    exact hx
  · rw [curvePolynomial_eval₂]
    exact directions_preserve d

end RationalTime

section FiniteParameters

universe u
variable {k E : Type u} [Field k] [CharZero k] [Field E] [CharZero E]
variable {n : ℕ}

/-- The spatial field in dimension n. -/
abbrev FieldOf (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)

theorem trdeg_spatial (k : Type u) [Field k] (d : ℕ) :
    Algebra.trdeg k (FieldOf k d) = (d : Cardinal) := by
  change Algebra.trdeg k (FractionRing (MvPolynomial (Fin d) k)) = _
  rw [fractionRing_trdeg, MvPolynomial.trdeg_of_isDomain]
  simp

variable (F : Type u) [Field F] [CharZero F] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [Module.Finite F E]

local instance : Algebra ℤ (CurveFunctionField E) := Ring.toIntAlgebra _

omit [CharZero k] [CharZero E] [CharZero F] in
theorem finite_curve [Algebra.EssFiniteType k F]
    (S : Type u) [Field S] [Algebra k S] [Algebra S (CurveFunctionField E)]
    [IsScalarTower k S (CurveFunctionField E)]
    (hdimF : Algebra.trdeg k F = (n : Cardinal))
    (hdimS : Algebra.trdeg k S = ((n+1 : ℕ) : Cardinal)) :
    Module.Finite S (CurveFunctionField E) := by
  let : Algebra.EssFiniteType k (CurveFunctionField E) :=
    polynomial_fractionRing_essFiniteType k F E
  apply finite_of_same_finite_trdeg (K := k)
  · rw [hdimS]
    exact Cardinal.natCast_lt_aleph0
  · rw [hdimS, polynomial_fractionRing_trdeg k F E, hdimF, Nat.cast_add, Nat.cast_one]

variable [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [IsScalarTower k (MvPolynomial (Fin n) k) F]

omit [CharZero k] [CharZero E] in
include F in
theorem find_partials :
    ∃ (d : Fin n → Derivation ℤ E E) (v : Fin n → E),
      (∀ i j, Function.Commute (d i) (d j)) ∧
      (∀ i j, d i (v j) = if i = j then 1 else 0) ∧
      ∀ i a, d i (algebraMap k E a) = 0 := by
  let d : Fin n → Derivation ℤ E E := fun i =>
    extendFiniteDerivation (spatial k F i)
  let v : Fin n → E := fun j => ev F E (MvPolynomial.X j : MvPolynomial (Fin n) k)
  have hd (i j : Fin n) : Function.Commute (d i) (d j) :=
    extendFiniteDerivation_commute _ _ (extendRingDerivation_commute _ _
      (integerPartials_commute i j))
  have hp (i : Fin n) (p : MvPolynomial (Fin n) k) :
      d i (ev F E p) = ev F E (MvPolynomial.pderiv i p) := by
    simp only [d, ev, RingHom.comp_apply, extendFiniteDerivation_apply]
    exact congrArg (algebraMap F E)
      (extendRingDerivation_apply (L := F) (integerPartial (R := k) i) p)
  have hv (i j : Fin n) : d i (v j) = if i = j then 1 else 0 := by
    simp only [v, hp, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, map_one, map_zero]
    split_ifs <;> simp_all
  refine ⟨d,v,hd,hv,?_⟩
  intro i a
  rw [IsScalarTower.algebraMap_apply k F E,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) F]
  change d i (ev F E (MvPolynomial.C a : MvPolynomial (Fin n) k)) = 0
  rw [hp, MvPolynomial.pderiv_C, map_zero]

omit [CharZero k] in
/-- Injectivity of polynomial substitution and constant values of the levels along
the curve suffice. The extension degree, Jacobian, lifted partials and chain
rules are derived from the finite coefficient field. -/
theorem of_injective [Algebra.EssFiniteType k F]
    (hdimF : Algebra.trdeg k F = (n : Cardinal))
    (S : Type u) [Field S] [CharZero S] [Algebra k S]
    [Algebra (MvPolynomial (Fin (n+1)) k) S] [IsFractionRing (MvPolynomial (Fin (n+1)) k) S]
    [IsScalarTower k (MvPolynomial (Fin (n+1)) k) S]
    (hdimS : Algebra.trdeg k S = ((n+1 : ℕ) : Cardinal))
    (C : Fin (n+1) → Polynomial E)
    (hinj : Function.Injective (MvPolynomial.aeval C :
      MvPolynomial (Fin (n+1)) k →ₐ[k] Polynomial E))
    (f : σ → MvPolynomial (Fin (n+1)) k)
    (hlevel : ∀ l, ∃ b : E, MvPolynomial.aeval C (f l) = Polynomial.C b)
    (A : MvPolynomial (Fin (n+1)) k) :
    ∃ T : Fin (n+1) → S,
      (∀ l, ∑ i, T i * spatial k S i
        (algebraMap (MvPolynomial (Fin (n+1)) k) S (f l)) = 0) ∧
      fieldDivergence (spatial k S) T =
        algebraMap (MvPolynomial (Fin (n+1)) k) S A := by
  let ι := (algebraMap (Polynomial E) (CurveFunctionField E)).comp
    (MvPolynomial.aeval C : MvPolynomial (Fin (n+1)) k →ₐ[k] Polynomial E).toRingHom
  have hi : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial E) (CurveFunctionField E)).comp hinj
  let ψ : S →+* CurveFunctionField E := IsFractionRing.lift hi
  let : Algebra S (CurveFunctionField E) := ψ.toAlgebra
  have hev (p : MvPolynomial (Fin (n+1)) k) :
      ev S (CurveFunctionField E) p =
        algebraMap (Polynomial E) (CurveFunctionField E) (MvPolynomial.aeval C p) :=
    IsFractionRing.lift_algebraMap (K := S) hi p
  have hco (a : k) :
      ev S (CurveFunctionField E)
        (MvPolynomial.C a : MvPolynomial (Fin (n+1)) k) =
        algebraMap E (CurveFunctionField E) (algebraMap k E a) := by
    rw [hev, MvPolynomial.aeval_C]
    rfl
  let : IsScalarTower k S (CurveFunctionField E) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := S) (A := CurveFunctionField E) (fun a => by
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n+1)) k) S]
      exact (hco a).symm)
  let : Module.Finite S (CurveFunctionField E) :=
    finite_curve (E := E) F S hdimF hdimS
  obtain ⟨d,v,hd,hv,hconst⟩ := find_partials (k := k) (n := n) (E := E) F
  refine variable_level (K := S) d v hd hv f ?_ ?_ ?_ A
  · intro l
    obtain ⟨b, hb⟩ := hlevel l
    refine ⟨b, ?_⟩
    rw [hev, hb]
    rfl
  · intro a
    refine ⟨algebraMap k E a, hco a, ?_⟩
    exact fun i => hconst i a
  · intro i
    rw [hev, MvPolynomial.aeval_X]
    exact ⟨C i, rfl⟩

end FiniteParameters
end AmbientCurve
end
