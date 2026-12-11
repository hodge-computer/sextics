import Proposal.QcrCartierRelation
import Proposal.QcrCartierLocal
import Proposal.QcrCartierTraceEq

/-!
# QcrCartierHrel

Consolidated module combining: `QcrCartierHrelBase`, `QcrCartierHrel`.
-/

set_option autoImplicit false

section

/-!
Finite étale trace descent and rational top-residue compatibility for Cartier.
The proofs follow Sections 3.2, 6 and 7 of Astra's two-file closure blueprint.
The coordinate extensions are self-contained, so this module is independent
of the parallel local-chart construction.
-/

noncomputable section

namespace QcrCartierHrelBase

open HodgeComputer.CechDeRham
open QcrCartierNonexactFinal QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open scoped BigOperators

section PolynomialCoordinates

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (L : Type) [Field L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L)

/-- Append one polynomial coordinate to the coefficient chart. -/
def polynomialCoordinates : MvPolynomial (Fin (d + 1)) R →ₐ[R] Polynomial L :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X
    (fun i ↦ Polynomial.C (φ (MvPolynomial.X i))))

private lemma polynomialCoordinates_castSucc (i : Fin d) :
    polynomialCoordinates R L d φ (MvPolynomial.X i.castSucc) =
      Polynomial.C (φ (MvPolynomial.X i)) := by
  simp [polynomialCoordinates]

private lemma polynomialCoordinates_last :
    polynomialCoordinates R L d φ (MvPolynomial.X (Fin.last d)) = Polynomial.X := by
  simp [polynomialCoordinates]

private lemma polynomialCoordinates_commutes :
    (Algebra.algHom R L (Polynomial L)).comp φ =
      (polynomialCoordinates R L d φ).comp (MvPolynomial.rename Fin.castSucc) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polynomialCoordinates_castSucc]
  rfl

variable [HasEtaleFrobSquare R p φ]

/-- Lift the coefficient ring into the appended-coordinate Frobenius square. -/
private def polynomialCoefficientSection : L →+* EtaleFrobTensor R p (polynomialCoordinates R L d φ) :=
  (EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
    (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
    (polynomialCoordinates_commutes R L d φ)).comp (etaleFrobeniusEquiv R p φ).symm.toRingHom

private lemma polynomialCoefficientSection_rightInverse (a : L) :
    etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
      (polynomialCoefficientSection R p L d φ a) = Polynomial.C a := by
  change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
    (EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
      (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
      (polynomialCoordinates_commutes R L d φ) ((etaleFrobeniusEquiv R p φ).symm a)) = _
  rw [etaleFrobeniusMap_mapSquare]
  change Algebra.algHom R L (Polynomial L)
    (etaleFrobeniusEquiv R p φ ((etaleFrobeniusEquiv R p φ).symm a)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

private lemma polynomialCoefficientSection_chart (a : MvPolynomial (Fin d) R) :
    polynomialCoefficientSection R p L d φ (φ a) =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ)
        (MvPolynomial.rename Fin.castSucc a) := by
  have he : (etaleFrobeniusEquiv R p φ).symm (φ a) =
      EtaleFrobTensor.includeRight R p φ a := by
    apply (etaleFrobeniusEquiv R p φ).injective
    simp only [RingEquiv.apply_symm_apply, EtaleFrobTensor.includeRight_apply,
      etaleFrobeniusEquiv_tmul, map_one, one_mul]
  change EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
    (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
    (polynomialCoordinates_commutes R L d φ) ((etaleFrobeniusEquiv R p φ).symm (φ a)) = _
  rw [he, EtaleFrobTensor.mapSquare_includeRight]

private def polynomialSection : Polynomial L →+* EtaleFrobTensor R p (polynomialCoordinates R L d φ) :=
  Polynomial.eval₂RingHom (polynomialCoefficientSection R p L d φ)
    (EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ)
      (MvPolynomial.X (Fin.last d)))

private lemma polynomialSection_rightInverse (a : Polynomial L) :
    etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
      (polynomialSection R p L d φ a) = a := by
  have hs : (etaleFrobeniusMap R p (polynomialCoordinates R L d φ)).comp
      (polynomialSection R p L d φ) = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
        (polynomialSection R p L d φ (Polynomial.C a)) = Polynomial.C a
      simp only [polynomialSection, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        polynomialCoefficientSection_rightInverse]
    · change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
        (polynomialSection R p L d φ Polynomial.X) = Polynomial.X
      simp only [polynomialSection, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        EtaleFrobTensor.includeRight_apply, etaleFrobeniusMap_tmul, map_one, one_mul,
        polynomialCoordinates_last]
  exact RingHom.congr_fun hs a

private lemma polynomialSection_chart (a : MvPolynomial (Fin (d + 1)) R) :
    polynomialSection R p L d φ (polynomialCoordinates R L d φ a) =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ) a := by
  have hs : (polynomialSection R p L d φ).comp (polynomialCoordinates R L d φ).toRingHom =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change polynomialSection R p L d φ (polynomialCoordinates R L d φ (MvPolynomial.C a)) = _
      rw [show polynomialCoordinates R L d φ (MvPolynomial.C a) =
        algebraMap R (Polynomial L) a from MvPolynomial.aeval_C _ _]
      change polynomialSection R p L d φ (Polynomial.C (algebraMap R L a)) = _
      simp only [polynomialSection, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [← φ.commutes a, polynomialCoefficientSection_chart, AlgHom.commutes]
      rfl
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change polynomialSection R p L d φ
          (polynomialCoordinates R L d φ (MvPolynomial.X (Fin.last d))) = _
        simp only [polynomialCoordinates_last, polynomialSection, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      · change polynomialSection R p L d φ
          (polynomialCoordinates R L d φ (MvPolynomial.X j.castSucc)) = _
        simp only [polynomialCoordinates_castSucc, polynomialSection, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          polynomialCoefficientSection_chart, MvPolynomial.rename_X]
  exact RingHom.congr_fun hs a

/-- Appending a polynomial coordinate preserves the relative Frobenius square. -/
theorem polynomialCoordinates_square : HasEtaleFrobSquare R p (polynomialCoordinates R L d φ) :=
  hasEtaleFrobSquare_of_section R p (polynomialCoordinates R L d φ)
    (polynomialSection R p L d φ) (polynomialSection_rightInverse R p L d φ)
    (polynomialSection_chart R p L d φ)

omit [HasEtaleFrobSquare R p φ] in
/-- Append one rational-function coordinate to the coefficient chart. -/
def ratFuncCoordinates : MvPolynomial (Fin (d + 1)) R →ₐ[R] RatFunc L :=
  (IsScalarTower.toAlgHom R (Polynomial L) (RatFunc L)).comp
    (polynomialCoordinates R L d φ)

/-- The rational-function coordinate chart has a relative Frobenius square. -/
theorem ratFuncCoordinates_square : HasEtaleFrobSquare R p (ratFuncCoordinates R L d φ) := by
  let := polynomialCoordinates_square R p L d φ
  exact hasEtaleFrobSquare_localization R p (polynomialCoordinates R L d φ)
    (nonZeroDivisors (Polynomial L))

end PolynomialCoordinates

section FiniteTrace

variable (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
variable (F A : Type) [Field F] [CommRing A]
variable [Algebra R F] [Algebra R A] [Algebra F A] [IsScalarTower R F A]
variable [Module.Finite F A] [Algebra.Etale F A]

omit [Fact p.Prime] [CharP R p] [Module.Finite F A] in
/-- Finite étale differential trace preserves closed forms. -/
theorem finiteAlgebraDiffTrace_closed (r : ℕ)
    (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) :
    deRhamDiff R F r (finiteAlgebraDiffTrace R F A r ω) = 0 := by
  rw [finiteAlgebraDiffTrace_diff, hω, map_zero]

/-- The actual Frobenius-twisted differential trace is the unweighted component sum. -/
theorem finiteAlgebraDiffTrace_twist_eq_sum
    {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra R (E i)] [∀ i, Algebra F (E i)]
    [∀ i, IsScalarTower R F (E i)] [∀ i, Module.Finite F (E i)]
    [∀ i, Algebra.IsSeparable F (E i)]
    (e : A ≃ₐ[F] ∀ i, E i) (r : ℕ)
    (η : deRhamModule R (FrobTwist R p A) r) :
    letI (i : ι) := Algebra.FormallyEtale.of_isSeparable F (E i)
    finiteAlgebraDiffTrace R (FrobTwist R p F) (FrobTwist R p A) r η =
      ∑ i, finiteAlgebraDiffTrace R (FrobTwist R p F)
        (FrobTwist R p (E i)) r
        (deRhamMap
          (FrobTwist.map (((Pi.evalAlgHom F E i).comp e.toAlgHom).restrictScalars R))
          r η) := by
  classical
  let (i : ι) := Algebra.FormallyEtale.of_isSeparable F (E i)
  let lhs := (finiteAlgebraDiffTrace R (FrobTwist R p F) (FrobTwist R p A) r).restrictScalars R
  let rhs : deRhamModule R (FrobTwist R p A) r →ₗ[R]
      deRhamModule R (FrobTwist R p F) r :=
    ∑ i, ((finiteAlgebraDiffTrace R (FrobTwist R p F)
      (FrobTwist R p (E i)) r).restrictScalars R).comp
        (deRhamMap (FrobTwist.map
          (((Pi.evalAlgHom F E i).comp e.toAlgHom).restrictScalars R)) r)
  have h : lhs = rhs := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
      (frobeniusFormMap_span R p A r)).mpr
    rintro ⟨_, ω, rfl⟩
    change finiteAlgebraDiffTrace R (FrobTwist R p F) (FrobTwist R p A) r
      (frobeniusFormMap R p A r ω) = _
    simp only [rhs, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, ← frobeniusFormMap_natural,
      finiteAlgebraDiffTrace_frobenius]
    rw [finiteAlgebraDiffTrace_eq_sum_of_equiv_pi R F A E e r, map_sum]
    rfl
  simpa only [lhs, rhs, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply] using LinearMap.congr_fun h η

/-- Trace commutes with Cartier for a prescribed intrinsic inverse-Cartier preimage. -/
theorem finiteAlgebraDiffTrace_cartier_of_invCartier
    (n : ℕ) (φF : MvPolynomial (Fin n) R →ₐ[R] F)
    [HasEtaleFrobSquare R p φF] (r : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (η : deRhamModule R (FrobTwist R p A) r)
    (hη : invCartier R p A r η =
      (deRhamFrobComplex R p A).mkH (Int.ofNat r) ω.val ω.property) :
    etaleCartier R p n φF r
        ⟨finiteAlgebraDiffTrace R F A r ω.val,
          finiteAlgebraDiffTrace_closed R F A r ω.val ω.property⟩ =
      finiteAlgebraDiffTrace R (FrobTwist R p F) (FrobTwist R p A) r η := by
  classical
  obtain ⟨ι, hι, E, hfield, halg, e, hE⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := A)).mp inferInstance
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Algebra R (E i) := ((algebraMap F (E i)).comp (algebraMap R F)).toAlgebra
  have (i : ι) : IsScalarTower R F (E i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have (i : ι) : Module.Finite F (E i) := (hE i).1
  have (i : ι) : Algebra.IsSeparable F (E i) := (hE i).2
  let (i : ι) := Algebra.FormallyEtale.of_isSeparable F (E i)
  let q (i : ι) := (((Pi.evalAlgHom F E i).comp e.toAlgHom).restrictScalars R)
  let φE (i : ι) := (IsScalarTower.toAlgHom R F (E i)).comp φF
  have hsquare (i : ι) : HasEtaleFrobSquare R p (φE i) := by
    have : Algebra.FinitePresentation F (E i) :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.Etale F (E i) := {}
    have : Algebra.IsStandardEtale F (E i) := isStandardEtale_of_etale_field
    have : HasEtaleFrobSquare R p (IsScalarTower.toAlgHom R F (E i)) :=
      hasEtaleFrobSquare_standardEtale R p _ (by
        change @Algebra.IsStandardEtale F (E i) _ _ (algebraMap F (E i)).toAlgebra
        rwa [toAlgebra_algebraMap])
    exact hasEtaleFrobSquare_comp R p φF _
  have hcomponent (i : ι) :
      etaleCartierLinear R p n φF r
        (finiteDiffTrace R F (E i) r (deRhamMap (q i) r ω.val)) =
      finiteAlgebraDiffTrace R (FrobTwist R p F) (FrobTwist R p (E i)) r
        (deRhamMap (FrobTwist.map (q i)) r η) := by
    have := hsquare i
    let ζ := closedFrobMap R p A (q i) r ω
    have hi : deRhamMap (FrobTwist.map (q i)) r η =
        etaleCartier R p n (φE i) r ζ := by
      apply (invCartier_bijective_of_frobSquare R p n (φE i) r).injective
      rw [← invCartier_natural, hη, invCartier_etaleCartier]
      rfl
    let := FrobTwist.fieldOfFrobSquare R p F n φF
    let := FrobTwist.fieldOfFrobSquare R p (E i) n (φE i)
    let := FrobTwist.isSeparable_of_frobSquares R p F (E i) n n φF (φE i)
    rw [hi, finiteAlgebraDiffTrace_eq_finiteDiffTrace]
    exact (etaleCartierLinear_closed R p n φF r
      ⟨_, finiteDiffTrace_closed R F (E i) r ζ.val ζ.property⟩).trans
        (etaleCartier_finiteDiffTrace R p F (E i) n n φF (φE i) r ζ.val ζ.property)
  rw [← etaleCartierLinear_closed]
  change etaleCartierLinear R p n φF r (finiteAlgebraDiffTrace R F A r ω.val) = _
  erw [finiteAlgebraDiffTrace_eq_sum_of_equiv_pi R F A E e r,
    map_sum, finiteAlgebraDiffTrace_twist_eq_sum R p F A E e r]
  exact Finset.sum_congr rfl fun i _ ↦ hcomponent i

end FiniteTrace

section RationalCoefficient

variable (R L : Type) [CommRing R] [Field L] [Algebra R L]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

private def exponentScale : ℤ →+ ℤ where
  toFun m := m * (p : ℤ)
  map_zero' := zero_mul _
  map_add' m n := add_mul m n _

private lemma exponentScale_order (m n : ℤ) :
    exponentScale p m ≤ exponentScale p n ↔ m ≤ n :=
  mul_le_mul_iff_left₀ (show (0 : ℤ) < p by exact_mod_cast (Fact.out : p.Prime).pos)

private def exponentEmbedding : ℤ ↪o ℤ :=
  ⟨⟨exponentScale p, fun _ _ h ↦ le_antisymm
      ((exponentScale_order p _ _).mp h.le)
      ((exponentScale_order p _ _).mp h.ge)⟩, exponentScale_order p _ _⟩

private def coefficientFrobenius [CharP L p] : LaurentSeries L →+* LaurentSeries L where
  toFun f := f.map (frobenius L p)
  map_one' := HahnSeries.map_one (frobenius L p).toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero (frobenius L p).toZeroHom
  map_add' _ _ := HahnSeries.map_add (frobenius L p).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (frobenius L p).toNonUnitalRingHom

private theorem projectionRatFuncToLaurent_pow [CharP L p] (f : RatFunc L) :
    projectionRatFuncToLaurent L (f ^ p) = HahnSeries.embDomain (exponentEmbedding p)
      ((projectionRatFuncToLaurent L f).map (frobenius L p)) := by
  let h : LaurentSeries L →+* LaurentSeries L :=
    (HahnSeries.embDomainRingHom (exponentScale p) (exponentEmbedding p).injective
      (exponentScale_order p)).comp (coefficientFrobenius L p)
  have heq : (projectionRatFuncToLaurent L).comp (frobenius (RatFunc L) p) =
      h.comp (projectionRatFuncToLaurent L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change projectionRatFuncToLaurent L
        ((algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a)) ^ p) = _
      rw [← map_pow, ← Polynomial.C_pow]
      change projectionRatFuncToLaurent L (algebraMap L (RatFunc L) (a ^ p)) =
        h (projectionRatFuncToLaurent L (algebraMap L (RatFunc L) a))
      simp only [projectionRatFuncToLaurent_constant]
      change HahnSeries.C (a ^ p) =
        HahnSeries.embDomainRingHom (exponentScale p) _ _
          ((HahnSeries.C a).map (frobenius L p))
      erw [HahnSeries.map_C, HahnSeries.embDomainRingHom_C]
      rfl
    · change projectionRatFuncToLaurent L
        ((algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ p) =
          h (projectionRatFuncToLaurent L (algebraMap (Polynomial L) (RatFunc L) Polynomial.X))
      rw [map_pow, projectionRatFuncToLaurent_poly, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow]
      change _ = HahnSeries.embDomain (exponentEmbedding p)
        ((HahnSeries.single 1 (1 : L)).map (frobenius L p))
      erw [HahnSeries.map_single (frobenius L p).toZeroHom]
      rw [HahnSeries.embDomain_single]
      simp [exponentEmbedding, exponentScale]
  exact RingHom.congr_fun heq f

/-- The residue coefficient of a Frobenius power selects the last residue digit. -/
theorem projectionLaurentCoefficient_pow_mul_X
    (f : RatFunc L) (j : Fin p) :
    projectionLaurentCoefficient R L (-1)
        (f ^ p * (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ j.val) =
      if j.val = p - 1 then
        (projectionLaurentCoefficient R L (-1) f) ^ p
      else 0 := by
  let : CharP L p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (algebra_prime_eq_zero R p L)
  change (projectionRatFuncToLaurent L
    (f ^ p * (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ j.val)).coeff (-1) = _
  rw [map_mul, projectionRatFuncToLaurent_pow L p f, map_pow,
    projectionRatFuncToLaurent_poly, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow,
    HahnSeries.coeff_mul_single, mul_one]
  simp only [nsmul_eq_mul, mul_one]
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hj0 : (0 : ℤ) ≤ j.val := by omega
  have hjp : (j.val : ℤ) < p := by exact_mod_cast j.isLt
  split_ifs with hj
  · have hi : (-1 : ℤ) - j.val = exponentEmbedding p (-1) := by
      change (-1 : ℤ) - j.val = -1 * p
      omega
    rw [hi, HahnSeries.embDomain_coeff]
    rfl
  · apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    change m * (p : ℤ) = -1 - j.val at hm
    have hmneg : m ≤ -1 := by
      by_contra h
      have hpos : 0 ≤ m := by omega
      have := mul_nonneg hpos hp.le
      omega
    have hmlow : -1 ≤ m := by
      by_contra h
      have hle : m ≤ -2 := by omega
      have := mul_le_mul_of_nonneg_right hle hp.le
      omega
    have hmone : m = -1 := by omega
    subst m
    have : j.val = p - 1 := by omega
    exact hj this

end RationalCoefficient

section ResidueSpanning

variable (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
variable {B : Type} [CommRing B] [Algebra R B]
private theorem scalar_residue_induction (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B)
    [HasEtaleFrobSquare R p φ] (P : B → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (c : FrobTwist R p B) (α : Fin n → Fin p),
      P (relFrob R p B c * φ (MvPolynomial.monomial (cartierResidueExponent p α) 1)))
    (x : B) : P x := by
  classical
  obtain ⟨t, rfl⟩ := (etaleFrobeniusEquiv R p φ).surjective x
  induction t using EtaleFrobTensor.induction_on with
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | pure c g =>
    change P (relFrob R p B c * φ g)
    induction g using MvPolynomial.induction_on' with
    | add g h hg hh => simpa only [map_add, mul_add] using hadd _ _ hg hh
    | monomial d a =>
      let q : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ d i / p)
      let α : Fin n → Fin p := fun i ↦ ⟨d i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
      have hd : p • q + cartierResidueExponent p α = d := by
        ext i
        exact Nat.div_add_mod (d i) p
      have he : MvPolynomial.monomial d a =
          MvPolynomial.expand p (MvPolynomial.monomial q a) *
            MvPolynomial.monomial (cartierResidueExponent p α) 1 := by
        rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hd]
      let c' := c * FrobTwist.map φ (polynomialTwistEquiv R p (Fin n) (MvPolynomial.monomial q a))
      have hr : relFrob R p B c' =
          relFrob R p B c * φ (MvPolynomial.expand p (MvPolynomial.monomial q a)) := by
        rw [map_mul]
        rw [show relFrob R p B (FrobTwist.map φ
          (polynomialTwistEquiv R p (Fin n) (MvPolynomial.monomial q a))) =
            φ (relFrob R p (MvPolynomial (Fin n) R)
              (polynomialTwistEquiv R p (Fin n) (MvPolynomial.monomial q a))) from
                AlgHom.congr_fun (FrobTwist.relFrob_natural (p := p) φ) _]
        rw [relFrob_polynomialTwistEquiv]
      rw [he, map_mul, ← mul_assoc, ← hr]
      exact hgen c' α

end ResidueSpanning

section RationalResidue

open QcrTraceForm
attribute [local instance] polynomialCoordinates_square ratFuncCoordinates_square

variable (R L : Type) [CommRing R] [Field L] [Algebra R L]
variable (p : ℕ) [Fact p.Prime] [CharP R p]
variable (φ : MvPolynomial (Fin 2) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]
private theorem polynomialBasis_eq : projectionKaehlerBasis R L (etaleKaehlerBasis R p 2 φ) =
    etaleKaehlerBasis R p 3 (polynomialCoordinates R L 2 φ) := by
  let := polynomialCoordinates_square R p L 2 φ
  apply DFunLike.ext
  intro i
  fin_cases i <;> simp [projectionKaehlerBasis, Module.Basis.mk_apply,
    projectionKaehlerGens, etaleKaehlerBasis_apply, polynomialCoordinates,
    KaehlerDifferential.map_D] <;> rfl
private theorem rationalBasis_eq : projectionRatFuncKaehlerBasis R L (etaleKaehlerBasis R p 2 φ) =
    etaleKaehlerBasis R p 3 (ratFuncCoordinates R L 2 φ) := by
  let : Algebra.FormallyEtale (Polynomial L) (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial L))
  apply DFunLike.ext
  intro i
  simp only [projectionRatFuncKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    polynomialBasis_eq R L p φ, etaleKaehlerBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl
private theorem twistedRationalBasis_eq :
    projectionTwistedRatFuncBasis R L (etaleKaehlerBasis R p 2 φ) p =
      twistedEtaleKaehlerBasis R p 3 (ratFuncCoordinates R L 2 φ) := by
  simp only [projectionTwistedRatFuncBasis, twistedEtaleKaehlerBasis, rationalBasis_eq R L p φ]

private theorem rationalResidue_basis (f : RatFunc L) :
    projectionResidue R L (etaleKaehlerBasis R p 2 φ)
      (f • deRhamMap (ratFuncCoordinates R L 2 φ) 3 (polyFormBasis R 3 3 polyTopIdx)) =
    projectionLaurentCoefficient R L (-1) f •
      (etaleFormBasis R p 2 φ 2 pfaffianTopIdx) := by
  change projectionLaurentCoefficient R L (-1)
    (projectionRatFuncTopCoord R L (etaleKaehlerBasis R p 2 φ)
      (f • deRhamMap (ratFuncCoordinates R L 2 φ) 3 (polyFormBasis R 3 3 polyTopIdx))) •
      ((etaleKaehlerBasis R p 2 φ).exteriorPower 2 pfaffianTopIdx) = _
  rw [map_smul]
  change projectionLaurentCoefficient R L (-1)
    (f * projectionRatFuncTopCoord R L (etaleKaehlerBasis R p 2 φ)
      (deRhamMap ((IsScalarTower.toAlgHom R (Polynomial L) (RatFunc L)).comp
        (polynomialCoordinates R L 2 φ)) 3 (polyFormBasis R 3 3 polyTopIdx))) •
      ((etaleKaehlerBasis R p 2 φ).exteriorPower 2 pfaffianTopIdx) = _
  rw [deRhamMap_comp_apply, projectionRatFuncTopCoord_map_poly, etaleFormBasis_map]
  simp [etaleFormBasis, ← polynomialBasis_eq R L p φ, projectionTopCoord, Module.Basis.coord_apply]

private theorem twistedResidue_basis (c : FrobTwist R p (RatFunc L)) :
    projectionTwistedResidue R L (etaleKaehlerBasis R p 2 φ) p
      (c • deRhamMap (FrobTwist.map (ratFuncCoordinates R L 2 φ)) 3
        (polynomialTwistFormEquiv R p 3 3 (polyFormBasis R 3 3 polyTopIdx))) =
      FrobTwist.mapLinear R p (projectionLaurentCoefficient R L (-1)) c •
        deRhamMap (FrobTwist.map φ) 2
          (polynomialTwistFormEquiv R p 2 2 (polyFormBasis R 2 2 pfaffianTopIdx)) := by
  rw [twistedEtaleFormBasis_map, twistedEtaleFormBasis_map]
  rw [twistedEtaleFormBasis, ← twistedRationalBasis_eq R L p φ,
    projectionTwistedResidue_basis]
  rfl

omit [Fact p.Prime] [CharP R p] [HasEtaleFrobSquare R p φ] in
private theorem rational_monomial (α : Fin 3 → Fin p) :
    ratFuncCoordinates R L 2 φ (MvPolynomial.monomial (cartierResidueExponent p α) 1) =
      algebraMap L (RatFunc L) ((φ (MvPolynomial.X 0)) ^ (α 0).val *
        (φ (MvPolynomial.X 1)) ^ (α 1).val) *
      (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ (α 2).val := by
  simp [polynomialCoordinates, ratFuncCoordinates, MvPolynomial.aeval_monomial,
    cartierResidueExponent, Finsupp.prod_fintype, Fin.prod_univ_succ, Fin.lastCases, mul_assoc]
  rfl
omit [Fact p.Prime] [CharP R p] [HasEtaleFrobSquare R p φ] in
private theorem parameter_monomial (α : Fin 2 → Fin p) :
    φ (MvPolynomial.monomial (cartierResidueExponent p α) 1) =
      φ (MvPolynomial.X 0) ^ (α 0).val * φ (MvPolynomial.X 1) ^ (α 1).val := by
  conv_lhs => rw [MvPolynomial.aeval_unique φ]
  simp [MvPolynomial.aeval_monomial, cartierResidueExponent, Finsupp.prod_fintype,
    Fin.prod_univ_succ]

private theorem coefficient_constant_mul (a : L) (f : RatFunc L) :
    projectionLaurentCoefficient R L (-1) (algebraMap L (RatFunc L) a * f) =
      a * projectionLaurentCoefficient R L (-1) f := by
  change (projectionRatFuncToLaurent L (algebraMap L (RatFunc L) a * f)).coeff (-1) = _
  rw [map_mul, projectionRatFuncToLaurent_constant, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]
  rfl

private theorem generator_residue (f : RatFunc L) (k : R) (α : Fin 3 → Fin p) :
    projectionResidue R L (etaleKaehlerBasis R p 2 φ)
      (FrobTwist.tmul R p (RatFunc L) f k •
        deRhamMap (ratFuncCoordinates R L 2 φ) 3
          (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) •
            polyFormBasis R 3 3 polyTopIdx)) =
      if (α 2).val = p - 1 then
        FrobTwist.tmul R p L (projectionLaurentCoefficient R L (-1) f) k •
          deRhamMap φ 2 (MvPolynomial.monomial
            (cartierResidueExponent p (fun i ↦ α i.castSucc)) (1 : R) •
              polyFormBasis R 2 2 pfaffianTopIdx)
      else 0 := by
  rw [deRhamMap_smul]
  change projectionResidue R L (etaleKaehlerBasis R p 2 φ)
    (relFrob R p (RatFunc L) (FrobTwist.tmul R p (RatFunc L) f k) •
      (ratFuncCoordinates R L 2 φ (MvPolynomial.monomial (cartierResidueExponent p α) 1) •
      deRhamMap (ratFuncCoordinates R L 2 φ) 3 (polyFormBasis R 3 3 polyTopIdx))) = _
  rw [FrobTwist.relFrob_tmul, Algebra.smul_def, smul_smul,
    rationalResidue_basis, rational_monomial]
  let a := φ (MvPolynomial.X 0) ^ (α 0).val * φ (MvPolynomial.X 1) ^ (α 1).val
  have hmul : algebraMap R (RatFunc L) k * f ^ p *
      (algebraMap L (RatFunc L) a *
        (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ (α 2).val) =
      algebraMap L (RatFunc L) (algebraMap R L k * a) *
        (f ^ p * (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) ^ (α 2).val) := by
    simp only [map_mul, IsScalarTower.algebraMap_apply R L (RatFunc L)]
    ring
  rw [hmul, coefficient_constant_mul, projectionLaurentCoefficient_pow_mul_X R L p]
  split_ifs with h
  · rw [deRhamMap_smul, etaleFormBasis_map, parameter_monomial]
    change (algebraMap R L k * a * (projectionLaurentCoefficient R L (-1) f) ^ p) •
      (etaleFormBasis R p 2 φ 2 pfaffianTopIdx) =
      relFrob R p L (FrobTwist.tmul R p L (projectionLaurentCoefficient R L (-1) f) k) •
        (a • etaleFormBasis R p 2 φ 2 pfaffianTopIdx)
    rw [FrobTwist.relFrob_tmul, Algebra.smul_def, smul_smul]
    congr 1
    ring
  · simp

omit [CharP R p] [HasEtaleFrobSquare R p φ] in
private theorem top_digits (α : Fin 3 → Fin p) :
    α = cartierResidueDigit p polyTopIdx.val ↔
      (α 2).val = p - 1 ∧
        (fun i : Fin 2 ↦ α i.castSucc) = cartierResidueDigit p pfaffianTopIdx.val := by
  constructor
  · rintro rfl
    constructor
    · simp [cartierResidueDigit, polyTopIdx]
    · funext i
      apply Fin.ext
      simp [cartierResidueDigit, polyTopIdx, pfaffianTopIdx]
  · rintro ⟨hlast, hinit⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · apply Fin.ext
      simpa [cartierResidueDigit, polyTopIdx] using hlast
    · have h := congrFun hinit j
      simpa [cartierResidueDigit, polyTopIdx, pfaffianTopIdx] using h
private theorem generator_cartier_residue
    (c : FrobTwist R p (RatFunc L)) (α : Fin 3 → Fin p) :
    projectionTwistedResidue R L (etaleKaehlerBasis R p 2 φ) p
      (etaleCartierCoordinateMap R p 3 (ratFuncCoordinates R L 2 φ) 3
        (c • deRhamMap (ratFuncCoordinates R L 2 φ) 3
          (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) •
            polyFormBasis R 3 3 polyTopIdx))) =
      etaleCartierCoordinateMap R p 2 φ 2
        (projectionResidue R L (etaleKaehlerBasis R p 2 φ)
          (c • deRhamMap (ratFuncCoordinates R L 2 φ) 3
            (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) •
              polyFormBasis R 3 3 polyTopIdx))) := by
  induction c using FrobTwist.induction_on with
  | add c d hc hd => simp only [add_smul, map_add, hc, hd]
  | pure f k =>
    erw [etaleCartierCoordinateMap_pullback R p 3 (ratFuncCoordinates R L 2 φ) 3]
    rw [generator_residue]
    split_ifs with h2
    · erw [etaleCartierCoordinateMap_pullback R p 2 φ 2]
      simp only [polyCartierFrob, LinearMap.coe_mk, AddHom.coe_mk,
        polyCartier_residue_monomial, apply_ite, map_zero, smul_zero,
        twistedResidue_basis, FrobTwist.mapLinear_tmul, top_digits, h2, true_and]
      split_ifs <;> rfl
    · have hα : α ≠ cartierResidueDigit p polyTopIdx.val :=
        fun h ↦ h2 ((top_digits p α).mp h).1
      simp only [polyCartierFrob, LinearMap.coe_mk, AddHom.coe_mk,
        polyCartier_residue_monomial, ite_eq_right hα, map_zero, smul_zero]

private theorem projectionResidue_coordinateMap
    (ω : deRhamModule R (RatFunc L) 3) :
    projectionTwistedResidue R L (etaleKaehlerBasis R p 2 φ) p
      (etaleCartierCoordinateMap R p 3 (ratFuncCoordinates R L 2 φ) 3 ω) =
    etaleCartierCoordinateMap R p 2 φ 2
      (projectionResidue R L (etaleKaehlerBasis R p 2 φ) ω) := by
  classical
  let b := etaleFormBasis R p 3 (ratFuncCoordinates R L 2 φ) 3
  have hS (S : Set.powersetCard (Fin 3) 3) : S = polyTopIdx := by
    apply Subtype.ext
    exact Finset.eq_univ_of_card S.val (by simp)
  have hω : ω = b.repr ω polyTopIdx • b polyTopIdx := by
    apply b.repr.injective
    ext S
    rw [hS S]
    simp
  rw [hω]
  generalize b.repr ω polyTopIdx = f
  apply scalar_residue_induction R p 3 (ratFuncCoordinates R L 2 φ)
    (fun f ↦ projectionTwistedResidue R L (etaleKaehlerBasis R p 2 φ) p
      (etaleCartierCoordinateMap R p 3 (ratFuncCoordinates R L 2 φ) 3 (f • b polyTopIdx)) =
      etaleCartierCoordinateMap R p 2 φ 2
        (projectionResidue R L (etaleKaehlerBasis R p 2 φ) (f • b polyTopIdx)))
  · intro x y hx hy
    simp only [add_smul, map_add, hx, hy]
  · intro c α
    have h := generator_cartier_residue R L p φ c α
    have he : c • deRhamMap (ratFuncCoordinates R L 2 φ) 3
        (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) •
          polyFormBasis R 3 3 polyTopIdx) =
        (relFrob R p (RatFunc L) c *
          ratFuncCoordinates R L 2 φ (MvPolynomial.monomial (cartierResidueExponent p α) 1)) •
            b polyTopIdx := by
      rw [deRhamMap_smul, etaleFormBasis_map]
      change relFrob R p (RatFunc L) c •
        (ratFuncCoordinates R L 2 φ (MvPolynomial.monomial (cartierResidueExponent p α) 1) •
          b polyTopIdx) = _
      exact smul_smul _ _ _
    rw [he] at h
    exact h

/-- The rational top-degree residue commutes with intrinsic Cartier. -/
theorem projectionResidue_etaleCartier
    (ω : deRhamModule R (RatFunc L) 3)
    (hω : deRhamDiff R (RatFunc L) 3 ω = 0) :
    projectionTwistedResidue R L (etaleKaehlerBasis R p 2 φ) p
        (etaleCartier R p 3 (ratFuncCoordinates R L 2 φ) 3 ⟨ω, hω⟩) =
      etaleCartier R p 2 φ 2
        ⟨projectionResidue R L (etaleKaehlerBasis R p 2 φ) ω,
          etaleForm_top_closed R p 2 φ _⟩ := by
  rw [etaleCartier_eq_coefficients, etaleCartier_eq_coefficients]
  exact projectionResidue_coordinateMap R L p φ ω

end RationalResidue

end QcrCartierHrelBase

end

end

section

/-! Cartier compatibility for overlap residues and the concrete reduction bridge. -/

noncomputable section

namespace QcrCartierHrel

open HodgeComputer.CechDeRham
open QcrTraceForm QcrCartierCurveModP QcrCartierNonexactFinal
open QcrCartierSealed QcrCartierFinal QcrCartierTheorem
open QcrCartierRelationSeal QcrCartierRelationFinish QcrCartierLocal QcrCartierHrelBase
open scoped BigOperators

section Overlap

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

local notation "Kp" => GenericFieldModP p
local notation "sC" => curveToKModP p
local notation "U₀" => Family.chartOpen (parametersModP p) 0
local notation "U∞" => Family.chartOpen (parametersModP p) 1

theorem overlapResidue_cartier
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger)
    (ω : closedDeRhamSec sC (U₀ ⊓ U∞) 3) :
    twistedOverlapResidueModP p (overlapRealizedCartierModP p hgood ω) =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨overlapResidueModP p ω.val,
          etaleForm_top_closed Kp p 2 (pfaffianFrobeniusCoordinatesModP p) _⟩ := by
  let F := RatFunc (PfaffianFieldModP p)
  let A := CurveFiberModP p
  let : Module.Free F A := Module.Free.of_divisionRing F A
  let : Module.Finite F A := Algebra.FormallyUnramified.finite_of_free F A
  have : IsScalarTower Kp F A :=
    IsScalarTower.of_algebraMap_eq (R := Kp) (S := F) (A := A) (fun _ ↦ rfl)
  let φF := QcrCartierHrelBase.ratFuncCoordinates Kp (PfaffianFieldModP p) 2
    (pfaffianFrobeniusCoordinatesModP p)
  let := QcrCartierHrelBase.ratFuncCoordinates_square Kp p (PfaffianFieldModP p) 2
    (pfaffianFrobeniusCoordinatesModP p)
  let hBij := curveAffineOpen_invCartier_bijective p hgood 0 (U₀ ⊓ U∞)
    ((Family.chartOpen_isAffine _ 0).inf (Family.chartOpen_isAffine _ 1)) inf_le_left 3
  let cω := closedCartierOfBijective p sC (U₀ ⊓ U∞) 3 hBij ω
  let ωA := closedFrobMap Kp p (Sec sC (U₀ ⊓ U∞)) (genericFiberMapModP p) 3
    ⟨ω.val, ω.property⟩
  let ηA := deRhamMap (FrobTwist.map (genericFiberMapModP p)) 3 cω
  have hη : invCartier Kp p A 3 ηA =
      (deRhamFrobComplex Kp p A).mkH 3 ωA.val ωA.property := by
    rw [show ηA = deRhamMap (FrobTwist.map (genericFiberMapModP p)) 3 cω from rfl,
      ← invCartier_natural]
    exact congrArg (H_dR_local.map Kp p (Sec sC (U₀ ⊓ U∞)) (genericFiberMapModP p) 3)
      (invCartier_cartierOfBijective p 3 hBij ⟨ω.val, ω.property⟩)
  simp only [twistedOverlapResidueModP, overlapRealizedCartierModP,
    twistedOverlapDifferentialTraceModP, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, ← deRhamMap_comp_apply,
    curveFrobeniusSectionHomModP_overlapGeneric]
  rw [← finiteAlgebraDiffTrace_cartier_of_invCartier Kp p F A 3 φF 3 ωA ηA hη]
  have hωA : ωA.val = deRhamMap (genericFiberMapModP p) 3 ω.val := rfl
  simpa only [pfaffianEtaleKaehlerBasisModP_eq, φF, hωA, overlapResidueModP,
    overlapDifferentialTraceModP, LinearMap.comp_apply, LinearMap.restrictScalars_apply] using
    projectionResidue_etaleCartier Kp (PfaffianFieldModP p) p
      (pfaffianFrobeniusCoordinatesModP p) (finiteAlgebraDiffTrace Kp F A 3 ωA.val)
      (QcrCartierHrelBase.finiteAlgebraDiffTrace_closed Kp F A 3 ωA.val ωA.property)

theorem cartierTwoOpenLiftModP_residue
    (h6 : (6 : ZMod p) ≠ 0)
    (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger)
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    twistedOverlapResidueModP p (cartierTwoOpenLiftModP p h6 hgood a).θ₀inf =
      etaleCartier Kp p 2 (pfaffianFrobeniusCoordinatesModP p) 2
        ⟨overlapResidueModP p (closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
          by
            rw [← geometricTraceModP_eq_closedOverlapResidue p h6 hres hgood a]
            exact geometricTraceModP_closed p h6 hres a⟩ := by
  simpa only [cartierTwoOpenLiftModP_overlap] using overlapResidue_cartier p hgood
    ⟨(closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
      (closedTwoOpenRepresentativeModP p hgood h6 a).closedOverlap⟩

end Overlap

theorem exists_cartierMatrix_geometricRelation :
    ∃ N₂ : ℤ, N₂ ≠ 0 ∧
      ∀ (p q : ℕ) [Fact p.Prime]
        [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
        [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]
        (_hq : p = 6 * q + 1) (h6 : (6 : ZMod p) ≠ 0)
        (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger),
        ¬ (p : ℤ) ∣ N₂ →
        ∃ C : Matrix (Fin 33) (Fin 33) (GenericFieldModP p), IsUnit C.det ∧
          ∀ a : Fin 33,
            etaleCartier (GenericFieldModP p) p 2 (pfaffianFrobeniusCoordinatesModP p) 2
                ⟨geometricTraceModP p h6 hres a, geometricTraceModP_closed p h6 hres a⟩ =
              ∑ b : Fin 33, C b a • twistedOverlapResidueModP p
                (frobeniusOverlapFormMap p 3 (twoOpenRepresentativeModP p h6 b).θ₀inf) :=
  ⟨curveSmoothBadInteger, curveSmoothBadInteger_ne_zero,
    fun p q _ _ _ hq h6 hres hgood ↦
      QcrCartierRelationFinal.cartierMatrix_geometricRelation_of_trace_comparison
        p h6 q hq hres fun a hc ↦
          trace_comparison_of_overlap_cartier p h6 hres hgood a hc
            (cartierTwoOpenLiftModP p h6 hgood a)
            (cartierTwoOpenLiftModP_residue p h6 hres hgood a)⟩

theorem hasCartierReductions :
    QcrCartierNonexact.HasCartierReductions QcrSeedTraceTheorem.concreteSpreadModel := by
  obtain ⟨N₁, hN₁, htrace⟩ :=
    QcrCartierTraceEqClose.exists_geometricTraceModP_eq_traceFormModP
  obtain ⟨N₂, hN₂, hmatrix⟩ := exists_cartierMatrix_geometricRelation
  refine ⟨QcrCartierNonexactSealed.cartierGeometryBadInteger * N₁ * N₂,
    mul_ne_zero (mul_ne_zero QcrCartierNonexactSealed.cartierGeometryBadInteger_ne_zero hN₁) hN₂,
    ?_⟩
  intro p q hp hdet hq hN hΔp
  obtain ⟨_, h6, _, hres, _, het⟩ := QcrCartierNonexactSealed.cartierGeometry_good p
    (fun h ↦ hN (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h N₁) N₂))
  obtain ⟨C, hC, hrelation⟩ := hmatrix p q hq h6 hres
    (fun h ↦ hN (dvd_mul_of_dvd_right h
      (QcrCartierNonexactSealed.cartierGeometryBadInteger * N₁)))
  exact ⟨QcrCartierNonexactSealed.cartierReduction_of_geometric_relation
    QcrSeedTraceTheorem.concreteSpreadModel p h6 hres hΔp
    (htrace p h6 hres hΔp (fun h ↦ hN (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h QcrCartierNonexactSealed.cartierGeometryBadInteger) N₂)))
    C hC hrelation⟩

theorem exists_traceFormClass_ne_zero_of_nonvanishing
    (hnonzero : QcrCartierNonexact.ReducedTargetNonvanishing
      QcrSeedTraceTheorem.concreteSpreadModel) :
    ∃ a : Fin 33, QcrCartierNonexact.concreteTraceFormClass a ≠ 0 :=
  QcrCartierNonexact.exists_traceFormClass_ne_zero _ hnonzero hasCartierReductions

end QcrCartierHrel

namespace QcrCartierRelationFinish

export QcrCartierHrel (exists_cartierMatrix_geometricRelation)

end QcrCartierRelationFinish

end

end
