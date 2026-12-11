import HodgeComputer.Constructions.FermatCover.FermatFields

/-!
The integral common cover `commonCoverPolynomial`, its quotient embedding,
and injective base change along coefficient ring homomorphisms.
From `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT assistance).
-/

noncomputable section

namespace FermatCover

open ResidueCalculus

open Polynomial

section CommonCover

variable {R : Type*} [CommRing R]

/-- The common cover as a monic polynomial in X0. Its four coefficient
variables are X1, X2, y, and T, in that order. -/
def commonCoverPolynomial (alpha beta : R) : (MvPolynomial (Fin 4) R)[X] :=
  X^6 +
    (C (MvPolynomial.C alpha * MvPolynomial.X 0 *
        MvPolynomial.X 2 * MvPolynomial.X 3) * X^3 +
      C (MvPolynomial.X 0^6 + MvPolynomial.X 1^6 +
        MvPolynomial.X 2^6 + MvPolynomial.X 3^6 +
        MvPolynomial.C beta * MvPolynomial.X 0^3 * MvPolynomial.X 1 *
          MvPolynomial.X 2 * MvPolynomial.X 3))

theorem commonCoverPolynomial_monic (alpha beta : R) :
    (commonCoverPolynomial alpha beta).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

/-- Set X1=X2=0, T=1, and translate y by a sixth root of -1. -/
def commonCoverSpecialization (eta : R) : MvPolynomial (Fin 4) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, X + C eta, 1]

theorem commonCoverPolynomial_specialization (alpha beta eta : R) :
    (commonCoverPolynomial alpha beta).map (commonCoverSpecialization eta) =
      (X : (R[X])[X])^6 + C ((X + C eta)^6 + 1) := by
  simp [commonCoverPolynomial, commonCoverSpecialization]

/-- The common-cover equation is irreducible without any further
restriction on alpha and beta. In particular it is irreducible over the
entire Fermat-curve coefficient domain. -/
theorem commonCoverPolynomial_irreducible [IsDomain R] [CharZero R]
    (alpha beta eta : R) (heta : eta^6 = -1) :
    Irreducible (commonCoverPolynomial alpha beta) := by
  have heta0 : eta ≠ 0 := by
    rintro rfl
    norm_num at heta
  apply (commonCoverPolynomial_monic alpha beta).irreducible_of_irreducible_map
    (commonCoverSpecialization eta)
  rw [commonCoverPolynomial_specialization]
  apply irreducible_power_add_constant ((X + C eta)^6 + 1 : R[X])
  · simp [coeff_X_add_C_pow, heta]
  · have hc : (((X + C eta)^6 + 1 : R[X]).coeff 1) = 6 * eta^5 := by
      simp [coeff_X_add_C_pow, coeff_one, mul_comm]
    rw [hc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ heta0)
  · decide

theorem commonCoverPolynomial_map {T : Type*} [CommRing T]
    (φ : R →+* T) (alpha beta : R) :
    (commonCoverPolynomial alpha beta).map (MvPolynomial.map φ) =
      commonCoverPolynomial (φ alpha) (φ beta) := by
  simp [commonCoverPolynomial]

/-- Monicity descends common-cover domainhood from the coefficient fraction
field. No rational coefficient is evaluated at a chosen seed point. -/
theorem commonCover_adjoinRoot_isDomain [IsDomain R] [CharZero R]
    (alpha beta eta : R) (heta : eta^6 = -1) :
    IsDomain (AdjoinRoot (commonCoverPolynomial alpha beta)) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have heta' : (φ eta)^6 = -1 := by
    rw [← map_pow, heta, map_neg, map_one]
  have hmap : IsDomain (AdjoinRoot
      ((commonCoverPolynomial alpha beta).map (MvPolynomial.map φ))) := by
    rw [commonCoverPolynomial_map]
    exact AdjoinRoot.isDomain_of_prime
      (commonCoverPolynomial_irreducible (φ alpha) (φ beta) (φ eta) heta').prime
  let := hmap
  exact adjoinRoot_isDomain_of_monic_map (MvPolynomial.map φ)
    (MvPolynomial.map_injective φ hφ) _ (commonCoverPolynomial_monic alpha beta)

end CommonCover

section QuotientEmbedding

open Polynomial

section CoefficientMap

variable {R : Type*} [CommRing R]

/-- The source coefficient order is X1,X2,S,P; the target coefficient
order is X1,X2,y,T. -/
def quotientCoverCoefficientMap :
    MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 4) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 2^2 + MvPolynomial.X 3^2,
      MvPolynomial.X 2 * MvPolynomial.X 3]

theorem quotientCoverCoefficientMap_map {K : Type*} [CommRing K]
    (φ : R →+* K) :
    (MvPolynomial.map φ).comp (quotientCoverCoefficientMap (R := R)) =
      (quotientCoverCoefficientMap (R := K)).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [quotientCoverCoefficientMap]
  · intro i
    fin_cases i <;> simp [quotientCoverCoefficientMap]

end CoefficientMap

section AlgebraicallyClosed

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Square roots of S+2P and S-2P give an explicit lift of every pair of
quadratic invariants. -/
theorem quadratic_cover_surjective (S P : K) :
    ∃ y T : K, y^2 + T^2 = S ∧ y * T = P := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (S + 2*P) (show 0 < 2 by decide)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (S - 2*P) (show 0 < 2 by decide)
  refine ⟨(a+b)/2, (a-b)/2, ?_, ?_⟩
  · field_simp
    linear_combination 2*ha + 2*hb
  · field_simp
    linear_combination ha - hb

theorem quotientCoverCoefficientMap_injective_algClosed :
    Function.Injective (quotientCoverCoefficientMap (R := K)) := by
  apply polynomialMap_injective_of_dense_evaluations
    (quotientCoverCoefficientMap (R := K)) 1 one_ne_zero
  intro x _
  obtain ⟨y, t, hS, hP⟩ := quadratic_cover_surjective (x 2) (x 3)
  let e : MvPolynomial (Fin 4) K →+* K := MvPolynomial.eval ![x 0, x 1, y, t]
  have he : e.comp (quotientCoverCoefficientMap (R := K)) = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, quotientCoverCoefficientMap]
    · intro i
      fin_cases i <;> simp [e, quotientCoverCoefficientMap, hS, hP]
  exact ⟨e, fun p => RingHom.congr_fun he p⟩

end AlgebraicallyClosed

section Injectivity

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Coefficient-map injectivity holds over an arbitrary characteristic-zero
domain, including the Fermat-curve coordinate domain. -/
theorem quotientCoverCoefficientMap_injective :
    Function.Injective (quotientCoverCoefficientMap (R := R)) := by
  let K := AlgebraicClosure (FractionRing R)
  let φ : R →+* K :=
    (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hzero : quotientCoverCoefficientMap (MvPolynomial.map φ p) = 0 := by
    have hcomm := RingHom.congr_fun (quotientCoverCoefficientMap_map φ) p
    simp only [RingHom.comp_apply] at hcomm
    rw [← hcomm, hp, map_zero]
  apply MvPolynomial.map_injective φ hφ
  apply quotientCoverCoefficientMap_injective_algClosed (K := K)
  simpa only [map_zero] using hzero

end Injectivity

section Hypersurface

variable {R : Type*} [CommRing R]

/-- Exact equation compatibility with the fixed S,P ordering. -/
theorem quotientPolynomial_commonCover (alpha beta : R) :
    (quotientPolynomial alpha beta).map quotientCoverCoefficientMap =
      commonCoverPolynomial alpha beta := by
  simp [quotientPolynomial, commonCoverPolynomial, quotientCoverCoefficientMap,
    -MvPolynomial.eval₂Hom_C_eq_bind₁, map_ofNat]
  ring

private theorem adjoinRoot_map_injective_of_eq
    {C D : Type*} [CommRing C] [CommRing D]
    (φ : C →+* D) (hφ : Function.Injective φ)
    (f : Polynomial C) (hf : f.Monic) (g : Polynomial D)
    (hfg : f.map φ = g) (hdiv : g ∣ f.map φ) :
    Function.Injective (AdjoinRoot.map φ f g hdiv) := by
  subst g
  exact adjoinRoot_map_injective φ hφ f hf

/-- The exact quotient coordinate ring maps into the common cover. -/
def quotientCommonCoverMap (alpha beta : R) :
    AdjoinRoot (quotientPolynomial alpha beta) →+*
      AdjoinRoot (commonCoverPolynomial alpha beta) :=
  AdjoinRoot.map quotientCoverCoefficientMap
    (quotientPolynomial alpha beta) (commonCoverPolynomial alpha beta)
    (by rw [quotientPolynomial_commonCover])

theorem quotientCommonCoverMap_injective [IsDomain R] [CharZero R]
    (alpha beta : R) : Function.Injective (quotientCommonCoverMap alpha beta) := by
  exact adjoinRoot_map_injective_of_eq quotientCoverCoefficientMap
    quotientCoverCoefficientMap_injective _ (quotientPolynomial_monic alpha beta)
    _ (quotientPolynomial_commonCover alpha beta) _

end Hypersurface

end QuotientEmbedding

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

def commonCoverBaseChange (φ : R →+* S) (a b : R) :
    AdjoinRoot (commonCoverPolynomial a b) →+*
      AdjoinRoot (commonCoverPolynomial (φ a) (φ b)) :=
  AdjoinRoot.map (MvPolynomial.map φ) (commonCoverPolynomial a b)
    (commonCoverPolynomial (φ a) (φ b))
    (by rw [commonCoverPolynomial_map])

private theorem map_injective_of_mapped_equation
    {C D : Type*} [CommRing C] [CommRing D]
    (φ : C →+* D) (hφ : Function.Injective φ)
    (f : Polynomial C) (hf : f.Monic) (g : Polynomial D)
    (hfg : f.map φ = g) (hdiv : g ∣ f.map φ) :
    Function.Injective (AdjoinRoot.map φ f g hdiv) := by
  subst g
  exact adjoinRoot_map_injective φ hφ f hf

theorem commonCoverBaseChange_injective (φ : R →+* S)
    (hφ : Function.Injective φ) (a b : R) :
    Function.Injective (commonCoverBaseChange φ a b) := by
  exact map_injective_of_mapped_equation (MvPolynomial.map φ)
    (MvPolynomial.map_injective φ hφ) _ (commonCoverPolynomial_monic a b)
    _ (commonCoverPolynomial_map φ a b) _

@[simp] theorem commonCoverBaseChange_root (φ : R →+* S) (a b : R) :
    commonCoverBaseChange φ a b (AdjoinRoot.root (commonCoverPolynomial a b)) =
      AdjoinRoot.root (commonCoverPolynomial (φ a) (φ b)) := by
  simp [commonCoverBaseChange]

@[simp] theorem commonCoverBaseChange_parameter
    (φ : R →+* S) (a b : R) (i : Fin 4) :
    commonCoverBaseChange φ a b (AdjoinRoot.of _ (MvPolynomial.X i)) =
      AdjoinRoot.of _ (MvPolynomial.X i) := by
  simp [commonCoverBaseChange]

@[simp] theorem commonCoverBaseChange_coefficient
    (φ : R →+* S) (a b r : R) :
    commonCoverBaseChange φ a b
      (algebraMap R (AdjoinRoot (commonCoverPolynomial a b)) r) =
      algebraMap S (AdjoinRoot (commonCoverPolynomial (φ a) (φ b))) (φ r) := by
  change commonCoverBaseChange φ a b (AdjoinRoot.of _ (MvPolynomial.C r)) =
    AdjoinRoot.of _ (MvPolynomial.C (φ r))
  simp [commonCoverBaseChange]

end BaseChange

end FermatCover
end
