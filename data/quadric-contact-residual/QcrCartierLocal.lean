import Proposal.QcrCartierRelation
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
Local Cartier infrastructure for the curve relation, following §§3–5 of Astra's closure
blueprint: étale Frobenius squares, localization of intrinsic Cartier, normalized curve
charts, and realization of the existing closed two-open lift. The overlap representative
is kept definitionally equal to its prescribed realized Cartier image.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierLocal

open HodgeComputer.CechDeRham
open QcrCartierNonexactFinal QcrCartierCurveModP
open scoped TensorProduct

section FrobeniusSquares

variable (R : Type) [CommRing R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem frobTwist_isLocalizationAway
    (A : Type) [CommRing A] [Algebra R A] (a : A) :
    letI : Algebra (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) :=
      (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toAlgebra
    IsLocalization.Away (FrobTwist.includeLeft R p A a)
      (FrobTwist R p (Localization.Away a)) := by
  let : Algebra (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) :=
    (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toAlgebra
  let := FrobTwist.leftAlgebra R p A
  change IsLocalization.Away (algebraMap A (FrobTwist R p A) a) _
  exact IsLocalization.isLocalization_of_algEquiv _
    (frobeniusLocalizationEquiv R p A a).symm

private theorem etaleFrobTensor_map_isLocalization
    {P A : Type} [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A]
    (φ : P →ₐ[R] A) (a : A) :
    let ℓ := IsScalarTower.toAlgHom R A (Localization.Away a)
    let ψ := ℓ.comp φ
    letI : Algebra (EtaleFrobTensor R p φ) (EtaleFrobTensor R p ψ) :=
      (EtaleFrobTensor.map R p φ ℓ).toAlgebra
    IsLocalization.Away (etaleFrobeniusSource R p φ a)
      (EtaleFrobTensor R p ψ) := by
  let ℓ := IsScalarTower.toAlgHom R A (Localization.Away a)
  let ψ := ℓ.comp φ
  let : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  let : Algebra (FrobTwist R p P) P := (FrobTwist.relFrob R p P).toAlgebra
  let : Algebra (FrobTwist R p P) (FrobTwist R p (Localization.Away a)) :=
    (FrobTwist.map ψ).toAlgebra
  let : Algebra (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) :=
    (FrobTwist.map ℓ).toAlgebra
  have : IsScalarTower (FrobTwist R p P) (FrobTwist R p A)
      (FrobTwist R p (Localization.Away a)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ AlgHom.congr_fun (FrobTwist.map_comp ℓ φ) x
  have : IsLocalization.Away (FrobTwist.includeLeft R p A a)
      (FrobTwist R p (Localization.Away a)) :=
    frobTwist_isLocalizationAway R p A a
  let : Algebra (FrobTwist R p A) (FrobTwist R p A) := Algebra.id _
  let : Algebra (FrobTwist R p A ⊗[FrobTwist R p P] P)
      (FrobTwist R p (Localization.Away a) ⊗[FrobTwist R p P] P) :=
    (EtaleFrobTensor.map R p φ ℓ).toAlgebra
  have : IsScalarTower (FrobTwist R p A) (FrobTwist R p A ⊗[FrobTwist R p P] P)
      (FrobTwist R p (Localization.Away a) ⊗[FrobTwist R p P] P) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (EtaleFrobTensor.map_tmul R p φ ℓ x 1).symm
  have hloc := IsLocalization.tensorProduct_tensorProduct (FrobTwist R p P) P
    (Submonoid.powers (FrobTwist.includeLeft R p A a))
    (FrobTwist R p (Localization.Away a))
    (show (EtaleFrobTensor.map R p φ ℓ).comp
        (EtaleFrobTensor.includeRight R p φ) = EtaleFrobTensor.includeRight R p ψ from
      RingHom.ext (EtaleFrobTensor.map_includeRight R p φ ℓ))
  rw [Algebra.algebraMapSubmonoid_powers] at hloc
  dsimp only
  change IsLocalization (Submonoid.powers
    (algebraMap (FrobTwist R p A) (FrobTwist R p A ⊗[FrobTwist R p P] P)
      (FrobTwist.includeLeft R p A a)))
    (FrobTwist R p (Localization.Away a) ⊗[FrobTwist R p P] P)
  exact hloc

private theorem isLocalizationAway_pow {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (a : A) [IsLocalization.Away a B] (k : ℕ) (hk : 0 < k) :
    IsLocalization.Away (a ^ k) B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp (n : ℕ) : (a ^ (m + 1)) ^ n = a ^ n * a ^ (m * n) := by
    rw [← pow_mul, Nat.add_one_mul, Nat.add_comm, pow_add]
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit a).pow (m + 1)
  · obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj a z
    refine ⟨n, x * a ^ (m * n), ?_⟩
    rw [← map_pow, hp, map_mul, ← mul_assoc, map_pow, hx, ← map_mul]
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq a hxy
    refine ⟨n, ?_⟩
    rw [hp, mul_right_comm, hn, mul_right_comm]

private theorem hasEtaleFrobSquare_of_etale
    {P A : Type} [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] (φ : P →ₐ[R] A)
    (hφ : letI : Algebra P A := φ.toAlgebra; Algebra.Etale P A) :
    HasEtaleFrobSquare R p φ := by
  let : Algebra P A := φ.toAlgebra
  have : Algebra.Etale P A := hφ
  let s : Set A := {a | Algebra.IsStandardEtale P (Localization.Away a)}
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    have : M.IsMaximal := hM
    obtain ⟨a, haM, ha⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := P) M
    exact haM (hle (Ideal.subset_span ha))
  let j := etaleFrobeniusSource R p φ
  have hjs : Ideal.span (j '' s) = ⊤ := by
    rw [← Ideal.map_span, hs, Ideal.map_top]
  refine ⟨bijective_of_isLocalization_of_span_eq_top hjs
    (fun b ↦ Localization.Away b.val)
    (fun b ↦ Localization.Away (etaleFrobeniusMap R p φ b.val))
    (etaleFrobeniusMap R p φ) ?_⟩
  rintro ⟨_, a, ha, rfl⟩
  let ℓ := IsScalarTower.toAlgHom R A (Localization.Away a)
  let ψ := ℓ.comp φ
  have hψ : ψ.toAlgebra = (inferInstance : Algebra P (Localization.Away a)) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  have hsquare : HasEtaleFrobSquare R p ψ := by
    apply hasEtaleFrobSquare_standardEtale
    rw [hψ]
    exact ha
  let : Algebra (EtaleFrobTensor R p φ) (EtaleFrobTensor R p ψ) :=
    (EtaleFrobTensor.map R p φ ℓ).toAlgebra
  have := etaleFrobTensor_map_isLocalization R p φ a
  have : IsLocalization.Away (etaleFrobeniusMap R p φ (j a))
      (Localization.Away a) := by
    rw [etaleFrobeniusMap_source]
    exact isLocalizationAway_pow a p (Fact.out : p.Prime).pos
  let eB := IsLocalization.algEquiv (Submonoid.powers (j a))
    (Localization.Away (j a)) (EtaleFrobTensor R p ψ)
  let eA := IsLocalization.algEquiv (Submonoid.powers (etaleFrobeniusMap R p φ (j a)))
    (Localization.Away (etaleFrobeniusMap R p φ (j a))) (Localization.Away a)
  have he : IsLocalization.Away.map (Localization.Away (j a))
      (Localization.Away (etaleFrobeniusMap R p φ (j a))) (etaleFrobeniusMap R p φ) (j a) =
      eA.symm.toRingHom.comp ((etaleFrobeniusMap R p ψ).comp eB.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (j a))
    ext x
    simp only [RingHom.comp_apply]
    change IsLocalization.Away.map _ _ _ _ (algebraMap _ _ x) =
      eA.symm (etaleFrobeniusMap R p ψ (eB (algebraMap _ _ x)))
    rw [IsLocalization.Away.map, IsLocalization.map_eq, eB.commutes]
    change algebraMap A _ (etaleFrobeniusMap R p φ x) =
      eA.symm (etaleFrobeniusMap R p ψ (EtaleFrobTensor.map R p φ ℓ x))
    rw [etaleFrobeniusMap_natural]
    exact (eA.symm.commutes (etaleFrobeniusMap R p φ x)).symm
  rw [he]
  exact eA.symm.bijective.comp (hsquare.bijective.comp eB.bijective)

/-- Append a polynomial coordinate to the given coefficient chart. -/
private def polynomialCoordinates (L : Type) [Field L] [Algebra R L]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] L) : MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial L :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X
    (fun i ↦ Polynomial.C (φ (MvPolynomial.X i))))

variable (L : Type) [Field L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L)

private lemma polynomialCoordinates_castSucc (i : Fin d) :
    polynomialCoordinates R L d φ (MvPolynomial.X i.castSucc) =
      Polynomial.C (φ (MvPolynomial.X i)) :=
  (MvPolynomial.aeval_X _ _).trans (Fin.lastCases_castSucc i)

private lemma polynomialCoordinates_last :
    polynomialCoordinates R L d φ (MvPolynomial.X (Fin.last d)) = Polynomial.X :=
  (MvPolynomial.aeval_X _ _).trans Fin.lastCases_last

private lemma polynomialCoordinates_coefficientSquare :
    (Algebra.algHom R L (Polynomial L)).comp φ =
      (polynomialCoordinates R L d φ).comp (MvPolynomial.rename Fin.castSucc) :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X,
      polynomialCoordinates_castSucc]
    rfl

variable [HasEtaleFrobSquare R p φ]

/-- Lift the coefficient ring into the polynomial-coordinate Frobenius square. -/
private def polynomialCoefficientSection : L →+* EtaleFrobTensor R p (polynomialCoordinates R L d φ) :=
  (EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
    (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
    (polynomialCoordinates_coefficientSquare R L d φ)).comp (etaleFrobeniusEquiv R p φ).symm.toRingHom

private lemma polynomialCoefficientSection_rightInverse (a : L) :
    etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
      (polynomialCoefficientSection R p L d φ a) = Polynomial.C a := by
  change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
    (EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
      (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
      (polynomialCoordinates_coefficientSquare R L d φ) ((etaleFrobeniusEquiv R p φ).symm a)) = _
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
    rw [RingEquiv.apply_symm_apply, EtaleFrobTensor.includeRight_apply,
      etaleFrobeniusEquiv_tmul, map_one, one_mul]
  change EtaleFrobTensor.mapSquare R p φ (polynomialCoordinates R L d φ)
    (Algebra.algHom R L (Polynomial L)) (MvPolynomial.rename Fin.castSucc)
    (polynomialCoordinates_coefficientSquare R L d φ) ((etaleFrobeniusEquiv R p φ).symm (φ a)) = _
  rw [he, EtaleFrobTensor.mapSquare_includeRight]

private def polynomialSection : Polynomial L →+*
    EtaleFrobTensor R p (polynomialCoordinates R L d φ) :=
  Polynomial.eval₂RingHom (polynomialCoefficientSection R p L d φ)
    (EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ)
      (MvPolynomial.X (Fin.last d)))

private lemma polynomialSection_C (a : L) :
    polynomialSection R p L d φ (Polynomial.C a) =
      polynomialCoefficientSection R p L d φ a := Polynomial.eval₂_C _ _

private lemma polynomialSection_X :
    polynomialSection R p L d φ Polynomial.X =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ)
        (MvPolynomial.X (Fin.last d)) := Polynomial.eval₂_X _ _

private lemma polynomialSection_rightInverse (a : Polynomial L) :
    etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
      (polynomialSection R p L d φ a) = a := by
  have hs : (etaleFrobeniusMap R p (polynomialCoordinates R L d φ)).comp
      (polynomialSection R p L d φ) = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro x
      change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
        (polynomialSection R p L d φ (Polynomial.C x)) = Polynomial.C x
      rw [polynomialSection_C, polynomialCoefficientSection_rightInverse]
    · change etaleFrobeniusMap R p (polynomialCoordinates R L d φ)
        (polynomialSection R p L d φ Polynomial.X) = Polynomial.X
      rw [polynomialSection_X, EtaleFrobTensor.includeRight_apply,
        etaleFrobeniusMap_tmul, map_one, one_mul, polynomialCoordinates_last]
  exact RingHom.congr_fun hs a

private lemma polynomialSection_chart (a : MvPolynomial (Fin (d + 1)) R) :
    polynomialSection R p L d φ (polynomialCoordinates R L d φ a) =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ) a := by
  have hs : (polynomialSection R p L d φ).comp
      (polynomialCoordinates R L d φ).toRingHom =
      EtaleFrobTensor.includeRight R p (polynomialCoordinates R L d φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change polynomialSection R p L d φ
        (polynomialCoordinates R L d φ (MvPolynomial.C r)) = _
      rw [show polynomialCoordinates R L d φ (MvPolynomial.C r) =
        algebraMap R (Polynomial L) r from MvPolynomial.aeval_C _ _]
      change polynomialSection R p L d φ (Polynomial.C (algebraMap R L r)) = _
      rw [polynomialSection_C, ← φ.commutes r, polynomialCoefficientSection_chart,
        AlgHom.commutes]
      rfl
    · refine Fin.lastCases ?_ (fun j ↦ ?_)
      · change polynomialSection R p L d φ
          (polynomialCoordinates R L d φ (MvPolynomial.X (Fin.last d))) = _
        rw [polynomialCoordinates_last, polynomialSection_X]
      · change polynomialSection R p L d φ
          (polynomialCoordinates R L d φ (MvPolynomial.X j.castSucc)) = _
        rw [polynomialCoordinates_castSucc, polynomialSection_C,
          polynomialCoefficientSection_chart, MvPolynomial.rename_X]
  exact RingHom.congr_fun hs a

private theorem polynomialCoordinates_square :
    HasEtaleFrobSquare R p (polynomialCoordinates R L d φ) :=
  hasEtaleFrobSquare_of_section R p (polynomialCoordinates R L d φ)
    (polynomialSection R p L d φ) (polynomialSection_rightInverse R p L d φ)
    (polynomialSection_chart R p L d φ)

end FrobeniusSquares

section CohomologyLocalization

attribute [local irreducible] FrobTwist

private def scalarRestrictComplex {S T : Type} [CommRing S] [CommRing T]
    (σ : S →+* T) (C : KComplex T) : KComplex S :=
  letI : Algebra S T := σ.toAlgebra
  letI (i : ℤ) : Module S (C.obj i) := Module.compHom (C.obj i) σ
  letI (i : ℤ) : IsScalarTower S T (C.obj i) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  { obj := C.obj
    d := fun i ↦ (C.d i).restrictScalars S
    d_comp_d := fun i ↦ LinearMap.ext fun x ↦ C.d_d i x }

private theorem scalarRestrict_dEq_apply {S T : Type} [CommRing S] [CommRing T]
    (σ : S →+* T) (C : KComplex T) {i j : ℤ} (h : i + 1 = j) (x : C.obj i) :
    (scalarRestrictComplex σ C).dEq h x = C.dEq h x := by
  subst j; rfl

private theorem isLocalizedModuleAway_pow
    {S M N : Type} [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module S M] [Module S N] (a : S) (f : M →ₗ[S] N)
    [IsLocalizedModule (Submonoid.powers a) f] (k : ℕ) (hk : 0 < k) :
    IsLocalizedModule (Submonoid.powers (a ^ k)) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp (n : ℕ) : (a ^ (m + 1)) ^ n = a ^ (m * n) * a ^ n := by
    rw [← pow_mul, Nat.add_one_mul, pow_add]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, map_pow]
    exact ((IsLocalizedModule.map_units f ⟨a, Submonoid.mem_powers a⟩).pow (m + 1)).pow n
  · intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y
    refine ⟨⟨a ^ (m * n) • x, ⟨(a ^ (m + 1)) ^ n, n, rfl⟩⟩, ?_⟩
    change (a ^ (m + 1)) ^ n • y = f (a ^ (m * n) • x)
    rw [hp, mul_smul, show a ^ n • y = f x from hx, map_smul]
  · intro x y hxy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) hxy
    refine ⟨⟨(a ^ (m + 1)) ^ n, n, rfl⟩, ?_⟩
    change (a ^ (m + 1)) ^ n • x = (a ^ (m + 1)) ^ n • y
    rw [hp, mul_smul, mul_smul, show a ^ n • x = a ^ n • y from hn]

/-- Homology of a chain map that is a localization at degrees `n - 1, n, n + 1` is localized. -/
private theorem isLocalizedModule_KComplex_H
    {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    (s : Submonoid S) [IsLocalization s T]
    (C : KComplex S) (D : KComplex T)
    (f : KChainMap C (scalarRestrictComplex (algebraMap S T) D))
    (n : ℤ)
    [IsLocalizedModule s (f.f (n - 1))]
    [IsLocalizedModule s (f.f n)]
    [IsLocalizedModule s (f.f (n + 1))]
    [Module S (D.H n)] [IsScalarTower S T (D.H n)]
    (hmap : C.H n →ₗ[S] D.H n)
    (hhmap : ∀ (x : C.obj n) (hx : C.d n x = 0),
      hmap (C.mkH n x hx) = D.mkH n (f.f n x) (by
        change (scalarRestrictComplex (algebraMap S T) D).d n (f.f n x) = 0
        rw [f.comm_apply, hx, map_zero])) :
    IsLocalizedModule s hmap := by
  let (i : ℤ) : Module S (D.obj i) := Module.compHom _ (algebraMap S T)
  have hfd (z : C.obj n) (hz : C.d n z = 0) : D.d n (f.f n z) = 0 := by
    change (scalarRestrictComplex (algebraMap S T) D).d n (f.f n z) = 0
    rw [f.comm_apply, hz, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hu := (IsLocalization.map_units T a).map (Algebra.lsmul S S (D.H n))
    rw [(Algebra.lsmul S S (D.H n)).commutes] at hu
    exact hu
  · refine fun y ↦ Submodule.Quotient.induction_on _ y fun ⟨η, hη⟩ ↦ ?_
    obtain ⟨⟨x, a⟩, hx⟩ := IsLocalizedModule.surj s (f.f n) η
    have hz : f.f (n + 1) (C.d n x) = f.f (n + 1) 0 := by
      rw [map_zero, ← f.comm_apply, ← show (a : S) • η = f.f n x from hx]
      change D.d n (algebraMap S T a • η) = 0
      rw [map_smul, hη, smul_zero]
    obtain ⟨b, hb⟩ := IsLocalizedModule.exists_of_eq (S := s) hz
    have hcycle : C.d n ((b : S) • x) = 0 := by
      rw [map_smul, show (b : S) • C.d n x = (b : S) • 0 from hb, smul_zero]
    refine ⟨⟨C.mkH n ((b : S) • x) hcycle, b * a⟩, ?_⟩
    rw [hhmap]
    change ((b * a : s) : S) • D.mkH n η hη = D.mkH n (f.f n ((b : S) • x)) _
    rw [← algebraMap_smul T ((b * a : s) : S)]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change ((b * a : s) : S) • η = f.f n ((b : S) • x)
    rw [Submonoid.coe_mul, mul_smul, show (a : S) • η = f.f n x from hx, map_smul]
    rfl
  · refine fun {x y} ↦ Submodule.Quotient.induction_on _ x fun ⟨x, hx⟩ ↦
      Submodule.Quotient.induction_on _ y fun ⟨y, hy⟩ hxy ↦ ?_
    have hmem : f.f n (x - y) ∈ D.boundaries n := by
      rw [map_sub]
      exact (D.mkH_eq_mkH_iff n (f.f n x) (f.f n y) (hfd x hx) (hfd y hy)).mp
        ((hhmap x hx).symm.trans (hxy.trans (hhmap y hy)))
    obtain ⟨η, hη⟩ := (D.mem_boundaries_iff n _).mp hmem
    obtain ⟨⟨z, a⟩, hz⟩ := IsLocalizedModule.surj s (f.f (n - 1)) η
    have he : f.f n ((a : S) • (x - y) - C.dEq (sub_add_cancel n 1) z) = f.f n 0 := by
      rw [map_zero, map_sub, map_smul, ← f.comm_dEq,
        ← show (a : S) • η = f.f (n - 1) z from hz, scalarRestrict_dEq_apply]
      change algebraMap S T a • (show D.obj n from f.f n (x - y)) -
        D.dEq (sub_add_cancel n 1) (algebraMap S T a • η) = 0
      rw [map_smul, hη, sub_self]
    obtain ⟨b, hb⟩ := IsLocalizedModule.exists_of_eq (S := s) he
    refine ⟨b * a, (C.mkH_eq_mkH_iff n _ _ _ _).mpr ?_⟩
    rw [← smul_sub]
    refine ⟨(b : S) • z, ?_⟩
    rw [map_smul, Submonoid.coe_mul, mul_smul]
    have hb' : (b : S) • ((a : S) • (x - y) - C.dEq (sub_add_cancel n 1) z) = 0 :=
      (show _ = (b : S) • (0 : C.obj n) from hb).trans (smul_zero _)
    rw [smul_sub, sub_eq_zero] at hb'
    exact hb'.symm

private def frobeniusLocalizationChainMap
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) :
    KChainMap (deRhamFrobComplex R p A)
      (scalarRestrictComplex
        (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
        (deRhamFrobComplex R p (Localization.Away a))) where
  f i :=
    { toFun := deRhamFrobMapInt R p A (IsScalarTower.toAlgHom R A (Localization.Away a)) i
      map_add' := map_add _
      map_smul' := fun c x ↦ (deRhamFrobMapInt R p A
        (IsScalarTower.toAlgHom R A (Localization.Away a)) i).map_smulₛₗ c x }
  comm i := LinearMap.ext fun x ↦ deRhamFrobMapInt_diff R p A
    (IsScalarTower.toAlgHom R A (Localization.Away a)) i x

private theorem frobeniusLocalizationForms_isLocalizedModule
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (r : ℕ) :
    IsLocalizedModule (Submonoid.powers (FrobTwist.includeLeft R p A a))
      ((frobeniusLocalizationChainMap R p A a).f (Int.ofNat r)) := by
  let ℓ := IsScalarTower.toAlgHom R A (Localization.Away a)
  let : Algebra (FrobTwist R p A) A := (FrobTwist.relFrob R p A).toAlgebra
  let : Module (FrobTwist R p A) (deRhamModule R A r) := deRhamFrobModule R p A r
  let : Module (FrobTwist R p A) (deRhamModule R (Localization.Away a) r) :=
    Module.compHom (deRhamModule R (Localization.Away a) r) (FrobTwist.map ℓ).toRingHom
  let : SMul (FrobTwist R p A) (deRhamModule R A r) :=
    (deRhamFrobModule R p A r).toSMul
  let : SMul (FrobTwist R p A) (deRhamModule R (Localization.Away a) r) :=
    (Module.compHom (deRhamModule R (Localization.Away a) r) (FrobTwist.map ℓ).toRingHom).toSMul
  have : IsScalarTower (FrobTwist R p A) A (deRhamModule R A r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (FrobTwist R p A) A (deRhamModule R (Localization.Away a) r) := by
    apply IsScalarTower.of_algebraMap_smul
    intro c ω
    apply Subtype.ext
    change algebraMap A (Localization.Away a) (FrobTwist.relFrob R p A c) • ω.val =
      FrobTwist.relFrob R p (Localization.Away a) (FrobTwist.map ℓ c) • ω
    exact congrArg (fun x : Localization.Away a ↦ x • ω.val)
      (AlgHom.congr_fun (FrobTwist.relFrob_natural ℓ) c).symm
  have := isLocalizedModule_deRhamModule R A (Localization.Away a) (Submonoid.powers a) r
  have := isLocalizedModuleAway_pow a (deRhamMapA R A (Localization.Away a) r) p
    (Fact.out : p.Prime).pos
  have : IsLocalizedModule
      (Submonoid.powers (algebraMap (FrobTwist R p A) A (FrobTwist.includeLeft R p A a)))
      (deRhamMapA R A (Localization.Away a) r) := by
    have he : algebraMap (FrobTwist R p A) A (FrobTwist.includeLeft R p A a) = a ^ p := by
      change FrobTwist.relFrob R p A (FrobTwist.tmul R p A a 1) = a ^ p
      rw [FrobTwist.relFrob_tmul, one_smul]
    rw [he]
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers (FrobTwist.includeLeft R p A a)
    (deRhamMapA R A (Localization.Away a) r)

private theorem frobeniusLocalizationChainMap_isLocalizedModule
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (i : ℤ) :
    IsLocalizedModule (Submonoid.powers (FrobTwist.includeLeft R p A a))
      ((frobeniusLocalizationChainMap R p A a).f i) := by
  cases i with
  | ofNat r => exact frobeniusLocalizationForms_isLocalizedModule R p A a r
  | negSucc r =>
    have : Subsingleton ((deRhamFrobComplex R p A).obj (Int.negSucc r)) :=
      inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton ((scalarRestrictComplex
        (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
        (deRhamFrobComplex R p (Localization.Away a))).obj (Int.negSucc r)) :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩,
      fun {_ _} _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
    convert (isUnit_one : IsUnit (1 : Module.End (FrobTwist R p A)
      ((scalarRestrictComplex
        (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
        (deRhamFrobComplex R p (Localization.Away a))).obj (Int.negSucc r)))) using 1
    exact Subsingleton.elim _ _

private def frobeniusLocalizationHMap
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (r : ℕ) :
    letI : Module (FrobTwist R p A) (H_dR_local (p := p) R (Localization.Away a) r) :=
      Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
    H_dR_local (p := p) R A r →ₗ[FrobTwist R p A]
      H_dR_local (p := p) R (Localization.Away a) r :=
  letI : Module (FrobTwist R p A) (H_dR_local (p := p) R (Localization.Away a) r) :=
    Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
  { toFun := H_dR_local.map R p A (IsScalarTower.toAlgHom R A (Localization.Away a)) r
    map_add' := map_add _
    map_smul' := fun c x ↦ (H_dR_local.map R p A
      (IsScalarTower.toAlgHom R A (Localization.Away a)) r).map_smulₛₗ c x }

private theorem frobeniusLocalizationHMap_isLocalizedModule
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (r : ℕ) :
    letI : Module (FrobTwist R p A) (H_dR_local (p := p) R (Localization.Away a) r) :=
      Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
    IsLocalizedModule (Submonoid.powers (FrobTwist.includeLeft R p A a))
      (frobeniusLocalizationHMap R p A a r) := by
  let σ := (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
  let : Algebra (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) := σ.toAlgebra
  have : IsLocalization (Submonoid.powers (FrobTwist.includeLeft R p A a))
      (FrobTwist R p (Localization.Away a)) :=
    frobTwist_isLocalizationAway R p A a
  let : Module (FrobTwist R p A) (H_dR_local (p := p) R (Localization.Away a) r) :=
    Module.compHom _ σ
  have : IsScalarTower (FrobTwist R p A) (FrobTwist R p (Localization.Away a))
      (H_dR_local (p := p) R (Localization.Away a) r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have (i : ℤ) := frobeniusLocalizationChainMap_isLocalizedModule R p A a i
  exact isLocalizedModule_KComplex_H
    (Submonoid.powers (FrobTwist.includeLeft R p A a))
    (deRhamFrobComplex R p A) (deRhamFrobComplex R p (Localization.Away a))
    (frobeniusLocalizationChainMap R p A a) (Int.ofNat r)
    (frobeniusLocalizationHMap R p A a r) (fun _ _ ↦ rfl)

private def frobeniusLocalizationSourceMap
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (r : ℕ) :
    letI : Module (FrobTwist R p A) (deRhamModule R (FrobTwist R p (Localization.Away a)) r) :=
      Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
    deRhamModule R (FrobTwist R p A) r →ₗ[FrobTwist R p A]
      deRhamModule R (FrobTwist R p (Localization.Away a)) r :=
  letI : Module (FrobTwist R p A) (deRhamModule R (FrobTwist R p (Localization.Away a)) r) :=
    Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
  { toFun := deRhamMap (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))) r
    map_add' := map_add _
    map_smul' := deRhamMap_smul
      (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))) r }

private theorem frobeniusLocalizationSourceMap_isLocalizedModule
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A] (a : A) (r : ℕ) :
    letI : Module (FrobTwist R p A) (deRhamModule R (FrobTwist R p (Localization.Away a)) r) :=
      Module.compHom _ (FrobTwist.map (IsScalarTower.toAlgHom R A (Localization.Away a))).toRingHom
    IsLocalizedModule (Submonoid.powers (FrobTwist.includeLeft R p A a))
      (frobeniusLocalizationSourceMap R p A a r) := by
  let ℓ := IsScalarTower.toAlgHom R A (Localization.Away a)
  let : Algebra (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) :=
    (FrobTwist.map ℓ).toAlgebra
  have : IsScalarTower R (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((FrobTwist.map ℓ).commutes c).symm
  let : Module (FrobTwist R p A) (deRhamModule R (FrobTwist R p (Localization.Away a)) r) :=
    Module.compHom _ (FrobTwist.map ℓ).toRingHom
  let : SMul (FrobTwist R p A) (deRhamModule R (FrobTwist R p (Localization.Away a)) r) :=
    (Module.compHom (deRhamModule R (FrobTwist R p (Localization.Away a)) r)
      (FrobTwist.map ℓ).toRingHom).toSMul
  have : IsLocalization.Away (FrobTwist.includeLeft R p A a)
      (FrobTwist R p (Localization.Away a)) :=
    frobTwist_isLocalizationAway R p A a
  have h := isLocalizedModule_deRhamModule R (FrobTwist R p A)
    (FrobTwist R p (Localization.Away a))
    (Submonoid.powers (FrobTwist.includeLeft R p A a)) r
  have he : deRhamMapA R (FrobTwist R p A) (FrobTwist R p (Localization.Away a)) r =
      frobeniusLocalizationSourceMap R p A a r := LinearMap.ext fun _ ↦ rfl
  rw [he] at h
  exact h

private theorem invCartier_bijective_of_localizationCover
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (A : Type) [CommRing A] [Algebra R A]
    (s : Set A) (hs : Ideal.span s = ⊤) (r : ℕ)
    (h : ∀ a : s, Function.Bijective (invCartier R p (Localization.Away a.val) r)) :
    Function.Bijective (invCartier R p A r) := by
  let j := FrobTwist.includeLeft R p A
  let sj : Set (FrobTwist R p A) := j '' s
  have hsj : Ideal.span sj = ⊤ := by
    rw [← Ideal.map_span, hs, Ideal.map_top]
  let pre (b : sj) : s := ⟨b.property.choose, b.property.choose_spec.1⟩
  have hpre (b : sj) : j (pre b).val = b.val := b.property.choose_spec.2
  let Src (b : sj) := deRhamModule R (FrobTwist R p (Localization.Away (pre b).val)) r
  let Tgt (b : sj) := H_dR_local (p := p) R (Localization.Away (pre b).val) r
  let ℓ (b : sj) := IsScalarTower.toAlgHom R A (Localization.Away (pre b).val)
  let (b : sj) : Module (FrobTwist R p A) (Src b) :=
    Module.compHom (Src b) (FrobTwist.map (ℓ b)).toRingHom
  let (b : sj) : SMul (FrobTwist R p A) (Src b) :=
    (Module.compHom (Src b) (FrobTwist.map (ℓ b)).toRingHom).toSMul
  let (b : sj) : Module (FrobTwist R p A) (Tgt b) :=
    Module.compHom (Tgt b) (FrobTwist.map (ℓ b)).toRingHom
  let (b : sj) : SMul (FrobTwist R p A) (Tgt b) :=
    (Module.compHom (Tgt b) (FrobTwist.map (ℓ b)).toRingHom).toSMul
  let fSrc (b : sj) : deRhamModule R (FrobTwist R p A) r →ₗ[FrobTwist R p A] Src b :=
    frobeniusLocalizationSourceMap R p A (pre b).val r
  let fH (b : sj) : H_dR_local (p := p) R A r →ₗ[FrobTwist R p A] Tgt b :=
    frobeniusLocalizationHMap R p A (pre b).val r
  have (b : sj) : IsLocalizedModule (Submonoid.powers b.val) (fSrc b) :=
    hpre b ▸ frobeniusLocalizationSourceMap_isLocalizedModule R p A (pre b).val r
  have (b : sj) : IsLocalizedModule (Submonoid.powers b.val) (fH b) :=
    hpre b ▸ frobeniusLocalizationHMap_isLocalizedModule R p A (pre b).val r
  apply bijective_of_isLocalized_span sj hsj Src fSrc Tgt fH (invCartier R p A r)
  intro b
  let C : Src b →ₗ[FrobTwist R p A] Tgt b :=
    { toFun := invCartier R p (Localization.Away (pre b).val) r
      map_add' := map_add _
      map_smul' := fun c x ↦ (invCartier R p (Localization.Away (pre b).val) r).map_smul
        (FrobTwist.map (ℓ b) c) x }
  have he : IsLocalizedModule.map (Submonoid.powers b.val) (fSrc b) (fH b)
      (invCartier R p A r) = C :=
    IsLocalizedModule.linearMap_ext (Submonoid.powers b.val) (fSrc b) (fH b) <|
      LinearMap.ext fun x ↦ by
        rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]
        exact invCartier_natural R p A (ℓ b) r x
  rw [he]
  exact h (pre b)

end CohomologyLocalization

section NormalizedCurveCharts

open QcrCurveIncidence QcrCurveSmooth QcrPfaffianSeed MvPolynomial

attribute [local irreducible] familyB familyQ

variable {L : Type} [Field L]

private def normalizedCurvePivot (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) :
    Family.AffineRing t a :=
  Family.quotient t a (familyB t 0 (![1, 2] r))

private def normalizedCurveCoordinate
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    MvPolynomial (Fin 1) L →ₐ[L]
      Localization.Away (normalizedCurveMinor t a r v) :=
  MvPolynomial.aeval (fun _ ↦
    algebraMap (Family.AffineRing t a)
      (Localization.Away (normalizedCurveMinor t a r v))
      (Family.quotient t a (MvPolynomial.X v)))

private theorem selectedRow_relation
    {E : Type} [CommRing E] (M D : Matrix (Fin 5) (Fin 5) E)
    (r : Fin 2) (hM : IsUnit M.det)
    (hrow : ∀ k : Fin 3, M (Fin.castAdd 2 k) = D (j4EvenRows r k))
    (c : Fin 5 → E) (h0 : c 0 = 0) (hj : c (![1, 2] r) = 0)
    (hc : ∀ u, ∑ i, c i * D i u = 0) :
    ∀ k : Fin 3, c (j4EvenRows r k) = 0 := by
  have he : Matrix.vecMul ![c (j4EvenRows r 0), c (j4EvenRows r 1), c (j4EvenRows r 2), 0, 0] M =
      Matrix.vecMul 0 M := by
    rw [Matrix.zero_vecMul]
    funext u
    have hcu := hc u
    rw [Fin.sum_univ_five] at hcu
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five, Pi.zero_apply]
    revert hrow hj
    refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i)) r
    · intro hrow hj
      have hrow0 : M 0 u = D 2 u := congrFun (hrow 0) u
      have hrow1 : M 1 u = D 3 u := congrFun (hrow 1) u
      have hrow2 : M 2 u = D 4 u := congrFun (hrow 2) u
      change c 1 = 0 at hj
      rw [h0, hj, zero_mul, zero_mul, zero_add, zero_add] at hcu
      change c 2 * M 0 u + c 3 * M 1 u + c 4 * M 2 u + 0 * M 3 u + 0 * M 4 u = 0
      rw [hrow0, hrow1, hrow2, zero_mul, zero_mul, add_zero, add_zero]
      exact hcu
    · intro hrow hj
      have hrow0 : M 0 u = D 1 u := congrFun (hrow 0) u
      have hrow1 : M 1 u = D 3 u := congrFun (hrow 1) u
      have hrow2 : M 2 u = D 4 u := congrFun (hrow 2) u
      change c 2 = 0 at hj
      rw [h0, hj, zero_mul, zero_mul, zero_add, add_zero] at hcu
      change c 1 * M 0 u + c 3 * M 1 u + c 4 * M 2 u + 0 * M 3 u + 0 * M 4 u = 0
      rw [hrow0, hrow1, hrow2, zero_mul, zero_mul, add_zero, add_zero]
      exact hcu
  have hz := Matrix.vecMul_injective_of_isUnit (M.isUnit_iff_isUnit_det.mpr hM) he
  refine Fin.cases (congrFun hz 0)
    (Fin.cases (congrFun hz 1) (Fin.cases (congrFun hz 2) (fun i ↦ Fin.elim0 i)))

private lemma deriv_triple_first {S E : Type} [CommRing S] [CommRing E]
    (q : S →+* E) (d : S →+ E)
    (hmul : ∀ f g, d (f * g) = q f * d g + q g * d f)
    {a b c x y z : S}
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) (hy : q y = 0) (hz : q z = 0) :
    d (a * x - b * y + c * z) = q x * d a := by
  rw [map_add, map_sub, hmul, hmul, hmul, ha, hb, hc, hy, hz,
    zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero, sub_zero, add_zero]

private lemma deriv_triple_second {S E : Type} [CommRing S] [CommRing E]
    (q : S →+* E) (d : S →+ E)
    (hmul : ∀ f g, d (f * g) = q f * d g + q g * d f)
    {a b c x y z : S}
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) (hx : q x = 0) (hz : q z = 0) :
    d (-(a * x - b * y + c * z)) = q y * d b := by
  rw [map_neg, map_add, map_sub, hmul, hmul, hmul, ha, hb, hc, hx, hz,
    zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero,
    zero_sub, zero_add, neg_neg]

private theorem one_eq_zero_of_isUnit_det_two_prop_rows {E : Type} [CommRing E]
    (M : Matrix (Fin 5) (Fin 5) E) (hM : IsUnit M.det)
    (c₀ c₁ : E) (z : Fin 5 → E)
    (h0 : ∀ u, M 0 u = c₀ * z u) (h1 : ∀ u, M 1 u = c₁ * z u) :
    (1 : E) = 0 := by
  have hrel (cs : Fin 5 → E) (hc : ∀ u, ∑ i, cs i * M i u = 0) : cs = 0 :=
    Matrix.vecMul_injective_of_isUnit (M.isUnit_iff_isUnit_det.mpr hM)
      ((funext hc).trans (Matrix.zero_vecMul M).symm)
  have hc : (![c₁, -c₀, 0, 0, 0] : Fin 5 → E) = 0 := hrel _ fun u ↦ by
    rw [Fin.sum_univ_five]
    change c₁ * M 0 u + -c₀ * M 1 u + 0 * M 2 u + 0 * M 3 u + 0 * M 4 u = 0
    rw [h0, h1, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, neg_mul,
      mul_left_comm c₁ c₀ (z u), add_neg_cancel]
  have hc0 : c₀ = 0 := neg_eq_zero.mp (congrFun hc 1)
  have hone : (![1, 0, 0, 0, 0] : Fin 5 → E) = 0 := hrel _ fun u ↦ by
    rw [Fin.sum_univ_five]
    change 1 * M 0 u + 0 * M 1 u + 0 * M 2 u + 0 * M 3 u + 0 * M 4 u = 0
    rw [h0, hc0, zero_mul, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul,
      add_zero, add_zero, add_zero, add_zero]
  exact congrFun hone 0

private theorem pfaffianDerivative_twoRows
    {S E : Type} [CommRing S] [CommRing E] (q : S →+* E) (d : Fin 5 → S →+ E)
    (hmul : ∀ u f g, d u (f * g) = q f * d u g + q g * d u f)
    (B : Matrix (Fin 5) (Fin 5) S) (hs : ∀ i j, B j i = -B i j) (r : Fin 2)
    (hpiv : q (B 0 (![1, 2] r)) = 0)
    (h0 : ∀ k : Fin 3, q (B 0 (j4EvenRows r k)) = 0)
    (hj : ∀ k : Fin 3, q (B (![1, 2] r) (j4EvenRows r k)) = 0) :
    ∃ c₀ c₁ : E,
      (∀ u, d u (pf5 B (j4EvenRows r 0)) = c₀ * d u (B 0 (![1, 2] r))) ∧
      (∀ u, d u (pf5 B (j4EvenRows r 1)) = c₁ * d u (B 0 (![1, 2] r))) := by
  revert hpiv h0 hj
  refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i)) r
  · intro hpiv h0 hj
    have h00 : q (B 0 2) = 0 := h0 0
    have h01 : q (B 0 3) = 0 := h0 1
    have h02 : q (B 0 4) = 0 := h0 2
    have hj0 : q (B 1 2) = 0 := hj 0
    have hj1 : q (B 1 3) = 0 := hj 1
    have hj2 : q (B 1 4) = 0 := hj 2
    change q (B 0 1) = 0 at hpiv
    refine ⟨q (B 3 4), -q (B 2 4),
      fun u ↦ deriv_triple_first q (d u) (hmul u) hpiv h01 h02 hj2 hj1,
      fun u ↦ ?_⟩
    change d u (-(B 0 1 * B 2 4 - B 0 2 * B 1 4 + B 0 4 * B 1 2)) = -q (B 2 4) * d u (B 0 1)
    rw [map_neg, deriv_triple_first q (d u) (hmul u) hpiv h00 h02 hj2 hj0, neg_mul]
  · intro hpiv h0 hj
    have h00 : q (B 0 1) = 0 := h0 0
    have h01 : q (B 0 3) = 0 := h0 1
    have h02 : q (B 0 4) = 0 := h0 2
    have hj0 : q (B 2 1) = 0 := hj 0
    have hj1 : q (B 2 3) = 0 := hj 1
    have hj2 : q (B 2 4) = 0 := hj 2
    change q (B 0 2) = 0 at hpiv
    have h12 : q (B 1 2) = 0 := by rw [hs, map_neg, hj0, neg_zero]
    refine ⟨-q (B 3 4), q (B 1 4), fun u ↦ ?_,
      fun u ↦ deriv_triple_second q (d u) (hmul u) h00 hpiv h02 hj2 h12⟩
    change d u (-(B 0 2 * B 3 4 - B 0 3 * B 2 4 + B 0 4 * B 2 3)) = -q (B 3 4) * d u (B 0 2)
    rw [map_neg, deriv_triple_first q (d u) (hmul u) hpiv h01 h02 hj2 hj1, neg_mul]

private theorem pfaffian_zeroPivot_one_eq_zero
    {E : Type} [CommRing E] (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6)
    (q : MvPolynomial (Fin 6) L →+* E)
    (hpf : ∀ i, q (familyPf t i) = 0)
    (hpiv : q (familyB t 0 (![1, 2] r)) = 0)
    (hM : IsUnit (Matrix.of fun i u : Fin 5 ↦
      q (pderiv (v.succAbove u) (normalizedCurveEquations t a r i))).det) :
    (1 : E) = 0 := by
  let M : Matrix (Fin 5) (Fin 5) E := fun i u ↦
    q (pderiv (v.succAbove u) (normalizedCurveEquations t a r i))
  let D : Matrix (Fin 5) (Fin 5) E := fun i u ↦
    q (pderiv (v.succAbove u) (familyPf t i))
  have hrow : ∀ k : Fin 3, M (Fin.castAdd 2 k) = D (j4EvenRows r k) :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)))
  have hsyz (i : Fin 5) (u : Fin 5) : ∑ k, q (familyB t i k) * D k u = 0 := by
    have hz := congrArg (fun f ↦ q (pderiv (v.succAbove u) f)) (familyPf_syzygy t i)
    simpa only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hpf,
      zero_mul, add_zero, map_zero] using hz
  have h0 : ∀ k : Fin 3, q (familyB t 0 (j4EvenRows r k)) = 0 :=
    selectedRow_relation M D r hM hrow (fun i ↦ q (familyB t 0 i))
      (by rw [familyB_diag, map_zero]) hpiv (hsyz 0)
  have hj : ∀ k : Fin 3, q (familyB t (![1, 2] r) (j4EvenRows r k)) = 0 :=
    selectedRow_relation M D r hM hrow (fun i ↦ q (familyB t (![1, 2] r) i))
      (by rw [familyB_skew, map_neg, hpiv, neg_zero])
      (by rw [familyB_diag, map_zero]) (hsyz _)
  let du (u : Fin 5) : MvPolynomial (Fin 6) L →+ E :=
    q.toAddMonoidHom.comp (pderiv (v.succAbove u)).toAddMonoidHom
  have hmul (u : Fin 5) (f g : MvPolynomial (Fin 6) L) :
      du u (f * g) = q f * du u g + q g * du u f := by
    change q (pderiv (v.succAbove u) (f * g)) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    rfl
  obtain ⟨c₀, c₁, hr0, hr1⟩ := pfaffianDerivative_twoRows q du hmul (familyB t)
    (familyB_skew t) r hpiv h0 hj
  exact one_eq_zero_of_isUnit_det_two_prop_rows M hM c₀ c₁
    (fun u ↦ du u (familyB t 0 (![1, 2] r))) hr0 hr1

private theorem normalizedCurvePivot_isUnit
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    IsUnit (algebraMap (Family.AffineRing t a)
      (Localization.Away (normalizedCurveMinor t a r v))
      (normalizedCurvePivot t a r)) := by
  let A := Family.AffineRing t a
  let B := Localization.Away (normalizedCurveMinor t a r v)
  let u := algebraMap A B (normalizedCurvePivot t a r)
  let I : Ideal B := Ideal.span {u}
  let q : MvPolynomial (Fin 6) L →+* B ⧸ I :=
    (Ideal.Quotient.mk I).comp ((algebraMap A B).comp (Family.quotient t a).toRingHom)
  have hpf (i : Fin 5) : q (familyPf t i) = 0 := by
    change Ideal.Quotient.mk I (algebraMap A B (Family.quotient t a (familyPf t i))) = 0
    have hi : Family.quotient t a (familyPf t i) = 0 := Family.quotient_curve t a _
      (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    rw [hi, map_zero, map_zero]
  have hpiv : q (familyB t 0 (![1, 2] r)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u))
  have hM : IsUnit (Matrix.of fun i j : Fin 5 ↦
      q (pderiv (v.succAbove j) (normalizedCurveEquations t a r i))).det := by
    have he : (Matrix.of fun i j : Fin 5 ↦
        q (pderiv (v.succAbove j) (normalizedCurveEquations t a r i))) =
        (Ideal.Quotient.mk I).mapMatrix ((algebraMap A B).mapMatrix
          ((normalizedCurveJacobian t a r).submatrix id v.succAbove)) := rfl
    rw [he, ← RingHom.map_det, ← RingHom.map_det]
    exact (IsLocalization.Away.algebraMap_isUnit (normalizedCurveMinor t a r v)).map
      (Ideal.Quotient.mk I)
  exact Ideal.span_singleton_eq_top.mp
    (Ideal.Quotient.zero_eq_one_iff.mp (pfaffian_zeroPivot_one_eq_zero t a r v q hpf hpiv hM).symm)

private def splitVarTo (v : Fin 6) :
    MvPolynomial (Fin 6) L →ₐ[L]
      MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L) :=
  aeval fun u : Fin 6 ↦
    if h : u = v then C (X 0)
    else X (Fin.exists_succAbove_eq h).choose

private def splitVarInv (v : Fin 6) :
    MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L) →ₐ[L]
      MvPolynomial (Fin 6) L where
  toRingHom :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (C : L →+* MvPolynomial (Fin 6) L)
        (fun _ : Fin 1 ↦ X v))
      (fun j : Fin 5 ↦ X (v.succAbove j))
  commutes' r := by
    change MvPolynomial.eval₂Hom _ _ (C (C r)) = C r
    rw [eval₂Hom_C, eval₂Hom_C]

private theorem splitVarTo_X_self (v : Fin 6) :
    splitVarTo (L := L) v (X v) = C (X 0) :=
  (aeval_X _ v).trans (dite_eq_left rfl)

private theorem splitVarTo_X_succAbove (v : Fin 6) (j : Fin 5) :
    splitVarTo (L := L) v (X (v.succAbove j)) = X j := by
  have hne : v.succAbove j ≠ v := Fin.succAbove_ne v j
  exact (aeval_X _ _).trans <| (dite_eq_right hne).trans <|
    congrArg X (Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec)

private theorem splitVarInv_C_X0 (v : Fin 6) :
    splitVarInv (L := L) v (C (X 0)) = X v :=
  (eval₂Hom_C _ _ _).trans (eval₂Hom_X' _ _ 0)

private theorem splitVarInv_X (v : Fin 6) (j : Fin 5) :
    splitVarInv (L := L) v (X j) = X (v.succAbove j) :=
  eval₂Hom_X' _ _ j

private theorem splitVarTo_C (v : Fin 6) (r : L) :
    splitVarTo (L := L) v (C r) = C (C r) :=
  aeval_C _ r

private theorem splitVarInv_CC (v : Fin 6) (r : L) :
    splitVarInv (L := L) v (C (C r)) = C r :=
  (eval₂Hom_C _ _ _).trans (eval₂Hom_C _ _ r)

private theorem splitVarTo_comp_inv (v : Fin 6) (p : MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L)) :
    splitVarTo (L := L) v (splitVarInv (L := L) v p) = p := by
  have h : (splitVarTo (L := L) v).comp (splitVarInv v) =
      AlgHom.id L (MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L)) := by
    apply MvPolynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      cases Subsingleton.elim i 0
      change splitVarTo (L := L) v (splitVarInv v (C (X 0))) = C (X 0)
      rw [splitVarInv_C_X0, splitVarTo_X_self]
    · intro j
      change splitVarTo (L := L) v (splitVarInv v (X j)) = X j
      rw [splitVarInv_X, splitVarTo_X_succAbove]
  exact AlgHom.congr_fun h p

private theorem splitVarInv_comp_to (v : Fin 6) (p : MvPolynomial (Fin 6) L) :
    splitVarInv (L := L) v (splitVarTo (L := L) v p) = p := by
  have h : (splitVarInv (L := L) v).comp (splitVarTo v) = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro u
    change splitVarInv (L := L) v (splitVarTo v (X u)) = X u
    by_cases hu : u = v
    · subst u; rw [splitVarTo_X_self, splitVarInv_C_X0]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
      rw [splitVarTo_X_succAbove, splitVarInv_X]
  exact AlgHom.congr_fun h p

private theorem pderiv_splitVarTo (v : Fin 6) (j : Fin 5) (p : MvPolynomial (Fin 6) L) :
    pderiv j (splitVarTo (L := L) v p) = splitVarTo (L := L) v (pderiv (v.succAbove j) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [splitVarTo_C, pderiv_C, pderiv_C, map_zero]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X p u hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    by_cases hu : u = v
    · subst u
      rw [splitVarTo_X_self, pderiv_C, pderiv_X, Pi.single_eq_of_ne (Fin.succAbove_ne v j).symm,
        map_zero, mul_zero]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hu
      rw [splitVarTo_X_succAbove, pderiv_X, pderiv_X]
      by_cases hkj : k = j
      · subst hkj
        rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hkj,
          Pi.single_eq_of_ne ((Fin.succAbove_right_injective).ne hkj), map_zero]

private theorem normalizedPivotOther_complete :
    ∀ (r : Fin 2) (k : Fin 5), k ≠ 0 → k ≠ ![1, 2] r → ∃ m : Fin 3, j4EvenRows r m = k := by
  decide

private theorem pivot_mul_curveIdeal_mem_five {R : Type*} [CommRing R]
    (B : Matrix (Fin 5) (Fin 5) R) (hd : ∀ i, B i i = 0) (hs : ∀ i j, B j i = -B i j)
    (q a_eq : R) (ridx : Fin 2) (eqs : Fin 5 → R)
    (h0 : eqs 0 = pf5 B (j4EvenRows ridx 0))
    (h1 : eqs 1 = pf5 B (j4EvenRows ridx 1))
    (h2 : eqs 2 = pf5 B (j4EvenRows ridx 2))
    (h3 : eqs 3 = q)
    (h4 : eqs 4 = a_eq)
    (r : R) (hr : r ∈ curveIdeal B q ⊔ Ideal.span {a_eq}) :
    B (0 : Fin 5) (![1, 2] ridx) * r ∈ Ideal.span (Set.range eqs) := by
  let I : Ideal R := Ideal.span (Set.range eqs)
  have hpiv : pivotIdeal B (0 : Fin 5) (![1, 2] ridx) ≤ I := by
    rw [pivotIdeal, Ideal.span_le]
    rintro _ ⟨k, ⟨hki, hkj⟩, rfl⟩
    obtain ⟨m, rfl⟩ := normalizedPivotOther_complete ridx k hki hkj
    exact Fin.cases (Ideal.subset_span ⟨0, h0⟩)
      (Fin.cases (Ideal.subset_span ⟨1, h1⟩)
        (Fin.cases (Ideal.subset_span ⟨2, h2⟩) (fun i ↦ Fin.elim0 i))) m
  let J : Ideal R :=
    { carrier := {x | B (0 : Fin 5) (![1, 2] ridx) * x ∈ I}
      add_mem' := fun hx hy ↦ by
        change B (0 : Fin 5) (![1, 2] ridx) * (_ + _) ∈ I
        rw [mul_add]; exact I.add_mem hx hy
      zero_mem' := by
        change B (0 : Fin 5) (![1, 2] ridx) * 0 ∈ I
        rw [mul_zero]; exact I.zero_mem
      smul_mem' := fun c _ hx ↦ by
        change B (0 : Fin 5) (![1, 2] ridx) * (c * _) ∈ I
        rw [mul_left_comm]; exact I.mul_mem_left c hx }
  have hle : curveIdeal B q ⊔ Ideal.span {a_eq} ≤ J := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [surfaceIdeal, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      change B (0 : Fin 5) (![1, 2] ridx) * pf5 B k ∈ I
      by_cases hkj : k = (![1, 2] ridx)
      · subst hkj; exact hpiv (pivot_mul_pf_mem B hd hs (0 : Fin 5) (![1, 2] ridx))
      · by_cases hki : k = (0 : Fin 5)
        · subst hki
          have hm := pivot_mul_pf_mem B hd hs (![1, 2] ridx) (0 : Fin 5)
          have heq : pivotIdeal B (![1, 2] ridx) (0 : Fin 5) =
              pivotIdeal B (0 : Fin 5) (![1, 2] ridx) :=
            congrArg Ideal.span (congrArg (Set.image (pf5 B)) (Set.ext fun _ ↦ and_comm))
          rw [heq, hs (0 : Fin 5) (![1, 2] ridx), neg_mul] at hm
          have hneg := I.neg_mem (hpiv hm)
          rw [neg_neg] at hneg
          exact hneg
        · exact I.mul_mem_left _ (hpiv (Ideal.subset_span ⟨k, ⟨hki, hkj⟩, rfl⟩))
    · rw [Ideal.span_singleton_le_iff_mem]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨3, h3⟩)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨4, h4⟩)
  exact hle hr

private theorem naive_jacobian_eq_mk_det {R : Type*} [CommRing R]
    (eqs : Fin 5 → MvPolynomial (Fin 5) R) :
    (Algebra.PreSubmersivePresentation.naive (R := R) (v := eqs) id
        Function.injective_id).jacobian =
      Ideal.Quotient.mk _ (Matrix.of fun i j : Fin 5 ↦ MvPolynomial.pderiv i (eqs j)).det := by
  let I := Ideal.span (Set.range eqs)
  let P := Algebra.PreSubmersivePresentation.naive (R := R) (v := eqs) id Function.injective_id
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have halg : ∀ p : MvPolynomial (Fin 5) R,
      algebraMap P.Ring (MvPolynomial (Fin 5) R ⧸ I) p = Ideal.Quotient.mk I p := by
    intro p
    rw [P.toGenerators.algebraMap_apply]
    have h : MvPolynomial.aeval (R := R) P.val = Ideal.Quotient.mkₐ R I := by
      ext i; rw [MvPolynomial.aeval_X]; rfl
    exact AlgHom.congr_fun h p
  rw [halg]
  refine congrArg (Ideal.Quotient.mk I) (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp only [Algebra.PreSubmersivePresentation.jacobiMatrix_naive, Matrix.of_apply, id_eq]

private abbrev normalizedSplitBase (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) : Type :=
  MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L) ⧸
    Ideal.span (Set.range fun i ↦ splitVarTo v (normalizedCurveEquations t a r i))

private def normalizedSplitMk (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L) →ₐ[MvPolynomial (Fin 1) L]
      normalizedSplitBase t a r v := Ideal.Quotient.mkₐ _ _

private def normalizedSplitPrePres (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    Algebra.PreSubmersivePresentation (MvPolynomial (Fin 1) L)
      (normalizedSplitBase t a r v) (Fin 5) (Fin 5) :=
  Algebra.PreSubmersivePresentation.naive
    (v := fun i ↦ splitVarTo v (normalizedCurveEquations t a r i)) id Function.injective_id

private instance normalizedCoordinateAlgebra
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    Algebra (MvPolynomial (Fin 1) L) (Localization.Away (normalizedCurveMinor t a r v)) :=
  (normalizedCurveCoordinate t a r v).toAlgebra

private def normalizedPolyToLocal
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L) →ₐ[MvPolynomial (Fin 1) L]
      Localization.Away (normalizedCurveMinor t a r v) :=
  MvPolynomial.aeval fun j : Fin 5 ↦
    algebraMap (Family.AffineRing t a) (Localization.Away (normalizedCurveMinor t a r v))
      (Family.quotient t a (X (v.succAbove j)))

private theorem normalizedPolyToLocal_apply
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6)
    (f : MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L)) :
    normalizedPolyToLocal t a r v f =
      algebraMap (Family.AffineRing t a) (Localization.Away (normalizedCurveMinor t a r v))
        (Family.quotient t a (splitVarInv v f)) := by
  have h : (normalizedPolyToLocal t a r v).toRingHom =
      (algebraMap (Family.AffineRing t a) _).comp
        ((Family.quotient t a).toRingHom.comp (splitVarInv v).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      have hq : (normalizedPolyToLocal t a r v).toRingHom.comp C =
          ((algebraMap (Family.AffineRing t a) _).comp
            ((Family.quotient t a).toRingHom.comp (splitVarInv v).toRingHom)).comp C := by
        apply MvPolynomial.ringHom_ext
        · intro l
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            normalizedPolyToLocal, aeval_C, splitVarInv_CC]
          change normalizedCurveCoordinate t a r v (C l) = _
          rw [normalizedCurveCoordinate, aeval_C]
          rfl
        · intro i
          cases Subsingleton.elim i 0
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            normalizedPolyToLocal, aeval_C, splitVarInv_C_X0]
          change normalizedCurveCoordinate t a r v (X 0) = _
          rw [normalizedCurveCoordinate, aeval_X]
      exact RingHom.congr_fun hq q
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        normalizedPolyToLocal, aeval_X, splitVarInv_X]
  exact RingHom.congr_fun h f

private def normalizedSplitToLocal
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    normalizedSplitBase t a r v →ₐ[MvPolynomial (Fin 1) L]
      Localization.Away (normalizedCurveMinor t a r v) :=
  Ideal.Quotient.liftₐ _ (normalizedPolyToLocal t a r v) (by
    change Ideal.span _ ≤ RingHom.ker (normalizedPolyToLocal t a r v).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change normalizedPolyToLocal t a r v (splitVarTo v (normalizedCurveEquations t a r i)) = 0
    rw [normalizedPolyToLocal_apply, splitVarInv_comp_to, normalizedCurveEquations_zero, map_zero])

private def normalizedJacobianPolynomial
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) : MvPolynomial (Fin 6) L :=
  (Matrix.of fun i j : Fin 5 ↦ pderiv (v.succAbove j) (normalizedCurveEquations t a r i)).det

private theorem normalizedJacobianPolynomial_quotient
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    Family.quotient t a (normalizedJacobianPolynomial t a r v) = normalizedCurveMinor t a r v :=
  RingHom.map_det (Family.quotient t a).toRingHom _

private theorem normalizedSplitPrePres_jacobian
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    (normalizedSplitPrePres t a r v).jacobian =
      normalizedSplitMk t a r v (splitVarTo v (normalizedJacobianPolynomial t a r v)) := by
  rw [show (normalizedSplitPrePres t a r v).jacobian = Ideal.Quotient.mk _
    (Matrix.of fun i j : Fin 5 ↦ pderiv i (splitVarTo v (normalizedCurveEquations t a r j))).det
    from naive_jacobian_eq_mk_det _]
  refine congrArg (Ideal.Quotient.mk _) ?_
  rw [normalizedJacobianPolynomial]
  change _ = (splitVarTo v).toRingHom _
  rw [RingHom.map_det, ← Matrix.det_transpose]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦
    pderiv_splitVarTo (L := L) v j (normalizedCurveEquations t a r i))

private def normalizedSplitLocElem
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) : normalizedSplitBase t a r v :=
  normalizedSplitMk t a r v (splitVarTo v (familyB t 0 (![1, 2] r))) *
    (normalizedSplitPrePres t a r v).jacobian

private theorem normalizedSplitLocElem_eq
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    normalizedSplitLocElem t a r v = normalizedSplitMk t a r v
      (splitVarTo v (familyB t 0 (![1, 2] r) * normalizedJacobianPolynomial t a r v)) := by
  rw [normalizedSplitLocElem, normalizedSplitPrePres_jacobian, map_mul, map_mul]

private theorem normalizedSplitToLocal_mk
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6)
    (f : MvPolynomial (Fin 5) (MvPolynomial (Fin 1) L)) :
    normalizedSplitToLocal t a r v (normalizedSplitMk t a r v f) =
      algebraMap (Family.AffineRing t a) (Localization.Away (normalizedCurveMinor t a r v))
        (Family.quotient t a (splitVarInv v f)) :=
  normalizedPolyToLocal_apply t a r v f

private instance normalizedSplitLocalAlgebra
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    Algebra (normalizedSplitBase t a r v) (Localization.Away (normalizedCurveMinor t a r v)) :=
  (normalizedSplitToLocal t a r v).toAlgebra

private instance normalizedSplitLocalTower
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    letI := normalizedCoordinateAlgebra t a r v
    letI := normalizedSplitLocalAlgebra t a r v
    letI : SMul (MvPolynomial (Fin 1) L) (Localization.Away (normalizedCurveMinor t a r v)) :=
      (normalizedCoordinateAlgebra t a r v).toSMul
    letI : SMul (normalizedSplitBase t a r v) (Localization.Away (normalizedCurveMinor t a r v)) :=
      (normalizedSplitLocalAlgebra t a r v).toSMul
    IsScalarTower (MvPolynomial (Fin 1) L) (normalizedSplitBase t a r v)
      (Localization.Away (normalizedCurveMinor t a r v)) :=
  letI := normalizedCoordinateAlgebra t a r v
  letI := normalizedSplitLocalAlgebra t a r v
  letI : SMul (MvPolynomial (Fin 1) L) (Localization.Away (normalizedCurveMinor t a r v)) :=
    (normalizedCoordinateAlgebra t a r v).toSMul
  letI : SMul (normalizedSplitBase t a r v) (Localization.Away (normalizedCurveMinor t a r v)) :=
    (normalizedSplitLocalAlgebra t a r v).toSMul
  IsScalarTower.of_algebraMap_eq
    (R := MvPolynomial (Fin 1) L) (S := normalizedSplitBase t a r v)
    (A := Localization.Away (normalizedCurveMinor t a r v))
    fun f ↦ ((normalizedSplitToLocal t a r v).commutes f).symm

private lemma mul_pow_succ_factor {E : Type*} [CommSemiring E]
    (u v w : E) (k : ℕ) :
    (u * v) ^ (k + 1) * w = (u ^ k * v) * (u * (v ^ k * w)) := by
  rw [mul_pow, pow_succ u, pow_succ v]
  ac_rfl

section NormalizedSplitEtale

attribute [local irreducible] normalizedCurveMinor normalizedJacobianPolynomial

private instance normalizedSplit_isLocalizationAway
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    IsLocalization.Away (normalizedSplitLocElem t a r v)
      (Localization.Away (normalizedCurveMinor t a r v)) := by
  let A := Family.AffineRing t a
  let B := Localization.Away (normalizedCurveMinor t a r v)
  let F := normalizedSplitToLocal t a r v
  let d := normalizedSplitLocElem t a r v
  let pivot := familyB t 0 (![1, 2] r)
  let J := normalizedJacobianPolynomial t a r v
  have hF : F d = algebraMap A B (normalizedCurvePivot t a r) *
      algebraMap A B (normalizedCurveMinor t a r v) := by
    dsimp only [F, d]
    rw [normalizedSplitLocElem_eq, normalizedSplitToLocal_mk, splitVarInv_comp_to,
      map_mul, normalizedJacobianPolynomial_quotient, map_mul]
    rfl
  refine IsLocalization.Away.mk d ?_ (fun z ↦ ?_) (fun x y hxy ↦ ?_)
  · change IsUnit (F d)
    rw [hF]
    exact (normalizedCurvePivot_isUnit t a r v).mul
      (IsLocalization.Away.algebraMap_isUnit (normalizedCurveMinor t a r v))
  · obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (normalizedCurveMinor t a r v) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨k, normalizedSplitMk t a r v (splitVarTo v f) *
      normalizedSplitMk t a r v (splitVarTo v pivot) ^ k, ?_⟩
    change z * F d ^ k = F _
    rw [map_mul F, map_pow F, normalizedSplitToLocal_mk, normalizedSplitToLocal_mk,
      splitVarInv_comp_to, splitVarInv_comp_to, hF, mul_pow]
    change z * (algebraMap A B (normalizedCurvePivot t a r) ^ k *
      algebraMap A B (normalizedCurveMinor t a r v) ^ k) =
      algebraMap A B (Family.quotient t a f) * algebraMap A B (normalizedCurvePivot t a r) ^ k
    rw [mul_left_comm, hx, mul_comm]
    rfl
  · have hsub : F (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (x - y)
    have hf' : normalizedSplitMk t a r v f = x - y := hf
    rw [← hf', normalizedSplitToLocal_mk] at hsub
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (normalizedCurveMinor t a r v)) B _).mp hsub
    have hmem : J ^ k * splitVarInv v f ∈ Family.affineIdeal t a := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Family.quotient t a _ = 0
      rw [map_mul, map_pow, normalizedJacobianPolynomial_quotient]
      exact hk
    have hmul := pivot_mul_curveIdeal_mem_five (familyB t) (familyB_diag t) (familyB_skew t)
      (familyQ t) (projectionForms a - 1) r (normalizedCurveEquations t a r)
      rfl rfl rfl rfl rfl _ hmem
    have hmul' : (pivot * J) ^ (k + 1) * splitVarInv v f ∈
        Ideal.span (Set.range (normalizedCurveEquations t a r)) := by
      rw [mul_pow_succ_factor]
      exact Ideal.mul_mem_left _ _ hmul
    have hsplit := Ideal.mem_map_of_mem (splitVarTo v).toRingHom hmul'
    rw [Ideal.map_span, ← Set.range_comp] at hsplit
    have hz : normalizedSplitMk t a r v
        (splitVarTo v ((pivot * J) ^ (k + 1) * splitVarInv v f)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsplit
    rw [map_mul, map_pow, map_mul, map_pow, ← normalizedSplitLocElem_eq,
      splitVarTo_comp_inv, hf'] at hz
    exact ⟨k + 1, sub_eq_zero.mp ((mul_sub (d ^ (k + 1)) x y).symm.trans hz)⟩

private theorem normalizedCurveCoordinate_etale
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    letI : Algebra (MvPolynomial (Fin 1) L)
        (Localization.Away (normalizedCurveMinor t a r v)) :=
      (normalizedCurveCoordinate t a r v).toAlgebra
    Algebra.Etale (MvPolynomial (Fin 1) L)
      (Localization.Away (normalizedCurveMinor t a r v)) := by
  let := normalizedCoordinateAlgebra t a r v
  let := normalizedSplitLocalAlgebra t a r v
  let : SMul (MvPolynomial (Fin 1) L) (Localization.Away (normalizedCurveMinor t a r v)) :=
    (normalizedCoordinateAlgebra t a r v).toSMul
  let : SMul (normalizedSplitBase t a r v) (Localization.Away (normalizedCurveMinor t a r v)) :=
    (normalizedSplitLocalAlgebra t a r v).toSMul
  have := normalizedSplitLocalTower t a r v
  let P := (Algebra.PreSubmersivePresentation.localizationAway (R := normalizedSplitBase t a r v)
    (Localization.Away (normalizedCurveMinor t a r v))
    (normalizedSplitLocElem t a r v)).comp (normalizedSplitPrePres t a r v)
  have hJ : IsUnit (normalizedSplitToLocal t a r v
      (normalizedSplitPrePres t a r v).jacobian) := by
    rw [normalizedSplitPrePres_jacobian, normalizedSplitToLocal_mk, splitVarInv_comp_to,
      normalizedJacobianPolynomial_quotient]
    exact IsLocalization.Away.algebraMap_isUnit (normalizedCurveMinor t a r v)
  have hP : IsUnit P.jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact hJ.mul (IsLocalization.Away.algebraMap_isUnit (normalizedSplitLocElem t a r v))
  let E : Algebra.SubmersivePresentation (MvPolynomial (Fin 1) L)
      (Localization.Away (normalizedCurveMinor t a r v))
      (Unit ⊕ Fin 5) (Unit ⊕ Fin 5) :=
    { toPreSubmersivePresentation := P, jacobian_isUnit := hP }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin 1) L)
      (Localization.Away (normalizedCurveMinor t a r v)) :=
    E.isStandardSmoothOfRelativeDimension (by
      rw [Algebra.Presentation.dimension, Nat.sub_self])
  infer_instance

end NormalizedSplitEtale

end NormalizedCurveCharts

section AffineCurveCartier

open AlgebraicGeometry CategoryTheory
open QcrCartierLift QcrCartierTheorem QcrTraceForm QcrCartierSealed QcrCartierFinal

private theorem normalizedCurveChart_frobeniusCoordinates
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (L : Type) [Field L] [Algebra R L] (n : ℕ)
    (φ : MvPolynomial (Fin n) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]
    (t : Fin 42 → L) (a : Fin 2) (r : Fin 2) (v : Fin 6) :
    ∃ ψ : MvPolynomial (Fin (n + 1)) R →ₐ[R]
      Localization.Away (normalizedCurveMinor t a r v), HasEtaleFrobSquare R p ψ := by
  let e := (MvPolynomial.uniqueAlgEquiv L (Fin 1)).symm.restrictScalars R
  have : HasEtaleFrobSquare R p e.toAlgHom :=
    hasEtaleFrobSquare_of_etale R p e.toAlgHom (RingHom.Etale.of_bijective e.bijective)
  let g := (normalizedCurveCoordinate t a r v).restrictScalars R
  have : HasEtaleFrobSquare R p g :=
    hasEtaleFrobSquare_of_etale R p g (normalizedCurveCoordinate_etale t a r v)
  have := polynomialCoordinates_square R p L n φ
  have := hasEtaleFrobSquare_comp R p (polynomialCoordinates R L n φ) e.toAlgHom
  exact ⟨g.comp (e.toAlgHom.comp (polynomialCoordinates R L n φ)),
    hasEtaleFrobSquare_comp R p _ _⟩

private theorem invCartier_bijective_of_etale_cover
    (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ)
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (s₀ : Set A) (hs₀ : Ideal.span s₀ = ⊤)
    (hchart : ∀ d ∈ s₀, ∃ ψ : MvPolynomial (Fin m) R →ₐ[R] Localization.Away d,
      HasEtaleFrobSquare R p ψ)
    (f : A →ₐ[R] B) (hf : f.toRingHom.Etale) (r : ℕ) :
    Function.Bijective (invCartier R p B r) := by
  have hs' : Ideal.span (f '' s₀) = ⊤ := by rw [← Ideal.map_span, hs₀, Ideal.map_top]
  apply invCartier_bijective_of_localizationCover R p B (f '' s₀) hs' r
  rintro ⟨_, d, hd, rfl⟩
  let g := IsLocalization.Away.mapₐ (Localization.Away d) (Localization.Away (f d)) f d
  have : HasEtaleFrobSquare R p g :=
    hasEtaleFrobSquare_of_etale R p g
      (RingHom.Etale.propertyIsLocal.localizationAwayPreserves f.toRingHom d
        (Localization.Away d) (Localization.Away (f d)) hf)
  obtain ⟨ψ, hψ⟩ := hchart d hd
  have := hψ
  have := hasEtaleFrobSquare_comp R p ψ g
  exact invCartier_bijective_of_frobSquare R p m (g.comp ψ) r

theorem curveAffineOpen_invCartier_bijective
    (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger)
    (j : Fin 2) (W : (Family.curveScheme (parametersModP p)).Opens)
    (hW : IsAffineOpen W) (hle : W ≤ Family.chartOpen (parametersModP p) j)
    (r : ℕ) :
    Function.Bijective (invCartier (GenericFieldModP p) p (Sec (curveToKModP p) W) r) := by
  let e := chartSecEquiv (K := GenericFieldModP p) (parametersModP p) j
  let f := (secRes (curveToKModP p) hle).comp e.toAlgHom
  have hf : f.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition e.toRingHom
      (secRes (curveToKModP p) hle).toRingHom
      (RingHom.Etale.of_bijective e.bijective)
      (secRes_etale (curveToKModP p) (Family.chartOpen_isAffine _ j) hW hle)
  exact invCartier_bijective_of_etale_cover (GenericFieldModP p) p 3
    (Set.range fun rv : Fin 2 × Fin 6 ↦ normalizedCurveMinor (parametersModP p) j rv.1 rv.2)
    (normalizedCurveMinor_span _ j (exists_smooth_good_integer.choose_spec.2 p hgood j))
    (by
      rintro _ ⟨rv, rfl⟩
      exact normalizedCurveChart_frobeniusCoordinates (GenericFieldModP p) p
        (PfaffianFieldModP p) 2 (pfaffianFrobeniusCoordinatesModP p)
        (parametersModP p) j rv.1 rv.2)
    f hf r

end AffineCurveCartier

section CurveFrobeniusOverlap

open AlgebraicGeometry CategoryTheory
open QcrTraceForm QcrCartierRelation QcrCartierRelationClose QcrCartierSealed QcrCartierFinal
open QcrCartierLift QcrCartierRelationFinish
open QcrCartierTheorem QcrCartierRelationSeal QcrCartierNonexactComplete

-- Section maps use the structure morphisms through their established API.
attribute [local irreducible] curveToKModP curveToKFrobModP
  Family.chartOpen curveFrobeniusMapModP
  closedTwoOpenRepresentativeModP closedPullbackGammaModP pulledAmbientCartierCochainModP
  curveJacobianOpen parametersModP parametersFrobModP

private theorem cartierOpensInter_mono {X : Scheme} {m q : ℕ} {V V' : Fin m → X.Opens}
    (h : ∀ i, V i ≤ V' i) (α : Fin (q + 1) → Fin m) : opensInter V α ≤ opensInter V' α :=
  iInf_mono fun k ↦ h (α k)

private theorem splitInter_le {X Y : Scheme} (f : Y ⟶ X) {m q : ℕ}
    {W : Fin m → X.Opens} {W' : Fin m → Y.Opens} {U : X.Opens} {U' : Y.Opens}
    (hWle : ∀ i, W' i ≤ f ⁻¹ᵁ W i) (hUle : U' ≤ f ⁻¹ᵁ U) (α : Fin (q + 1) → Fin m) :
    opensInter (fun i ↦ W' i ⊓ U') α ≤ f ⁻¹ᵁ opensInter (fun i ↦ W i ⊓ U) α :=
  fun _ hx ↦ (mem_opensInter (fun i ↦ W i ⊓ U) α _).mpr fun k ↦
    ⟨hWle (α k) ((opensInter_le (fun i ↦ W' i ⊓ U') α k) hx).1,
      hUle ((opensInter_le (fun i ↦ W' i ⊓ U') α k) hx).2⟩

private def realizedCartierOn
    {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)
    (σ : ∀ {U : X.Opens} {W : Y.Opens}, W ≤ f ⁻¹ᵁ U → FrobTwist K p (Sec sX U) →ₐ[K] Sec sY W)
    (r : ℕ) {U : X.Opens} {W : Y.Opens} (hle : W ≤ f ⁻¹ᵁ U)
    (hC : Function.Bijective (invCartier K p (Sec sX U) r))
    (ω : closedDeRhamSec sX U r) : deRhamSec sY W r :=
  deRhamMap (σ hle) r (closedCartierOfBijective p sX U r hC ω)

private theorem realizedCartierOn_sub
    {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)
    (σ : ∀ {U : X.Opens} {W : Y.Opens}, W ≤ f ⁻¹ᵁ U → FrobTwist K p (Sec sX U) →ₐ[K] Sec sY W)
    (r : ℕ) {U : X.Opens} {W : Y.Opens} (hle : W ≤ f ⁻¹ᵁ U)
    (hC : Function.Bijective (invCartier K p (Sec sX U) r))
    (ω₁ ω₂ : closedDeRhamSec sX U r) :
    realizedCartierOn p sX sY f σ r hle hC (ω₁ - ω₂) =
      realizedCartierOn p sX sY f σ r hle hC ω₁ - realizedCartierOn p sX sY f σ r hle hC ω₂ :=
  (congrArg (deRhamMap (σ hle) r) (map_sub (closedCartierOfBijective p sX U r hC) ω₁ ω₂)).trans
    (map_sub (deRhamMap (σ hle) r) _ _)

private theorem frobCartier_natural
    {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)
    (σ : ∀ {U : X.Opens} {W : Y.Opens}, W ≤ f ⁻¹ᵁ U → FrobTwist K p (Sec sX U) →ₐ[K] Sec sY W)
    (r : ℕ)
    (hσ : ∀ {U₁ U₂ : X.Opens} {W₁ W₂ : Y.Opens} (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
      (h₁ : W₁ ≤ f ⁻¹ᵁ U₁) (h₂ : W₂ ≤ f ⁻¹ᵁ U₂) (η : frobDeRhamSec sX p U₂ r),
      deRhamSecRes sY hW r (deRhamMap (σ h₂) r η) =
        deRhamMap (σ h₁) r (frobDeRhamSecRes sX p hU r η))
    {U₁ U₂ : X.Opens} {W₁ W₂ : Y.Opens}
    (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
    (h₁ : W₁ ≤ f ⁻¹ᵁ U₁) (h₂ : W₂ ≤ f ⁻¹ᵁ U₂)
    (hC₁ : Function.Bijective (invCartier K p (Sec sX U₁) r))
    (hC₂ : Function.Bijective (invCartier K p (Sec sX U₂) r))
    (ω : closedDeRhamSec sX U₂ r) :
    deRhamSecRes sY hW r (realizedCartierOn p sX sY f σ r h₂ hC₂ ω) =
      realizedCartierOn p sX sY f σ r h₁ hC₁ (closedDeRhamSecRes sX hU r ω) :=
  (hσ hU hW h₁ h₂ (closedCartierOfBijective p sX U₂ r hC₂ ω)).trans
    (congrArg (deRhamMap (σ h₁) r) (closedCartierOfBijective_natural p sX hU r hC₂ hC₁ ω))

private lemma sub_eq_of_eq {A C : Type} [Sub A] [Sub C]
    (g : A → C) (hg : ∀ x y, g (x - y) = g x - g y)
    {a a₀ a₁ : A} {c c₀ c₁ : C}
    (ha : a = a₀ - a₁) (h : c = g a) (h0 : c₀ = g a₀) (h1 : c₁ = g a₁) :
    c = c₀ - c₁ := by
  rw [h, ha, hg, ← h0, ← h1]

private lemma cechDiff_zero_apply {K : Type} [CommRing K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens) (r : ℕ)
    (b : cechObj sX V r 0) (α : Fin (0 + 1 + 1) → Fin m) :
    cechDiff sX V r 0 b α =
      deRhamSecRes sX (opensInter_le_face V α 0) r (b (α ∘ Fin.succAbove 0)) -
        deRhamSecRes sX (opensInter_le_face V α 1) r (b (α ∘ Fin.succAbove 1)) := by
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
    deRhamSecRes sX (opensInter_le_face V α k) r (b (α ∘ k.succAbove))) = _
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • _ + (-1 : ℤ) ^ 1 • _ = _
  rw [pow_zero, one_zsmul, pow_one, neg_one_zsmul, sub_eq_add_neg]

/-- Opaque-scheme Čech differential compatibility for realized Cartier splittings. -/
private theorem frobCartierSplit_diff
    {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)
    (σ : ∀ {U : X.Opens} {W : Y.Opens}, W ≤ f ⁻¹ᵁ U → FrobTwist K p (Sec sX U) →ₐ[K] Sec sY W)
    (r : ℕ)
    (hσ : ∀ {U₁ U₂ : X.Opens} {W₁ W₂ : Y.Opens} (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
      (h₁ : W₁ ≤ f ⁻¹ᵁ U₁) (h₂ : W₂ ≤ f ⁻¹ᵁ U₂) (η : frobDeRhamSec sX p U₂ r),
      deRhamSecRes sY hW r (deRhamMap (σ h₂) r η) =
        deRhamMap (σ h₁) r (frobDeRhamSecRes sX p hU r η))
    {m : ℕ} (U : X.Opens) (U' : Y.Opens) (W : Fin m → X.Opens) (W' : Fin m → Y.Opens)
    (hUle : U' ≤ f ⁻¹ᵁ U) (hWle : ∀ i, W' i ≤ f ⁻¹ᵁ W i)
    (hWInterLe : ∀ α : Fin 2 → Fin m, opensInter W' α ≤ f ⁻¹ᵁ opensInter W α)
    (hBijW1 : ∀ α : Fin 2 → Fin m,
      Function.Bijective (invCartier K p (Sec sX (opensInter W α)) r))
    (hBij0 : ∀ β : Fin 1 → Fin m,
      Function.Bijective (invCartier K p (Sec sX (opensInter (fun i ↦ W i ⊓ U) β)) r))
    (hBij1 : ∀ α : Fin 2 → Fin m,
      Function.Bijective (invCartier K p (Sec sX (opensInter (fun i ↦ W i ⊓ U) α)) r))
    (γ : cechObj sX W r 1) (hγ : cechFormDiff sX W r 1 γ = 0)
    (γ' : cechObj sY W' r 1)
    (hγ' : ∀ α, γ' α = realizedCartierOn p sX sY f σ r (hWInterLe α) (hBijW1 α)
      ⟨γ α, congrFun hγ α⟩)
    (b : cechObj sX (fun i ↦ W i ⊓ U) r 0) (hb : cechFormDiff sX (fun i ↦ W i ⊓ U) r 0 b = 0)
    (he : cechDiff sX (fun i ↦ W i ⊓ U) r 0 b = cechRes sX (fun _ ↦ inf_le_left) r 1 γ) :
    cechDiff sY (fun i ↦ W' i ⊓ U') r 0
        (fun β ↦ realizedCartierOn p sX sY f σ r (splitInter_le f hWle hUle β) (hBij0 β)
          ⟨b β, congrFun hb β⟩) =
      cechRes sY (fun _ ↦ inf_le_left) r 1 γ' := by
  funext α
  have hα : closedDeRhamSecRes sX (cartierOpensInter_mono (fun _ ↦ inf_le_left) α) r
        ⟨γ α, congrFun hγ α⟩ =
      closedDeRhamSecRes sX (opensInter_le_face (fun i ↦ W i ⊓ U) α 0) r
          ⟨b (α ∘ Fin.succAbove 0), congrFun hb _⟩ -
        closedDeRhamSecRes sX (opensInter_le_face (fun i ↦ W i ⊓ U) α 1) r
          ⟨b (α ∘ Fin.succAbove 1), congrFun hb _⟩ :=
    Subtype.ext (((cechDiff_zero_apply sX (fun i ↦ W i ⊓ U) r b α).symm.trans (congrFun he α)).symm)
  exact (cechDiff_zero_apply sY (fun i ↦ W' i ⊓ U') r _ α).trans <| (sub_eq_of_eq
    (realizedCartierOn p sX sY f σ r (splitInter_le f hWle hUle α) (hBij1 α))
    (realizedCartierOn_sub p sX sY f σ r (splitInter_le f hWle hUle α) (hBij1 α))
    hα
    ((congrArg (deRhamSecRes sY (cartierOpensInter_mono (fun _ ↦ inf_le_left) α) r) (hγ' α)).trans <|
      frobCartier_natural p sX sY f σ r hσ (cartierOpensInter_mono (fun _ ↦ inf_le_left) α)
        (cartierOpensInter_mono (fun _ ↦ inf_le_left) α) (splitInter_le f hWle hUle α)
        (hWInterLe α) (hBij1 α) (hBijW1 α) _)
    (frobCartier_natural p sX sY f σ r hσ (opensInter_le_face (fun i ↦ W i ⊓ U) α 0)
      (opensInter_le_face (fun i ↦ W' i ⊓ U') α 0) (splitInter_le f hWle hUle α)
      (splitInter_le f hWle hUle (α ∘ Fin.succAbove 0)) (hBij1 α) (hBij0 _) _)
    (frobCartier_natural p sX sY f σ r hσ (opensInter_le_face (fun i ↦ W i ⊓ U) α 1)
      (opensInter_le_face (fun i ↦ W' i ⊓ U') α 1) (splitInter_le f hWle hUle α)
      (splitInter_le f hWle hUle (α ∘ Fin.succAbove 1)) (hBij1 α) (hBij0 _) _)).symm

private theorem opensInter_inf_isAffine {X : Scheme} [X.IsSeparated] {m q : ℕ}
    {W : Fin m → X.Opens} {U : X.Opens} (hW : ∀ i, IsAffineOpen (W i)) (hU : IsAffineOpen U)
    (α : Fin (q + 1) → Fin m) :
    IsAffineOpen (opensInter (fun i ↦ W i ⊓ U) α) :=
  IsAffineOpen.iInf fun k ↦ (hW (α k)).inf hU

private theorem opensInter_inf_le {X : Scheme} {m q : ℕ}
    {W : Fin m → X.Opens} {U V : X.Opens} (h : U ≤ V) (α : Fin (q + 1) → Fin m) :
    opensInter (fun i ↦ W i ⊓ U) α ≤ V :=
  ((opensInter_le (fun i ↦ W i ⊓ U) α 0).trans inf_le_right).trans h

/-- Opaque-scheme transport of a closed two-open lift through the realized Cartier map. -/
private def frobCartierTwoOpenLift
    {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Scheme} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)
    (σ : ∀ {U : X.Opens} {W : Y.Opens}, W ≤ f ⁻¹ᵁ U → FrobTwist K p (Sec sX U) →ₐ[K] Sec sY W)
    (r : ℕ)
    (hσ : ∀ {U₁ U₂ : X.Opens} {W₁ W₂ : Y.Opens} (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂)
      (h₁ : W₁ ≤ f ⁻¹ᵁ U₁) (h₂ : W₂ ≤ f ⁻¹ᵁ U₂) (η : frobDeRhamSec sX p U₂ r),
      deRhamSecRes sY hW r (deRhamMap (σ h₂) r η) =
        deRhamMap (σ h₁) r (frobDeRhamSecRes sX p hU r η))
    {m : ℕ} (U₀ U₁ : X.Opens) (U₀' U₁' : Y.Opens) (W : Fin m → X.Opens) (W' : Fin m → Y.Opens)
    (hU₀aff : IsAffineOpen U₀) (hU₁aff : IsAffineOpen U₁) (hWaff : ∀ i, IsAffineOpen (W i))
    (hU₀le : U₀' ≤ f ⁻¹ᵁ U₀) (hU₁le : U₁' ≤ f ⁻¹ᵁ U₁)
    (hOverlapLe : U₀' ⊓ U₁' ≤ f ⁻¹ᵁ (U₀ ⊓ U₁))
    (hWle : ∀ i, W' i ≤ f ⁻¹ᵁ W i)
    (hWInterLe : ∀ α : Fin 2 → Fin m, opensInter W' α ≤ f ⁻¹ᵁ opensInter W α)
    (hBijW1 : ∀ α : Fin 2 → Fin m,
      Function.Bijective (invCartier K p (Sec sX (opensInter W α)) r))
    (hBij0 : ∀ V : X.Opens, IsAffineOpen V → V ≤ U₀ →
      Function.Bijective (invCartier K p (Sec sX V) r))
    (hBij1 : ∀ V : X.Opens, IsAffineOpen V → V ≤ U₁ →
      Function.Bijective (invCartier K p (Sec sX V) r))
    (γ : cechObj sX W r 1) (hγ : cechFormDiff sX W r 1 γ = 0)
    (γ' : cechObj sY W' r 1)
    (hγ' : ∀ α, γ' α = realizedCartierOn p sX sY f σ r (hWInterLe α) (hBijW1 α)
      ⟨γ α, congrFun hγ α⟩)
    (T : ClosedTwoOpenLift sX U₀ U₁ W r γ) :
    TwoOpenLift sY U₀' U₁' W' r γ' where
  b₀ := fun β ↦ realizedCartierOn p sX sY f σ r (splitInter_le f hWle hU₀le β)
    (hBij0 _ (opensInter_inf_isAffine hWaff hU₀aff β) (opensInter_inf_le le_rfl β))
    ⟨T.b₀ β, congrFun T.closed₀ β⟩
  binf := fun β ↦ realizedCartierOn p sX sY f σ r (splitInter_le f hWle hU₁le β)
    (hBij1 _ (opensInter_inf_isAffine hWaff hU₁aff β) (opensInter_inf_le le_rfl β))
    ⟨T.binf β, congrFun T.closedInf β⟩
  θ₀inf := realizedCartierOn p sX sY f σ r hOverlapLe
    (hBij0 _ (hU₀aff.inf hU₁aff) inf_le_left) ⟨T.θ₀inf, T.closedOverlap⟩
  hb₀ := frobCartierSplit_diff p sX sY f σ r hσ U₀ U₀' W W' hU₀le hWle hWInterLe hBijW1
    (fun β ↦ hBij0 _ (opensInter_inf_isAffine hWaff hU₀aff β) (opensInter_inf_le le_rfl β))
    (fun α ↦ hBij0 _ (opensInter_inf_isAffine hWaff hU₀aff α) (opensInter_inf_le le_rfl α))
    γ hγ γ' hγ' T.b₀ T.closed₀ T.hb₀
  hbinf := frobCartierSplit_diff p sX sY f σ r hσ U₁ U₁' W W' hU₁le hWle hWInterLe hBijW1
    (fun β ↦ hBij1 _ (opensInter_inf_isAffine hWaff hU₁aff β) (opensInter_inf_le le_rfl β))
    (fun α ↦ hBij1 _ (opensInter_inf_isAffine hWaff hU₁aff α) (opensInter_inf_le le_rfl α))
    γ hγ γ' hγ' T.binf T.closedInf T.hbinf
  hθ := by
    funext α
    have hBij01 : Function.Bijective (invCartier K p
        (Sec sX (opensInter (fun i ↦ W i ⊓ (U₀ ⊓ U₁)) α)) r) :=
      hBij0 _ (opensInter_inf_isAffine hWaff (hU₀aff.inf hU₁aff) α) (opensInter_inf_le inf_le_left α)
    have hα : closedDeRhamSecRes sX (opensInter_le_of_le (fun _ ↦ inf_le_right) α) r
          ⟨T.θ₀inf, T.closedOverlap⟩ =
        closedDeRhamSecRes sX (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_left) α) r
            ⟨T.b₀ α, congrFun T.closed₀ α⟩ -
          closedDeRhamSecRes sX
            (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_right) α) r
            ⟨T.binf α, congrFun T.closedInf α⟩ :=
      Subtype.ext (congrFun T.hθ α)
    exact sub_eq_of_eq
      (realizedCartierOn p sX sY f σ r (splitInter_le f hWle hOverlapLe α) hBij01)
      (realizedCartierOn_sub p sX sY f σ r (splitInter_le f hWle hOverlapLe α) hBij01)
      hα
      (frobCartier_natural p sX sY f σ r hσ (opensInter_le_of_le (fun _ ↦ inf_le_right) α)
        (opensInter_le_of_le (fun _ ↦ inf_le_right) α)
        (splitInter_le f hWle hOverlapLe α) hOverlapLe hBij01 _ _)
      (frobCartier_natural p sX sY f σ r hσ
        (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_left) α)
        (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_left) α)
        (splitInter_le f hWle hOverlapLe α) (splitInter_le f hWle hU₀le α)
        hBij01 _ _)
      (frobCartier_natural p sX sY f σ r hσ
        (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_right) α)
        (cartierOpensInter_mono (fun _ ↦ inf_le_inf_left _ inf_le_right) α)
        (splitInter_le f hWle hOverlapLe α) (splitInter_le f hWle hU₁le α)
        hBij01 _ _)

variable (p : ℕ) [Fact p.Prime]
variable [Fact (¬ (p : ℤ) ∣ QcrPfaffianSeed.dPhi_sub_Z.det)]

theorem curveFrobeniusOverlap_leModP :
    Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1 ≤
      (curveFrobeniusMapModP p) ⁻¹ᵁ
        (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) :=
  inf_le_inf (curveFrobeniusMapModP_chartOpen_le p 0)
    (curveFrobeniusMapModP_chartOpen_le p 1)

def overlapRealizedCartierModP
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger)
    (ω : closedDeRhamSec (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 3) :
    deRhamSec (curveToKFrobModP p)
      (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1) 3 :=
  deRhamMap (curveFrobeniusSectionHomModP p (curveFrobeniusOverlap_leModP p)) 3
    (closedCartierOfBijective p (curveToKModP p)
      (Family.chartOpen (parametersModP p) 0 ⊓ Family.chartOpen (parametersModP p) 1) 3
      (curveAffineOpen_invCartier_bijective p hgood 0 _
        ((Family.chartOpen_isAffine (parametersModP p) 0).inf
          (Family.chartOpen_isAffine (parametersModP p) 1)) inf_le_left 3) ω)

private theorem curveFrobeniusSectionHomModP_overlapSections :
    curveFrobeniusSectionHomModP p (curveFrobeniusOverlap_leModP p) =
      (frobeniusOverlapRingSecEquiv p).toAlgHom.comp
        (FrobTwist.map (reducedOverlapSecEquiv p).symm.toAlgHom) := by
  apply frobTwist_algHom_ext p
  intro x
  change secBaseChange (curveToKModP p) (curveToKFrobModP p) (curveFrobeniusOverlap_leModP p) x *
      algebraMap (GenericFieldModP p)
        (Sec (curveToKFrobModP p)
          (Family.chartOpen (parametersFrobModP p) 0 ⊓ Family.chartOpen (parametersFrobModP p) 1)) 1 =
    frobeniusOverlapRingSecEquiv p
      (FrobTwist.map (reducedOverlapSecEquiv p).symm.toAlgHom
        (FrobTwist.tmul (GenericFieldModP p) p _ x 1))
  rw [map_one, mul_one, FrobTwist.map_tmul]
  simpa only [AlgEquiv.apply_symm_apply, AlgEquiv.coe_toAlgHom, FrobTwist.includeLeft_apply] using
    curveFrobeniusMapModP_overlap p ((reducedOverlapSecEquiv p).symm x)

theorem curveFrobeniusSectionHomModP_overlapGeneric :
    (twistedGenericFiberMapModP p).comp
        (curveFrobeniusSectionHomModP p (curveFrobeniusOverlap_leModP p)) =
      FrobTwist.map (genericFiberMapModP p) := by
  rw [curveFrobeniusSectionHomModP_overlapSections, ← AlgHom.comp_assoc,
    frobeniusOverlapGeneric_square, ← FrobTwist.map_comp]
  rfl

variable (h6 : (6 : ZMod p) ≠ 0)

private theorem curveCover_invCartier_bijective
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) {q : ℕ} (α : Fin (q + 1) → Fin 60) :
    Function.Bijective (invCartier (GenericFieldModP p) p
      (Sec (curveToKModP p) ((curveJacobianCoverModP p h6).inter α)) 3) :=
  curveAffineOpen_invCartier_bijective p hgood (curveCoverEquiv (α 0)).1 _
    ((curveJacobianCoverModP p h6).inter_isAffine α)
    ((opensInter_le (curveJacobianCoverModP p h6).open_ α 0).trans
      (curveJacobianOpen_le (parametersModP p) (genericFModP p) _ _)) 3

private theorem realizedGammaCochain_eq
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) (α : Fin 2 → Fin 60) :
    pulledAmbientCartierCochainModP p h6 a α =
      deRhamMap (curveFrobeniusSectionHomModP p (curveFrobeniusInter_leModP p h6 α)) 3
        (closedCartierOfBijective p (curveToKModP p) ((curveJacobianCoverModP p h6).inter α) 3
          (curveCover_invCartier_bijective p h6 hgood α)
          ⟨(closedPullbackGammaModP p h6 a).val α,
            congrFun (closedPullbackGammaModP p h6 a).deRham_closed α⟩) :=
  (congrFun (curveFrobeniusIntrinsicCochainMapModP_cartier p h6 a).symm α).trans <|
    congrArg (deRhamMap (curveFrobeniusSectionHomModP p (curveFrobeniusInter_leModP p h6 α)) 3)
      (intrinsicPulledCartier_eq_cartierOfBijective p h6 a α
        (curveCover_invCartier_bijective p h6 hgood α))

def cartierTwoOpenLiftModP
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    TwoOpenLift (curveToKFrobModP p)
      (Family.chartOpen (parametersFrobModP p) 0)
      (Family.chartOpen (parametersFrobModP p) 1)
      (twistedCurveJacobianCoverModP p h6).open_ 3
      (pulledAmbientCartierCochainModP p h6 a) :=
  frobCartierTwoOpenLift p (curveToKModP p) (curveToKFrobModP p) (curveFrobeniusMapModP p)
    (fun h ↦ curveFrobeniusSectionHomModP p h) 3
    (fun hU hW h₁ h₂ ↦ curveFrobeniusSectionHomModP_deRham_natural p hU hW h₁ h₂ 3)
    (Family.chartOpen (parametersModP p) 0) (Family.chartOpen (parametersModP p) 1)
    (Family.chartOpen (parametersFrobModP p) 0) (Family.chartOpen (parametersFrobModP p) 1)
    (curveJacobianCoverModP p h6).open_ (twistedCurveJacobianCoverModP p h6).open_
    (Family.chartOpen_isAffine (parametersModP p) 0)
    (Family.chartOpen_isAffine (parametersModP p) 1)
    (curveJacobianCoverModP p h6).isAffine
    (curveFrobeniusMapModP_chartOpen_le p 0) (curveFrobeniusMapModP_chartOpen_le p 1)
    (curveFrobeniusOverlap_leModP p)
    (curveFrobeniusMapModP_cover_le p h6) (curveFrobeniusInter_leModP p h6)
    (curveCover_invCartier_bijective p h6 hgood)
    (fun V hV hle ↦ curveAffineOpen_invCartier_bijective p hgood 0 V hV hle 3)
    (fun V hV hle ↦ curveAffineOpen_invCartier_bijective p hgood 1 V hV hle 3)
    (closedPullbackGammaModP p h6 a).val (closedPullbackGammaModP p h6 a).deRham_closed
    (pulledAmbientCartierCochainModP p h6 a) (realizedGammaCochain_eq p h6 hgood a)
    (closedTwoOpenRepresentativeModP p hgood h6 a)

theorem cartierTwoOpenLiftModP_overlap
    (hgood : ¬ (p : ℤ) ∣ curveSmoothBadInteger) (a : Fin 33) :
    (cartierTwoOpenLiftModP p h6 hgood a).θ₀inf =
      overlapRealizedCartierModP p hgood
        ⟨(closedTwoOpenRepresentativeModP p hgood h6 a).θ₀inf,
          (closedTwoOpenRepresentativeModP p hgood h6 a).closedOverlap⟩ := rfl

end CurveFrobeniusOverlap

end QcrCartierLocal
