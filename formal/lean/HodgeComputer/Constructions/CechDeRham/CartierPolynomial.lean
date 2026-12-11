import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Relative Frobenius and polynomial Cartier constructions

The Frobenius twist uses a separate copy of the coefficient ring with its Frobenius
algebra structure. Its external base action comes from the ordinary right factor,
so no inverse to coefficient Frobenius or perfectness assumption is used.

This file defines the Frobenius-linear local complex, its graded cohomology product,
and intrinsic inverse Cartier in every degree, with multiplicativity and naturality.
Polynomial coefficient extraction and closed inverse representatives give the intrinsic
Cartier isomorphism. A Frobenius-linear monomial contraction proves its homotopy identity
in every degree and supplies an explicit primitive in positive top degree.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- A copy of the base ring with structural map given by Frobenius. -/
def FrobScalar (R : Type u) (_p : ℕ) : Type u := R

namespace FrobScalar

instance : CommRing (FrobScalar R p) := inferInstanceAs (CommRing R)

/-- The identity of underlying rings, distinct from the Frobenius structural map. -/
def of : R ≃+* FrobScalar R p := RingEquiv.refl R

instance : Algebra R (FrobScalar R p) :=
  ((of R p).toRingHom.comp (frobenius R p)).toAlgebra

end FrobScalar

variable (A : Type v) [CommRing A] [Algebra R A]

include R in
omit [Fact p.Prime] in
/-- The prime vanishes in every base algebra, including the zero algebra. -/
lemma algebra_prime_eq_zero : (p : A) = 0 := by
  rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]

/-- The `p`th-power ring map on a base algebra. This also covers the zero algebra. -/
def algebraFrobenius : A →+* A where
  toFun a := a ^ p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p
  map_add' a b := by
    rw [add_pow_prime_eq (Fact.out : p.Prime), algebra_prime_eq_zero R p A]
    simp

/-- A copy of an algebra whose structural map is followed by Frobenius. -/
def FrobTarget (_R : Type u) (_p : ℕ) (A : Type v) : Type v := A

namespace FrobTarget

instance : CommRing (FrobTarget R p A) := inferInstanceAs (CommRing A)

/-- Identity on the underlying rings. -/
def of : A ≃+* FrobTarget R p A := RingEquiv.refl A

instance : Algebra R (FrobTarget R p A) :=
  ((of R p A).toRingHom.comp ((algebraFrobenius R p A).comp (algebraMap R A))).toAlgebra

/-- Absolute Frobenius, linear for the twisted target action. -/
def power : A →ₐ[R] FrobTarget R p A where
  __ := (of R p A).toRingHom.comp (algebraFrobenius R p A)
  commutes' _ := rfl

/-- Inclusion of Frobenius-twisted coefficients in the Frobenius-twisted target. -/
def scalar : FrobScalar R p →ₐ[R] FrobTarget R p A where
  __ := (of R p A).toRingHom.comp ((algebraMap R A).comp (FrobScalar.of R p).symm)
  commutes' r := by
    change algebraMap R A (r ^ p) = (algebraMap R A r) ^ p
    exact map_pow _ _ _

end FrobTarget

/-- Relative Frobenius twist `A ⊗_{R,F_R} R`, with the ordinary right-factor base action. -/
def FrobTwist : Type (max u v) := TensorProduct R A (FrobScalar R p)

namespace FrobTwist

instance : CommRing (FrobTwist R p A) :=
  inferInstanceAs (CommRing (TensorProduct R A (FrobScalar R p)))

instance : Algebra R (FrobTwist R p A) :=
  ((Algebra.TensorProduct.includeRight : FrobScalar R p →ₐ[R]
    TensorProduct R A (FrobScalar R p)).toRingHom.comp (FrobScalar.of R p)).toAlgebra

/-- A pure tensor, with its right coefficient viewed in the ordinary base ring. -/
def tmul (a : A) (r : R) : FrobTwist R p A :=
  TensorProduct.tmul R a (FrobScalar.of R p r)

@[simp]
lemma algebraMap_eq_tmul (r : R) : algebraMap R (FrobTwist R p A) r = tmul R p A 1 r :=
  rfl

/-- Induction on the additive generators of the twist. -/
@[elab_as_elim]
lemma induction_on {P : FrobTwist R p A → Prop} (x : FrobTwist R p A)
    (pure : ∀ a r, P (tmul R p A a r))
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  TensorProduct.inductionOn x (fun a r ↦ pure a ((FrobScalar.of R p).symm r)) add

/-- The relative Frobenius map sends `a ⊗ r` to `r • a^p`. -/
def relFrob : FrobTwist R p A →ₐ[R] A where
  __ := (FrobTarget.of R p A).symm.toRingHom.comp
    (Algebra.TensorProduct.lift (FrobTarget.power R p A) (FrobTarget.scalar R p A)
      (fun _ _ ↦ Commute.all _ _)).toRingHom
  commutes' r := by
    change (1 : A) ^ p * algebraMap R A r = algebraMap R A r
    simp

@[simp]
lemma relFrob_tmul (a : A) (r : R) :
    relFrob R p A (tmul R p A a r) = r • a ^ p := by
  change a ^ p * algebraMap R A r = r • a ^ p
  rw [Algebra.smul_def, mul_comm]

variable {R p A} {B : Type v} [CommRing B] [Algebra R B]

/-- Base change of an algebra homomorphism to Frobenius twists. -/
def map (f : A →ₐ[R] B) : FrobTwist R p A →ₐ[R] FrobTwist R p B where
  __ := (Algebra.TensorProduct.map f (AlgHom.id R (FrobScalar R p))).toRingHom
  commutes' r := by
    change (Algebra.TensorProduct.map f (AlgHom.id R (FrobScalar R p)))
      (TensorProduct.tmul R 1 (FrobScalar.of R p r)) =
        TensorProduct.tmul R 1 (FrobScalar.of R p r)
    simp

@[simp]
lemma map_tmul (f : A →ₐ[R] B) (a : A) (r : R) :
    map f (tmul R p A a r) = tmul R p B (f a) r := by
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- Relative Frobenius is natural in the algebra. -/
lemma relFrob_natural (f : A →ₐ[R] B) :
    (relFrob R p B).comp (map f) = f.comp (relFrob R p A) := by
  ext x
  induction x using induction_on with
  | pure a r => simp [map_smul]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

@[simp]
lemma map_id : map (p := p) (AlgHom.id R A) = AlgHom.id R (FrobTwist R p A) := by
  apply AlgHom.ext
  intro x
  induction x using induction_on with
  | pure a r => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

lemma map_comp {C : Type v} [CommRing C] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) : map (p := p) (g.comp f) = (map g).comp (map f) := by
  apply AlgHom.ext
  intro x
  induction x using induction_on with
  | pure a r => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end FrobTwist

/-- Relative Frobenius with the twist argument inferred from its algebra. -/
abbrev relFrob : FrobTwist R p A →ₐ[R] A := FrobTwist.relFrob R p A

/-- Polynomial base change to the Frobenius twist, as an equivalence of rings. -/
def polynomialTwistRingEquiv (σ : Type v) :
    FrobTwist R p (MvPolynomial σ R) ≃+* MvPolynomial σ R :=
  (Algebra.TensorProduct.comm R (MvPolynomial σ R) (FrobScalar R p)).toRingEquiv.trans
    ((MvPolynomial.algebraTensorAlgEquiv R (FrobScalar R p)).toRingEquiv.trans
      (MvPolynomial.mapEquiv σ (FrobScalar.of R p).symm))

/-- A polynomial algebra is isomorphic to its relative Frobenius twist over any base.
Coefficients use the right tensor factor; variables map to `X i ⊗ 1`. -/
def polynomialTwistEquiv (σ : Type v) :
    MvPolynomial σ R ≃ₐ[R] FrobTwist R p (MvPolynomial σ R) :=
  AlgEquiv.symm {
    __ := polynomialTwistRingEquiv R p σ
    commutes' r := by
      change (MvPolynomial.mapEquiv σ (FrobScalar.of R p).symm)
        (MvPolynomial.algebraTensorAlgEquiv R (FrobScalar R p)
          (TensorProduct.tmul R (FrobScalar.of R p r) 1)) = MvPolynomial.C r
      simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.mapEquiv_apply,
        Algebra.smul_def]
  }

/-- The differential of every relative Frobenius value is zero. -/
lemma kaehlerD_relFrob (x : FrobTwist R p A) :
    KaehlerDifferential.D R A (relFrob R p A x) = 0 := by
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [relFrob, FrobTwist.relFrob_tmul, Derivation.map_smul, Derivation.leibniz_pow]
    rw [← Nat.cast_smul_eq_nsmul A, algebra_prime_eq_zero R p A, zero_smul, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Multiplication by a closed scalar commutes with the exterior derivative. -/
lemma deRhamDiff_smul_of_kaehlerD_eq_zero (a : A)
    (ha : KaehlerDifferential.D R A a = 0) (r : ℕ) (ω : deRhamModule R A r) :
    deRhamDiff R A r (a • ω) = a • deRhamDiff R A r ω := by
  apply Subtype.ext
  change deRhamTotalDiff R A (a • ω.val) = a • deRhamTotalDiff R A ω.val
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, ha, map_zero,
    zero_mul, zero_add, AlgHom.commutes, ← Algebra.smul_def]

/-- Relative Frobenius makes every differential-form module a module over the twist. -/
instance deRhamFrobModule (r : ℕ) :
    Module (FrobTwist R p A) (deRhamModule R A r) :=
  Module.compHom (deRhamModule R A r) (relFrob R p A).toRingHom

instance deRhamFrobModule_isScalarTower (r : ℕ) :
    IsScalarTower R (FrobTwist R p A) (deRhamModule R A r) :=
  IsScalarTower.of_algebraMap_smul fun a ω ↦ by
    change relFrob R p A (algebraMap R (FrobTwist R p A) a) • ω = a • ω
    rw [AlgHom.commutes, algebraMap_smul]

/-- The exterior derivative is linear over the relative Frobenius twist. -/
def deRhamFrobDiff (r : ℕ) :
    deRhamModule R A r →ₗ[FrobTwist R p A] deRhamModule R A (r + 1) where
  toFun := deRhamDiff R A r
  map_add' := map_add _
  map_smul' x ω :=
    deRhamDiff_smul_of_kaehlerD_eq_zero R A (relFrob R p A x) (kaehlerD_relFrob R p A x) r ω

/-- The local de Rham complex with its relative Frobenius scalar structure. -/
def deRhamFrobComplex : KComplex (FrobTwist R p A) :=
  KComplex.ofNat (deRhamModule R A) (deRhamFrobDiff R p A)
    (fun r ↦ LinearMap.ext fun ω ↦
      LinearMap.congr_fun (deRhamDiff_comp_eq_zero R A r) ω)

variable {p} in
/-- Local de Rham cohomology, viewed as a module over the relative Frobenius twist. -/
abbrev H_dR_local (r : ℕ) := (deRhamFrobComplex R p A).H (Int.ofNat r)

instance H_dR_local.baseModule (r : ℕ) : Module R (H_dR_local (p := p) R A r) :=
  Module.compHom _ (algebraMap R (FrobTwist R p A))

instance H_dR_local.baseScalarTower (r : ℕ) :
    IsScalarTower R (FrobTwist R p A) (H_dR_local (p := p) R A r) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The ordered coordinate-wedge basis of polynomial differential forms. -/
def polyFormBasis (n r : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) r) (MvPolynomial (Fin n) R)
      (deRhamModule R (MvPolynomial (Fin n) R) r) :=
  (KaehlerDifferential.mvPolynomialBasis R (Fin n)).exteriorPower r

/-- The exponent vector obtained by dividing all entries by `p`. -/
def polyCartierQuotient {n : ℕ} (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapRange (· / p) (Nat.zero_div p)

/-- The monomial exponents retained by Cartier in the coordinate wedge `S`. -/
def polyCartierDigits {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) : Prop :=
  ∀ i, d i % p = if i ∈ S then p - 1 else 0

instance polyCartierDigits_decidable {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    Decidable (polyCartierDigits p S d) :=
  inferInstanceAs (Decidable (∀ i, d i % p = if i ∈ S then p - 1 else 0))

/-- Insert the powers contributed by Frobenius and by the wedged coordinates. -/
def polyInvCartierExponent {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i ↦ p * d i + if i ∈ S then p - 1 else 0)
    (fun i _ ↦ Finset.mem_univ i)

omit [Fact p.Prime] in
@[simp]
lemma polyInvCartierExponent_apply {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (i : Fin n) : polyInvCartierExponent p S d i = p * d i + if i ∈ S then p - 1 else 0 :=
  rfl

lemma polyInvCartierExponent_digits {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    polyCartierDigits p S (polyInvCartierExponent p S d) := by
  intro i
  simp only [polyInvCartierExponent_apply, Nat.add_mod, Nat.mul_mod_right, zero_add]
  simp only [Nat.mod_mod]
  split_ifs
  · exact Nat.mod_eq_of_lt (show p - 1 < p from
      Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)
  · exact Nat.zero_mod p

lemma polyCartierQuotient_invExponent {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    polyCartierQuotient p (polyInvCartierExponent p S d) = d := by
  ext i
  change (p * d i + if i ∈ S then p - 1 else 0) / p = d i
  have hp := (Fact.out : p.Prime).pos
  rw [Nat.mul_add_div hp]
  split_ifs
  · rw [Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), add_zero]
  · simp

/-- Monomial extraction on the coefficient of one coordinate wedge. -/
def polyCoefficientCartier {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R := by
  classical
  exact (Finsupp.linearCombination R fun d ↦
    if polyCartierDigits p S d then MvPolynomial.monomial (polyCartierQuotient p d) (1 : R)
      else 0).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The polynomial representative of inverse Cartier on one coordinate wedge. -/
def polyCoefficientInvCartier {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  (Finsupp.linearCombination R fun d ↦
    MvPolynomial.monomial (polyInvCartierExponent p S d) (1 : R)).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [CharP R p] [Fact p.Prime] in
lemma polyCoefficientCartier_monomial {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (a : R) : polyCoefficientCartier R p S (MvPolynomial.monomial d a) =
      if polyCartierDigits p S d then MvPolynomial.monomial (polyCartierQuotient p d) a
      else 0 := by
  classical
  change Finsupp.linearCombination R _ (Finsupp.single d a) = _
  rw [Finsupp.linearCombination_single]
  split_ifs <;> simp [MvPolynomial.smul_monomial]

omit [CharP R p] [Fact p.Prime] in
@[simp]
lemma polyCoefficientInvCartier_monomial {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (a : R) : polyCoefficientInvCartier R p S (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (polyInvCartierExponent p S d) a := by
  change Finsupp.linearCombination R _ (Finsupp.single d a) = _
  rw [Finsupp.linearCombination_single]
  simp [MvPolynomial.smul_monomial]

omit [CharP R p] in
lemma polyCoefficientCartier_comp_invCartier {n : ℕ} (S : Finset (Fin n))
    (f : MvPolynomial (Fin n) R) :
    polyCoefficientCartier R p S (polyCoefficientInvCartier R p S f) = f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial d a =>
    change polyCoefficientCartier R p S
      (polyCoefficientInvCartier R p S (MvPolynomial.monomial d a)) = _
    rw [polyCoefficientInvCartier_monomial, polyCoefficientCartier_monomial,
      ite_eq_left (polyInvCartierExponent_digits p S d), polyCartierQuotient_invExponent]

/-- Extend coefficient maps to polynomial forms by the ordered coordinate-wedge basis. -/
def polyFormMap (n r : ℕ)
    (f : Set.powersetCard (Fin n) r → MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R) :
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r :=
  (Finsupp.lsum R fun S ↦
    ((LinearMap.toSpanSingleton (MvPolynomial (Fin n) R) _
      (polyFormBasis R n r S)).restrictScalars R).comp (f S)).comp ((polyFormBasis R n r).repr.toLinearMap.restrictScalars R)

/-- The explicit polynomial Cartier operator on differential forms. -/
def polyCartier (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r :=
  polyFormMap R n r (fun S ↦ polyCoefficientCartier R p S.val)

/-- A coordinate representative of inverse Cartier, before taking its cohomology class. -/
def polyInvCartierRepresentative (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r :=
  polyFormMap R n r (fun S ↦ polyCoefficientInvCartier R p S.val)

omit [CharP R p] [Fact p.Prime] in
lemma polyFormMap_smul_basis (n r : ℕ)
    (f : Set.powersetCard (Fin n) r → MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R)
    (S : Set.powersetCard (Fin n) r) (a : MvPolynomial (Fin n) R) :
    polyFormMap R n r f (a • polyFormBasis R n r S) = f S a • polyFormBasis R n r S := by
  change Finsupp.lsum R _ ((polyFormBasis R n r).repr (a • polyFormBasis R n r S)) = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.lsum_single]
  rfl

omit [CharP R p] in
/-- Extraction is a left inverse to the explicit polynomial inverse representative. -/
lemma polyCartier_comp_invCartierRepresentative (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyCartier R p n r (polyInvCartierRepresentative R p n r ω) = ω := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single S a =>
    rw [Module.Basis.repr_symm_single]
    change polyFormMap R n r _ (polyFormMap R n r _ (a • polyFormBasis R n r S)) = _
    rw [polyFormMap_smul_basis, polyFormMap_smul_basis,
      polyCoefficientCartier_comp_invCartier]

/-- The closed one-form representing inverse Cartier on `d(a ⊗ 1)`. -/
def invCartierOneForm (a : A) : deRhamModule R A 1 :=
  ⟨a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a),
    Submodule.smul_mem _ _ (by simp)⟩

omit [CharP R p] [Fact p.Prime] in
lemma invCartierOneForm_closed (a : A) :
    deRhamDiff R A 1 (invCartierOneForm R p A a) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff R A
    (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) = 0
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    Derivation.leibniz_pow, map_nsmul, map_smul, deRhamTotalDiff_ι_D, mul_zero, add_zero,
    smul_mul_assoc, smul_mul_assoc]
  simp

/-- The local degree-one class prescribed by the intrinsic inverse Cartier formula. -/
def invCartierOneClass (a : A) : H_dR_local (p := p) R A 1 :=
  (deRhamFrobComplex R p A).mkH 1 (invCartierOneForm R p A a)
    (invCartierOneForm_closed R p A a)

/-- The integral polynomial `((X+Y)^p-X^p-Y^p)/p`, with no division in the base ring. -/
def cartierAdditivityPolynomial : MvPolynomial (Fin 2) ℤ :=
  ∑ k ∈ Finset.Ioo 0 p,
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ k *
      MvPolynomial.X 1 ^ (p - k) * MvPolynomial.C ((p.choose k / p : ℕ) : ℤ)

/-- Multiplying the integral correction polynomial by `p` recovers the binomial numerator. -/
lemma cartierAdditivityPolynomial_mul_prime :
    (p : MvPolynomial (Fin 2) ℤ) * cartierAdditivityPolynomial p =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p := by
  have h := add_pow_prime_eq' (R := MvPolynomial (Fin 2) ℤ) (Fact.out : p.Prime)
    (MvPolynomial.X 0) (MvPolynomial.X 1)
  dsimp [cartierAdditivityPolynomial]
  rw [h]
  abel

omit [CharP R p] [Fact p.Prime] in
/-- The intrinsic inverse-Cartier generator is natural before taking its class. -/
lemma invCartierOneForm_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (a : A) :
    deRhamMap f 1 (invCartierOneForm R p A a) = invCartierOneForm R p B (f a) := by
  apply Subtype.ext
  change deRhamAlgMap f (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) =
    f a ^ (p - 1) • ExteriorAlgebra.ι B (KaehlerDifferential.D R B (f a))
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
    kaehlerMap_D, map_pow, ← Algebra.smul_def]

@[simp]
lemma polynomialTwistEquiv_X (σ : Type v) (i : σ) :
    polynomialTwistEquiv R p σ (MvPolynomial.X i) =
      FrobTwist.tmul R p (MvPolynomial σ R) (MvPolynomial.X i) 1 := by
  apply (polynomialTwistEquiv R p σ).symm.injective
  change (polynomialTwistEquiv R p σ).symm
    (polynomialTwistEquiv R p σ (MvPolynomial.X i)) =
    (MvPolynomial.mapEquiv σ (FrobScalar.of R p).symm)
      (MvPolynomial.algebraTensorAlgEquiv R (FrobScalar R p)
        (TensorProduct.tmul R (FrobScalar.of R p 1) (MvPolynomial.X i)))
  simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.mapEquiv_apply]

/-- The partial derivatives of the integral correction polynomial. -/
lemma cartierAdditivityPolynomial_pderiv (i : Fin 2) :
    MvPolynomial.pderiv i (cartierAdditivityPolynomial p) =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) -
        MvPolynomial.X i ^ (p - 1) := by
  have h := congrArg (MvPolynomial.pderiv i) (cartierAdditivityPolynomial_mul_prime p)
  have hp : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 2) ℤ ↦ f.coeff 0) h0
    have hz : (p : ℤ) = 0 := by simpa using hc
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) hz
  apply mul_left_cancel₀ hp
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul] at h <;>
    linear_combination h

/-- Chain rule for evaluating a two-variable integral polynomial in a relative algebra. -/
lemma kaehlerD_eval_two (a b : A) (f : MvPolynomial (Fin 2) ℤ) :
    let e := MvPolynomial.eval₂Hom (Int.castRingHom A) (fun i : Fin 2 ↦ if i = 0 then a else b)
    KaehlerDifferential.D R A (e f) =
      e (MvPolynomial.pderiv 0 f) • KaehlerDifferential.D R A a +
        e (MvPolynomial.pderiv 1 f) • KaehlerDifferential.D R A b := by
  let e := MvPolynomial.eval₂Hom (Int.castRingHom A) (fun i : Fin 2 ↦ if i = 0 then a else b)
  change KaehlerDifferential.D R A (e f) =
    e (MvPolynomial.pderiv 0 f) • KaehlerDifferential.D R A a +
      e (MvPolynomial.pderiv 1 f) • KaehlerDifferential.D R A b
  induction f using MvPolynomial.induction_on with
  | C c => simp [e]
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_smul]
    abel
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, hf]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [e, smul_add, add_smul] <;> module

/-- The total exponent, including the differential of every wedged coordinate. -/
def polyCartierWeight {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) (i : Fin n) : ℕ :=
  d i + if i ∈ S then 1 else 0

/-- Coordinates whose total exponent is nonzero modulo `p`. -/
def polyCartierNonzeroWeights {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ polyCartierWeight S d i % p ≠ 0

/-- Integration on one monomial in an ordered coordinate wedge. The first coordinate
with nonzero weight modulo `p` is contracted, with its Koszul sign and inverse weight. -/
def polyCartierHomotopyMonomial (n r : ℕ) (S : Set.powersetCard (Fin n) (r + 1))
    (d : Fin n →₀ ℕ) : deRhamModule R (MvPolynomial (Fin n) R) r := by
  classical
  let bad := polyCartierNonzeroWeights p S.val d
  exact if hb : bad.Nonempty then
    let i := bad.min' hb
    if hi : i ∈ S.val then
      let T : Set.powersetCard (Fin n) r :=
        ⟨S.val.erase i, by
          change (S.val.erase i).card = r
          rw [Finset.card_erase_of_mem hi, S.property]
          omega⟩
      let sign : R := (-1) ^ (S.val.filter (fun j ↦ j < i)).card
      let coeff : R := sign *
        ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹)
      MvPolynomial.monomial (d + Finsupp.single i 1) coeff • polyFormBasis R n r T
    else 0
  else 0

/-- The explicit polynomial integration homotopy on all forms, extended linearly
from its monomial values. It lowers form degree by one. -/
def polyCartierHomotopy (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) (r + 1) →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r :=
  (Finsupp.lsum R fun S ↦
    (Finsupp.linearCombination R (polyCartierHomotopyMonomial R p n r S)).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).comp
    ((polyFormBasis R n (r + 1)).repr.toLinearMap.restrictScalars R)

/-- Evaluate the integral correction polynomial without dividing in the base ring. -/
def cartierAdditivityCorrection (a b : A) : A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A)
    (fun i : Fin 2 ↦ if i = 0 then a else b) (cartierAdditivityPolynomial p)

omit [CharP R p] in
/-- The integral correction witnesses additivity of inverse Cartier modulo exact forms. -/
lemma kaehlerD_cartierAdditivityCorrection (a b : A) :
    KaehlerDifferential.D R A (cartierAdditivityCorrection p A a b) =
      (a + b) ^ (p - 1) • KaehlerDifferential.D R A (a + b) -
        a ^ (p - 1) • KaehlerDifferential.D R A a -
        b ^ (p - 1) • KaehlerDifferential.D R A b := by
  unfold cartierAdditivityCorrection
  rw [kaehlerD_eval_two]
  rw [cartierAdditivityPolynomial_pderiv, cartierAdditivityPolynomial_pderiv]
  let e := MvPolynomial.eval₂Hom (Int.castRingHom A)
    (fun i : Fin 2 ↦ if i = 0 then a else b)
  change e (((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1)) -
      MvPolynomial.X 0 ^ (p - 1)) • KaehlerDifferential.D R A a +
    e (((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1)) -
      MvPolynomial.X 1 ^ (p - 1)) • KaehlerDifferential.D R A b = _
  have he0 : e (MvPolynomial.X 0) = a := by simp [e]
  have he1 : e (MvPolynomial.X 1) = b := by simp [e]
  simp only [map_sub, map_pow, map_add, he0, he1, sub_smul, smul_add]
  abel

/-- A scalar, regarded as a differential form of degree zero. -/
def deRhamZeroForm (a : A) : deRhamModule R A 0 :=
  ⟨algebraMap A (DeRhamAlg R A) a, by
    change algebraMap A (DeRhamAlg R A) a ∈ (1 : Submodule A (DeRhamAlg R A))
    exact Submodule.mem_one.mpr ⟨a, rfl⟩⟩

omit [CharP R p] in
/-- Explicit exactness of the additive defect of inverse-Cartier generators. -/
lemma invCartierOneForm_add_exact (a b : A) :
    invCartierOneForm R p A (a + b) - invCartierOneForm R p A a -
        invCartierOneForm R p A b =
      deRhamDiff R A 0 (deRhamZeroForm R A (cartierAdditivityCorrection p A a b)) := by
  apply Subtype.ext
  have h := congrArg (ExteriorAlgebra.ι A) (kaehlerD_cartierAdditivityCorrection R p A a b)
  simp only [map_sub, map_smul] at h
  exact (deRhamTotalDiff_algebraMap R A _).trans h |>.symm

/-- Addition of cocycles induces addition of their cohomology classes. -/
lemma KComplex.mkH_add {K : Type u} [CommRing K] (C : KComplex.{u, v} K) (n : ℤ)
    (x y : C.obj n) (hx : C.d n x = 0) (hy : C.d n y = 0) :
    C.mkH n (x + y) (by rw [map_add, hx, hy, add_zero]) =
      C.mkH n x hx + C.mkH n y hy := rfl

/-- The intrinsic degree-one inverse-Cartier formula is additive in cohomology. -/
lemma invCartierOneClass_add (a b : A) :
    invCartierOneClass R p A (a + b) =
      invCartierOneClass R p A a + invCartierOneClass R p A b := by
  unfold invCartierOneClass
  refine Eq.trans ?_ (KComplex.mkH_add (deRhamFrobComplex R p A) 1
    (invCartierOneForm R p A a) (invCartierOneForm R p A b)
    (invCartierOneForm_closed R p A a) (invCartierOneForm_closed R p A b))
  apply ((deRhamFrobComplex R p A).mkH_eq_mkH_iff 1 _ _ _ _).mpr
  apply ((deRhamFrobComplex R p A).mem_boundaries_succ_iff 0 _).mpr
  refine ⟨deRhamZeroForm R A (cartierAdditivityCorrection p A a b), ?_⟩
  change deRhamDiff R A 0 (deRhamZeroForm R A (cartierAdditivityCorrection p A a b)) =
    invCartierOneForm R p A (a + b) -
      (invCartierOneForm R p A a + invCartierOneForm R p A b)
  exact (invCartierOneForm_add_exact R p A a b).symm.trans
    (sub_add_eq_sub_sub _ _ _).symm

/-- Cartier extraction kills a partial derivative in a wedged coordinate. -/
lemma polyCoefficientCartier_pderiv {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) (f : MvPolynomial (Fin n) R) :
    polyCoefficientCartier R p S (MvPolynomial.pderiv i f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | monomial d a =>
    rw [MvPolynomial.pderiv_monomial, polyCoefficientCartier_monomial]
    split_ifs with h
    · have hdigit := h i
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hi, ite_true] at hdigit
      by_cases hd : d i = 0
      · simp [hd]
      · have hpos : 0 < d i := Nat.pos_of_ne_zero hd
        have hmod : d i % p = 0 := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos]
          rw [Nat.add_mod, hdigit, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
            Nat.sub_add_cancel (Fact.out : p.Prime).one_le, Nat.mod_self]
        have hz : (d i : R) = 0 :=
          (CharP.cast_eq_zero_iff R p (d i)).mpr (Nat.dvd_of_mod_eq_zero hmod)
        rw [hz, mul_zero, map_zero]
    · rfl

/-- Pullback of forms is semilinear for the corresponding map of Frobenius twists. -/
def deRhamFrobMap {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) :
    deRhamModule R A r →ₛₗ[(FrobTwist.map (p := p) f).toRingHom] deRhamModule R B r where
  toFun := deRhamMap f r
  map_add' := map_add _
  map_smul' c ω := by
    apply Subtype.ext
    change deRhamAlgMap f (relFrob R p A c • ω.val) =
      relFrob R p B (FrobTwist.map f c) • (deRhamMap f r ω).val
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap]
    have h := AlgHom.congr_fun (FrobTwist.relFrob_natural f) c
    change relFrob R p B (FrobTwist.map f c) = f (relFrob R p A c) at h
    rw [h, ← Algebra.smul_def]
    rfl

/-- The same semilinear pullback, including the zero objects in negative degrees. -/
def deRhamFrobMapInt {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (k : ℤ) :
    (deRhamFrobComplex R p A).obj k →ₛₗ[(FrobTwist.map (p := p) f).toRingHom]
      (deRhamFrobComplex R p B).obj k :=
  match k with
  | .ofNat r => deRhamFrobMap R p A f r
  | .negSucc _ => 0

/-- Semilinear pullback commutes with the differential in every degree. -/
lemma deRhamFrobMapInt_diff {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (k : ℤ) (ω : (deRhamFrobComplex R p A).obj k) :
    (deRhamFrobComplex R p B).d k (deRhamFrobMapInt R p A f k ω) =
      deRhamFrobMapInt R p A f (k + 1) ((deRhamFrobComplex R p A).d k ω) := by
  cases k with
  | ofNat r => exact (deRhamMap_diff f r ω).symm
  | negSucc k =>
    cases k with
    | zero => exact (map_zero _).symm
    | succ k => rfl

namespace H_dR_local

/-- Functoriality of local cohomology, with the actual map of twists as scalar map. -/
def map {B : Type v} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (r : ℕ) :
    H_dR_local (p := p) R A r →ₛₗ[(FrobTwist.map (p := p) f).toRingHom]
      H_dR_local (p := p) R B r :=
  Submodule.mapQ _ _
    ((deRhamFrobMapInt R p A f (Int.ofNat r)).restrict fun ω hω ↦ by
      change (deRhamFrobComplex R p B).d _ _ = 0
      rw [deRhamFrobMapInt_diff, hω, map_zero])
    (by
      rintro ⟨ω, hω⟩ hb
      obtain ⟨η, hη⟩ : ω ∈ (deRhamFrobComplex R p A).boundaries (Int.ofNat r) := hb
      refine ⟨deRhamFrobMapInt R p A f (Int.ofNat r - 1) η, ?_⟩
      have hcomm (i j : ℤ) (h : i + 1 = j)
          (x : (deRhamFrobComplex R p A).obj i) :
          (deRhamFrobComplex R p B).dEq h (deRhamFrobMapInt R p A f i x) =
            deRhamFrobMapInt R p A f j ((deRhamFrobComplex R p A).dEq h x) := by
        subst j
        exact deRhamFrobMapInt_diff R p A f i x
      rw [hcomm, hη]
      rfl)

@[simp]
lemma map_mkH {B : Type v} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (r : ℕ) (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) :
    map R p A f r ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω hω) =
      (deRhamFrobComplex R p B).mkH (Int.ofNat r) (deRhamMap f r ω)
        (by
          change deRhamDiff R B r (deRhamMap f r ω) = 0
          rw [← deRhamMap_diff, hω, map_zero]) := rfl

lemma map_id (r : ℕ) (x : H_dR_local (p := p) R A r) :
    map R p A (AlgHom.id R A) r x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H ω =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact LinearMap.congr_fun (deRhamMap_id (K := R) (A := A) r) ω.val

lemma map_comp {B C : Type v} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) (r : ℕ) (x : H_dR_local (p := p) R A r) :
    map R p A (g.comp f) r x = map R p B g r (map R p A f r x) := by
  induction x using Submodule.Quotient.induction_on with
  | H ω =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact LinearMap.congr_fun (deRhamMap_comp g f r) ω.val

end H_dR_local

/-- The intrinsic degree-one class is natural under every base-algebra homomorphism. -/
lemma invCartierOneClass_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (a : A) :
    H_dR_local.map R p A f 1 (invCartierOneClass R p A a) =
      invCartierOneClass R p B (f a) := by
  unfold invCartierOneClass
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact invCartierOneForm_natural R p A f a

omit [CharP R p] in
/-- The inverse-Cartier generator satisfies the Frobenius Leibniz formula already on forms. -/
lemma invCartierOneForm_mul (a b : A) :
    invCartierOneForm R p A (a * b) =
      a ^ p • invCartierOneForm R p A b + b ^ p • invCartierOneForm R p A a := by
  apply Subtype.ext
  change (a * b) ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A (a * b)) =
    a ^ p • (b ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A b)) +
      b ^ p • (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a))
  rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_add, mul_pow]
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  simp only [smul_smul]
  have ha : a ^ (p - 1) * b ^ (p - 1) * a = a ^ p * b ^ (p - 1) := by
    calc
      _ = (a ^ (p - 1) * a) * b ^ (p - 1) := by ring
      _ = _ := by rw [← pow_succ, hp]
  have hb : a ^ (p - 1) * b ^ (p - 1) * b = b ^ p * a ^ (p - 1) := by
    calc
      _ = (b ^ (p - 1) * b) * a ^ (p - 1) := by ring
      _ = _ := by rw [← pow_succ, hp]
  rw [ha, hb]

/-- The degree-one inverse-Cartier class vanishes on base constants. -/
lemma invCartierOneClass_algebraMap (a : R) :
    invCartierOneClass R p A (algebraMap R A a) = 0 := by
  unfold invCartierOneClass
  have h : invCartierOneForm R p A (algebraMap R A a) = 0 := by
    apply Subtype.ext
    simp [invCartierOneForm]
  simp only [h, KComplex.mkH]
  rfl

/-- Degree-zero inverse Cartier sends a twisted scalar to its closed Frobenius value. -/
def invCartierZero : FrobTwist R p A →ₗ[FrobTwist R p A] H_dR_local (p := p) R A 0 where
  toFun c := (deRhamFrobComplex R p A).mkH 0 (deRhamZeroForm R A (relFrob R p A c))
    (by
      apply Subtype.ext
      change deRhamTotalDiff R A (algebraMap A (DeRhamAlg R A) (relFrob R p A c)) = 0
      rw [deRhamTotalDiff_algebraMap, kaehlerD_relFrob, map_zero])
  map_add' c d := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change algebraMap A (DeRhamAlg R A) (relFrob R p A (c + d)) =
      algebraMap A (DeRhamAlg R A) (relFrob R p A c) +
        algebraMap A (DeRhamAlg R A) (relFrob R p A d)
    rw [map_add, map_add]
  map_smul' c d := by
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change algebraMap A (DeRhamAlg R A) (relFrob R p A (c * d)) =
      relFrob R p A c • algebraMap A (DeRhamAlg R A) (relFrob R p A d)
    rw [map_mul, map_mul, Algebra.smul_def]

omit [Fact p.Prime] in
/-- Outside a coordinate wedge, every inverse-Cartier coefficient has zero derivative. -/
lemma polyCoefficientInvCartier_pderiv {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv i (polyCoefficientInvCartier R p S f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | monomial d a =>
    rw [polyCoefficientInvCartier_monomial, MvPolynomial.pderiv_monomial]
    have hz : (polyInvCartierExponent p S d i : R) = 0 := by
      simp only [polyInvCartierExponent_apply, hi, ite_false, add_zero, Nat.cast_mul,
        CharP.cast_eq_zero, zero_mul]
    rw [hz, mul_zero, map_zero]

omit [CharP R p] [Fact p.Prime] in
/-- Coordinate expression for the universal differential of a polynomial. -/
lemma polynomial_kaehlerD_eq_sum (n : ℕ) (f : MvPolynomial (Fin n) R) :
    KaehlerDifferential.D R (MvPolynomial (Fin n) R) f =
      ∑ i : Fin n, MvPolynomial.pderiv i f •
        KaehlerDifferential.D R (MvPolynomial (Fin n) R) (MvPolynomial.X i) := by
  classical
  apply (KaehlerDifferential.mvPolynomialBasis R (Fin n)).repr.injective
  apply Finsupp.ext
  intro j
  simp [KaehlerDifferential.mvPolynomialBasis_repr_apply, Finsupp.single_apply]

omit [CharP R p] [Fact p.Prime] in
/-- An exterior product of exact one-forms is closed. -/
lemma exactDifferentialWedge_closed (r : ℕ) (a : Fin r → A) :
    deRhamTotalDiff R A
      (ExteriorAlgebra.ιMulti A r (fun i ↦ KaehlerDifferential.D R A (a i))) = 0 := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply,
      ← map_one (algebraMap A (DeRhamAlg R A)), deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D]
    have htail := ih (fun i ↦ a i.succ)
    change deRhamTotalDiff R A
      (ExteriorAlgebra.ιMulti A r (fun i ↦ KaehlerDifferential.D R A (a i.succ))) = 0 at htail
    change 0 * _ + _ * deRhamTotalDiff R A
      (ExteriorAlgebra.ιMulti A r (fun i ↦ KaehlerDifferential.D R A (a i.succ))) = 0
    rw [htail, zero_mul, mul_zero, add_zero]

omit [CharP R p] [Fact p.Prime] in
/-- Every ordered coordinate-wedge basis element is closed. -/
lemma polyFormBasis_closed (n r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamDiff R (MvPolynomial (Fin n) R) r (polyFormBasis R n r S) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff R (MvPolynomial (Fin n) R) (polyFormBasis R n r S).val = 0
  simp only [polyFormBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family]
  change deRhamTotalDiff R (MvPolynomial (Fin n) R)
    (ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) r
      (fun i ↦ KaehlerDifferential.mvPolynomialBasis R (Fin n)
        (Set.powersetCard.ofFinEmbEquiv.symm S i))) = 0
  simp only [KaehlerDifferential.mvPolynomialBasis_apply]
  exact
    exactDifferentialWedge_closed R (MvPolynomial (Fin n) R) r
      (fun i ↦ MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S i))

omit [CharP R p] [Fact p.Prime] in
/-- The wedge of an inverse-Cartier generator with itself is zero in every characteristic. -/
lemma invCartierOneForm_wedge_self (a : A) :
    deRhamWedge R A 1 1 (invCartierOneForm R p A a) (invCartierOneForm R p A a) = 0 := by
  apply Subtype.ext
  change (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) *
    (a ^ (p - 1) • ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) = 0
  rw [smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]

omit [CharP R p] [Fact p.Prime] in
/-- Wedging a coordinate already present in an ordered coordinate wedge gives zero. -/
lemma polyFormBasis_coordinate_mul (n r : ℕ) (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∈ S.val) :
    ExteriorAlgebra.ι (MvPolynomial (Fin n) R)
      (KaehlerDifferential.D R (MvPolynomial (Fin n) R) (MvPolynomial.X i)) *
        (polyFormBasis R n r S).val = 0 := by
  classical
  let T : Set.powersetCard (Fin n) 1 := ⟨{i}, by simp⟩
  let b := KaehlerDifferential.mvPolynomialBasis R (Fin n)
  have hT : ExteriorAlgebra.ιMulti_family (MvPolynomial (Fin n) R) 1 b T =
      ExteriorAlgebra.ι (MvPolynomial (Fin n) R) (b i) := by
    rw [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    congr 1
    simp [T, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Finset.orderEmbOfFin_singleton]
  have hdis : ¬Disjoint T.val S.val := by
    simpa only [T, Finset.disjoint_singleton_left, not_not] using hi
  have h := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint
    (MvPolynomial (Fin n) R) b T S hdis
  rw [hT] at h
  simpa only [b, KaehlerDifferential.mvPolynomialBasis_apply, polyFormBasis,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe] using h

omit [Fact p.Prime] in
/-- Each inverse coefficient times its coordinate wedge is closed. -/
lemma polyCoefficientInvCartier_smul_basis_closed (n r : ℕ)
    (S : Set.powersetCard (Fin n) r) (f : MvPolynomial (Fin n) R) :
    deRhamDiff R (MvPolynomial (Fin n) R) r
      (polyCoefficientInvCartier R p S.val f • polyFormBasis R n r S) = 0 := by
  classical
  apply Subtype.ext
  change deRhamTotalDiff R (MvPolynomial (Fin n) R)
    (polyCoefficientInvCartier R p S.val f • (polyFormBasis R n r S).val) = 0
  have hclosed := congrArg Subtype.val (polyFormBasis_closed R n r S)
  change deRhamTotalDiff R (MvPolynomial (Fin n) R) (polyFormBasis R n r S).val = 0 at hclosed
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hclosed, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, polynomial_kaehlerD_eq_sum]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_mul_assoc]
  by_cases hi : i ∈ S.val
  · rw [polyFormBasis_coordinate_mul R n r S i hi, smul_zero]
  · rw [polyCoefficientInvCartier_pderiv R p S.val i hi f, zero_smul]

omit [Fact p.Prime] in
/-- The explicit inverse-Cartier representative is closed in every form degree. -/
lemma polyInvCartierRepresentative_closed (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    deRhamDiff R (MvPolynomial (Fin n) R) r
      (polyInvCartierRepresentative R p n r ω) = 0 := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    change deRhamDiff R (MvPolynomial (Fin n) R) r (polyFormMap R n r _
      (f • polyFormBasis R n r S)) = 0
    rw [polyFormMap_smul_basis]
    exact polyCoefficientInvCartier_smul_basis_closed R p n r S f

/-- The class of the coordinate inverse-Cartier representative. -/
def polyInvCartierClass (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    H_dR_local (p := p) R (MvPolynomial (Fin n) R) r :=
  (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r)
    (polyInvCartierRepresentative R p n r ω) (polyInvCartierRepresentative_closed R p n r ω)

/-- The underlying ring map into the left factor of the relative Frobenius twist.
Its base-ring action is Frobenius, so it is intentionally only a ring homomorphism. -/
def FrobTwist.includeLeft : A →+* FrobTwist R p A :=
  Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := FrobScalar R p)

@[simp]
lemma FrobTwist.includeLeft_apply (a : A) :
    FrobTwist.includeLeft R p A a = FrobTwist.tmul R p A a 1 := rfl

/-- Left base coefficients become Frobenius powers in the external base action. -/
lemma FrobTwist.includeLeft_algebraMap (r : R) :
    FrobTwist.includeLeft R p A (algebraMap R A r) =
      algebraMap R (FrobTwist R p A) (r ^ p) := by
  change TensorProduct.tmul R (algebraMap R A r) (1 : FrobScalar R p) =
    TensorProduct.tmul R (1 : A) (FrobScalar.of R p (r ^ p))
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  change TensorProduct.tmul R (1 : A) (FrobScalar.of R p (r ^ p) * 1) = _
  rw [mul_one]

@[simp]
lemma FrobTwist.tmul_mul_tmul (a b : A) (r s : R) :
    FrobTwist.tmul R p A a r * FrobTwist.tmul R p A b s =
      FrobTwist.tmul R p A (a * b) (r * s) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- The external scalar action acts on the right tensor coefficient. -/
lemma FrobTwist.smul_tmul (r s : R) (a : A) :
    r • FrobTwist.tmul R p A a s = FrobTwist.tmul R p A a (r * s) := by
  rw [Algebra.smul_def, FrobTwist.algebraMap_eq_tmul, FrobTwist.tmul_mul_tmul, one_mul]

lemma FrobTwist.tmul_eq_smul (a : A) (r : R) :
    FrobTwist.tmul R p A a r = r • FrobTwist.includeLeft R p A a := by
  rw [FrobTwist.includeLeft_apply, FrobTwist.smul_tmul, mul_one]

/-- Relative Frobenius followed by the left inclusion is absolute Frobenius on the twist. -/
lemma FrobTwist.includeLeft_relFrob (x : FrobTwist R p A) :
    FrobTwist.includeLeft R p A (relFrob R p A x) = x ^ p := by
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [FrobTwist.relFrob_tmul, Algebra.smul_def, map_mul,
      FrobTwist.includeLeft_algebraMap, map_pow, FrobTwist.tmul_eq_smul,
      Algebra.smul_def, mul_pow, map_pow]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact ((algebraFrobenius R p (FrobTwist R p A)).map_add x y).symm

/-- Frobenius Leibniz rule for the intrinsic class, over the correct tensor-factor scalars. -/
lemma invCartierOneClass_mul (a b : A) :
    invCartierOneClass R p A (a * b) =
      FrobTwist.includeLeft R p A a • invCartierOneClass R p A b +
        FrobTwist.includeLeft R p A b • invCartierOneClass R p A a := by
  unfold invCartierOneClass
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change invCartierOneForm R p A (a * b) =
    relFrob R p A (FrobTwist.includeLeft R p A a) • invCartierOneForm R p A b +
      relFrob R p A (FrobTwist.includeLeft R p A b) • invCartierOneForm R p A a
  simp only [FrobTwist.includeLeft_apply, relFrob, FrobTwist.relFrob_tmul, one_smul]
  exact invCartierOneForm_mul R p A a b

/-- A separate scalar-restriction copy of `H¹`, on which `a : A` acts through `a ⊗ 1`.
The copy keeps this Frobenius action separate from the external ordinary `R`-action. -/
def InvCartierOneTarget : Type v := H_dR_local (p := p) R A 1

instance : AddCommGroup (InvCartierOneTarget R p A) :=
  inferInstanceAs (AddCommGroup (H_dR_local (p := p) R A 1))

instance : Module A (InvCartierOneTarget R p A) :=
  Module.compHom (H_dR_local (p := p) R A 1) (FrobTwist.includeLeft R p A)

instance : Module R (InvCartierOneTarget R p A) :=
  Module.compHom (InvCartierOneTarget R p A) (algebraMap R A)

instance : IsScalarTower R A (InvCartierOneTarget R p A) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The intrinsic inverse-Cartier generator, regarded as a derivation.
Additivity is supplied by the integral correction and Leibniz by the Frobenius rule. -/
def invCartierOneDerivation : Derivation R A (InvCartierOneTarget R p A) where
  toFun := invCartierOneClass R p A
  map_add' := invCartierOneClass_add R p A
  map_smul' r a := by
    change invCartierOneClass R p A (r • a) =
      FrobTwist.includeLeft R p A (algebraMap R A r) • invCartierOneClass R p A a
    rw [Algebra.smul_def, invCartierOneClass_mul, invCartierOneClass_algebraMap,
      smul_zero, add_zero]
  map_one_eq_zero' := by
    change invCartierOneClass R p A 1 = 0
    simpa only [map_one] using invCartierOneClass_algebraMap R p A 1
  leibniz' := invCartierOneClass_mul R p A

/-- The universal Kähler lift of the intrinsic degree-one inverse-Cartier derivation. -/
def invCartierOneKaehler :
    KaehlerDifferential R A →ₗ[A] InvCartierOneTarget R p A :=
  (invCartierOneDerivation R p A).liftKaehlerDifferential

@[simp]
lemma invCartierOneKaehler_D (a : A) :
    invCartierOneKaehler R p A (KaehlerDifferential.D R A a) =
      invCartierOneClass R p A a := by
  exact Derivation.liftKaehlerDifferential_comp (invCartierOneDerivation R p A) |>
    congrArg (fun d ↦ d a)

/-- The intrinsic one-form class is Frobenius semilinear in base coefficients. -/
lemma invCartierOneClass_smul (r : R) (a : A) :
    invCartierOneClass R p A (r • a) = r ^ p • invCartierOneClass R p A a := by
  rw [Algebra.smul_def, invCartierOneClass_mul, invCartierOneClass_algebraMap,
    smul_zero, add_zero, FrobTwist.includeLeft_algebraMap, algebraMap_smul]

/-- Extend the inverse-Cartier generator to the relative twist by balanced additivity. -/
def invCartierOneTensorAdd : FrobTwist R p A →+ H_dR_local (p := p) R A 1 :=
  TensorProduct.liftAddHom
    { toFun := fun a ↦
        { toFun := fun r ↦ (FrobScalar.of R p).symm r • invCartierOneClass R p A a
          map_zero' := by simp
          map_add' := by intros; simp [add_smul] }
      map_zero' := by
        ext r
        have hzero : invCartierOneClass R p A 0 = 0 := by
          simpa using invCartierOneClass_algebraMap R p A 0
        simp [hzero]
      map_add' := by
        intros
        ext r
        simp [invCartierOneClass_add, smul_add] }
    (by
      intro r a s
      change (FrobScalar.of R p).symm s • invCartierOneClass R p A (r • a) =
        (FrobScalar.of R p).symm (r • s) • invCartierOneClass R p A a
      rw [invCartierOneClass_smul, smul_smul]
      change _ = (r ^ p * (FrobScalar.of R p).symm s) • invCartierOneClass R p A a
      rw [mul_comm])

@[simp]
lemma invCartierOneTensorAdd_tmul (a : A) (r : R) :
    invCartierOneTensorAdd R p A (FrobTwist.tmul R p A a r) =
      r • invCartierOneClass R p A a := rfl

lemma invCartierOneTensorAdd_smul (r : R) (x : FrobTwist R p A) :
    invCartierOneTensorAdd R p A (r • x) = r • invCartierOneTensorAdd R p A x := by
  induction x using FrobTwist.induction_on with
  | pure a s => rw [FrobTwist.smul_tmul, invCartierOneTensorAdd_tmul,
      invCartierOneTensorAdd_tmul, smul_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

lemma invCartierOneTensorAdd_mul (x y : FrobTwist R p A) :
    invCartierOneTensorAdd R p A (x * y) =
      x • invCartierOneTensorAdd R p A y + y • invCartierOneTensorAdd R p A x := by
  induction x using FrobTwist.induction_on with
  | pure a r =>
    induction y using FrobTwist.induction_on with
    | pure b s =>
      rw [FrobTwist.tmul_mul_tmul, invCartierOneTensorAdd_tmul,
        invCartierOneTensorAdd_tmul, invCartierOneTensorAdd_tmul,
        invCartierOneClass_mul, smul_add, FrobTwist.tmul_eq_smul,
        FrobTwist.tmul_eq_smul]
      simp only [smul_assoc, smul_comm (FrobTwist.includeLeft R p A a) s,
        smul_comm (FrobTwist.includeLeft R p A b) r, smul_smul, mul_comm s r]
    | add y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, smul_add, add_smul]
      abel
  | add x z hx hz =>
    rw [add_mul, map_add, hx, hz, add_smul, map_add, smul_add]
    abel

/-- The intrinsic inverse-Cartier derivation on the relative Frobenius twist. -/
def invCartierOneTwistDerivation :
    Derivation R (FrobTwist R p A) (H_dR_local (p := p) R A 1) where
  __ := invCartierOneTensorAdd R p A
  map_smul' := invCartierOneTensorAdd_smul R p A
  map_one_eq_zero' := by
    change invCartierOneTensorAdd R p A 1 = 0
    have h : FrobTwist.tmul R p A 1 1 = 1 := rfl
    rw [← h, invCartierOneTensorAdd_tmul, one_smul]
    simpa using invCartierOneClass_algebraMap R p A 1
  leibniz' := invCartierOneTensorAdd_mul R p A

/-- Intrinsic inverse Cartier in degree one, with forms on the relative twist as source. -/
def invCartierOne : deRhamModule R (FrobTwist R p A) 1 →ₗ[FrobTwist R p A]
    H_dR_local (p := p) R A 1 :=
  (invCartierOneTwistDerivation R p A).liftKaehlerDifferential.comp
    (exteriorPower.oneEquiv (FrobTwist R p A)
      (KaehlerDifferential R (FrobTwist R p A))).toLinearMap

@[simp]
lemma invCartierOne_ιMulti_D (x : FrobTwist R p A) :
    invCartierOne R p A (exteriorPower.ιMulti (FrobTwist R p A) 1
      (fun _ ↦ KaehlerDifferential.D R (FrobTwist R p A) x)) =
        invCartierOneTensorAdd R p A x := by
  simp only [invCartierOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    exteriorPower.oneEquiv_ιMulti, Derivation.liftKaehlerDifferential_comp_D]
  rfl

@[simp]
lemma invCartierOne_ιMulti_D_tmul (a : A) (r : R) :
    invCartierOne R p A (exteriorPower.ιMulti (FrobTwist R p A) 1
      (fun _ ↦ KaehlerDifferential.D R (FrobTwist R p A) (FrobTwist.tmul R p A a r))) =
        r • invCartierOneClass R p A a := by
  rw [invCartierOne_ιMulti_D, invCartierOneTensorAdd_tmul]

lemma H_dR_local.map_base_smul {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) (c : R) (x : H_dR_local (p := p) R A r) :
    H_dR_local.map R p A f r (c • x) = c • H_dR_local.map R p A f r x := by
  change H_dR_local.map R p A f r (algebraMap R (FrobTwist R p A) c • x) = _
  rw [map_smulₛₗ]
  change FrobTwist.map f (algebraMap R (FrobTwist R p A) c) • _ = _
  rw [AlgHom.commutes, algebraMap_smul]

lemma invCartierOneTensorAdd_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (x : FrobTwist R p A) :
    H_dR_local.map R p A f 1 (invCartierOneTensorAdd R p A x) =
      invCartierOneTensorAdd R p B (FrobTwist.map f x) := by
  induction x using FrobTwist.induction_on with
  | pure a r => rw [FrobTwist.map_tmul, invCartierOneTensorAdd_tmul,
      invCartierOneTensorAdd_tmul, H_dR_local.map_base_smul, invCartierOneClass_natural]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [CharP R p] [Fact p.Prime] in
lemma deRhamMap_oneEquiv_symm_D {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (a : A) :
    deRhamMap f 1 ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm
      (KaehlerDifferential.D R A a)) =
        (exteriorPower.oneEquiv B (KaehlerDifferential R B)).symm
          (KaehlerDifferential.D R B (f a)) := by
  apply Subtype.ext
  simp only [exteriorPower.oneEquiv_symm_apply, deRhamMap_coe,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, deRhamAlgMap_ι, kaehlerMap_D]

/-- Intrinsic degree-one inverse Cartier commutes with every base-algebra homomorphism. -/
lemma invCartierOne_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (ω : deRhamModule R (FrobTwist R p A) 1) :
    H_dR_local.map R p A f 1 (invCartierOne R p A ω) =
      invCartierOne R p B (deRhamMap (FrobTwist.map f) 1 ω) := by
  obtain ⟨η, rfl⟩ :=
    (exteriorPower.oneEquiv (FrobTwist R p A)
      (KaehlerDifferential R (FrobTwist R p A))).symm.surjective ω
  have hη : η ∈ Submodule.span (FrobTwist R p A)
      (Set.range (KaehlerDifferential.D R (FrobTwist R p A))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hη using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨x, rfl⟩ := hη
    rw [deRhamMap_oneEquiv_symm_D]
    simpa only [exteriorPower.oneEquiv_symm_apply, invCartierOne_ιMulti_D] using
      invCartierOneTensorAdd_natural R p A f x
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c η _ hη =>
    simp only [map_smul, deRhamMap_smul, map_smulₛₗ, hη]
    rfl

omit [CharP R p] [Fact p.Prime] in
/-- Wedges of closed forms are closed. -/
lemma deRhamWedge_closed (r s : ℕ) (ω : deRhamModule R A r) (η : deRhamModule R A s)
    (hω : deRhamDiff R A r ω = 0) (hη : deRhamDiff R A s η = 0) :
    deRhamDiff R A (r + s) (deRhamWedge R A r s ω η) = 0 := by
  apply Subtype.ext
  have hdω := congrArg Subtype.val hω
  have hdη := congrArg Subtype.val hη
  change deRhamTotalDiff R A ω.val = 0 at hdω
  change deRhamTotalDiff R A η.val = 0 at hdη
  change deRhamTotalDiff R A (ω.val * η.val) = 0
  rw [deRhamTotalDiff_mul, hdω, hdη, zero_mul, mul_zero, add_zero]

/-- The wedge product is bilinear for the Frobenius scalar action. -/
def deRhamFrobWedge (r s : ℕ) :
    deRhamModule R A r →ₗ[FrobTwist R p A]
      deRhamModule R A s →ₗ[FrobTwist R p A] deRhamModule R A (r + s) where
  toFun ω :=
    { toFun := deRhamWedge R A r s ω
      map_add' := map_add _
      map_smul' c η := (deRhamWedge R A r s ω).map_smul (relFrob R p A c) η }
  map_add' ω η := LinearMap.ext fun ξ ↦
    LinearMap.congr_fun ((deRhamWedge R A r s).map_add ω η) ξ
  map_smul' c ω := LinearMap.ext fun η ↦
    LinearMap.congr_fun ((deRhamWedge R A r s).map_smul (relFrob R p A c) ω) η

/-- The Frobenius-linear wedge product of cocycles. -/
def closedFrobWedge (r s : ℕ) :
    (deRhamFrobComplex R p A).cycles (Int.ofNat r) →ₗ[FrobTwist R p A]
      (deRhamFrobComplex R p A).cycles (Int.ofNat s) →ₗ[FrobTwist R p A]
        (deRhamFrobComplex R p A).cycles (Int.ofNat (r + s)) where
  toFun ω :=
    { toFun := fun η ↦ ⟨deRhamWedge R A r s ω.val η.val,
        deRhamWedge_closed R A r s ω.val η.val ω.property η.property⟩
      map_add' η ξ := Subtype.ext ((deRhamFrobWedge R p A r s ω.val).map_add η.val ξ.val)
      map_smul' c η := Subtype.ext ((deRhamFrobWedge R p A r s ω.val).map_smul c η.val) }
  map_add' ω η := LinearMap.ext fun ξ ↦ Subtype.ext
    (LinearMap.congr_fun ((deRhamFrobWedge R p A r s).map_add ω.val η.val) ξ.val)
  map_smul' c ω := LinearMap.ext fun η ↦ Subtype.ext
    (LinearMap.congr_fun ((deRhamFrobWedge R p A r s).map_smul c ω.val) η.val)

/-- A primitive in the preceding degree witnesses membership in local boundaries. -/
lemma deRhamFrob_mem_boundaries_of_primitive (r t : ℕ) (ht : r + 1 = t)
    (ω : deRhamModule R A t) (ξ : deRhamModule R A r)
    (hξ : deRhamTotalDiff R A ξ.val = ω.val) :
    ω ∈ (deRhamFrobComplex R p A).boundaries (Int.ofNat t) := by
  subst t
  apply ((deRhamFrobComplex R p A).mem_boundaries_succ_iff (Int.ofNat r) ω).mpr
  exact ⟨ξ, Subtype.ext hξ⟩

lemma closedFrobWedge_boundary_left (r s : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (η : (deRhamFrobComplex R p A).cycles (Int.ofNat s))
    (hω : ω ∈ (deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat r)) :
    closedFrobWedge R p A r s ω η ∈
      (deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat (r + s)) := by
  change deRhamWedge R A r s ω.val η.val ∈
    (deRhamFrobComplex R p A).boundaries (Int.ofNat (r + s))
  cases r with
  | zero =>
    obtain ⟨ξ, hξ⟩ := hω
    have hz : ω.val = 0 := hξ.symm
    have hw : deRhamWedge R A 0 s ω.val η.val = 0 :=
      (congrArg (fun x : deRhamModule R A 0 ↦ deRhamWedge R A 0 s x η.val) hz).trans
        (LinearMap.congr_fun (deRhamWedge R A 0 s).map_zero η.val)
    exact hw.symm ▸ Submodule.zero_mem _
  | succ r =>
    obtain ⟨ξ, hξ⟩ :=
      ((deRhamFrobComplex R p A).mem_boundaries_succ_iff (Int.ofNat r) ω.val).mp hω
    apply deRhamFrob_mem_boundaries_of_primitive R p A (r + s) (r + 1 + s)
      (by omega) _ (deRhamWedge R A r s ξ η.val)
    have hdξ := congrArg Subtype.val hξ
    have hdη := congrArg Subtype.val η.property
    change deRhamTotalDiff R A ξ.val = ω.val.val at hdξ
    change deRhamTotalDiff R A η.val.val = 0 at hdη
    change deRhamTotalDiff R A (ξ.val * η.val.val) = ω.val.val * η.val.val
    rw [deRhamTotalDiff_mul, hdξ, hdη, mul_zero, add_zero]

lemma closedFrobWedge_boundary_right (r s : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r))
    (η : (deRhamFrobComplex R p A).cycles (Int.ofNat s))
    (hη : η ∈ (deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat s)) :
    closedFrobWedge R p A r s ω η ∈
      (deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat (r + s)) := by
  change deRhamWedge R A r s ω.val η.val ∈
    (deRhamFrobComplex R p A).boundaries (Int.ofNat (r + s))
  cases s with
  | zero =>
    obtain ⟨ξ, hξ⟩ := hη
    have hz : η.val = 0 := hξ.symm
    have hw : deRhamWedge R A r 0 ω.val η.val = 0 :=
      (congrArg (deRhamWedge R A r 0 ω.val) hz).trans
        (deRhamWedge R A r 0 ω.val).map_zero
    exact hw.symm ▸ Submodule.zero_mem _
  | succ s =>
    obtain ⟨ξ, hξ⟩ :=
      ((deRhamFrobComplex R p A).mem_boundaries_succ_iff (Int.ofNat s) η.val).mp hη
    apply deRhamFrob_mem_boundaries_of_primitive R p A (r + s) (r + (s + 1))
      rfl _ ((-1 : ℤ) ^ r • deRhamWedge R A r s ω.val ξ)
    have hdξ := congrArg Subtype.val hξ
    have hdω := congrArg Subtype.val ω.property
    change deRhamTotalDiff R A ξ.val = η.val.val at hdξ
    change deRhamTotalDiff R A ω.val.val = 0 at hdω
    change deRhamTotalDiff R A ((-1 : ℤ) ^ r • (ω.val.val * ξ.val)) =
      ω.val.val * η.val.val
    rw [map_zsmul, deRhamTotalDiff_mul, hdω, hdξ, zero_mul, zero_add,
      deRhamParity_mem_exteriorPower R A ω.val.property, smul_mul_assoc,
      smul_smul, ← pow_add, ← two_mul, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow,
      one_zsmul]

/-- Wedge product on local de Rham cohomology, over the relative Frobenius twist. -/
def H_dR_local.wedge (r s : ℕ) :
    H_dR_local (p := p) R A r →ₗ[FrobTwist R p A]
      H_dR_local (p := p) R A s →ₗ[FrobTwist R p A] H_dR_local (p := p) R A (r + s) :=
  LinearMap.liftQ₂ _ _
    ((closedFrobWedge R p A r s).compr₂
      ((deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat (r + s))).mkQ)
    (by
      intro ω hω
      apply LinearMap.ext
      intro η
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact closedFrobWedge_boundary_left R p A r s ω η hω)
    (by
      intro η hη
      apply LinearMap.ext
      intro ω
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact closedFrobWedge_boundary_right R p A r s ω η hη)

@[simp]
lemma H_dR_local.wedge_mkH (r s : ℕ) (ω : deRhamModule R A r) (η : deRhamModule R A s)
    (hω : deRhamDiff R A r ω = 0) (hη : deRhamDiff R A s η = 0) :
    H_dR_local.wedge R p A r s
      ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω hω)
      ((deRhamFrobComplex R p A).mkH (Int.ofNat s) η hη) =
    (deRhamFrobComplex R p A).mkH (Int.ofNat (r + s))
      (deRhamWedge R A r s ω η) (deRhamWedge_closed R A r s ω η hω hη) := rfl

omit [CharP R p] [Fact p.Prime] in
lemma deRhamOneEquiv_coe (ω : deRhamModule R A 1) :
    ExteriorAlgebra.ι A (exteriorPower.oneEquiv A (KaehlerDifferential R A) ω) = ω.val := by
  have h := congrArg Subtype.val
    ((exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm_apply_apply ω)
  simpa only [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one] using h

/-- An ordered wedge of closed one-forms. -/
def closedOneWedgeForm (r : ℕ)
    (ω : Fin r → (deRhamFrobComplex R p A).cycles 1) : deRhamModule R A r :=
  exteriorPower.ιMulti A r
    (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i).val)

omit [CharP R p] [Fact p.Prime] in
lemma deRhamOneWedge_closed (r : ℕ) (ω : Fin r → deRhamModule R A 1)
    (hω : ∀ i, deRhamDiff R A 1 (ω i) = 0) :
    deRhamTotalDiff R A (ExteriorAlgebra.ιMulti A r
      (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i))) = 0 := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap A (DeRhamAlg R A)),
      deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,
      deRhamOneEquiv_coe R A (ω 0), deRhamTotalDiff_mul]
    have hdω := congrArg Subtype.val (hω 0)
    change deRhamTotalDiff R A (ω 0).val = 0 at hdω
    have htail := ih (fun i ↦ ω i.succ) (fun i ↦ hω i.succ)
    change deRhamTotalDiff R A (ExteriorAlgebra.ιMulti A r
      (Matrix.vecTail (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i)))) = 0
      at htail
    rw [hdω, htail, zero_mul, mul_zero, add_zero]

lemma closedOneWedgeForm_closed (r : ℕ)
    (ω : Fin r → (deRhamFrobComplex R p A).cycles 1) :
    deRhamDiff R A r (closedOneWedgeForm R p A r ω) = 0 :=
  Subtype.ext (deRhamOneWedge_closed R A r (fun i ↦ (ω i).val) (fun i ↦ (ω i).property))

/-- Transport local cohomology along an equality of form degrees. -/
def H_dR_local.cast {r s : ℕ} (h : r = s) :
    H_dR_local (p := p) R A r ≃ₗ[FrobTwist R p A] H_dR_local (p := p) R A s := by
  subst s
  exact LinearEquiv.refl _ _

lemma H_dR_local.cast_mkH {r s : ℕ} (h : r = s)
    (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0)
    (η : deRhamModule R A s) (hη : deRhamDiff R A s η = 0)
    (he : ω.val = η.val) :
    H_dR_local.cast R p A h ((deRhamFrobComplex R p A).mkH (Int.ofNat r) ω hω) =
      (deRhamFrobComplex R p A).mkH (Int.ofNat s) η hη := by
  subst s
  have hωη : ω = η := Subtype.ext he
  subst η
  rfl

/-- Ordered multiplication of degree-one cohomology classes. -/
def H_dR_local.wedgeOne : (r : ℕ) →
    MultilinearMap (RingHom.id (FrobTwist R p A))
      (fun _ : Fin r ↦ H_dR_local (p := p) R A 1)
      (H_dR_local (p := p) R A r)
  | 0 => MultilinearMap.constOfIsEmpty _ _ (invCartierZero R p A 1)
  | r + 1 =>
    (H_dR_local.cast R p A (Nat.add_comm 1 r)).toLinearMap.compMultilinearMap
      (LinearMap.uncurryLeft
        { toFun := fun x ↦ (H_dR_local.wedge R p A 1 r x).compMultilinearMap
            (H_dR_local.wedgeOne r)
          map_add' := fun x y ↦ by
            ext v
            exact LinearMap.congr_fun ((H_dR_local.wedge R p A 1 r).map_add x y) _
          map_smul' := fun c x ↦ by
            ext v
            exact LinearMap.congr_fun ((H_dR_local.wedge R p A 1 r).map_smul c x) _ })

lemma H_dR_local.wedgeOne_mkH (r : ℕ)
    (ω : Fin r → (deRhamFrobComplex R p A).cycles 1) :
    H_dR_local.wedgeOne R p A r
      (fun i ↦ (deRhamFrobComplex R p A).mkH 1 (ω i).val (ω i).property) =
        (deRhamFrobComplex R p A).mkH (Int.ofNat r) (closedOneWedgeForm R p A r ω)
          (closedOneWedgeForm_closed R p A r ω) := by
  induction r with
  | zero =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    apply Subtype.ext
    change algebraMap A (DeRhamAlg R A) (relFrob R p A 1) =
      ExteriorAlgebra.ιMulti A 0 _
    rw [map_one, map_one, ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    change H_dR_local.cast R p A (Nat.add_comm 1 r)
      (H_dR_local.wedge R p A 1 r
        ((deRhamFrobComplex R p A).mkH 1 (ω 0).val (ω 0).property)
        (H_dR_local.wedgeOne R p A r
          (fun i ↦ (deRhamFrobComplex R p A).mkH 1 (ω i.succ).val (ω i.succ).property))) = _
    rw [ih (fun i ↦ ω i.succ)]
    refine (congrArg (H_dR_local.cast R p A (Nat.add_comm 1 r))
      (H_dR_local.wedge_mkH R p A 1 r (ω 0).val
        (closedOneWedgeForm R p A r (fun i ↦ ω i.succ)) (ω 0).property
        (closedOneWedgeForm_closed R p A r (fun i ↦ ω i.succ)))).trans ?_
    apply H_dR_local.cast_mkH
    change (ω 0).val.val * (ExteriorAlgebra.ιMulti A r
      (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i.succ).val)) =
      ExteriorAlgebra.ιMulti A (r + 1)
        (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i).val)
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamOneEquiv_coe R A (ω 0).val]
    rfl

/-- The product of degree-one cohomology classes is alternating, including in characteristic two. -/
def H_dR_local.alternatingOne (r : ℕ) :
    AlternatingMap (FrobTwist R p A) (H_dR_local (p := p) R A 1)
      (H_dR_local (p := p) R A r) (Fin r) where
  __ := H_dR_local.wedgeOne R p A r
  map_eq_zero_of_eq' v i j hij hne := by
    let ω : Fin r → (deRhamFrobComplex R p A).cycles 1 := fun k ↦ (v k).out
    have hv : (fun k ↦ (deRhamFrobComplex R p A).mkH 1 (ω k).val (ω k).property) = v := by
      funext k
      exact Submodule.Quotient.mk_out (v k)
    change H_dR_local.wedgeOne R p A r v = 0
    refine (congrArg (H_dR_local.wedgeOne R p A r) hv.symm).trans ?_
    refine (H_dR_local.wedgeOne_mkH R p A r ω).trans ?_
    have hω : ω i = ω j := congrArg Quotient.out hij
    have hz : closedOneWedgeForm R p A r ω = 0 := by
      apply (exteriorPower.ιMulti A r).map_eq_zero_of_eq _ _ hne
      exact congrArg (fun x : (deRhamFrobComplex R p A).cycles 1 ↦
        exteriorPower.oneEquiv A (KaehlerDifferential R A) x.val) hω
    apply ((deRhamFrobComplex R p A).mkH_eq_zero_iff _ _ _).mpr
    exact hz.symm ▸ Submodule.zero_mem _

/-- Intrinsic inverse Cartier in every exterior degree. -/
def invCartier (r : ℕ) : deRhamModule R (FrobTwist R p A) r →ₗ[FrobTwist R p A]
    H_dR_local (p := p) R A r :=
  exteriorPower.alternatingMapLinearEquiv
    ((H_dR_local.alternatingOne R p A r).compLinearMap
      (invCartierOneTwistDerivation R p A).liftKaehlerDifferential)

lemma H_dR_local.wedgeOne_apply (r : ℕ) (v : Fin r → H_dR_local (p := p) R A 1) :
    H_dR_local.wedgeOne R p A r v =
      (deRhamFrobComplex R p A).mkH (Int.ofNat r)
        (closedOneWedgeForm R p A r (fun i ↦ (v i).out))
        (closedOneWedgeForm_closed R p A r (fun i ↦ (v i).out)) := by
  have hv : (fun i ↦ (deRhamFrobComplex R p A).mkH 1 (v i).out.val (v i).out.property) = v := by
    funext i
    exact Submodule.Quotient.mk_out (v i)
  exact (congrArg (H_dR_local.wedgeOne R p A r) hv.symm).trans
    (H_dR_local.wedgeOne_mkH R p A r (fun i ↦ (v i).out))

lemma H_dR_local.wedgeOne_one (v : Fin 1 → H_dR_local (p := p) R A 1) :
    H_dR_local.wedgeOne R p A 1 v = v 0 := by
  refine (H_dR_local.wedgeOne_apply R p A 1 v).trans ?_
  have he : closedOneWedgeForm R p A 1 (fun i ↦ (v i).out) = (v 0).out.val := by
    apply Subtype.ext
    change ExteriorAlgebra.ιMulti A 1
      (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (v i).out.val) = _
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact deRhamOneEquiv_coe R A (v 0).out.val
  exact (congrArg Submodule.Quotient.mk (Subtype.ext he)).trans
    (Submodule.Quotient.mk_out (v 0))

@[simp]
lemma invCartier_ιMulti (r : ℕ) (v : Fin r → KaehlerDifferential R (FrobTwist R p A)) :
    invCartier R p A r (exteriorPower.ιMulti (FrobTwist R p A) r v) =
      H_dR_local.wedgeOne R p A r
        (fun i ↦ (invCartierOneTwistDerivation R p A).liftKaehlerDifferential (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Degree-zero intrinsic inverse Cartier is the relative Frobenius class. -/
lemma invCartier_zero : invCartier R p A 0 =
    (invCartierZero R p A).comp
      (exteriorPower.zeroEquiv (FrobTwist R p A)
        (KaehlerDifferential R (FrobTwist R p A))).toLinearMap := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change invCartier R p A 0 (exteriorPower.ιMulti (FrobTwist R p A) 0 v) = _
  rw [invCartier_ιMulti]
  simp only [H_dR_local.wedgeOne, MultilinearMap.constOfIsEmpty_apply,
    LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    exteriorPower.zeroEquiv_ιMulti]
  rfl

/-- The graded intrinsic map agrees with the degree-one Kähler construction. -/
lemma invCartier_one : invCartier R p A 1 = invCartierOne R p A := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change invCartier R p A 1 (exteriorPower.ιMulti (FrobTwist R p A) 1 v) = _
  rw [invCartier_ιMulti, H_dR_local.wedgeOne_one]
  simp only [LinearMap.compAlternatingMap_apply, invCartierOne, LinearMap.comp_apply,
    LinearEquiv.coe_coe, exteriorPower.oneEquiv_ιMulti]

omit [CharP R p] [Fact p.Prime] in
lemma deRhamOneEquiv_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (ω : deRhamModule R A 1) :
    exteriorPower.oneEquiv B (KaehlerDifferential R B) (deRhamMap f 1 ω) =
      kaehlerMap f (exteriorPower.oneEquiv A (KaehlerDifferential R A) ω) := by
  apply (ExteriorAlgebra.ι_leftInverse (R := B)).injective
  rw [deRhamOneEquiv_coe, ← deRhamAlgMap_ι, deRhamOneEquiv_coe]
  rfl

omit [CharP R p] [Fact p.Prime] in
lemma deRhamAlgMap_ιMulti {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) (v : Fin r → KaehlerDifferential R A) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti A r v) =
      ExteriorAlgebra.ιMulti B r (fun i ↦ kaehlerMap f (v i)) := by
  induction r with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, deRhamAlgMap_ι,
      ExteriorAlgebra.ιMulti_succ_apply, ih]
    rfl

omit [CharP R p] [Fact p.Prime] in
lemma deRhamMap_ιMulti {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) (v : Fin r → KaehlerDifferential R A) :
    deRhamMap f r (exteriorPower.ιMulti A r v) =
      exteriorPower.ιMulti B r (fun i ↦ kaehlerMap f (v i)) :=
  Subtype.ext (deRhamAlgMap_ιMulti R A f r v)

/-- Pullback of closed forms, retaining the Frobenius semilinear structure. -/
def closedFrobMap {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) :
    (deRhamFrobComplex R p A).cycles (Int.ofNat r) →ₛₗ[(FrobTwist.map (p := p) f).toRingHom]
      (deRhamFrobComplex R p B).cycles (Int.ofNat r) :=
  (deRhamFrobMap R p A f r).restrict fun ω hω ↦ by
    change deRhamDiff R B r (deRhamMap f r ω) = 0
    change deRhamDiff R A r ω = 0 at hω
    rw [← deRhamMap_diff, hω, map_zero]

lemma H_dR_local.wedgeOne_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) (v : Fin r → H_dR_local (p := p) R A 1) :
    H_dR_local.map R p A f r (H_dR_local.wedgeOne R p A r v) =
      H_dR_local.wedgeOne R p B r (fun i ↦ H_dR_local.map R p A f 1 (v i)) := by
  let ω : Fin r → (deRhamFrobComplex R p A).cycles 1 := fun i ↦ (v i).out
  let η : Fin r → (deRhamFrobComplex R p B).cycles 1 := fun i ↦ closedFrobMap R p A f 1 (ω i)
  have hη : (fun i ↦ (deRhamFrobComplex R p B).mkH 1 (η i).val (η i).property) =
      (fun i ↦ H_dR_local.map R p A f 1 (v i)) := by
    funext i
    exact congrArg (H_dR_local.map R p A f 1) (Submodule.Quotient.mk_out (v i))
  refine (congrArg (H_dR_local.map R p A f r)
    (H_dR_local.wedgeOne_apply R p A r v)).trans ?_
  refine Eq.trans ?_ ((H_dR_local.wedgeOne_mkH R p B r η).symm.trans
    (congrArg (H_dR_local.wedgeOne R p B r) hη))
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ιMulti A r
    (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (ω i).val)) =
      ExteriorAlgebra.ιMulti B r
        (fun i ↦ exteriorPower.oneEquiv B (KaehlerDifferential R B)
          (deRhamMap f 1 (ω i).val))
  rw [deRhamAlgMap_ιMulti]
  congr 1
  funext i
  exact (deRhamOneEquiv_natural R A f (ω i).val).symm

lemma invCartierOneKaehlerTwist_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (η : KaehlerDifferential R (FrobTwist R p A)) :
    H_dR_local.map R p A f 1 ((invCartierOneTwistDerivation R p A).liftKaehlerDifferential η) =
      (invCartierOneTwistDerivation R p B).liftKaehlerDifferential
        (kaehlerMap (FrobTwist.map f) η) := by
  have hη : η ∈ Submodule.span (FrobTwist R p A)
      (Set.range (KaehlerDifferential.D R (FrobTwist R p A))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hη using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨x, rfl⟩ := hη
    rw [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact invCartierOneTensorAdd_natural R p A f x
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c η _ hη =>
    simp only [map_smul, kaehlerMap_smul, map_smulₛₗ, hη]
    rfl

/-- Intrinsic inverse Cartier is natural under arbitrary maps of base algebras. -/
lemma invCartier_natural {B : Type v} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (r : ℕ) (ω : deRhamModule R (FrobTwist R p A) r) :
    H_dR_local.map R p A f r (invCartier R p A r ω) =
      invCartier R p B r (deRhamMap (FrobTwist.map f) r ω) := by
  have hω : ω ∈ Submodule.span (FrobTwist R p A)
      (Set.range (exteriorPower.ιMulti (FrobTwist R p A) r)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨v, rfl⟩ := hω
    rw [deRhamMap_ιMulti, invCartier_ιMulti, invCartier_ιMulti,
      H_dR_local.wedgeOne_natural]
    congr 1
    funext i
    exact invCartierOneKaehlerTwist_natural R p A f (v i)
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c ω _ hω =>
    simp only [map_smul, deRhamMap_smul, map_smulₛₗ, hω]
    rfl

omit [CharP R p] [Fact p.Prime] in
lemma deRhamWedge_ιMulti (r s : ℕ)
    (v : Fin r → KaehlerDifferential R A) (w : Fin s → KaehlerDifferential R A) :
    deRhamWedge R A r s (exteriorPower.ιMulti A r v) (exteriorPower.ιMulti A s w) =
      exteriorPower.ιMulti A (r + s) (Fin.append v w) :=
  Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti v w)

lemma H_dR_local.wedgeOne_append (r s : ℕ)
    (v : Fin r → H_dR_local (p := p) R A 1)
    (w : Fin s → H_dR_local (p := p) R A 1) :
    H_dR_local.wedgeOne R p A (r + s) (Fin.append v w) =
      H_dR_local.wedge R p A r s
        (H_dR_local.wedgeOne R p A r v) (H_dR_local.wedgeOne R p A s w) := by
  rw [H_dR_local.wedgeOne_apply R p A r v, H_dR_local.wedgeOne_apply R p A s w]
  refine (H_dR_local.wedgeOne_apply R p A (r + s) (Fin.append v w)).trans ?_
  refine Eq.trans ?_ (H_dR_local.wedge_mkH R p A r s
    (closedOneWedgeForm R p A r (fun i ↦ (v i).out))
    (closedOneWedgeForm R p A s (fun i ↦ (w i).out))
    (closedOneWedgeForm_closed R p A r (fun i ↦ (v i).out))
    (closedOneWedgeForm_closed R p A s (fun i ↦ (w i).out))).symm
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A (r + s)
    (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A)
      (Fin.append v w i).out.val) =
    ExteriorAlgebra.ιMulti A r
      (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (v i).out.val) *
    ExteriorAlgebra.ιMulti A s
      (fun i ↦ exteriorPower.oneEquiv A (KaehlerDifferential R A) (w i).out.val)
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.append_left,
    Fin.append_right]

/-- Intrinsic inverse Cartier respects the graded wedge product. -/
lemma invCartier_wedge (r s : ℕ)
    (ω : deRhamModule R (FrobTwist R p A) r)
    (η : deRhamModule R (FrobTwist R p A) s) :
    invCartier R p A (r + s) (deRhamWedge R (FrobTwist R p A) r s ω η) =
      H_dR_local.wedge R p A r s (invCartier R p A r ω) (invCartier R p A s η) := by
  let left : deRhamModule R (FrobTwist R p A) r →ₗ[FrobTwist R p A]
      deRhamModule R (FrobTwist R p A) s →ₗ[FrobTwist R p A]
        H_dR_local (p := p) R A (r + s) :=
    (deRhamWedge R (FrobTwist R p A) r s).compr₂ (invCartier R p A (r + s))
  let right : deRhamModule R (FrobTwist R p A) r →ₗ[FrobTwist R p A]
      deRhamModule R (FrobTwist R p A) s →ₗ[FrobTwist R p A]
        H_dR_local (p := p) R A (r + s) :=
    ((H_dR_local.wedge R p A r s).compl₂ (invCartier R p A s)).comp
      (invCartier R p A r)
  have h : left = right := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change invCartier R p A (r + s)
      (deRhamWedge R (FrobTwist R p A) r s
        (exteriorPower.ιMulti (FrobTwist R p A) r v)
        (exteriorPower.ιMulti (FrobTwist R p A) s w)) =
      H_dR_local.wedge R p A r s
        (invCartier R p A r (exteriorPower.ιMulti (FrobTwist R p A) r v))
        (invCartier R p A s (exteriorPower.ιMulti (FrobTwist R p A) s w))
    rw [deRhamWedge_ιMulti, invCartier_ιMulti, invCartier_ιMulti, invCartier_ιMulti]
    refine Eq.trans ?_ (H_dR_local.wedgeOne_append R p A r s
      (fun i ↦ (invCartierOneTwistDerivation R p A).liftKaehlerDifferential (v i))
      (fun i ↦ (invCartierOneTwistDerivation R p A).liftKaehlerDifferential (w i)))
    congr 1
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp only [Fin.append_left,
      Fin.append_right]
  exact LinearMap.congr_fun (LinearMap.congr_fun h ω) η

omit [Fact p.Prime] in
/-- The integration homotopy agrees with its prescribed value on a monomial wedge. -/
lemma polyCartierHomotopy_monomial_smul_basis (n r : ℕ)
    (S : Set.powersetCard (Fin n) (r + 1)) (d : Fin n →₀ ℕ) (a : R) :
    polyCartierHomotopy R p n r (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S) =
      a • polyCartierHomotopyMonomial R p n r S d := by
  change Finsupp.lsum R _ ((polyFormBasis R n (r + 1)).repr
    (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S)) = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.lsum_single]
  change Finsupp.linearCombination R _ (Finsupp.single d a) = _
  exact Finsupp.linearCombination_single _ _ _

/-- In one variable, contraction of the constant top form produces the coordinate. -/
lemma polyCartierHomotopyMonomial_one_variable :
    polyCartierHomotopyMonomial R p 1 0 ⟨{0}, by simp⟩ 0 =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) •
        polyFormBasis R 1 0 ⟨∅, rfl⟩ := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hb : polyCartierNonzeroWeights p ({0} : Finset (Fin 1)) 0 = {0} := by
    ext i
    simp [polyCartierNonzeroWeights, polyCartierWeight, Fin.eq_zero i,
      Nat.mod_eq_of_lt hp]
  simp [polyCartierHomotopyMonomial, hb, polyCartierWeight, MvPolynomial.X]

/-- The actual homotopy sends the constant one-form in one variable to the coordinate. -/
lemma polyCartierHomotopy_one_variable_basis :
    polyCartierHomotopy R p 1 0 (polyFormBasis R 1 1 ⟨{0}, by simp⟩) =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) •
        polyFormBasis R 1 0 ⟨∅, rfl⟩ := by
  simpa using (polyCartierHomotopy_monomial_smul_basis R p 1 0
    ⟨{0}, by simp⟩ 0 1).trans (by
      rw [one_smul, polyCartierHomotopyMonomial_one_variable])

omit [CharP R p] in
/-- The constant top form in one variable has zero Cartier extraction. -/
lemma polyCartier_one_variable_basis :
    polyCartier R p 1 1 (polyFormBasis R 1 1 ⟨{0}, by simp⟩) = 0 := by
  classical
  have hnot : ¬ polyCartierDigits p ({0} : Finset (Fin 1)) 0 := by
    intro h
    have hzero := h 0
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.zero_mod, Finset.mem_singleton,
      ite_true] at hzero
    have hp := (Fact.out : p.Prime).one_lt
    omega
  have hc : polyCoefficientCartier R p ({0} : Finset (Fin 1)) 1 = 0 := by
    simpa [hnot] using polyCoefficientCartier_monomial R p ({0} : Finset (Fin 1)) 0 1
  simpa [polyCartier, hc] using polyFormMap_smul_basis R 1 1
    (fun S ↦ polyCoefficientCartier R p S.val) ⟨{0}, by simp⟩ 1

/-- Top-degree contraction cannot be set to zero, already in one polynomial variable. -/
lemma polyCartierHomotopy_one_variable_ne_zero [Nontrivial R] :
    polyCartierHomotopy R p 1 0 ≠ 0 := by
  intro h
  have hx := polyCartierHomotopy_one_variable_basis R p
  rw [h, LinearMap.zero_apply] at hx
  have hcoord := congrArg
    (fun ω ↦ (polyFormBasis R 1 0).repr ω ⟨∅, rfl⟩) hx
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hcoord
  exact MvPolynomial.X_ne_zero (0 : Fin 1) hcoord.symm

omit [CharP R p] [Fact p.Prime] in
/-- Polynomial differential forms vanish above the number of coordinates. -/
lemma polynomialForm_eq_zero_of_lt (n r : ℕ) (h : n < r)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) : ω = 0 := by
  apply (polyFormBasis R n r).repr.injective
  ext S
  have hcard : S.val.card ≤ n := by
    simpa using Finset.card_le_univ S.val
  have hdegree : S.val.card = r := S.property
  omega

omit [CharP R p] [Fact p.Prime] in
/-- Every top-degree polynomial differential form is closed. -/
lemma polynomialForm_top_closed (n : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) n) :
    deRhamDiff R (MvPolynomial (Fin n) R) n ω = 0 :=
  polynomialForm_eq_zero_of_lt R n (n + 1) (Nat.lt_succ_self n) _

omit [Fact p.Prime] in
/-- The vanishing upper boundary of the homotopy has source degree `n + 1`. -/
lemma polyCartierHomotopy_above_top (n : ℕ) : polyCartierHomotopy R p n n = 0 := by
  apply LinearMap.ext
  intro ω
  rw [polynomialForm_eq_zero_of_lt R n (n + 1) (Nat.lt_succ_self n) ω,
    map_zero, LinearMap.zero_apply]

/-- The index of the full ordered coordinate wedge. -/
def polyTopIndex (n : ℕ) : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩

/-- Delete one coordinate from the full ordered wedge. -/
def polyTopErasedIndex (m : ℕ) (i : Fin (m + 1)) : Set.powersetCard (Fin (m + 1)) m :=
  ⟨{i}ᶜ, by simp [Finset.card_compl]⟩

omit [CharP R p] [Fact p.Prime] in
lemma polyFormBasis_top_coe (n : ℕ) :
    (polyFormBasis R n n (polyTopIndex n)).val =
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) n
        (fun i ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R) (MvPolynomial.X i)) := by
  have he : (fun i : Fin n ↦ i) = Finset.univ.orderEmbOfFin (by simp :
      (Finset.univ : Finset (Fin n)).card = n) :=
    Finset.orderEmbOfFin_unique _ (fun i ↦ Finset.mem_univ i) strictMono_id
  simp only [polyFormBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family,
    KaehlerDifferential.mvPolynomialBasis_apply, Function.comp_def,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, polyTopIndex, ← he]

omit [CharP R p] [Fact p.Prime] in
lemma polyFormBasis_topErase_coe (m : ℕ) (i : Fin (m + 1)) :
    (polyFormBasis R (m + 1) m (polyTopErasedIndex m i)).val =
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin (m + 1)) R) m
        (fun j ↦ KaehlerDifferential.D R (MvPolynomial (Fin (m + 1)) R)
          (MvPolynomial.X (i.succAbove j))) := by
  simp only [polyFormBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family,
    Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply, polyTopErasedIndex,
    Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb,
    Fin.coe_succAboveOrderEmb, KaehlerDifferential.mvPolynomialBasis_apply]

omit [CharP R p] [Fact p.Prime] in
/-- Restoring the deleted coordinate contributes its ordered-wedge sign. -/
lemma polyFormBasis_top_insert (m : ℕ) (i : Fin (m + 1)) :
    ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) R)
      (KaehlerDifferential.D R (MvPolynomial (Fin (m + 1)) R) (MvPolynomial.X i)) *
        (polyFormBasis R (m + 1) m (polyTopErasedIndex m i)).val =
      (-1 : R) ^ i.val • (polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1))).val := by
  rw [polyFormBasis_topErase_coe, polyFormBasis_top_coe]
  let v : Fin (m + 1) → KaehlerDifferential R (MvPolynomial (Fin (m + 1)) R) :=
    fun j ↦ KaehlerDifferential.D R (MvPolynomial (Fin (m + 1)) R) (MvPolynomial.X j)
  have hc : ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) R) (v i) *
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin (m + 1)) R) m (i.removeNth v) =
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin (m + 1)) R) (m + 1)
          (Fin.cons (v i) (i.removeNth v)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  change ExteriorAlgebra.ι (MvPolynomial (Fin (m + 1)) R) (v i) *
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin (m + 1)) R) m (i.removeNth v) = _
  rw [hc, Fin.cons_removeNth_eq_comp_cycleRange_symm, AlternatingMap.map_perm]
  simp only [Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

omit [CharP R p] [Fact p.Prime] in
/-- Only the missing coordinate contributes to the derivative of a codimension-one wedge. -/
lemma polyFormBasis_topErase_diff (m : ℕ) (i : Fin (m + 1))
    (f : MvPolynomial (Fin (m + 1)) R) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (f • polyFormBasis R (m + 1) m (polyTopErasedIndex m i)) =
        MvPolynomial.pderiv i f •
          ((-1 : R) ^ i.val • polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1))) := by
  classical
  apply Subtype.ext
  change deRhamTotalDiff R (MvPolynomial (Fin (m + 1)) R)
    (f • (polyFormBasis R (m + 1) m (polyTopErasedIndex m i)).val) = _
  have hclosed := congrArg Subtype.val (polyFormBasis_closed R (m + 1) m (polyTopErasedIndex m i))
  change deRhamTotalDiff R (MvPolynomial (Fin (m + 1)) R)
    (polyFormBasis R (m + 1) m (polyTopErasedIndex m i)).val = 0 at hclosed
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hclosed, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, polynomial_kaehlerD_eq_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, smul_mul_assoc, polyFormBasis_top_insert]
    rfl
  · intro j _ hji
    rw [map_smul, smul_mul_assoc,
      polyFormBasis_coordinate_mul R (m + 1) m (polyTopErasedIndex m i) j
        (by simpa [polyTopErasedIndex] using hji), smul_zero]
  · simp

/-- A nonzero residue weight has the prescribed multiplicative inverse in the base ring. -/
lemma cartier_inverse_weight (k : ℕ) (hk : k % p ≠ 0) :
    ZMod.castHom (dvd_refl p) R ((k : ZMod p)⁻¹) * (k : R) = 1 := by
  have hu : IsUnit (k : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact fun h ↦ hk (Nat.mod_eq_zero_of_dvd h)
  have h := congrArg (ZMod.castHom (dvd_refl p) R) (ZMod.inv_mul_of_unit (k : ZMod p) hu)
  simpa only [map_mul, map_natCast, map_one] using h

/-- Integration in the deleted coordinate gives the specified top monomial. -/
lemma polyTop_monomial_primitive (m : ℕ) (i : Fin (m + 1))
    (d : Fin (m + 1) →₀ ℕ) (hd : (d i + 1) % p ≠ 0) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (MvPolynomial.monomial (d + Finsupp.single i 1)
        ((-1 : R) ^ i.val * ZMod.castHom (dvd_refl p) R (((d i + 1 : ℕ) : ZMod p)⁻¹)) •
          polyFormBasis R (m + 1) m (polyTopErasedIndex m i)) =
      MvPolynomial.monomial d (1 : R) •
        polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1)) := by
  rw [polyFormBasis_topErase_diff, MvPolynomial.pderiv_monomial, add_tsub_cancel_right]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [smul_comm, ← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  have hsign : (-1 : R) ^ i.val * (-1 : R) ^ i.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hc := cartier_inverse_weight R p (d i + 1) hd
  congr 2
  calc
    _ = ((-1 : R) ^ i.val * (-1 : R) ^ i.val) *
        (ZMod.castHom (dvd_refl p) R (((d i + 1 : ℕ) : ZMod p)⁻¹) * ((d i + 1 : ℕ) : R)) := by ring
    _ = 1 := by rw [hsign, hc, one_mul]

omit [CharP R p] [Fact p.Prime] in
lemma polyInvCartierExponent_quotient {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (hd : polyCartierDigits p S d) : polyInvCartierExponent p S (polyCartierQuotient p d) = d := by
  ext i
  change p * (d i / p) + (if i ∈ S then p - 1 else 0) = d i
  rw [← hd i]
  exact Nat.div_add_mod (d i) p

omit [CharP R p] in
lemma polyCartierDigits_iff_weights_zero {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    polyCartierDigits p S d ↔ ∀ i, polyCartierWeight S d i % p = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hp1 := (Fact.out : p.Prime).one_lt
  constructor
  · intro hd i
    by_cases hi : i ∈ S
    · simp only [polyCartierWeight, hi, ite_true]
      rw [Nat.add_mod, hd i, ite_eq_left hi, Nat.mod_eq_of_lt hp1,
        Nat.sub_add_cancel (Fact.out : p.Prime).one_le, Nat.mod_self]
    · simpa only [polyCartierWeight, hi, ite_false, add_zero] using hd i
  · intro hd i
    by_cases hi : i ∈ S
    · have hw := hd i
      simp only [polyCartierWeight, hi, ite_true] at hw
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp1] at hw
      have hpos : 0 < d i % p + 1 := Nat.succ_pos _
      have hle : d i % p + 1 ≤ p := Nat.mod_lt _ hp
      have hge : p ≤ d i % p + 1 := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hw)
      simp only [hi, ite_true]
      omega
    · simpa only [polyCartierWeight, hi, ite_false, add_zero] using hd i

/-- On a retained monomial, the prescribed contraction vanishes. -/
lemma polyCartierHomotopyMonomial_of_digits (n r : ℕ)
    (S : Set.powersetCard (Fin n) (r + 1)) (d : Fin n →₀ ℕ)
    (hd : polyCartierDigits p S.val d) : polyCartierHomotopyMonomial R p n r S d = 0 := by
  have hz : polyCartierNonzeroWeights p S.val d = ∅ := by
    ext i
    simp only [polyCartierNonzeroWeights, Finset.mem_filter, Finset.mem_univ, true_and,
      (polyCartierDigits_iff_weights_zero p S.val d).mp hd i, ne_eq, not_true_eq_false]
    simp
  simp [polyCartierHomotopyMonomial, hz]

/-- The explicit contraction differentiates to every top monomial discarded by Cartier. -/
lemma polyCartierHomotopyMonomial_top_diff (m : ℕ) (d : Fin (m + 1) →₀ ℕ)
    (hd : ¬polyCartierDigits p Finset.univ d) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (polyCartierHomotopyMonomial R p (m + 1) m (polyTopIndex (m + 1)) d) =
        MvPolynomial.monomial d (1 : R) •
          polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1)) := by
  classical
  let bad := polyCartierNonzeroWeights p Finset.univ d
  have hb : bad.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp (fun h ↦ hd ((polyCartierDigits_iff_weights_zero p _ d).mpr h))
    exact ⟨i, by simpa only [bad, polyCartierNonzeroWeights, Finset.mem_filter,
      Finset.mem_univ, true_and] using hi⟩
  let i := bad.min' hb
  have hi : (d i + 1) % p ≠ 0 := by
    have h : i ∈ bad := bad.min'_mem hb
    change i ∈ polyCartierNonzeroWeights p Finset.univ d at h
    simpa only [polyCartierNonzeroWeights, Finset.mem_filter, Finset.mem_univ,
      true_and, polyCartierWeight, ite_true] using h
  have hcount : (Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i)).card = i.val := by
    have he : Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i) = Finset.Iio i := by
      ext j
      simp
    rw [he]
    exact Fin.card_Iio i
  have hset : Finset.univ.erase i = ({i}ᶜ : Finset (Fin (m + 1))) := by ext j; simp
  have hrep : polyCartierHomotopyMonomial R p (m + 1) m (polyTopIndex (m + 1)) d =
      MvPolynomial.monomial (d + Finsupp.single i 1)
        ((-1 : R) ^ i.val * ZMod.castHom (dvd_refl p) R (((d i + 1 : ℕ) : ZMod p)⁻¹)) •
          polyFormBasis R (m + 1) m (polyTopErasedIndex m i) := by
    unfold polyCartierHomotopyMonomial
    dsimp only
    split_ifs with hnon hmem
    · change MvPolynomial.monomial (d + Finsupp.single i 1)
        ((-1 : R) ^ (Finset.univ.filter (fun j ↦ j < i)).card *
          ZMod.castHom (dvd_refl p) R ((polyCartierWeight Finset.univ d i : ZMod p)⁻¹)) • _ = _
      rw [hcount]
      simp only [polyCartierWeight, Finset.mem_univ, ite_true]
      congr 2
      exact Subtype.ext hset
    · exact (hmem (Finset.mem_univ _)).elim
    · exact (hnon hb).elim
  rw [hrep]
  exact polyTop_monomial_primitive R p m i d hi

lemma polyCartierHomotopy_top_monomial (m : ℕ) (d : Fin (m + 1) →₀ ℕ) (a : R) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (polyCartierHomotopy R p (m + 1) m
        (MvPolynomial.monomial d a • polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1)))) =
      MvPolynomial.monomial d a • polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1)) -
        polyInvCartierRepresentative R p (m + 1) (m + 1)
          (polyCartier R p (m + 1) (m + 1)
            (MvPolynomial.monomial d a • polyFormBasis R (m + 1) (m + 1) (polyTopIndex (m + 1)))) := by
  rw [polyCartierHomotopy_monomial_smul_basis, map_smul]
  unfold polyCartier polyInvCartierRepresentative
  rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
  by_cases hd : polyCartierDigits p (polyTopIndex (m + 1)).val d
  · rw [ite_eq_left hd, polyFormMap_smul_basis, polyCoefficientInvCartier_monomial,
      polyInvCartierExponent_quotient p _ d hd,
      polyCartierHomotopyMonomial_of_digits R p (m + 1) m _ d hd,
      map_zero, smul_zero, sub_self]
  · rw [ite_eq_right hd, zero_smul, map_zero, sub_zero,
      polyCartierHomotopyMonomial_top_diff R p m d hd,
      ← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- The top-degree contraction identity, with its actual nonzero degree-`m + 1` contraction. -/
theorem polyCartierHomotopy_top_identity (m : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin (m + 1)) R) (m + 1)) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (polyCartierHomotopy R p (m + 1) m ω) =
        ω - polyInvCartierRepresentative R p (m + 1) (m + 1)
          (polyCartier R p (m + 1) (m + 1) ω) := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R (m + 1) (m + 1)).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    have hS : S = polyTopIndex (m + 1) := by
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S.val)
      simpa only [Finset.card_univ, Fintype.card_fin] using le_of_eq S.property.symm
    subst S
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simp only [add_smul, map_add, hf, hg]; abel
    | monomial d a => exact polyCartierHomotopy_top_monomial R p m d a

/-- Vanishing top Cartier coefficient has the prescribed contraction as a primitive. -/
theorem polyCartier_top_exact (m : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin (m + 1)) R) (m + 1))
    (hω : polyCartier R p (m + 1) (m + 1) ω = 0) :
    deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m
      (polyCartierHomotopy R p (m + 1) m ω) = ω := by
  rw [polyCartierHomotopy_top_identity, hω, map_zero, sub_zero]

theorem polyCartier_top_exact_exists (m : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin (m + 1)) R) (m + 1))
    (hω : polyCartier R p (m + 1) (m + 1) ω = 0) :
    ∃ ξ, deRhamDiff R (MvPolynomial (Fin (m + 1)) R) m ξ = ω :=
  ⟨polyCartierHomotopy R p (m + 1) m ω, polyCartier_top_exact R p m ω hω⟩

/-- Degree-indexed contraction, including the zero map in degree zero. -/
def polyCartierHomotopyAt (n : ℕ) : (r : ℕ) →
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) (r - 1)
  | 0 => 0
  | r + 1 => polyCartierHomotopy R p n r

omit [Fact p.Prime] in
@[simp]
lemma polyCartierHomotopyAt_zero (n : ℕ) : polyCartierHomotopyAt R p n 0 = 0 := rfl

omit [Fact p.Prime] in
@[simp]
lemma polyCartierHomotopyAt_succ (n r : ℕ) :
    polyCartierHomotopyAt R p n (r + 1) = polyCartierHomotopy R p n r := rfl

omit [Fact p.Prime] in
/-- The upper zero map is in degree `n + 1`; contraction in degree `n` is retained. -/
lemma polyCartierHomotopyAt_above_top (n : ℕ) : polyCartierHomotopyAt R p n (n + 1) = 0 :=
  polyCartierHomotopy_above_top R p n

/-- Position sign for inserting or deleting a coordinate in an ordered wedge. -/
def polyWedgeSign {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : R :=
  (-1 : R) ^ (S.filter (fun j ↦ j < i)).card

omit [CharP R p] [Fact p.Prime] in
lemma polyWedgeSign_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    polyWedgeSign R S i * polyWedgeSign R S i = 1 := by
  rw [polyWedgeSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

omit [CharP R p] [Fact p.Prime] in
lemma polyWedgeSign_insert {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hj : j ∉ S) :
    polyWedgeSign R (insert j S) i = if j < i then -polyWedgeSign R S i else polyWedgeSign R S i := by
  classical
  unfold polyWedgeSign
  rw [Finset.filter_insert]
  split_ifs with hji
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_neg_one]
  · rfl

omit [CharP R p] [Fact p.Prime] in
lemma polyWedgeSign_erase {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hj : j ∈ S) :
    polyWedgeSign R (S.erase j) i = if j < i then -polyWedgeSign R S i else polyWedgeSign R S i := by
  have h := polyWedgeSign_insert R (S.erase j) i j (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  split_ifs at h ⊢ with hji
  · simpa only [neg_neg] using (congrArg Neg.neg h).symm
  · exact h.symm

/-- The ordered wedge index obtained by deleting a known member. -/
def polyEraseIndex {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1))
    (i : Fin n) (hi : i ∈ S.val) : Set.powersetCard (Fin n) r :=
  ⟨S.val.erase i, by
    change (S.val.erase i).card = r
    rw [Finset.card_erase_of_mem hi, S.property]
    omega⟩

/-- The ordered wedge index obtained by inserting a new coordinate. -/
def polyInsertIndex {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∉ S.val) : Set.powersetCard (Fin n) (r + 1) :=
  ⟨insert i S.val, by
    change (insert i S.val).card = r + 1
    rw [Finset.card_insert_of_notMem hi, S.property]⟩

@[simp]
lemma polyInsertIndex_val {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∉ S.val) : (polyInsertIndex S i hi).val = insert i S.val := rfl

@[simp]
lemma polyEraseIndex_val {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1))
    (i : Fin n) (hi : i ∈ S.val) : (polyEraseIndex S i hi).val = S.val.erase i := rfl

omit [CharP R p] [Fact p.Prime] in
lemma polyWedgeSign_erase_self {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    polyWedgeSign R (S.erase i) i = polyWedgeSign R S i := by
  unfold polyWedgeSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hj⟩, hji⟩
    exact ⟨hj, hji⟩
  · rintro ⟨hj, hji⟩
    exact ⟨⟨hji.ne, hj⟩, hji⟩

/-- The position of a coordinate in the increasing enumeration is its lower-set cardinality. -/
lemma polyWedgePosition_enum {n r : ℕ} (S : Set.powersetCard (Fin n) r) (k : Fin r) :
    (S.val.filter (fun j ↦ j < Set.powersetCard.ofFinEmbEquiv.symm S k)).card = k.val := by
  classical
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have he : S.val.filter (fun j ↦ j < e k) = (Finset.Iio k).image e := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjS, hjk⟩ := Finset.mem_filter.mp hj
      obtain ⟨l, hl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hjS
      exact Finset.mem_image.mpr ⟨l, Finset.mem_Iio.mpr (e.lt_iff_lt.mp (hl ▸ hjk)), hl⟩
    · intro hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.val S.property l,
        e.strictMono (Finset.mem_Iio.mp hl)⟩
  rw [he, Finset.card_image_of_injective _ e.injective]
  exact Fin.card_Iio k

/-- Deleting an enumerated coordinate deletes precisely that position in the enumeration. -/
lemma polyEraseIndex_enum {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1)) (k : Fin (r + 1))
    (hk : Set.powersetCard.ofFinEmbEquiv.symm S k ∈ S.val) :
    (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm
      (polyEraseIndex S (Set.powersetCard.ofFinEmbEquiv.symm S k) hk) j) =
        fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm S (k.succAbove j) := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  symm
  apply Finset.orderEmbOfFin_unique
  · intro j
    exact Finset.mem_erase.mpr ⟨e.injective.ne (k.succAbove_ne j),
      Finset.orderEmbOfFin_mem S.val S.property (k.succAbove j)⟩
  · exact e.strictMono.comp (Fin.strictMono_succAbove k)

omit [CharP R p] [Fact p.Prime] in
lemma polyFormBasis_coe (n r : ℕ) (S : Set.powersetCard (Fin n) r) :
    (polyFormBasis R n r S).val = ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) r
      (fun k ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
        (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k))) := by
  simp only [polyFormBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, Function.comp_def, KaehlerDifferential.mvPolynomialBasis_apply]

omit [CharP R p] [Fact p.Prime] in
/-- Restoring a deleted coordinate has the position sign in every exterior degree. -/
lemma polyFormBasis_erase_restore {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1))
    (i : Fin n) (hi : i ∈ S.val) :
    ExteriorAlgebra.ι (MvPolynomial (Fin n) R)
      (KaehlerDifferential.D R (MvPolynomial (Fin n) R) (MvPolynomial.X i)) *
        (polyFormBasis R n r (polyEraseIndex S i hi)).val =
      polyWedgeSign R S.val i • (polyFormBasis R n (r + 1) S).val := by
  obtain ⟨k, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).mpr hi
  rw [polyFormBasis_coe, polyFormBasis_coe]
  have he := polyEraseIndex_enum S k hi
  have hv : (fun j ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
      (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm
        (polyEraseIndex S (Set.powersetCard.ofFinEmbEquiv.symm S k) hi) j))) =
      fun j ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
        (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S (k.succAbove j))) := by
    funext j
    exact congrArg (fun a : Fin n ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
      (MvPolynomial.X a)) (congrFun he j)
  rw [hv, polyWedgeSign, polyWedgePosition_enum]
  let v : Fin (r + 1) → KaehlerDifferential R (MvPolynomial (Fin n) R) :=
    fun j ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
      (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S j))
  have hc : ExteriorAlgebra.ι (MvPolynomial (Fin n) R) (v k) *
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) r (k.removeNth v) =
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) (r + 1)
          (Fin.cons (v k) (k.removeNth v)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rfl
  change ExteriorAlgebra.ι (MvPolynomial (Fin n) R) (v k) *
      ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) r (k.removeNth v) = _
  rw [hc, Fin.cons_removeNth_eq_comp_cycleRange_symm, AlternatingMap.map_perm]
  simp only [Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

omit [CharP R p] [Fact p.Prime] in
lemma polyFormBasis_insert {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∉ S.val) :
    ExteriorAlgebra.ι (MvPolynomial (Fin n) R)
      (KaehlerDifferential.D R (MvPolynomial (Fin n) R) (MvPolynomial.X i)) *
        (polyFormBasis R n r S).val =
      polyWedgeSign R S.val i •
        (polyFormBasis R n (r + 1) (polyInsertIndex S i hi)).val := by
  have h := polyFormBasis_erase_restore R (polyInsertIndex S i hi) i
    (Finset.mem_insert_self i S.val)
  have he : polyEraseIndex (polyInsertIndex S i hi) i
      (Finset.mem_insert_self i S.val) = S :=
    Subtype.ext (Finset.erase_insert hi)
  rw [he] at h
  simpa only [polyInsertIndex, polyWedgeSign_insert R S.val i i hi,
    lt_self_iff_false, ite_false] using h

omit [CharP R p] [Fact p.Prime] in
/-- The differential in the ordered coordinate basis. -/
lemma polyFormBasis_diff {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (f : MvPolynomial (Fin n) R) :
    deRhamDiff R (MvPolynomial (Fin n) R) r (f • polyFormBasis R n r S) =
      ∑ i : Fin n, if hi : i ∈ S.val then 0 else
        MvPolynomial.pderiv i f •
          (polyWedgeSign R S.val i • polyFormBasis R n (r + 1) (polyInsertIndex S i hi)) := by
  classical
  apply Subtype.ext
  change deRhamTotalDiff R (MvPolynomial (Fin n) R)
    (f • (polyFormBasis R n r S).val) = _
  have hclosed := congrArg Subtype.val (polyFormBasis_closed R n r S)
  change deRhamTotalDiff R (MvPolynomial (Fin n) R) (polyFormBasis R n r S).val = 0 at hclosed
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hclosed, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, polynomial_kaehlerD_eq_sum, map_sum, Finset.sum_mul]
  rw [Submodule.coe_sum]
  change _ = ∑ i : Fin n, (if hi : i ∈ S.val then 0 else
    MvPolynomial.pderiv i f •
      (polyWedgeSign R S.val i • polyFormBasis R n (r + 1) (polyInsertIndex S i hi))).val
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_mul_assoc]
  split_ifs with hi
  · rw [polyFormBasis_coordinate_mul R n r S i hi, smul_zero]
    rfl
  · rw [polyFormBasis_insert R S i hi]
    rfl

/-- Cartier coefficient extraction annihilates every polynomial boundary. -/
lemma polyCartier_diff (n r : ℕ) (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyCartier R p n (r + 1) (deRhamDiff R (MvPolynomial (Fin n) R) r ω) = 0 := by
  classical
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single S f =>
    rw [Module.Basis.repr_symm_single, polyFormBasis_diff, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · exact map_zero _
    · rw [smul_comm, map_smul]
      change polyWedgeSign R S.val i • polyFormMap R n (r + 1) _
        (MvPolynomial.pderiv i f • polyFormBasis R n (r + 1) (polyInsertIndex S i hi)) = 0
      rw [polyFormMap_smul_basis,
        polyCoefficientCartier_pderiv R p (polyInsertIndex S i hi).val i
          (Finset.mem_insert_self i S.val), zero_smul, smul_zero]

omit [CharP R p] [Fact p.Prime] in
lemma polyWedgeSign_exchange {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ S) (hj : j ∉ S) :
    polyWedgeSign R S i * polyWedgeSign R (S.erase i) j =
      -(polyWedgeSign R S j * polyWedgeSign R (insert j S) i) := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  rw [polyWedgeSign_erase R S j i hi, polyWedgeSign_insert R S i j hj]
  rcases lt_or_gt_of_ne hij with hij | hji
  · rw [ite_eq_left hij, ite_eq_right (not_lt_of_gt hij)]
    ring
  · rw [ite_eq_right (not_lt_of_gt hji), ite_eq_left hji]
    ring

lemma polyCartierWeight_erase {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (i : Fin n) (hi : i ∈ S) :
    polyCartierWeight (S.erase i) (d + Finsupp.single i 1) = polyCartierWeight S d := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [polyCartierWeight, hi]
  · simp [polyCartierWeight, hji]

lemma polyCartierWeight_insert {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (i : Fin n) (hi : i ∉ S) (hd : 0 < d i) :
    polyCartierWeight (insert i S) (d - Finsupp.single i 1) = polyCartierWeight S d := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [polyCartierWeight, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finset.mem_insert_self, ite_true, hi, ite_false, add_zero]
    exact Nat.sub_add_cancel hd
  · simp [polyCartierWeight, hji]

omit [Fact p.Prime] in
lemma polyCartierNonzeroWeights_insert {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (i : Fin n) (hi : i ∉ S) (hd : 0 < d i) :
    polyCartierNonzeroWeights p (insert i S) (d - Finsupp.single i 1) =
      polyCartierNonzeroWeights p S d := by
  simp only [polyCartierNonzeroWeights, polyCartierWeight_insert S d i hi hd]

omit [Fact p.Prime] in
/-- A specified least nonzero weight evaluates the contraction without a choice ambiguity. -/
lemma polyCartierHomotopyMonomial_at {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1))
    (d : Fin n →₀ ℕ) (hb : (polyCartierNonzeroWeights p S.val d).Nonempty)
    (i : Fin n) (he : (polyCartierNonzeroWeights p S.val d).min' hb = i) :
    polyCartierHomotopyMonomial R p n r S d =
      if hi : i ∈ S.val then
        MvPolynomial.monomial (d + Finsupp.single i 1)
          (polyWedgeSign R S.val i *
            ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹)) •
              polyFormBasis R n r (polyEraseIndex S i hi)
      else 0 := by
  classical
  unfold polyCartierHomotopyMonomial
  dsimp only
  rw [dite_eq_left hb]
  simp only [he]
  rfl

omit [Fact p.Prime] in
/-- Coordinate expansion of contraction after the differential, at a fixed weight. -/
lemma polyCartierHomotopy_diff_monomial {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (d : Fin n →₀ ℕ) (a : R) (hb : (polyCartierNonzeroWeights p S.val d).Nonempty)
    (i : Fin n) (he : (polyCartierNonzeroWeights p S.val d).min' hb = i) :
    polyCartierHomotopy R p n r
      (deRhamDiff R (MvPolynomial (Fin n) R) r
        (MvPolynomial.monomial d a • polyFormBasis R n r S)) =
      ∑ j : Fin n, if hj : j ∈ S.val then 0 else
        if d j = 0 then 0 else
          if hi : i ∈ insert j S.val then
            MvPolynomial.monomial (d - Finsupp.single j 1 + Finsupp.single i 1)
              (polyWedgeSign R S.val j * (a * (d j : R)) *
                (polyWedgeSign R (insert j S.val) i *
                  ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹))) •
              polyFormBasis R n r (polyEraseIndex (polyInsertIndex S j hj) i hi)
          else 0 := by
  classical
  rw [polyFormBasis_diff, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj hd hi
  · exact map_zero _
  · rw [MvPolynomial.pderiv_monomial, hd, Nat.cast_zero, mul_zero, map_zero,
      zero_smul, map_zero]
  · rw [MvPolynomial.pderiv_monomial, smul_comm, map_smul,
      polyCartierHomotopy_monomial_smul_basis]
    have hw := polyCartierNonzeroWeights_insert p S.val d j hj (Nat.pos_of_ne_zero hd)
    have hb' : (polyCartierNonzeroWeights p (polyInsertIndex S j hj).val
        (d - Finsupp.single j 1)).Nonempty := by
      rw [polyInsertIndex_val, hw]
      exact hb
    have he' : (polyCartierNonzeroWeights p (polyInsertIndex S j hj).val
        (d - Finsupp.single j 1)).min' hb' = i := by
      simpa only [polyInsertIndex_val, hw] using he
    rw [polyCartierHomotopyMonomial_at R p _ _ hb' i he']
    simp only [polyInsertIndex_val, dite_eq_left hi,
      polyCartierWeight_insert S.val d j hj (Nat.pos_of_ne_zero hd)]
    rw [smul_smul, ← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  · rw [MvPolynomial.pderiv_monomial, smul_comm, map_smul,
      polyCartierHomotopy_monomial_smul_basis]
    have hw := polyCartierNonzeroWeights_insert p S.val d j hj (Nat.pos_of_ne_zero hd)
    have hb' : (polyCartierNonzeroWeights p (polyInsertIndex S j hj).val
        (d - Finsupp.single j 1)).Nonempty := by
      rw [polyInsertIndex_val, hw]
      exact hb
    have he' : (polyCartierNonzeroWeights p (polyInsertIndex S j hj).val
        (d - Finsupp.single j 1)).min' hb' = i := by
      simpa only [polyInsertIndex_val, hw] using he
    rw [polyCartierHomotopyMonomial_at R p _ _ hb' i he']
    split_ifs with hi'
    · exact (hi hi').elim
    · rw [smul_zero, smul_zero]

/-- When the contracted coordinate is absent, its own derivative is the unique surviving term. -/
lemma polyCartierHomotopy_diff_of_not_mem {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (d : Fin n →₀ ℕ) (a : R) (hb : (polyCartierNonzeroWeights p S.val d).Nonempty)
    (i : Fin n) (he : (polyCartierNonzeroWeights p S.val d).min' hb = i)
    (hi : i ∉ S.val) :
    polyCartierHomotopy R p n r
      (deRhamDiff R (MvPolynomial (Fin n) R) r
        (MvPolynomial.monomial d a • polyFormBasis R n r S)) =
      MvPolynomial.monomial d a • polyFormBasis R n r S := by
  classical
  have hwi : d i % p ≠ 0 := by
    have hm := (polyCartierNonzeroWeights p S.val d).min'_mem hb
    rw [he] at hm
    change i ∈ polyCartierNonzeroWeights p S.val d at hm
    have hw : polyCartierWeight S.val d i % p ≠ 0 := (Finset.mem_filter.mp hm).2
    simpa only [polyCartierWeight, hi, ite_false, add_zero] using hw
  have hdi : d i ≠ 0 := by intro h; exact hwi (by rw [h, Nat.zero_mod])
  rw [polyCartierHomotopy_diff_monomial R p S d a hb i he, Finset.sum_eq_single i]
  · simp only [hi, hdi, dite_false, ite_false,
      Finset.mem_insert_self, dite_true, Finsupp.sub_add_single_one_cancel hdi,
      polyCartierWeight, add_zero,
      polyWedgeSign_insert R S.val i i hi, lt_self_iff_false]
    have hindex : polyEraseIndex (polyInsertIndex S i hi) i
        (Finset.mem_insert_self i S.val) = S := Subtype.ext (Finset.erase_insert hi)
    rw [hindex]
    congr 2
    calc
      _ = a * (polyWedgeSign R S.val i * polyWedgeSign R S.val i) *
          (ZMod.castHom (dvd_refl p) R ((d i : ZMod p)⁻¹) * (d i : R)) := by ring
      _ = a := by rw [polyWedgeSign_sq, cartier_inverse_weight R p (d i) hwi, mul_one, mul_one]
  · intro j _ hji
    have hij : i ∉ insert j S.val := by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hji, hi⟩
    split_ifs <;> simp_all only
  · simp

/-- The two orders of deleting and inserting distinct coordinates give the same wedge index. -/
lemma polyEraseInsert_exchange {n r : ℕ} (S : Set.powersetCard (Fin n) (r + 1))
    (i j : Fin n) (hi : i ∈ S.val) (hj : j ∉ S.val) :
    polyInsertIndex (polyEraseIndex S i hi) j
      (fun h ↦ hj (Finset.mem_of_mem_erase h)) =
      polyEraseIndex (polyInsertIndex S j hj) i (Finset.mem_insert_of_mem hi) := by
  apply Subtype.ext
  change insert j (S.val.erase i) = (insert j S.val).erase i
  ext k
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  by_cases hki : k = i
  · subst k
    simp [hij]
  · simp [hki]

lemma polyExponent_exchange {n : ℕ} (d : Fin n →₀ ℕ) (i j : Fin n) (hji : j ≠ i) :
    d + Finsupp.single i 1 - Finsupp.single j 1 =
      d - Finsupp.single j 1 + Finsupp.single i 1 := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [Ne.symm hji]
  · simp [Finsupp.single_apply, hki]

/-- For a present selected coordinate, the mixed derivatives cancel in pairs. -/
lemma polyCartierHomotopy_monomial_identity_of_mem {n r : ℕ}
    (S : Set.powersetCard (Fin n) (r + 1)) (d : Fin n →₀ ℕ)
    (hb : (polyCartierNonzeroWeights p S.val d).Nonempty) (i : Fin n)
    (he : (polyCartierNonzeroWeights p S.val d).min' hb = i) (hi : i ∈ S.val) :
    deRhamDiff R (MvPolynomial (Fin n) R) r (polyCartierHomotopyMonomial R p n r S d) +
      polyCartierHomotopy R p n (r + 1)
        (deRhamDiff R (MvPolynomial (Fin n) R) (r + 1)
          (MvPolynomial.monomial d (1 : R) • polyFormBasis R n (r + 1) S)) =
      MvPolynomial.monomial d (1 : R) • polyFormBasis R n (r + 1) S := by
  classical
  have hwi : (d i + 1) % p ≠ 0 := by
    have hm := (polyCartierNonzeroWeights p S.val d).min'_mem hb
    rw [he] at hm
    change i ∈ polyCartierNonzeroWeights p S.val d at hm
    have hw : polyCartierWeight S.val d i % p ≠ 0 := (Finset.mem_filter.mp hm).2
    simpa only [polyCartierWeight, hi, ite_true] using hw
  rw [polyCartierHomotopyMonomial_at R p S d hb i he, dite_eq_left hi,
    polyFormBasis_diff, polyCartierHomotopy_diff_monomial R p S d 1 hb i he,
    ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · simp only [polyEraseIndex_val, Finset.notMem_erase, dite_false, dite_true,
      add_zero, MvPolynomial.pderiv_monomial, add_tsub_cancel_right,
      Finsupp.add_apply, Finsupp.single_eq_same, polyWedgeSign_erase_self,
      polyCartierWeight, hi, ite_true]
    have hindex : polyInsertIndex (polyEraseIndex S i hi) i
        (Finset.notMem_erase i S.val) = S := Subtype.ext (Finset.insert_erase hi)
    rw [hindex, smul_comm, ← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
    congr 2
    calc
      _ = (polyWedgeSign R S.val i * polyWedgeSign R S.val i) *
          (ZMod.castHom (dvd_refl p) R (((d i + 1 : ℕ) : ZMod p)⁻¹) * ((d i + 1 : ℕ) : R)) := by ring
      _ = 1 := by rw [polyWedgeSign_sq, cartier_inverse_weight R p (d i + 1) hwi, one_mul]
  · intro j _ hji
    by_cases hj : j ∈ S.val
    · have hj' : j ∈ (polyEraseIndex S i hi).val := Finset.mem_erase.mpr ⟨hji, hj⟩
      rw [dite_eq_left hj', dite_eq_left hj, add_zero]
    · have hj' : j ∉ (polyEraseIndex S i hi).val := fun h ↦ hj (Finset.mem_of_mem_erase h)
      rw [dite_eq_right hj', dite_eq_right hj, MvPolynomial.pderiv_monomial]
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
      by_cases hd : d j = 0
      · simp only [hd, Nat.cast_zero, mul_zero, map_zero, zero_smul, ite_true, add_zero]
      · rw [ite_eq_right hd, dite_eq_left (Finset.mem_insert_of_mem hi),
          polyExponent_exchange d i j hji, polyEraseInsert_exchange S i j hi hj,
          smul_comm, ← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul,
          ← add_smul, ← map_add]
        have hc : polyWedgeSign R (S.val.erase i) j *
            (polyWedgeSign R S.val i *
              ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹) * (d j : R)) +
            polyWedgeSign R S.val j * (1 * (d j : R)) *
              (polyWedgeSign R (insert j S.val) i *
                ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹)) = 0 := by
          calc
            _ = ((polyWedgeSign R S.val i * polyWedgeSign R (S.val.erase i) j) +
                polyWedgeSign R S.val j * polyWedgeSign R (insert j S.val) i) *
                (ZMod.castHom (dvd_refl p) R ((polyCartierWeight S.val d i : ZMod p)⁻¹) * (d j : R)) := by ring
            _ = 0 := by rw [polyWedgeSign_exchange R S.val i j hi hj, neg_add_cancel, zero_mul]
        rw [polyEraseIndex_val, hc, map_zero, zero_smul]
  · simp

omit [CharP R p] [Fact p.Prime] in
/-- The polynomial Cartier projection retains precisely the zero-weight monomials. -/
lemma polyInvCartierRepresentative_cartier_monomial {n r : ℕ}
    (S : Set.powersetCard (Fin n) r) (d : Fin n →₀ ℕ) (a : R) :
    polyInvCartierRepresentative R p n r
      (polyCartier R p n r (MvPolynomial.monomial d a • polyFormBasis R n r S)) =
      if polyCartierDigits p S.val d then
        MvPolynomial.monomial d a • polyFormBasis R n r S else 0 := by
  classical
  unfold polyCartier polyInvCartierRepresentative
  rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial]
  split_ifs with hd
  · rw [polyFormMap_smul_basis, polyCoefficientInvCartier_monomial,
      polyInvCartierExponent_quotient p S.val d hd]
  · rw [zero_smul, map_zero]

/-- The monomial homotopy identity in every positive degree. -/
lemma polyCartierHomotopy_succ_monomial {n r : ℕ}
    (S : Set.powersetCard (Fin n) (r + 1)) (d : Fin n →₀ ℕ) (a : R) :
    deRhamDiff R (MvPolynomial (Fin n) R) r
        (polyCartierHomotopy R p n r (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S)) +
      polyCartierHomotopy R p n (r + 1)
        (deRhamDiff R (MvPolynomial (Fin n) R) (r + 1)
          (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S)) =
      MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S -
        polyInvCartierRepresentative R p n (r + 1)
          (polyCartier R p n (r + 1) (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S)) := by
  classical
  by_cases hd : polyCartierDigits p S.val d
  · have hrep := polyInvCartierRepresentative_cartier_monomial R p S d a
    rw [ite_eq_left hd] at hrep
    have hc := polyInvCartierRepresentative_closed R p n (r + 1)
      (polyCartier R p n (r + 1) (MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S))
    rw [hrep] at hc
    rw [hrep, sub_self, hc, map_zero, polyCartierHomotopy_monomial_smul_basis,
      polyCartierHomotopyMonomial_of_digits R p n r S d hd, smul_zero, map_zero, add_zero]
  · rw [polyInvCartierRepresentative_cartier_monomial, ite_eq_right hd, sub_zero]
    have hb : (polyCartierNonzeroWeights p S.val d).Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp
        (fun h ↦ hd ((polyCartierDigits_iff_weights_zero p S.val d).mpr h))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := (polyCartierNonzeroWeights p S.val d).min' hb
    have hu : deRhamDiff R (MvPolynomial (Fin n) R) r
          (polyCartierHomotopyMonomial R p n r S d) +
        polyCartierHomotopy R p n (r + 1)
          (deRhamDiff R (MvPolynomial (Fin n) R) (r + 1)
            (MvPolynomial.monomial d (1 : R) • polyFormBasis R n (r + 1) S)) =
        MvPolynomial.monomial d (1 : R) • polyFormBasis R n (r + 1) S := by
      by_cases hi : i ∈ S.val
      · exact polyCartierHomotopy_monomial_identity_of_mem R p S d hb i rfl hi
      · rw [polyCartierHomotopyMonomial_at R p S d hb i rfl, dite_eq_right hi,
          map_zero, zero_add]
        exact polyCartierHomotopy_diff_of_not_mem R p S d 1 hb i rfl hi
    have hm : MvPolynomial.monomial d a • polyFormBasis R n (r + 1) S =
        a • (MvPolynomial.monomial d (1 : R) • polyFormBasis R n (r + 1) S) := by
      rw [← smul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [polyCartierHomotopy_monomial_smul_basis, map_smul, hm, map_smul, map_smul,
      ← smul_add, hu]

/-- The polynomial contraction identity in each positive degree. -/
theorem polyCartierHomotopy_succ_identity (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) (r + 1)) :
    deRhamDiff R (MvPolynomial (Fin n) R) r (polyCartierHomotopy R p n r ω) +
      polyCartierHomotopy R p n (r + 1) (deRhamDiff R (MvPolynomial (Fin n) R) (r + 1) ω) =
      ω - polyInvCartierRepresentative R p n (r + 1) (polyCartier R p n (r + 1) ω) := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n (r + 1)).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg =>
      simp only [add_smul, map_add]
      rw [add_add_add_comm, hf, hg]
      abel
    | monomial d a => exact polyCartierHomotopy_succ_monomial R p S d a

/-- The monomial contraction identity in degree zero, where the incoming homotopy is zero. -/
lemma polyCartierHomotopy_zero_monomial {n : ℕ}
    (S : Set.powersetCard (Fin n) 0) (d : Fin n →₀ ℕ) (a : R) :
    polyCartierHomotopy R p n 0
      (deRhamDiff R (MvPolynomial (Fin n) R) 0
        (MvPolynomial.monomial d a • polyFormBasis R n 0 S)) =
      MvPolynomial.monomial d a • polyFormBasis R n 0 S -
        polyInvCartierRepresentative R p n 0
          (polyCartier R p n 0 (MvPolynomial.monomial d a • polyFormBasis R n 0 S)) := by
  classical
  by_cases hd : polyCartierDigits p S.val d
  · have hrep := polyInvCartierRepresentative_cartier_monomial R p S d a
    rw [ite_eq_left hd] at hrep
    have hc := polyInvCartierRepresentative_closed R p n 0
      (polyCartier R p n 0 (MvPolynomial.monomial d a • polyFormBasis R n 0 S))
    rw [hrep] at hc
    rw [hc, map_zero, hrep, sub_self]
  · rw [polyInvCartierRepresentative_cartier_monomial, ite_eq_right hd, sub_zero]
    have hb : (polyCartierNonzeroWeights p S.val d).Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp
        (fun h ↦ hd ((polyCartierDigits_iff_weights_zero p S.val d).mpr h))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := (polyCartierNonzeroWeights p S.val d).min' hb
    have hi : i ∉ S.val := by rw [Finset.card_eq_zero.mp S.property]; exact Finset.notMem_empty i
    exact polyCartierHomotopy_diff_of_not_mem R p S d a hb i rfl hi

theorem polyCartierHomotopy_zero_identity (n : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) 0) :
    polyCartierHomotopy R p n 0 (deRhamDiff R (MvPolynomial (Fin n) R) 0 ω) =
      ω - polyInvCartierRepresentative R p n 0 (polyCartier R p n 0 ω) := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n 0).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simp only [add_smul, map_add, hf, hg]; abel
    | monomial d a => exact polyCartierHomotopy_zero_monomial R p S d a

/-- The incoming differential, with its zero extension at degree zero. -/
def deRhamPreviousDiff : (r : ℕ) → deRhamModule R A (r - 1) →ₗ[R] deRhamModule R A r
  | 0 => 0
  | r + 1 => deRhamDiff R A r

/-- The polynomial Cartier projection and the prescribed contraction form a homotopy in all degrees. -/
theorem polyCartierHomotopyAt_identity (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    ω - polyInvCartierRepresentative R p n r (polyCartier R p n r ω) =
      deRhamPreviousDiff R (MvPolynomial (Fin n) R) r (polyCartierHomotopyAt R p n r ω) +
        polyCartierHomotopy R p n r (deRhamDiff R (MvPolynomial (Fin n) R) r ω) := by
  cases r with
  | zero =>
    simpa only [deRhamPreviousDiff, LinearMap.zero_apply, zero_add, polyCartierHomotopyAt] using
      (polyCartierHomotopy_zero_identity R p n ω).symm
  | succ r => exact (polyCartierHomotopy_succ_identity R p n r ω).symm

/-- Polynomial coefficient extraction vanishes on the cohomological boundary submodule. -/
lemma polyCartier_of_boundary (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (hω : ω ∈ (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).boundaries (Int.ofNat r)) :
    polyCartier R p n r ω = 0 := by
  cases r with
  | zero =>
    obtain ⟨η, hη⟩ := hω
    have hη0 : η = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hη0, map_zero] at hη
    change (0 : deRhamModule R (MvPolynomial (Fin n) R) 0) = ω at hη
    rw [← hη]
    exact map_zero _
  | succ r =>
    obtain ⟨η, hη⟩ := ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mem_boundaries_succ_iff
      (Int.ofNat r) ω).mp hω
    change deRhamDiff R (MvPolynomial (Fin n) R) r η = ω at hη
    rw [← hη]
    exact polyCartier_diff R p n r η

instance deRhamFrobCycles_baseModule (r : ℕ) :
    Module R ((deRhamFrobComplex R p A).cycles (Int.ofNat r)) :=
  Module.compHom _ (algebraMap R (FrobTwist R p A))

instance deRhamFrobCycles_baseScalarTower (r : ℕ) :
    IsScalarTower R (FrobTwist R p A) ((deRhamFrobComplex R p A).cycles (Int.ofNat r)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

lemma deRhamFrobCycles_base_smul_val (r : ℕ) (a : R)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    (a • ω).val = a • (show deRhamModule R A r from ω.val) := by
  change relFrob R p A (algebraMap R (FrobTwist R p A) a) •
    (show deRhamModule R A r from ω.val) = a • (show deRhamModule R A r from ω.val)
  rw [AlgHom.commutes, algebraMap_smul]

/-- Coefficient extraction on closed polynomial forms. -/
def polyCartierCycles (n r : ℕ) :
    (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).cycles (Int.ofNat r) →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r where
  toFun ω := polyCartier R p n r ω.val
  map_add' ω η := map_add _ ω.val η.val
  map_smul' a ω := by
    rw [deRhamFrobCycles_base_smul_val]
    exact (polyCartier R p n r).map_smul a ω.val

/-- Coefficient extraction descends to polynomial de Rham cohomology. -/
def polyCartierOnH (n r : ℕ) :
    H_dR_local (p := p) R (MvPolynomial (Fin n) R) r →ₗ[R]
      deRhamModule R (MvPolynomial (Fin n) R) r :=
  ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).boundariesInCycles (Int.ofNat r)).restrictScalars R
    |>.liftQ (polyCartierCycles R p n r) (by
      intro ω hω
      exact polyCartier_of_boundary R p n r ω.val hω)

@[simp]
lemma polyCartierOnH_mkH (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (hω : deRhamDiff R (MvPolynomial (Fin n) R) r ω = 0) :
    polyCartierOnH R p n r
      ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r) ω hω) =
      polyCartier R p n r ω := rfl

/-- The closed inverse representatives define an `R`-linear map to cohomology. -/
def polyInvCartierClassLinear (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[R]
      H_dR_local (p := p) R (MvPolynomial (Fin n) R) r where
  toFun := polyInvCartierClass R p n r
  map_add' ω η := by
    unfold polyInvCartierClass
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ ω η))
  map_smul' a ω := by
    change polyInvCartierClass R p n r (a • ω) =
      algebraMap R (FrobTwist R p (MvPolynomial (Fin n) R)) a • polyInvCartierClass R p n r ω
    unfold polyInvCartierClass
    unfold KComplex.mkH
    rw [← Submodule.Quotient.mk_smul]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change polyInvCartierRepresentative R p n r (a • ω) =
      relFrob R p (MvPolynomial (Fin n) R)
        (algebraMap R (FrobTwist R p (MvPolynomial (Fin n) R)) a) •
          polyInvCartierRepresentative R p n r ω
    rw [AlgHom.commutes, algebraMap_smul, map_smul]

/-- A closed polynomial form is cohomologous to its extracted inverse representative. -/
lemma polyCartier_class_identity (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (hω : deRhamDiff R (MvPolynomial (Fin n) R) r ω = 0) :
    (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r) ω hω =
      polyInvCartierClass R p n r (polyCartier R p n r ω) := by
  cases r with
  | zero =>
    have h := polyCartierHomotopy_zero_identity R p n ω
    rw [hω, map_zero] at h
    have he := sub_eq_zero.mp h.symm
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext he
  | succ r =>
    apply ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH_eq_mkH_iff
      (Int.ofNat (r + 1)) _ _ _ _).mpr
    apply ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mem_boundaries_succ_iff
      (Int.ofNat r) _).mpr
    refine ⟨polyCartierHomotopy R p n r ω, ?_⟩
    have h := polyCartierHomotopy_succ_identity R p n r ω
    rw [hω, map_zero, add_zero] at h
    exact h

/-- Polynomial de Rham cohomology in coordinate form, with coefficient extraction as inverse. -/
def polyCartierCoordinateEquiv (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r ≃ₗ[R]
      H_dR_local (p := p) R (MvPolynomial (Fin n) R) r where
  __ := polyInvCartierClassLinear R p n r
  invFun := polyCartierOnH R p n r
  left_inv ω := polyCartier_comp_invCartierRepresentative R p n r ω
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H ω => exact (polyCartier_class_identity R p n r ω.val ω.property).symm

@[simp]
lemma polyCartierCoordinateEquiv_symm_mkH (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (hω : deRhamDiff R (MvPolynomial (Fin n) R) r ω = 0) :
    (polyCartierCoordinateEquiv R p n r).symm
      ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r) ω hω) =
      polyCartier R p n r ω := rfl

omit [CharP R p] [Fact p.Prime] in
/-- Algebra equivalences induce equivalences of differential-form modules. -/
def deRhamFormEquiv {B : Type v} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (r : ℕ) : deRhamModule R A r ≃ₗ[R] deRhamModule R B r where
  __ := deRhamMap e.toAlgHom r
  invFun := deRhamMap e.symm.toAlgHom r
  left_inv ω := by
    have h := LinearMap.congr_fun (deRhamMap_comp e.symm.toAlgHom e.toAlgHom r) ω
    rw [AlgEquiv.symm_comp, deRhamMap_id] at h
    exact h.symm
  right_inv ω := by
    have h := LinearMap.congr_fun (deRhamMap_comp e.toAlgHom e.symm.toAlgHom r) ω
    rw [AlgEquiv.comp_symm, deRhamMap_id] at h
    exact h.symm

/-- Polynomial coordinates on forms over the relative Frobenius twist. -/
def polynomialTwistFormEquiv (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r ≃ₗ[R]
      deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r :=
  deRhamFormEquiv R (MvPolynomial (Fin n) R) (polynomialTwistEquiv R p (Fin n)) r

/-- In polynomial coordinates, relative Frobenius expands every variable by `p`. -/
lemma relFrob_polynomialTwistEquiv (n : ℕ) (f : MvPolynomial (Fin n) R) :
    relFrob R p (MvPolynomial (Fin n) R) (polynomialTwistEquiv R p (Fin n) f) =
      MvPolynomial.expand p f := by
  have h : (relFrob R p (MvPolynomial (Fin n) R)).comp
      (polynomialTwistEquiv R p (Fin n)).toAlgHom = MvPolynomial.expand p := by
    ext i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, polynomialTwistEquiv_X,
      FrobTwist.relFrob_tmul, one_smul, MvPolynomial.expand_X]
  exact AlgHom.congr_fun h f

omit [CharP R p] [Fact p.Prime] in
lemma polyInvCartierExponent_add_zero {n : ℕ} (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    polyInvCartierExponent p S d = p • d + polyInvCartierExponent p S 0 := by
  ext i
  simp [polyInvCartierExponent_apply]

omit [CharP R p] [Fact p.Prime] in
lemma polyCoefficientInvCartier_one {n : ℕ} (S : Finset (Fin n)) :
    polyCoefficientInvCartier R p S 1 =
      MvPolynomial.monomial (polyInvCartierExponent p S 0) (1 : R) := by
  change polyCoefficientInvCartier R p S (MvPolynomial.monomial 0 (1 : R)) = _
  exact polyCoefficientInvCartier_monomial R p S 0 (1 : R)

omit [CharP R p] [Fact p.Prime] in
/-- Inverse coefficients are Frobenius-linear in the polynomial coordinates. -/
lemma polyCoefficientInvCartier_expand {n : ℕ} (S : Finset (Fin n)) (f : MvPolynomial (Fin n) R) :
    polyCoefficientInvCartier R p S f =
      MvPolynomial.expand p f * polyCoefficientInvCartier R p S 1 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_mul]
  | monomial d a =>
    rw [polyCoefficientInvCartier_monomial, MvPolynomial.expand_monomial,
      polyCoefficientInvCartier_one, MvPolynomial.monomial_mul_monomial, mul_one,
      polyInvCartierExponent_add_zero]

omit [CharP R p] [Fact p.Prime] in
/-- The coordinate-wedge coefficient is the product of the usual inverse-Cartier factors. -/
lemma polyCoefficientInvCartier_one_prod {n r : ℕ} (S : Set.powersetCard (Fin n) r) :
    polyCoefficientInvCartier R p S.val 1 =
      ∏ k : Fin r, (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k) :
        MvPolynomial (Fin n) R) ^ (p - 1) := by
  classical
  rw [polyCoefficientInvCartier_one]
  have hp : (∏ k : Fin r, (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k) :
        MvPolynomial (Fin n) R) ^ (p - 1)) = ∏ i ∈ S.val, (MvPolynomial.X i) ^ (p - 1) := by
    refine Finset.prod_bij (fun k _ ↦ Set.powersetCard.ofFinEmbEquiv.symm S k) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.orderEmbOfFin_mem S.val S.property k
    · intro k _ l _ h
      exact (Set.powersetCard.ofFinEmbEquiv.symm S).injective h
    · intro i hi
      obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).mpr hi
      exact ⟨k, Finset.mem_univ k, hk⟩
    · intro k _
      rfl
  rw [hp, MvPolynomial.prod_X_pow]
  apply congrArg (fun d : Fin n →₀ ℕ ↦ MvPolynomial.monomial d (1 : R))
  ext i
  simp [polyInvCartierExponent_apply, Finsupp.indicator_apply]

omit [CharP R p] [Fact p.Prime] in
lemma polyInvCartierRepresentative_basis {n r : ℕ} (S : Set.powersetCard (Fin n) r) :
    polyInvCartierRepresentative R p n r (polyFormBasis R n r S) =
      polyCoefficientInvCartier R p S.val 1 • polyFormBasis R n r S := by
  change polyFormMap R n r (fun T ↦ polyCoefficientInvCartier R p T.val)
    (polyFormBasis R n r S) = _
  have h := polyFormMap_smul_basis R n r
    (fun T ↦ polyCoefficientInvCartier R p T.val) S 1
  simpa only [one_smul] using h

lemma invCartierOneKaehlerTwist_D_tmul (a : A) :
    (invCartierOneTwistDerivation R p A).liftKaehlerDifferential
      (KaehlerDifferential.D R (FrobTwist R p A) (FrobTwist.tmul R p A a 1)) =
        invCartierOneClass R p A a := by
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change invCartierOneTensorAdd R p A (FrobTwist.tmul R p A a 1) = _
  rw [invCartierOneTensorAdd_tmul, one_smul]

omit [CharP R p] [Fact p.Prime] in
lemma deRhamOneEquiv_invCartierOneForm (a : A) :
    exteriorPower.oneEquiv A (KaehlerDifferential R A) (invCartierOneForm R p A a) =
      a ^ (p - 1) • KaehlerDifferential.D R A a := by
  apply (ExteriorAlgebra.ι_leftInverse (R := A)).injective
  rw [deRhamOneEquiv_coe, map_smul]
  rfl

lemma invCartier_ιMulti_D_tmul (r : ℕ) (a : Fin r → A) :
    invCartier R p A r (exteriorPower.ιMulti (FrobTwist R p A) r
      (fun k ↦ KaehlerDifferential.D R (FrobTwist R p A) (FrobTwist.tmul R p A (a k) 1))) =
      H_dR_local.wedgeOne R p A r (fun k ↦ invCartierOneClass R p A (a k)) := by
  rw [invCartier_ιMulti]
  apply congrArg (H_dR_local.wedgeOne R p A r)
  funext k
  exact invCartierOneKaehlerTwist_D_tmul R p A (a k)

/-- Intrinsic inverse Cartier has the prescribed coordinate-wedge representative. -/
lemma invCartier_polynomial_basis {n r : ℕ} (S : Set.powersetCard (Fin n) r) :
    invCartier R p (MvPolynomial (Fin n) R) r
      (polynomialTwistFormEquiv R p n r (polyFormBasis R n r S)) =
        polyInvCartierClass R p n r (polyFormBasis R n r S) := by
  have hb : polyFormBasis R n r S = exteriorPower.ιMulti (MvPolynomial (Fin n) R) r
      (fun k ↦ KaehlerDifferential.D R (MvPolynomial (Fin n) R)
        (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k))) :=
    Subtype.ext (polyFormBasis_coe R n r S)
  change invCartier R p (MvPolynomial (Fin n) R) r
    (deRhamMap (polynomialTwistEquiv R p (Fin n)).toAlgHom r (polyFormBasis R n r S)) = _
  have hm : deRhamMap (polynomialTwistEquiv R p (Fin n)).toAlgHom r (polyFormBasis R n r S) =
      exteriorPower.ιMulti (FrobTwist R p (MvPolynomial (Fin n) R)) r
        (fun k ↦ KaehlerDifferential.D R (FrobTwist R p (MvPolynomial (Fin n) R))
          (FrobTwist.tmul R p (MvPolynomial (Fin n) R)
            (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k)) 1)) := by
    rw [hb, deRhamMap_ιMulti]
    apply congrArg (exteriorPower.ιMulti (FrobTwist R p (MvPolynomial (Fin n) R)) r)
    funext k
    rw [kaehlerMap_D]
    exact congrArg (KaehlerDifferential.D R (FrobTwist R p (MvPolynomial (Fin n) R)))
      (polynomialTwistEquiv_X R p (Fin n) (Set.powersetCard.ofFinEmbEquiv.symm S k))
  rw [hm, invCartier_ιMulti_D_tmul]
  let η : Fin r → (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).cycles 1 := fun k ↦
    ⟨invCartierOneForm R p (MvPolynomial (Fin n) R)
      (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k)),
        invCartierOneForm_closed R p (MvPolynomial (Fin n) R)
          (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k))⟩
  change H_dR_local.wedgeOne R p (MvPolynomial (Fin n) R) r
    (fun k ↦ (deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH 1 (η k).val (η k).property) = _
  rw [H_dR_local.wedgeOne_mkH]
  unfold polyInvCartierClass KComplex.mkH
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) r
    (fun k ↦ exteriorPower.oneEquiv (MvPolynomial (Fin n) R)
      (KaehlerDifferential R (MvPolynomial (Fin n) R))
        (invCartierOneForm R p (MvPolynomial (Fin n) R)
          (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k)))) =
    (polyInvCartierRepresentative R p n r (polyFormBasis R n r S)).val
  simp only [deRhamOneEquiv_invCartierOneForm]
  rw [AlternatingMap.map_smul_univ, polyInvCartierRepresentative_basis,
    polyCoefficientInvCartier_one_prod]
  exact congrArg (fun x ↦ (∏ k : Fin r,
    (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S k) : MvPolynomial (Fin n) R) ^ (p - 1)) • x)
      (polyFormBasis_coe R n r S).symm

/-- In polynomial coordinates, the representative class is linear over the twist. -/
lemma polyInvCartierClass_smul_basis {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (f : MvPolynomial (Fin n) R) :
    polyInvCartierClass R p n r (f • polyFormBasis R n r S) =
      polynomialTwistEquiv R p (Fin n) f • polyInvCartierClass R p n r (polyFormBasis R n r S) := by
  unfold polyInvCartierClass KComplex.mkH
  rw [← Submodule.Quotient.mk_smul]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change polyInvCartierRepresentative R p n r (f • polyFormBasis R n r S) =
    relFrob R p (MvPolynomial (Fin n) R) (polynomialTwistEquiv R p (Fin n) f) •
      polyInvCartierRepresentative R p n r (polyFormBasis R n r S)
  rw [relFrob_polynomialTwistEquiv, polyInvCartierRepresentative_basis]
  change polyFormMap R n r _ (f • polyFormBasis R n r S) = _
  rw [polyFormMap_smul_basis, polyCoefficientInvCartier_expand, mul_smul]

/-- The coordinate representative construction is the intrinsic graded inverse Cartier map. -/
lemma invCartier_polynomial (n r : ℕ) (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    invCartier R p (MvPolynomial (Fin n) R) r (polynomialTwistFormEquiv R p n r ω) =
      polyInvCartierClass R p n r ω := by
  change invCartier R p (MvPolynomial (Fin n) R) r (polynomialTwistFormEquiv R p n r ω) =
    polyInvCartierClassLinear R p n r ω
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    change invCartier R p (MvPolynomial (Fin n) R) r
      (deRhamMap (polynomialTwistEquiv R p (Fin n)).toAlgHom r (f • polyFormBasis R n r S)) =
        polyInvCartierClass R p n r (f • polyFormBasis R n r S)
    rw [deRhamMap_smul, map_smul, polyInvCartierClass_smul_basis]
    exact congrArg (fun x ↦ polynomialTwistEquiv R p (Fin n) f • x)
      (invCartier_polynomial_basis R p S)

/-- The polynomial Cartier isomorphism has intrinsic inverse Cartier as its forward map. -/
def polyCartierEquiv (n r : ℕ) :
    deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r ≃ₗ[FrobTwist R p (MvPolynomial (Fin n) R)]
      H_dR_local (p := p) R (MvPolynomial (Fin n) R) r where
  __ := invCartier R p (MvPolynomial (Fin n) R) r
  invFun x := polynomialTwistFormEquiv R p n r (polyCartierOnH R p n r x)
  left_inv ω := by
    obtain ⟨η, rfl⟩ := (polynomialTwistFormEquiv R p n r).surjective ω
    change polynomialTwistFormEquiv R p n r (polyCartierOnH R p n r
      (invCartier R p (MvPolynomial (Fin n) R) r (polynomialTwistFormEquiv R p n r η))) =
        polynomialTwistFormEquiv R p n r η
    rw [invCartier_polynomial]
    exact congrArg (polynomialTwistFormEquiv R p n r)
      ((polyCartierCoordinateEquiv R p n r).symm_apply_apply η)
  right_inv x := by
    change invCartier R p (MvPolynomial (Fin n) R) r
      (polynomialTwistFormEquiv R p n r (polyCartierOnH R p n r x)) = x
    rw [invCartier_polynomial]
    exact (polyCartierCoordinateEquiv R p n r).apply_symm_apply x

@[simp]
lemma polyCartierEquiv_apply (n r : ℕ)
    (ω : deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r) :
    polyCartierEquiv R p n r ω = invCartier R p (MvPolynomial (Fin n) R) r ω := rfl

@[simp]
lemma polyCartierEquiv_symm_mkH (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (hω : deRhamDiff R (MvPolynomial (Fin n) R) r ω = 0) :
    (polyCartierEquiv R p n r).symm
      ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r) ω hω) =
      polynomialTwistFormEquiv R p n r (polyCartier R p n r ω) := rfl

omit [Fact p.Prime] in
lemma polyCartierWeight_frobShift {n : ℕ} (S : Finset (Fin n))
    (d e : Fin n →₀ ℕ) (i : Fin n) :
    polyCartierWeight S (p • e + d) i = p * e i + polyCartierWeight S d i := by
  simp [polyCartierWeight, add_assoc]

omit [Fact p.Prime] in
lemma polyCartierNonzeroWeights_frobShift {n : ℕ} (S : Finset (Fin n))
    (d e : Fin n →₀ ℕ) :
    polyCartierNonzeroWeights p S (p • e + d) = polyCartierNonzeroWeights p S d := by
  ext i
  simp only [polyCartierNonzeroWeights, Finset.mem_filter, Finset.mem_univ, true_and,
    polyCartierWeight_frobShift]
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

omit [Fact p.Prime] in
/-- Multiplying by a Frobenius monomial commutes with the prescribed contraction. -/
lemma polyCartierHomotopyMonomial_frobShift {n r : ℕ}
    (S : Set.powersetCard (Fin n) (r + 1)) (d e : Fin n →₀ ℕ) :
    polyCartierHomotopyMonomial R p n r S (p • e + d) =
      MvPolynomial.monomial (p • e) (1 : R) • polyCartierHomotopyMonomial R p n r S d := by
  classical
  have hw := polyCartierNonzeroWeights_frobShift p S.val d e
  by_cases hb : (polyCartierNonzeroWeights p S.val d).Nonempty
  · let i := (polyCartierNonzeroWeights p S.val d).min' hb
    have hb' : (polyCartierNonzeroWeights p S.val (p • e + d)).Nonempty := by rw [hw]; exact hb
    have he : (polyCartierNonzeroWeights p S.val (p • e + d)).min' hb' = i := by
      simp only [hw]
      rfl
    rw [polyCartierHomotopyMonomial_at R p S (p • e + d) hb' i he,
      polyCartierHomotopyMonomial_at R p S d hb i rfl]
    split_ifs with hi
    · simp only [polyCartierWeight_frobShift, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, zero_add]
      rw [smul_smul, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
    · exact (smul_zero _).symm
  · have hb' : ¬(polyCartierNonzeroWeights p S.val (p • e + d)).Nonempty := by rw [hw]; exact hb
    simp [polyCartierHomotopyMonomial, hb, hb']

omit [Fact p.Prime] in
lemma polyCartierHomotopy_expand_basis {n r : ℕ}
    (S : Set.powersetCard (Fin n) (r + 1)) (f g : MvPolynomial (Fin n) R) :
    polyCartierHomotopy R p n r ((MvPolynomial.expand p f * g) • polyFormBasis R n (r + 1) S) =
      MvPolynomial.expand p f • polyCartierHomotopy R p n r (g • polyFormBasis R n (r + 1) S) := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => simp only [map_add, add_mul, add_smul, hf, hh]
  | monomial e a =>
    induction g using MvPolynomial.induction_on' with
    | add g h hg hh => simp only [mul_add, add_smul, map_add, hg, hh, smul_add]
    | monomial d b =>
      rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_mul_monomial,
        polyCartierHomotopy_monomial_smul_basis, polyCartierHomotopy_monomial_smul_basis,
        polyCartierHomotopyMonomial_frobShift]
      have ha : MvPolynomial.monomial (p • e) a =
          a • MvPolynomial.monomial (p • e) (1 : R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [ha, mul_smul, smul_assoc, smul_comm b (MvPolynomial.monomial (p • e) (1 : R))]

/-- The polynomial contraction is linear for the relative Frobenius scalar action. -/
lemma polyCartierHomotopy_frob_smul (n r : ℕ) (c : FrobTwist R p (MvPolynomial (Fin n) R))
    (ω : deRhamModule R (MvPolynomial (Fin n) R) (r + 1)) :
    polyCartierHomotopy R p n r (c • ω) = c • polyCartierHomotopy R p n r ω := by
  obtain ⟨f, rfl⟩ := (polynomialTwistEquiv R p (Fin n)).surjective c
  change polyCartierHomotopy R p n r
    (relFrob R p (MvPolynomial (Fin n) R) (polynomialTwistEquiv R p (Fin n) f) • ω) =
    relFrob R p (MvPolynomial (Fin n) R) (polynomialTwistEquiv R p (Fin n) f) •
      polyCartierHomotopy R p n r ω
  rw [relFrob_polynomialTwistEquiv]
  obtain ⟨x, rfl⟩ := (polyFormBasis R n (r + 1)).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single S g =>
    rw [Module.Basis.repr_symm_single, smul_smul]
    exact polyCartierHomotopy_expand_basis R p S f g

/-- The same contraction bundled over the relative Frobenius twist. -/
def polyCartierFrobHomotopy (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) (r + 1) →ₗ[FrobTwist R p (MvPolynomial (Fin n) R)]
      deRhamModule R (MvPolynomial (Fin n) R) r where
  toFun := polyCartierHomotopy R p n r
  map_add' := map_add _
  map_smul' := polyCartierHomotopy_frob_smul R p n r

omit [CharP R p] [Fact p.Prime] in
lemma polyCoefficientInvCartier_mul {n : ℕ} (S : Finset (Fin n))
    (f g : MvPolynomial (Fin n) R) :
    polyCoefficientInvCartier R p S (f * g) =
      MvPolynomial.expand p f * polyCoefficientInvCartier R p S g := by
  rw [polyCoefficientInvCartier_expand R p S (f * g),
    polyCoefficientInvCartier_expand R p S g, map_mul, mul_assoc]

omit [CharP R p] [Fact p.Prime] in
lemma polyInvCartierRepresentative_smul (n r : ℕ) (f : MvPolynomial (Fin n) R)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyInvCartierRepresentative R p n r (f • ω) =
      MvPolynomial.expand p f • polyInvCartierRepresentative R p n r ω := by
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single S g =>
    rw [Module.Basis.repr_symm_single, smul_smul]
    change polyFormMap R n r _ ((f * g) • polyFormBasis R n r S) =
      MvPolynomial.expand p f • polyFormMap R n r _ (g • polyFormBasis R n r S)
    rw [polyFormMap_smul_basis, polyFormMap_smul_basis, polyCoefficientInvCartier_mul, mul_smul]

/-- Closed polynomial inverse representatives, with their intrinsic Frobenius scalar structure. -/
def polyInvCartierRepFrob (n r : ℕ) :
    deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r →ₗ[FrobTwist R p (MvPolynomial (Fin n) R)]
      deRhamModule R (MvPolynomial (Fin n) R) r where
  toFun ω := polyInvCartierRepresentative R p n r ((polynomialTwistFormEquiv R p n r).symm ω)
  map_add' ω η := by rw [map_add, map_add]
  map_smul' c ω := by
    change polyInvCartierRepresentative R p n r
      (deRhamMap (polynomialTwistEquiv R p (Fin n)).symm.toAlgHom r (c • ω)) =
      relFrob R p (MvPolynomial (Fin n) R) c • polyInvCartierRepresentative R p n r
        (deRhamMap (polynomialTwistEquiv R p (Fin n)).symm.toAlgHom r ω)
    rw [deRhamMap_smul, polyInvCartierRepresentative_smul,
      ← relFrob_polynomialTwistEquiv]
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

@[simp]
lemma polyInvCartierRepFrob_twist (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyInvCartierRepFrob R p n r (polynomialTwistFormEquiv R p n r ω) =
      polyInvCartierRepresentative R p n r ω := by
  change polyInvCartierRepresentative R p n r
    ((polynomialTwistFormEquiv R p n r).symm (polynomialTwistFormEquiv R p n r ω)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma polyInvCartierRepFrob_injective (n r : ℕ) :
    Function.Injective (polyInvCartierRepFrob R p n r) := by
  intro ω η h
  apply (polynomialTwistFormEquiv R p n r).symm.injective
  have hc := congrArg (polyCartier R p n r) h
  simpa only [polyInvCartierRepFrob, LinearMap.coe_mk, AddHom.coe_mk,
    polyCartier_comp_invCartierRepresentative] using hc

lemma polyCartierProjection_frob_smul (n r : ℕ)
    (c : FrobTwist R p (MvPolynomial (Fin n) R))
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyInvCartierRepresentative R p n r (polyCartier R p n r (c • ω)) =
      c • polyInvCartierRepresentative R p n r (polyCartier R p n r ω) := by
  have hd (k : ℕ) (η : deRhamModule R (MvPolynomial (Fin n) R) k) :
      deRhamDiff R (MvPolynomial (Fin n) R) k (c • η) =
        c • deRhamDiff R (MvPolynomial (Fin n) R) k η :=
    (deRhamFrobDiff R p (MvPolynomial (Fin n) R) k).map_smul c η
  cases r with
  | zero =>
    have h := polyCartierHomotopy_zero_identity R p n (c • ω)
    rw [hd, polyCartierHomotopy_frob_smul, polyCartierHomotopy_zero_identity, smul_sub] at h
    exact (sub_right_inj.mp h).symm
  | succ r =>
    have h := polyCartierHomotopy_succ_identity R p n r (c • ω)
    rw [polyCartierHomotopy_frob_smul, hd, hd, polyCartierHomotopy_frob_smul,
      ← smul_add, polyCartierHomotopy_succ_identity, smul_sub] at h
    exact (sub_right_inj.mp h).symm

/-- Polynomial coefficient extraction with values in the twist, linear over that twist. -/
def polyCartierFrob (n r : ℕ) :
    deRhamModule R (MvPolynomial (Fin n) R) r →ₗ[FrobTwist R p (MvPolynomial (Fin n) R)]
      deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r where
  toFun ω := polynomialTwistFormEquiv R p n r (polyCartier R p n r ω)
  map_add' ω η := by rw [map_add, map_add]
  map_smul' c ω := by
    apply polyInvCartierRepFrob_injective R p n r
    rw [(polyInvCartierRepFrob R p n r).map_smul, polyInvCartierRepFrob_twist,
      polyInvCartierRepFrob_twist]
    exact polyCartierProjection_frob_smul R p n r c ω

@[simp]
lemma polyCartierFrob_inv (n r : ℕ)
    (ω : deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r) :
    polyCartierFrob R p n r (polyInvCartierRepFrob R p n r ω) = ω := by
  change polynomialTwistFormEquiv R p n r (polyCartier R p n r
    (polyInvCartierRepresentative R p n r ((polynomialTwistFormEquiv R p n r).symm ω))) = _
  rw [polyCartier_comp_invCartierRepresentative, LinearEquiv.apply_symm_apply]

lemma polyCartierFrob_diff (n r : ℕ)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    polyCartierFrob R p n (r + 1) (deRhamFrobDiff R p (MvPolynomial (Fin n) R) r ω) = 0 := by
  change polynomialTwistFormEquiv R p n (r + 1)
    (polyCartier R p n (r + 1) (deRhamDiff R (MvPolynomial (Fin n) R) r ω)) = 0
  rw [polyCartier_diff, map_zero]

lemma polyInvCartierRepFrob_closed (n r : ℕ)
    (ω : deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r) :
    deRhamFrobDiff R p (MvPolynomial (Fin n) R) r (polyInvCartierRepFrob R p n r ω) = 0 :=
  polyInvCartierRepresentative_closed R p n r _

end HodgeComputer.CechDeRham
