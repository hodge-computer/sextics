import HodgeComputer.Constructions.CechDeRham.CartierEtale
import HodgeComputer.Constructions.CechDeRham.CechCartier
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue
import HodgeComputer.Constructions.CechDeRham.CurveTrace

/-!
# Cartier trace and semilinear nonexactness

Cartier commutes with finite separable differential trace and with the coefficient
residue on actual Laurent Kähler forms. The constructions include field structures
on the relative Frobenius twists, residue on local de Rham cohomology, canonical
base change of coordinate differential bases, and the finite-dimensional semilinear
kernel comparison used to deduce nonexactness from an invertible Cartier matrix.

Closed two-open lifts descend the local finite-trace/residue square to curve trace
and geometric pullback. Vanishing in the next degree supplies these lifts automatically.
The twisted trace uses a realization of the twisted section rings, constructed over
a perfect base by composing the structure morphism with inverse Frobenius.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v w

section SemilinearKernel

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k] {V : Type v} {V' : Type w}
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A semilinear equivalence over a field automorphism preserves dimension. -/
lemma finrank_eq_of_semilinearEquiv (σ : k ≃+* k)
    (e : V ≃ₛₗ[RingHomClass.toRingHom σ] V') :
    Module.finrank k V = Module.finrank k V' := by
  simpa only [Module.finrank, Cardinal.toNat_lift] using
    congrArg Cardinal.toNat
      (lift_rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective e.map_smul')

variable {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
variable (σ : k ≃+* k) (ψ : V →ₗ[k] W) (ψ' : V' →ₗ[k] W')
variable (T : V ≃ₛₗ[RingHomClass.toRingHom σ] V') (C : W → W')
variable (hC : C 0 = 0) (hcomm : ∀ v, C (ψ v) = ψ' (T v))

include hC hcomm in
/-- A commuting square with a zero-preserving lower map carries kernels into kernels. -/
lemma ker_image_le_ker_twist :
    (LinearMap.ker ψ).map T.toLinearMap ≤ LinearMap.ker ψ' := by
  rintro _ ⟨v, hv, rfl⟩
  exact (hcomm v).symm.trans ((congrArg C hv).trans hC)

end SemilinearKernel

section SemilinearKernelEquality

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k] {V V' W W' : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
variable [Module.Finite k V']
variable (σ : k ≃+* k) (ψ : V →ₗ[k] W) (ψ' : V' →ₗ[k] W')
variable (T : V ≃ₛₗ[RingHomClass.toRingHom σ] V') (C : W → W')
variable (hC : C 0 = 0) (hcomm : ∀ v, C (ψ v) = ψ' (T v))
variable (hdim : Module.finrank k (LinearMap.ker ψ) = Module.finrank k (LinearMap.ker ψ'))

include hC hcomm hdim in
/-- Equal kernel dimensions turn the inclusion induced by the commuting square into equality. -/
lemma ker_map_eq_ker_twist :
    (LinearMap.ker ψ).map T.toLinearMap = LinearMap.ker ψ' := by
  exact Submodule.eq_of_le_of_finrank_eq (ker_image_le_ker_twist σ ψ ψ' T C hC hcomm)
    ((finrank_eq_of_semilinearEquiv σ (T.submoduleMap (LinearMap.ker ψ))).symm.trans hdim)

include hC hcomm hdim in
/-- Set-theoretic form of the semilinear kernel equality. -/
lemma ker_image_eq_ker_twist :
    T '' (LinearMap.ker ψ : Set V) = (LinearMap.ker ψ' : Set V') :=
  congrArg (fun S : Submodule k V' ↦ (S : Set V'))
    (ker_map_eq_ker_twist σ ψ ψ' T C hC hcomm hdim)

include hC hcomm hdim in
/-- Cartier is nonzero on every nonzero value of a family with unchanged kernel dimension. -/
lemma cartier_ne_zero_of_ne_zero (v : V) (hv : ψ v ≠ 0) : C (ψ v) ≠ 0 := by
  intro hzero
  have hmem : T v ∈ LinearMap.ker ψ' := (hcomm v).symm.trans hzero
  rw [← ker_map_eq_ker_twist σ ψ ψ' T C hC hcomm hdim] at hmem
  obtain ⟨w, hw, he⟩ := hmem
  exact hv ((congrArg ψ (T.injective he)).symm.trans hw)

include hC hcomm hdim in
/-- A differential annihilated by Cartier cannot produce a nonzero value of the family. -/
theorem not_exact_of_cartier_commutes {Wprev : Type*} (d : Wprev → W)
    (hd : ∀ η, C (d η) = 0) (v : V) (hv : ψ v ≠ 0) :
    ∀ η, d η ≠ ψ v := by
  intro η he
  exact cartier_ne_zero_of_ne_zero σ ψ ψ' T C hC hcomm hdim v hv
    ((congrArg C he).symm.trans (hd η))

include hC hcomm hdim in
/-- The semilinear obstruction, specialized by taking `σ` to inverse Frobenius. -/
theorem semilinear_cartier_nonexact {Wprev : Type*} (d : Wprev → W)
    (hd : ∀ η, C (d η) = 0) (v : V) (hv : ψ v ≠ 0) :
    ∀ η, d η ≠ ψ v :=
  not_exact_of_cartier_commutes σ ψ ψ' T C hC hcomm hdim d hd v hv

end SemilinearKernelEquality

section ScalarBaseChange

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k] {V V' W W' : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Transporting both ends of a linear map along a scalar automorphism transports its kernel. -/
def kerEquivOfSemilinearSquare (σ : k ≃+* k) (ψ : V →ₗ[k] W) (ψ' : V' →ₗ[k] W')
    (S : V ≃ₛₗ[RingHomClass.toRingHom σ] V')
    (U : W ≃ₛₗ[RingHomClass.toRingHom σ] W')
    (h : ∀ v, U (ψ v) = ψ' (S v)) :
    LinearMap.ker ψ ≃ₛₗ[RingHomClass.toRingHom σ] LinearMap.ker ψ' where
  toFun v := ⟨S v.val, (h v.val).symm.trans ((congrArg U v.property).trans (map_zero U))⟩
  invFun v := ⟨S.symm v.val, U.injective (by
    rw [h, S.apply_symm_apply, v.property, map_zero])⟩
  left_inv v := Subtype.ext (S.symm_apply_apply v.val)
  right_inv v := Subtype.ext (S.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (map_add S v.val w.val)
  map_smul' a v := Subtype.ext (S.map_smul' a v.val)

/-- Kernel dimension is unchanged by base change presented by semilinear equivalences. -/
lemma finrank_ker_eq_of_semilinear_baseChange (σ : k ≃+* k)
    (ψ : V →ₗ[k] W) (ψ' : V' →ₗ[k] W')
    (S : V ≃ₛₗ[RingHomClass.toRingHom σ] V')
    (U : W ≃ₛₗ[RingHomClass.toRingHom σ] W')
    (h : ∀ v, U (ψ v) = ψ' (S v)) :
    Module.finrank k (LinearMap.ker ψ) = Module.finrank k (LinearMap.ker ψ') :=
  finrank_eq_of_semilinearEquiv σ (kerEquivOfSemilinearSquare σ ψ ψ' S U h)

end ScalarBaseChange

/-- Scalar transport along an automorphism, a model of base change along that automorphism. -/
def CartierScalarTwist {k : Type u} [Field k] (_σ : k ≃+* k) (V : Type v) : Type v := V

namespace CartierScalarTwist

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k] (σ : k ≃+* k) (V : Type v)
variable [AddCommGroup V] [Module k V]

instance : AddCommGroup (CartierScalarTwist σ V) := inferInstanceAs (AddCommGroup V)

instance : Module k (CartierScalarTwist σ V) := Module.compHom V σ.symm.toRingHom

/-- The identity on elements becomes semilinear after scalar transport. -/
def equiv : V ≃ₛₗ[RingHomClass.toRingHom σ] CartierScalarTwist σ V where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := congrArg (· • v) (σ.symm_apply_apply a).symm

variable {V} {W : Type w} [AddCommGroup W] [Module k W]

/-- Scalar transport of a linear map. -/
def map (ψ : V →ₗ[k] W) : CartierScalarTwist σ V →ₗ[k] CartierScalarTwist σ W where
  toFun v := ψ v
  map_add' := ψ.map_add
  map_smul' a v := ψ.map_smul (σ.symm a) v

/-- Frobenius base change over a perfect field preserves the dimension of every kernel.
Take `σ` to be the Frobenius ring equivalence; no finite-dimensionality is required here. -/
lemma finrank_ker_map (ψ : V →ₗ[k] W) :
    Module.finrank k (LinearMap.ker ψ) = Module.finrank k (LinearMap.ker (map σ ψ)) :=
  finrank_ker_eq_of_semilinear_baseChange σ ψ (map σ ψ)
    (equiv σ V) (equiv σ W) (fun _ ↦ rfl)

end CartierScalarTwist

section FiniteFamilies

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k] {W W' : Type*}
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Apply a scalar automorphism to every coefficient in a finite family. -/
def coefficientSemilinearEquiv (σ : k ≃+* k) (n : ℕ) :
    (Fin n → k) ≃ₛₗ[RingHomClass.toRingHom σ] (Fin n → k) where
  toFun v i := σ (v i)
  invFun v i := σ.symm (v i)
  left_inv v := funext fun i ↦ σ.symm_apply_apply (v i)
  right_inv v := funext fun i ↦ σ.apply_symm_apply (v i)
  map_add' v w := funext fun i ↦ map_add σ (v i) (w i)
  map_smul' a v := funext fun i ↦ map_mul σ a (v i)

/-- A semilinear identification of two families gives equality of their relation dimensions. -/
lemma finrank_ker_family_baseChange (σ : k ≃+* k) (n : ℕ)
    (ω : Fin n → W) (ω' : Fin n → W')
    (U : W ≃ₛₗ[RingHomClass.toRingHom σ] W') (hω : ∀ i, U (ω i) = ω' i) :
    Module.finrank k (LinearMap.ker (Fintype.linearCombination k ω)) =
      Module.finrank k (LinearMap.ker (Fintype.linearCombination k ω')) := by
  apply finrank_ker_eq_of_semilinear_baseChange σ _ _ (coefficientSemilinearEquiv σ n) U
  intro v
  simp only [Fintype.linearCombination_apply, map_sum, map_smulₛₗ, hω]
  rfl

/-- The matrix of a linear operator on a family gives its action on all linear combinations. -/
lemma linearCombination_cartier_matrix (n : ℕ) (ω : Fin n → W) (ω' : Fin n → W')
    (C : W →ₗ[k] W') (M : Matrix (Fin n) (Fin n) k)
    (hM : ∀ i, C (ω i) = ∑ j, M j i • ω' j) (v : Fin n → k) :
    C (Fintype.linearCombination k ω v) =
      Fintype.linearCombination k ω' (M.mulVec v) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, hM, Finset.smul_sum,
    smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    congrArg (· • ω' j) (mul_comm (v i) (M j i))

end FiniteFamilies

section CartierExact

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra R A]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]

/-- Coordinate Cartier, regarded as a map linear over the original base ring. -/
def etaleCartierLinear (r : ℕ) :
    deRhamModule R A r →ₗ[R] deRhamModule R (FrobTwist R p A) r :=
  (etaleCartierCoordinateMap R p n φ r).restrictScalars R

/-- On closed forms the coordinate extension is intrinsic Cartier. -/
lemma etaleCartierLinear_closed (r : ℕ)
    (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    etaleCartierLinear R p n φ r ω.val = etaleCartier R p n φ r ω :=
  (etaleCartier_eq_coefficients R p n φ r ω).symm

/-- Exact forms have zero Cartier image in every degree. -/
lemma etaleCartierLinear_diff (r : ℕ) (η : deRhamModule R A r) :
    etaleCartierLinear R p n φ (r + 1) (deRhamDiff R A r η) = 0 := by
  change etaleCartierSourceMap R p n φ (r + 1)
    (etaleCartierCoefficients R p n φ (r + 1) (deRhamFrobDiff R p A r η)) = 0
  rw [etaleCartierCoefficients_diff, map_zero]

end CartierExact

section CartierMatrix

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {k : Type u} [Field k]

/-- An invertible coefficient matrix acts by a linear equivalence. -/
def cartierMatrixEquiv (n : ℕ) (M : Matrix (Fin n) (Fin n) k) (hM : IsUnit M.det) :
    (Fin n → k) ≃ₗ[k] (Fin n → k) :=
  LinearEquiv.ofBijective M.mulVecLin
    ⟨Matrix.mulVec_injective_of_det_ne_zero hM.ne_zero,
      LinearMap.surjective_of_injective (f := M.mulVecLin)
        (Matrix.mulVec_injective_of_det_ne_zero hM.ne_zero)⟩

variable (p : ℕ) [CharP k p] [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra k L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) k →ₐ[k] L) [HasEtaleFrobSquare k p φ]

/-- The matrix obstruction only needs equality of the spaces of relations among the two families. -/
theorem not_exact_of_cartier_matrix_of_finrank (n : ℕ)
    (ω : Fin n → deRhamModule k L 2) (hω : ∀ i, deRhamDiff k L 2 (ω i) = 0)
    (ω' : Fin n → deRhamModule k (FrobTwist k p L) 2)
    (M : Matrix (Fin n) (Fin n) k) (hM : IsUnit M.det)
    (hCartier : ∀ i, etaleCartier k p d φ 2 ⟨ω i, hω i⟩ = ∑ j, M j i • ω' j)
    (hdim : Module.finrank k (LinearMap.ker (Fintype.linearCombination k ω)) =
      Module.finrank k (LinearMap.ker (Fintype.linearCombination k ω')))
    (i₀ : Fin n) (hne : ω i₀ ≠ 0) :
    ∀ η : deRhamModule k L 1, deRhamDiff k L 1 η ≠ ω i₀ := by
  have hcolumns (i : Fin n) : etaleCartierLinear k p d φ 2 (ω i) =
      ∑ j, M j i • ω' j :=
    (etaleCartierLinear_closed k p d φ 2 ⟨ω i, hω i⟩).trans (hCartier i)
  have h := not_exact_of_cartier_commutes (RingEquiv.refl k)
    (Fintype.linearCombination k ω) (Fintype.linearCombination k ω')
    (cartierMatrixEquiv n M hM) (etaleCartierLinear k p d φ 2)
    (map_zero _) (linearCombination_cartier_matrix n ω ω' _ M hcolumns) hdim
    (deRhamDiff k L 1) (etaleCartierLinear_diff k p d φ 1)
    (Pi.single i₀ 1) (by simpa using hne)
  simpa using h

/-- Matrix-form nonexactness for families identified by Frobenius scalar base change.
The semilinear equivalence `baseChange` records the identification of the two form spaces;
its scalar automorphism can be the Frobenius equivalence of any perfect field. -/
theorem not_exact_of_invertible_cartier_matrix (σ : k ≃+* k) (n : ℕ)
    (ω : Fin n → deRhamModule k L 2) (hω : ∀ i, deRhamDiff k L 2 (ω i) = 0)
    (ω' : Fin n → deRhamModule k (FrobTwist k p L) 2)
    (baseChange : deRhamModule k L 2 ≃ₛₗ[RingHomClass.toRingHom σ]
      deRhamModule k (FrobTwist k p L) 2)
    (hbaseChange : ∀ i, baseChange (ω i) = ω' i)
    (M : Matrix (Fin n) (Fin n) k) (hM : IsUnit M.det)
    (hCartier : ∀ i, etaleCartier k p d φ 2 ⟨ω i, hω i⟩ = ∑ j, M j i • ω' j)
    (i₀ : Fin n) (hne : ω i₀ ≠ 0) :
    ∀ η : deRhamModule k L 1, deRhamDiff k L 1 η ≠ ω i₀ :=
  not_exact_of_cartier_matrix_of_finrank p d φ n ω hω ω' M hM hCartier
    (finrank_ker_family_baseChange σ n ω ω' baseChange hbaseChange) i₀ hne

end CartierMatrix

namespace FrobTwist

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (σ : R ≃+* R) (hσ : ∀ a, σ a = a ^ p)
variable (A : Type u) [CommRing A] [Algebra R A]

/-- Inverse Frobenius on the right scalar factor, with values in the original algebra. -/
def perfectScalar : FrobScalar R p →ₐ[R] A where
  __ := (algebraMap R A).comp (σ.symm.toRingHom.comp (FrobScalar.of R p).symm.toRingHom)
  commutes' a := by
    change algebraMap R A (σ.symm (a ^ p)) = algebraMap R A a
    rw [← hσ, σ.symm_apply_apply]

/-- Over a perfect base, untwisting uses inverse Frobenius on the right coefficient. -/
def perfectUntwist : FrobTwist R p A →+* A :=
  (Algebra.TensorProduct.lift (AlgHom.id R A) (perfectScalar R p σ hσ A)
    (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp]
lemma perfectUntwist_tmul (a : A) (b : R) :
    perfectUntwist R p σ hσ A (tmul R p A a b) = a * algebraMap R A (σ.symm b) :=
  rfl

/-- The underlying ring identification is available when coefficient Frobenius is invertible. -/
def perfectRingEquiv : FrobTwist R p A ≃+* A where
  __ := perfectUntwist R p σ hσ A
  invFun := includeLeft R p A
  left_inv x := by
    change includeLeft R p A (perfectUntwist R p σ hσ A x) = x
    induction x using FrobTwist.induction_on with
    | pure a b =>
      rw [perfectUntwist_tmul, map_mul, includeLeft_algebraMap, ← hσ, σ.apply_symm_apply,
        algebraMap_eq_tmul, includeLeft_apply, tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv a := by
    change perfectUntwist R p σ hσ A (includeLeft R p A a) = a
    rw [includeLeft_apply, perfectUntwist_tmul, map_one, map_one, mul_one]

@[simp]
lemma perfectRingEquiv_symm_apply (a : A) :
    (perfectRingEquiv R p σ hσ A).symm a = includeLeft R p A a := rfl

/-- The perfect-base identification respects scalar multiplication through inverse Frobenius. -/
lemma perfectRingEquiv_smul (a : R) (x : FrobTwist R p A) :
    perfectRingEquiv R p σ hσ A (a • x) =
      σ.symm a • perfectRingEquiv R p σ hσ A x := by
  rw [Algebra.smul_def, map_mul]
  change (perfectUntwist R p σ hσ A (tmul R p A 1 a)) *
    perfectUntwist R p σ hσ A x = _
  rw [perfectUntwist_tmul, one_mul, Algebra.smul_def]
  rfl

/-- A field remains a field after twisting along an invertible coefficient Frobenius. -/
abbrev perfectField (F : Type u) [Field F] [Algebra R F] : Field (FrobTwist R p F) :=
  (MulEquiv.isField (Field.toIsField F) (perfectRingEquiv R p σ hσ F).toMulEquiv).toField

end FrobTwist

section LaurentCartierCoefficients

open scoped LaurentPolynomial

/-- Exponent of the inverse Cartier representative of `T^m dT`. -/
def laurentInvCartierExponent (p : ℕ) (m : ℤ) : ℤ := (p : ℤ) * m + p - 1

@[simp]
lemma laurentInvCartierExponent_neg_one (p : ℕ) : laurentInvCartierExponent p (-1) = -1 := by
  simp [laurentInvCartierExponent]

lemma laurentInvCartierExponent_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (laurentInvCartierExponent p) := by
  intro m n h
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_left_cancel₀ hp (add_right_cancel (sub_left_injective h))

/-- The exponent giving a residue is fixed by inverse Cartier and has no other preimage. -/
lemma laurentInvCartierExponent_eq_neg_one_iff (p : ℕ) [Fact p.Prime] (m : ℤ) :
    laurentInvCartierExponent p m = -1 ↔ m = -1 := by
  simpa only [laurentInvCartierExponent_neg_one] using
    (laurentInvCartierExponent_injective p).eq_iff (a := m) (b := -1)

variable (L : Type u) [CommRing L] (p : ℕ) [Fact p.Prime]

/-- The Laurent coefficient rule for inverse Cartier in the last-`dT` component. -/
def laurentPolyInvCartier : L[T;T⁻¹] →ₗ[L] L[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv L).symm.toLinearMap.comp
    ((Finsupp.lmapDomain L L (laurentInvCartierExponent p)).comp
      (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap)

/-- The Laurent coefficient rule for Cartier in the last-`dT` component. -/
def laurentPolyCartier : L[T;T⁻¹] →ₗ[L] L[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv L).symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (laurentInvCartierExponent p)
      (laurentInvCartierExponent_injective p)).comp
      (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap)

/-- Inverse Cartier preserves the coefficient of `T⁻¹ dT`. -/
lemma invCartier_laurentPolyRes (f : L[T;T⁻¹]) :
    laurentPolyRes L (laurentPolyInvCartier L p f) = laurentPolyRes L f := by
  change (Finsupp.mapDomain (laurentInvCartierExponent p) f.coeff) (-1) = f.coeff (-1)
  simpa only [laurentInvCartierExponent_neg_one] using
    Finsupp.mapDomain_apply_of_injective (laurentInvCartierExponent_injective p) f.coeff (-1)

/-- Cartier coefficient extraction preserves Laurent polynomial residue. -/
lemma cartier_laurentPolyRes (f : L[T;T⁻¹]) :
    laurentPolyRes L (laurentPolyCartier L p f) = laurentPolyRes L f := by
  change f.coeff (laurentInvCartierExponent p (-1)) = f.coeff (-1)
  rw [laurentInvCartierExponent_neg_one]

end LaurentCartierCoefficients

section FiniteTraceClosed

variable (R F E : Type u) [CommRing R] [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]

/-- Differential trace preserves closed forms. -/
lemma finiteDiffTrace_closed (r : ℕ) (ω : deRhamModule R E r)
    (hω : deRhamDiff R E r ω = 0) :
    deRhamDiff R F r (finiteDiffTrace R F E r ω) = 0 := by
  rw [finiteDiffTrace_diff, hω, map_zero]

/-- Differential trace preserves exact forms, with the trace of the primitive. -/
lemma finiteDiffTrace_exact (r : ℕ) (η : deRhamModule R E r) :
    finiteDiffTrace R F E (r + 1) (deRhamDiff R E r η) =
      deRhamDiff R F r (finiteDiffTrace R F E r η) :=
  (finiteDiffTrace_diff R F E r η).symm

/-- Trace on closed forms, linear over the original differential base. -/
def finiteDiffTraceClosed (r : ℕ) :
    LinearMap.ker (deRhamDiff R E r) →ₗ[R] LinearMap.ker (deRhamDiff R F r) where
  toFun ω := ⟨finiteDiffTrace R F E r ω.val, finiteDiffTrace_closed R F E r ω.val ω.property⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' a ω := Subtype.ext ((finiteDiffTraceK R F E r).map_smul a ω.val)

end FiniteTraceClosed

section CartierEmbeddingSums

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable (nA nB : ℕ) (φA : MvPolynomial (Fin nA) R →ₐ[R] A)
variable (φB : MvPolynomial (Fin nB) R →ₐ[R] B)
variable [HasEtaleFrobSquare R p φA] [HasEtaleFrobSquare R p φB]

/-- A finite sum of pullbacks of a closed form is closed. -/
lemma deRhamMap_sum_closed {ι : Type*} [Fintype ι] (f : ι → A →ₐ[R] B)
    (r : ℕ) (ω : deRhamModule R A r) (hω : deRhamDiff R A r ω = 0) :
    deRhamDiff R B r (∑ i, deRhamMap (f i) r ω) = 0 := by
  simp only [map_sum, ← deRhamMap_diff, hω, map_zero, Finset.sum_const_zero]

/-- Cartier commutes with finite sums of pullbacks, as used in the embedding formula for trace. -/
lemma etaleCartier_sum_pullbacks {ι : Type*} [Fintype ι] (f : ι → A →ₐ[R] B)
    (r : ℕ) (ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r)) :
    etaleCartier R p nB φB r
      ⟨∑ i, deRhamMap (f i) r ω.val, deRhamMap_sum_closed R f r ω.val ω.property⟩ =
        ∑ i, deRhamMap (FrobTwist.map (p := p) (f i)) r
          (etaleCartier R p nA φA r ω) := by
  let z (i : ι) : (deRhamFrobComplex R p B).cycles (Int.ofNat r) :=
    ⟨deRhamMap (f i) r ω.val, (deRhamMap_diff (f i) r ω.val).symm.trans
      ((congrArg (deRhamMap (f i) (r + 1)) ω.property).trans (map_zero _))⟩
  have hz : (⟨∑ i, deRhamMap (f i) r ω.val,
      deRhamMap_sum_closed R f r ω.val ω.property⟩ :
      (deRhamFrobComplex R p B).cycles (Int.ofNat r)) = ∑ i, z i := by
    apply Subtype.ext
    exact (map_sum ((deRhamFrobComplex R p B).cycles (Int.ofNat r)).subtype z
      Finset.univ).symm
  rw [hz, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ etaleCartier_natural R p nA φA nB φB (f i) r ω

end CartierEmbeddingSums

section CartierTraceEmbeddingComparison

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E N : Type u) [Field F] [Field E] [Field N]
variable [Algebra R F] [Algebra R E] [Algebra R N] [Algebra F E] [Algebra F N]
variable [IsScalarTower R F E] [IsScalarTower R F N]
variable [Module.Finite F E] [Algebra.IsSeparable F E]
variable (nF nE nN : ℕ)
variable (φF : MvPolynomial (Fin nF) R →ₐ[R] F)
variable (φE : MvPolynomial (Fin nE) R →ₐ[R] E)
variable (φN : MvPolynomial (Fin nN) R →ₐ[R] N)
variable [HasEtaleFrobSquare R p φF] [HasEtaleFrobSquare R p φE]
variable [HasEtaleFrobSquare R p φN]

include φN in
/-- The embedding-sum trace formula commutes with Cartier after pullback to the common field. -/
theorem etaleCartier_finiteDiffTrace_embedding_sum {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (r : ℕ) (ω : (deRhamFrobComplex R p E).cycles (Int.ofNat r)) :
    deRhamMap (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F N)) r
      (etaleCartier R p nF φF r
        ⟨finiteDiffTrace R F E r ω.val, finiteDiffTrace_closed R F E r ω.val ω.property⟩) =
      ∑ i, deRhamMap (FrobTwist.map (p := p) ((σ i).restrictScalars R)) r
        (etaleCartier R p nE φE r ω) := by
  rw [← etaleCartier_natural R p nF φF nN φN]
  have hs := finiteDiffTrace_eq_sum_of_embeddings R F E N σ htr r ω.val
  have he : (⟨deRhamMap (IsScalarTower.toAlgHom R F N) r
      (finiteDiffTrace R F E r ω.val), by
        change deRhamDiff R N r _ = 0
        rw [hs]
        exact deRhamMap_sum_closed R (fun i ↦ (σ i).restrictScalars R) r ω.val ω.property⟩ :
      (deRhamFrobComplex R p N).cycles (Int.ofNat r)) =
      ⟨∑ i, deRhamMap ((σ i).restrictScalars R) r ω.val,
        deRhamMap_sum_closed R (fun i ↦ (σ i).restrictScalars R) r ω.val ω.property⟩ :=
    Subtype.ext hs
  rw [he]
  exact etaleCartier_sum_pullbacks R p nE nN φE φN
    (fun i ↦ (σ i).restrictScalars R) r ω

include φN in
/-- Descent of the embedding-sum identity along an injective twisted pullback.
This applies to a twisted trace once its embedding formula is supplied. -/
theorem etaleCartier_finiteDiffTrace_of_embedding_sum {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (r : ℕ)
    (traceTwist : deRhamModule R (FrobTwist R p E) r →ₗ[R]
      deRhamModule R (FrobTwist R p F) r)
    (htraceTwist : ∀ η, deRhamMap
      (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F N)) r (traceTwist η) =
        ∑ i, deRhamMap (FrobTwist.map (p := p) ((σ i).restrictScalars R)) r η)
    (hinj : Function.Injective
      (deRhamMap (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F N)) r))
    (ω : (deRhamFrobComplex R p E).cycles (Int.ofNat r)) :
    etaleCartier R p nF φF r
      ⟨finiteDiffTrace R F E r ω.val, finiteDiffTrace_closed R F E r ω.val ω.property⟩ =
        traceTwist (etaleCartier R p nE φE r ω) :=
  hinj ((etaleCartier_finiteDiffTrace_embedding_sum R p F E N nF nE nN φF φE φN
    σ htr r ω).trans (htraceTwist _).symm)

end CartierTraceEmbeddingComparison

section TensorKernelBaseChange

open scoped TensorProduct

/-- Kernel dimension is preserved by scalar extension of vector spaces. -/
lemma finrank_ker_tensorBaseChange (k K : Type*) [Field k] [Field K] [Algebra k K]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ψ : V →ₗ[k] W) :
    Module.finrank K (LinearMap.ker (ψ.baseChange K)) = Module.finrank k (LinearMap.ker ψ) := by
  have he : Function.Exact ((LinearMap.ker ψ).subtype.baseChange K) (ψ.baseChange K) :=
    Module.Flat.lTensor_exact K ψ.exact_subtype_ker_map
  have hinj : Function.Injective ((LinearMap.ker ψ).subtype.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker ψ).subtype
      Subtype.val_injective
  rw [he.linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

/-- The scalar copy used for Frobenius base change has the original field operations. -/
instance FrobScalar.field (k : Type u) [Field k] (p : ℕ) : Field (FrobScalar k p) :=
  inferInstanceAs (Field k)

/-- The actual tensor-product Frobenius base change preserves kernel dimension.
The target scalar field is the copy carrying the right-factor action. -/
lemma finrank_ker_frobenius_baseChange (k : Type u) [Field k]
    (p : ℕ) [CharP k p] [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ψ : V →ₗ[k] W) :
    Module.finrank (FrobScalar k p) (LinearMap.ker (ψ.baseChange (FrobScalar k p))) =
      Module.finrank k (LinearMap.ker ψ) :=
  finrank_ker_tensorBaseChange k (FrobScalar k p) ψ

end TensorKernelBaseChange

section FiniteTraceCohomology

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The trace on closed representatives of the Frobenius-linear local complex. -/
def finiteDiffTraceFrobClosed (r : ℕ) :
    (deRhamFrobComplex R p E).cycles (Int.ofNat r) →ₗ[R]
      (deRhamFrobComplex R p F).cycles (Int.ofNat r) where
  toFun ω := ⟨finiteDiffTrace R F E r ω.val, finiteDiffTrace_closed R F E r ω.val ω.property⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' a ω := by
    apply Subtype.ext
    change finiteDiffTraceK R F E r (a • ω).val =
      (a • (⟨finiteDiffTrace R F E r ω.val,
        finiteDiffTrace_closed R F E r ω.val ω.property⟩ :
        (deRhamFrobComplex R p F).cycles (Int.ofNat r))).val
    rw [deRhamFrobCycles_base_smul_val, deRhamFrobCycles_base_smul_val]
    exact (finiteDiffTraceK R F E r).map_smul a ω.val

/-- Differential trace on local de Rham cohomology, with Frobenius scalars forgotten. -/
def finiteDiffTraceH (r : ℕ) : H_dR_local (p := p) R E r →ₗ[R] H_dR_local (p := p) R F r :=
  (((deRhamFrobComplex R p E).boundariesInCycles (Int.ofNat r)).restrictScalars R).mapQ
    (((deRhamFrobComplex R p F).boundariesInCycles (Int.ofNat r)).restrictScalars R)
    (finiteDiffTraceFrobClosed R p F E r) (by
      intro ω hω
      cases r with
      | zero =>
        obtain ⟨η, hη⟩ := hω
        have hη0 : η = 0 := Subsingleton.elim (α := PUnit) _ _
        rw [hη0, map_zero] at hη
        change (0 : deRhamModule R E 0) = ω.val at hη
        change finiteDiffTrace R F E 0 ω.val ∈ (deRhamFrobComplex R p F).boundaries 0
        rw [← hη, map_zero]
        exact Submodule.zero_mem _
      | succ r =>
        obtain ⟨η, hη⟩ := ((deRhamFrobComplex R p E).mem_boundaries_succ_iff
          (Int.ofNat r) ω.val).mp hω
        apply ((deRhamFrobComplex R p F).mem_boundaries_succ_iff (Int.ofNat r) _).mpr
        exact ⟨finiteDiffTrace R F E r η,
          (finiteDiffTrace_diff R F E r η).trans (congrArg (finiteDiffTrace R F E (r + 1)) hη)⟩)

@[simp]
lemma finiteDiffTraceH_mkH (r : ℕ) (ω : deRhamModule R E r)
    (hω : deRhamDiff R E r ω = 0) :
    finiteDiffTraceH R p F E r ((deRhamFrobComplex R p E).mkH (Int.ofNat r) ω hω) =
      (deRhamFrobComplex R p F).mkH (Int.ofNat r) (finiteDiffTrace R F E r ω)
        (finiteDiffTrace_closed R F E r ω hω) := rfl

end FiniteTraceCohomology

section FrobeniusTrace

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]

include R in
omit [Algebra R E] [IsScalarTower R F E] in
/-- Finite separable scalar trace commutes with the characteristic power. -/
lemma finiteTrace_pow_prime (x : E) :
    Algebra.trace F E (x ^ p) = (Algebra.trace F E x) ^ p := by
  let N := IntermediateField.normalClosure F E (AlgebraicClosure F)
  let : Algebra R N := ((algebraMap F N).comp (algebraMap R F)).toAlgebra
  apply (algebraMap F N).injective
  rw [trace_eq_sum_normalClosure, map_pow, trace_eq_sum_normalClosure]
  simp only [map_pow]
  exact (map_sum (algebraFrobenius R p N) (fun σ : E →ₐ[F] N ↦ σ x) Finset.univ).symm

include p in
omit [IsScalarTower R F E] in
/-- A closed Frobenius power with scalar trace one exists even when the degree is divisible by `p`. -/
lemma exists_closed_trace_one :
    ∃ x : E, KaehlerDifferential.D R E x = 0 ∧ Algebra.trace F E x = 1 := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F E 1
  refine ⟨x ^ p, ?_, by rw [finiteTrace_pow_prime R p F E, hx, one_pow]⟩
  simpa only [relFrob, FrobTwist.includeLeft_apply, FrobTwist.relFrob_tmul, one_smul] using
    kaehlerD_relFrob R p E (FrobTwist.includeLeft R p E x)

/-- A trace-one Frobenius coefficient splits pullback on local cohomology. -/
lemma finiteDiffTraceH_frob_smul_map (x : E) (hx : Algebra.trace F E x = 1)
    (r : ℕ) (z : H_dR_local (p := p) R F r) :
    finiteDiffTraceH R p F E r
      (FrobTwist.includeLeft R p E x •
        H_dR_local.map R p F (IsScalarTower.toAlgHom R F E) r z) = z := by
  induction z using Submodule.Quotient.induction_on with
  | H ω =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change finiteDiffTrace R F E r
      (relFrob R p E (FrobTwist.includeLeft R p E x) •
        deRhamMap (IsScalarTower.toAlgHom R F E) r ω.val) = ω.val
    rw [relFrob, FrobTwist.includeLeft_apply, FrobTwist.relFrob_tmul, one_smul]
    exact (finiteDiffTrace_smul_map R F E r (x ^ p) ω.val).trans
      (by rw [finiteTrace_pow_prime R p F E, hx, one_pow]; exact one_smul F _)

/-- Pullback on local de Rham cohomology is injective for finite separable field extensions.
The splitting uses a trace-one Frobenius power and does not divide by the extension degree. -/
lemma H_dR_local_map_injective_of_isSeparable (r : ℕ) :
    Function.Injective (H_dR_local.map R p F (IsScalarTower.toAlgHom R F E) r) := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F E 1
  intro z w h
  rw [← finiteDiffTraceH_frob_smul_map R p F E x hx r z,
    ← finiteDiffTraceH_frob_smul_map R p F E x hx r w, h]

end FrobeniusTrace

section TwistedFields

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra R A]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]

include φ in
/-- Degree-zero Cartier injectivity implies injectivity of relative Frobenius. -/
lemma relFrob_injective_of_frobSquare : Function.Injective (relFrob R p A) := by
  let e := exteriorPower.zeroEquiv (FrobTwist R p A)
    (KaehlerDifferential R (FrobTwist R p A))
  intro x y h
  apply e.symm.injective
  apply (invCartier_bijective_of_frobSquare R p n φ 0).injective
  rw [invCartier_zero, LinearMap.comp_apply, LinearMap.comp_apply]
  change invCartierZero R p A (e (e.symm x)) = invCartierZero R p A (e (e.symm y))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (congrArg (deRhamZeroForm R A) h)

end TwistedFields

namespace FrobTwist

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F : Type u) [Field F] [Algebra R F]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] F) [HasEtaleFrobSquare R p φ]

/-- Injective relative Frobenius supplies inverses in the tensor twist of a field. -/
lemma isField_of_relFrob_injective (hinj : Function.Injective (relFrob R p F)) :
    IsField (FrobTwist R p F) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg (relFrob R p F) h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    have hx' : relFrob R p F x ≠ 0 := fun h ↦ hx (hinj (h.trans (map_zero _).symm))
    refine ⟨includeLeft R p F ((relFrob R p F x)⁻¹) * x ^ (p - 1), hinj ?_⟩
    rw [map_mul, map_mul, map_pow, map_one, includeLeft_apply, relFrob_tmul, one_smul]
    calc
      _ = (relFrob R p F x * relFrob R p F x ^ (p - 1)) *
          ((relFrob R p F x)⁻¹) ^ p := by ring
      _ = relFrob R p F x ^ p * ((relFrob R p F x)⁻¹) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx', one_pow]

include φ in
/-- The Frobenius twist of a field with a Frobenius chart is a field, over any base ring. -/
lemma isField_of_frobSquare : IsField (FrobTwist R p F) :=
  isField_of_relFrob_injective R p F (relFrob_injective_of_frobSquare R p n φ)

/-- The natural field structure extends the existing tensor-product ring structure. -/
abbrev fieldOfFrobSquare : Field (FrobTwist R p F) :=
  (isField_of_frobSquare R p F n φ).toField

end FrobTwist

namespace FrobTwist

open scoped TensorProduct

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E : Type u) [CommRing F] [CommRing E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]

/-- Base change of an algebra extension to the relative Frobenius twists. -/
instance extensionAlgebra : Algebra (FrobTwist R p F) (FrobTwist R p E) :=
  (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F E)).toAlgebra

instance extensionScalarTower : IsScalarTower R (FrobTwist R p F) (FrobTwist R p E) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (AlgHom.commutes (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F E)) a).symm

/-- The left-factor action, kept explicit to distinguish it from the external base action. -/
abbrev leftAlgebra : Algebra F (FrobTwist R p F) :=
  inferInstanceAs (Algebra F (TensorProduct R F (FrobScalar R p)))

/-- Associativity identifies twisting an extension with extending its twisted base. -/
def extensionBaseChangeRingEquiv :
    letI := leftAlgebra R p F
    (FrobTwist R p F) ⊗[F] E ≃+* FrobTwist R p E := by
  letI := leftAlgebra R p F
  exact (Algebra.TensorProduct.comm F (FrobTwist R p F) E).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R F E E (FrobScalar R p)).toRingEquiv

/-- The base-change identification is linear over the twisted intermediate algebra. -/
def extensionBaseChangeEquiv :
    letI := leftAlgebra R p F
    (FrobTwist R p F) ⊗[F] E ≃ₐ[FrobTwist R p F] FrobTwist R p E := by
  letI := leftAlgebra R p F
  refine { extensionBaseChangeRingEquiv R p F E with commutes' := ?_ }
  intro x
  change extensionBaseChangeRingEquiv R p F E (algebraMap _ _ x) =
    FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F E) x
  induction x using FrobTwist.induction_on with
  | pure a b =>
    change TensorProduct.tmul R (a • (1 : E)) (FrobScalar.of R p b) =
      TensorProduct.tmul R (algebraMap F E a) (FrobScalar.of R p b)
    rw [Algebra.smul_def, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

instance extensionFinite [Module.Finite F E] :
    Module.Finite (FrobTwist R p F) (FrobTwist R p E) := by
  let := leftAlgebra R p F
  exact Module.Finite.equiv (extensionBaseChangeEquiv R p F E).toLinearEquiv

instance extensionFormallyEtale [Algebra.FormallyEtale F E] :
    Algebra.FormallyEtale (FrobTwist R p F) (FrobTwist R p E) := by
  let := leftAlgebra R p F
  exact Algebra.FormallyEtale.of_equiv (extensionBaseChangeEquiv R p F E)

end FrobTwist

section ScalarTraceBaseChange

open scoped TensorProduct

/-- Scalar trace on a base-changed algebra agrees with the base change of scalar trace. -/
lemma algebraTrace_baseChange_one_tmul (F E S : Type*) [Field F] [CommRing E] [CommRing S]
    [Algebra F E] [Algebra F S] [Module.Finite F E] (x : E) :
    Algebra.trace S (S ⊗[F] E) ((1 : S) ⊗ₜ[F] x) = algebraMap F S (Algebra.trace F E x) := by
  have hm : Algebra.lmul S (S ⊗[F] E) ((1 : S) ⊗ₜ[F] x) =
      (Algebra.lmul F E x).baseChange S := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change ((1 : S) ⊗ₜ[F] x) * (a ⊗ₜ[F] b) = a ⊗ₜ[F] (x * b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [Algebra.trace_apply, hm, LinearMap.trace_baseChange]
  rfl

end ScalarTraceBaseChange

namespace FrobTwist

open scoped TensorProduct

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]

@[simp]
lemma extensionAlgebra_tmul (a : F) (b : R) :
    algebraMap (FrobTwist R p F) (FrobTwist R p E) (tmul R p F a b) =
      tmul R p E (algebraMap F E a) b := rfl

/-- Scalar trace on twisted fields is obtained by twisting the original scalar trace. -/
lemma trace_tmul [Module.Finite F E] (a : E) (b : R) :
    Algebra.trace (FrobTwist R p F) (FrobTwist R p E) (tmul R p E a b) =
      tmul R p F (Algebra.trace F E a) b := by
  let := leftAlgebra R p F
  let e := extensionBaseChangeEquiv R p F E
  have he : e ((1 : FrobTwist R p F) ⊗ₜ[F] a) = includeLeft R p E a := by
    change TensorProduct.tmul R ((1 : F) • a) (1 : FrobScalar R p) = _
    rw [one_smul]
    rfl
  have ht : Algebra.trace (FrobTwist R p F) (FrobTwist R p E) (includeLeft R p E a) =
      includeLeft R p F (Algebra.trace F E a) := by
    rw [← he, Algebra.trace_eq_of_algEquiv]
    exact algebraTrace_baseChange_one_tmul F E (FrobTwist R p F) a
  have hab : tmul R p E a b = (tmul R p F 1 b) • includeLeft R p E a := by
    rw [Algebra.smul_def, extensionAlgebra_tmul, map_one, includeLeft_apply,
      tmul_mul_tmul, one_mul, mul_one]
  rw [hab, map_smul, ht, smul_eq_mul, includeLeft_apply, tmul_mul_tmul, one_mul, mul_one]

/-- Reducedness of the tensor twist is enough for relative Frobenius to be injective. -/
lemma relFrob_injective_of_isReduced [IsReduced (FrobTwist R p E)] :
    Function.Injective (relFrob R p E) := by
  intro x y h
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine ⟨p, ?_⟩
  rw [← includeLeft_relFrob, map_sub, h, sub_self, map_zero]

variable [Module.Finite F E] [Algebra.IsSeparable F E]

/-- A separable extension of a field with a Frobenius chart also has a field as its twist. -/
lemma isField_of_separable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] F)
    [HasEtaleFrobSquare R p φ] : IsField (FrobTwist R p E) := by
  let := fieldOfFrobSquare R p F n φ
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have : IsReduced (FrobTwist R p E) :=
    Algebra.FormallyUnramified.isReduced_of_field (FrobTwist R p F) (FrobTwist R p E)
  exact isField_of_relFrob_injective R p E (relFrob_injective_of_isReduced R p E)

/-- The field structure on a twisted separable extension, without a chart on the extension. -/
abbrev fieldOfSeparable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] F)
    [HasEtaleFrobSquare R p φ] : Field (FrobTwist R p E) :=
  (isField_of_separable R p F E n φ).toField

end FrobTwist

section TwistedEmbeddingSums

open scoped TensorProduct

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E N : Type u) [Field F] [Field E] [Field N]
variable [Algebra R F] [Algebra R E] [Algebra R N] [Algebra F E] [Algebra F N]
variable [IsScalarTower R F E] [IsScalarTower R F N]

/-- Base change of an embedding, as an algebra map over the twisted intermediate field. -/
def FrobTwist.mapEmbedding (σ : E →ₐ[F] N) :
    FrobTwist R p E →ₐ[FrobTwist R p F] FrobTwist R p N where
  __ := (FrobTwist.map (p := p) (σ.restrictScalars R)).toRingHom
  commutes' x := by
    change FrobTwist.map (p := p) (σ.restrictScalars R)
      (algebraMap (FrobTwist R p F) (FrobTwist R p E) x) =
        algebraMap (FrobTwist R p F) (FrobTwist R p N) x
    induction x using FrobTwist.induction_on with
    | pure a b =>
      change FrobTwist.tmul R p N (σ (algebraMap F E a)) b =
        FrobTwist.tmul R p N (algebraMap F N a) b
      rw [σ.commutes]
    | add x y hx hy => simp only [map_add, hx, hy]

variable [Module.Finite F E]

/-- The original embedding-sum trace formula base-changes to the actual tensor twists. -/
lemma FrobTwist.trace_eq_sum_mapEmbedding {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (x : FrobTwist R p E) :
    algebraMap (FrobTwist R p F) (FrobTwist R p N)
      (Algebra.trace (FrobTwist R p F) (FrobTwist R p E) x) =
        ∑ i, FrobTwist.mapEmbedding R p F E N (σ i) x := by
  induction x using FrobTwist.induction_on with
  | pure a b =>
    rw [FrobTwist.trace_tmul, FrobTwist.extensionAlgebra_tmul]
    change FrobTwist.tmul R p N (algebraMap F N (Algebra.trace F E a)) b =
      ∑ i, FrobTwist.tmul R p N (σ i a) b
    rw [htr]
    exact TensorProduct.sum_tmul _ _ _
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

variable [Algebra.IsSeparable F E]

/-- Differential trace on local cohomology has the same embedding-sum formula as forms. -/
lemma finiteDiffTraceH_eq_sum_of_embeddings {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (r : ℕ) (z : H_dR_local (p := p) R E r) :
    H_dR_local.map R p F (IsScalarTower.toAlgHom R F N) r (finiteDiffTraceH R p F E r z) =
      ∑ i, H_dR_local.map R p E ((σ i).restrictScalars R) r z := by
  induction z using Submodule.Quotient.induction_on with
  | H ω =>
    let ζ i := closedFrobMap R p E ((σ i).restrictScalars R) r ω
    change ((deRhamFrobComplex R p N).boundariesInCycles (Int.ofNat r)).mkQ _ =
      ∑ i, ((deRhamFrobComplex R p N).boundariesInCycles (Int.ofNat r)).mkQ (ζ i)
    rw [← map_sum]
    apply congrArg ((deRhamFrobComplex R p N).boundariesInCycles (Int.ofNat r)).mkQ
    apply Subtype.ext
    change deRhamMap (IsScalarTower.toAlgHom R F N) r (finiteDiffTrace R F E r ω.val) =
      ((deRhamFrobComplex R p N).cycles (Int.ofNat r)).subtype (∑ i, ζ i)
    rw [map_sum]
    exact finiteDiffTrace_eq_sum_of_embeddings R F E N σ htr r ω.val

end TwistedEmbeddingSums

section InverseCartierTraceDescent

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E N : Type u) [Field F] [Field E] [Field N]
variable [Algebra R F] [Algebra R E] [Algebra R N] [Algebra F E] [Algebra F N]
variable [IsScalarTower R F E] [IsScalarTower R F N]
variable [Module.Finite F E] [Algebra.IsSeparable F E]
variable [Module.Finite F N] [Algebra.IsSeparable F N]

/-- Inverse Cartier commutes with any trace having the base-changed embedding formula. -/
lemma invCartier_finiteDiffTrace_of_embedding_sum {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (r : ℕ)
    (traceTwist : deRhamModule R (FrobTwist R p E) r →ₗ[R]
      deRhamModule R (FrobTwist R p F) r)
    (htraceTwist : ∀ η, deRhamMap
      (FrobTwist.map (p := p) (IsScalarTower.toAlgHom R F N)) r (traceTwist η) =
        ∑ i, deRhamMap (FrobTwist.map (p := p) ((σ i).restrictScalars R)) r η)
    (η : deRhamModule R (FrobTwist R p E) r) :
    invCartier R p F r (traceTwist η) =
      finiteDiffTraceH R p F E r (invCartier R p E r η) := by
  apply H_dR_local_map_injective_of_isSeparable R p F N r
  rw [invCartier_natural, htraceTwist, map_sum,
    finiteDiffTraceH_eq_sum_of_embeddings R p F E N σ htr]
  exact Finset.sum_congr rfl fun i _ ↦
    (invCartier_natural R p E ((σ i).restrictScalars R) r η).symm

end InverseCartierTraceDescent

section CartierFiniteTrace

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]
variable (nF nE : ℕ) (φF : MvPolynomial (Fin nF) R →ₐ[R] F)
variable (φE : MvPolynomial (Fin nE) R →ₐ[R] E)
variable [HasEtaleFrobSquare R p φF] [HasEtaleFrobSquare R p φE]

include φF φE

/-- Finite separability survives Frobenius base change with the natural field structures. -/
lemma FrobTwist.isSeparable_of_frobSquares :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    Algebra.IsSeparable (FrobTwist R p F) (FrobTwist R p E) := by
  let := FrobTwist.fieldOfFrobSquare R p F nF φF
  let := FrobTwist.fieldOfFrobSquare R p E nE φE
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  exact (Algebra.FormallyEtale.iff_isSeparable (FrobTwist R p F) (FrobTwist R p E)).mp
    inferInstance

/-- Intrinsic inverse Cartier commutes with finite separable differential trace on cohomology. -/
theorem invCartier_finiteDiffTrace (r : ℕ) (η : deRhamModule R (FrobTwist R p E) r) :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    letI := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
    invCartier R p F r (finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) r η) =
      finiteDiffTraceH R p F E r (invCartier R p E r η) := by
  let := FrobTwist.fieldOfFrobSquare R p F nF φF
  let := FrobTwist.fieldOfFrobSquare R p E nE φE
  let := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
  let N := IntermediateField.normalClosure F E (AlgebraicClosure F)
  let : Algebra R N := ((algebraMap F N).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Field (FrobTwist R p N) := FrobTwist.fieldOfSeparable R p F N nF φF
  apply invCartier_finiteDiffTrace_of_embedding_sum R p F E N
    (fun σ : E →ₐ[F] N ↦ σ) (trace_eq_sum_normalClosure F E) r
    (finiteDiffTraceK R (FrobTwist R p F) (FrobTwist R p E) r) _ η
  intro θ
  exact finiteDiffTrace_eq_sum_of_embeddings R (FrobTwist R p F) (FrobTwist R p E)
    (FrobTwist R p N) (fun σ : E →ₐ[F] N ↦ FrobTwist.mapEmbedding R p F E N σ)
    (FrobTwist.trace_eq_sum_mapEmbedding R p F E N (fun σ ↦ σ)
      (trace_eq_sum_normalClosure F E)) r θ

/-- Cartier on closed forms commutes with the actual finite separable differential trace. -/
theorem etaleCartier_finiteDiffTrace (r : ℕ) (ω : deRhamModule R E r)
    (hω : deRhamDiff R E r ω = 0) :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    letI := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
    etaleCartier R p nF φF r ⟨finiteDiffTrace R F E r ω, finiteDiffTrace_closed R F E r ω hω⟩ =
      finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) r
        (etaleCartier R p nE φE r ⟨ω, hω⟩) := by
  let := FrobTwist.fieldOfFrobSquare R p F nF φF
  let := FrobTwist.fieldOfFrobSquare R p E nE φE
  let := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
  apply (invCartier_bijective_of_frobSquare R p nF φF r).injective
  rw [invCartier_etaleCartier, invCartier_finiteDiffTrace, invCartier_etaleCartier]
  rfl

end CartierFiniteTrace

section FrobeniusSquareTransport

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {P Q A B : Type u} [CommRing P] [CommRing Q] [CommRing A] [CommRing B]
variable [Algebra R P] [Algebra R Q] [Algebra R A] [Algebra R B]
variable (φ : P →ₐ[R] A) (ψ : Q →ₐ[R] B) (f : A →ₐ[R] B) (g : P →ₐ[R] Q)
variable (h : f.comp φ = ψ.comp g)

/-- A commuting square of coordinate algebras induces a map of Frobenius squares. -/
def EtaleFrobTensor.mapSquare : EtaleFrobTensor R p φ →+* EtaleFrobTensor R p ψ :=
  EtaleFrobTensor.lift R p φ
    ((EtaleFrobTensor.includeLeft R p ψ).comp (FrobTwist.map f).toRingHom)
    ((EtaleFrobTensor.includeRight R p ψ).comp g.toRingHom) (fun c ↦ by
      change EtaleFrobTensor.includeLeft R p ψ (FrobTwist.map f (FrobTwist.map φ c)) = _
      rw [← AlgHom.comp_apply, ← FrobTwist.map_comp, h, FrobTwist.map_comp,
        AlgHom.comp_apply, EtaleFrobTensor.includeLeft_map]
      exact congrArg (EtaleFrobTensor.includeRight R p ψ)
        (AlgHom.congr_fun (FrobTwist.relFrob_natural g) c))

lemma EtaleFrobTensor.mapSquare_tmul (a : FrobTwist R p A) (b : P) :
    EtaleFrobTensor.mapSquare R p φ ψ f g h (EtaleFrobTensor.tmul R p φ a b) =
      EtaleFrobTensor.tmul R p ψ (FrobTwist.map f a) (g b) := by
  rw [EtaleFrobTensor.mapSquare, EtaleFrobTensor.lift_tmul, EtaleFrobTensor.tmul_eq_mul]
  rfl

lemma EtaleFrobTensor.mapSquare_includeRight (b : P) :
    EtaleFrobTensor.mapSquare R p φ ψ f g h (EtaleFrobTensor.includeRight R p φ b) =
      EtaleFrobTensor.includeRight R p ψ (g b) := by
  simp only [EtaleFrobTensor.includeRight_apply, EtaleFrobTensor.mapSquare_tmul, map_one]

lemma etaleFrobeniusMap_mapSquare (x : EtaleFrobTensor R p φ) :
    etaleFrobeniusMap R p ψ (EtaleFrobTensor.mapSquare R p φ ψ f g h x) =
      f (etaleFrobeniusMap R p φ x) := by
  induction x using EtaleFrobTensor.induction_on with
  | pure a b =>
    rw [EtaleFrobTensor.mapSquare_tmul, etaleFrobeniusMap_tmul, etaleFrobeniusMap_tmul,
      map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun (FrobTwist.relFrob_natural f) a)
      (AlgHom.congr_fun h b).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end FrobeniusSquareTransport

section LaurentFrobeniusChart

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L)

/-- Append the invertible Laurent coordinate to the given coefficient chart. -/
def laurentFrobChart : MvPolynomial (Fin (d + 1)) R →ₐ[R] L[T;T⁻¹] :=
  MvPolynomial.aeval (Fin.lastCases (LaurentPolynomial.T 1)
    (fun i ↦ LaurentPolynomial.C (φ (MvPolynomial.X i))))

lemma laurentFrobChart_castSucc (i : Fin d) :
    laurentFrobChart R d φ (MvPolynomial.X i.castSucc) =
      LaurentPolynomial.C (φ (MvPolynomial.X i)) := by
  simp [laurentFrobChart]

lemma laurentFrobChart_last :
    laurentFrobChart R d φ (MvPolynomial.X (Fin.last d)) = LaurentPolynomial.T 1 := by
  simp [laurentFrobChart]

lemma laurentFrobChart_square :
    (Algebra.algHom R L L[T;T⁻¹]).comp φ =
      (laurentFrobChart R d φ).comp (MvPolynomial.rename Fin.castSucc) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, laurentFrobChart_castSucc]
  rfl

variable [HasEtaleFrobSquare R p φ]

/-- Lift the coefficient ring into the appended-coordinate Frobenius square. -/
def laurentFrobCoefficientSection : L →+* EtaleFrobTensor R p (laurentFrobChart R d φ) :=
  (EtaleFrobTensor.mapSquare R p φ (laurentFrobChart R d φ)
    (Algebra.algHom R L L[T;T⁻¹]) (MvPolynomial.rename Fin.castSucc)
    (laurentFrobChart_square R d φ)).comp (etaleFrobeniusEquiv R p φ).symm.toRingHom

lemma laurentFrobCoefficientSection_rightInverse (a : L) :
    etaleFrobeniusMap R p (laurentFrobChart R d φ)
      (laurentFrobCoefficientSection R p d φ a) = LaurentPolynomial.C a := by
  change etaleFrobeniusMap R p (laurentFrobChart R d φ)
    (EtaleFrobTensor.mapSquare R p φ (laurentFrobChart R d φ)
      (Algebra.algHom R L L[T;T⁻¹]) (MvPolynomial.rename Fin.castSucc)
      (laurentFrobChart_square R d φ) ((etaleFrobeniusEquiv R p φ).symm a)) = _
  rw [etaleFrobeniusMap_mapSquare]
  change Algebra.algHom R L L[T;T⁻¹]
    (etaleFrobeniusEquiv R p φ ((etaleFrobeniusEquiv R p φ).symm a)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

lemma laurentFrobCoefficientSection_chart (a : MvPolynomial (Fin d) R) :
    laurentFrobCoefficientSection R p d φ (φ a) =
      EtaleFrobTensor.includeRight R p (laurentFrobChart R d φ)
        (MvPolynomial.rename Fin.castSucc a) := by
  have he : (etaleFrobeniusEquiv R p φ).symm (φ a) =
      EtaleFrobTensor.includeRight R p φ a := by
    apply (etaleFrobeniusEquiv R p φ).injective
    simp only [RingEquiv.apply_symm_apply, EtaleFrobTensor.includeRight_apply,
      etaleFrobeniusEquiv_tmul, map_one, one_mul]
  change EtaleFrobTensor.mapSquare R p φ (laurentFrobChart R d φ)
    (Algebra.algHom R L L[T;T⁻¹]) (MvPolynomial.rename Fin.castSucc)
    (laurentFrobChart_square R d φ) ((etaleFrobeniusEquiv R p φ).symm (φ a)) = _
  rw [he, EtaleFrobTensor.mapSquare_includeRight]

omit [HasEtaleFrobSquare R p φ] in
lemma laurentFrobCoordinate_isUnit :
    IsUnit (EtaleFrobTensor.includeRight R p (laurentFrobChart R d φ)
      (MvPolynomial.X (Fin.last d))) := by
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  rw [← map_pow, ← etaleFrobeniusSource_coordinate, laurentFrobChart_last]
  exact (LaurentPolynomial.isUnit_T 1).map
    (etaleFrobeniusSource R p (laurentFrobChart R d φ))

/-- The section of the appended Laurent Frobenius square. -/
def laurentFrobSection : L[T;T⁻¹] →+* EtaleFrobTensor R p (laurentFrobChart R d φ) :=
  LaurentPolynomial.eval₂ (laurentFrobCoefficientSection R p d φ)
    (laurentFrobCoordinate_isUnit R p d φ).unit

lemma laurentFrobSection_C (a : L) :
    laurentFrobSection R p d φ (LaurentPolynomial.C a) =
      laurentFrobCoefficientSection R p d φ a := LaurentPolynomial.eval₂_C _ _ a

lemma laurentFrobSection_T :
    laurentFrobSection R p d φ (LaurentPolynomial.T 1) =
      EtaleFrobTensor.includeRight R p (laurentFrobChart R d φ)
        (MvPolynomial.X (Fin.last d)) := by
  rw [laurentFrobSection, LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]

lemma laurentFrobSection_rightInverse (a : L[T;T⁻¹]) :
    etaleFrobeniusMap R p (laurentFrobChart R d φ) (laurentFrobSection R p d φ a) = a := by
  have hs : (etaleFrobeniusMap R p (laurentFrobChart R d φ)).comp
      (laurentFrobSection R p d φ) = RingHom.id L[T;T⁻¹] := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial L))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change etaleFrobeniusMap R p (laurentFrobChart R d φ)
        (laurentFrobSection R p d φ ((Polynomial.C a).toLaurent)) =
          (Polynomial.C a).toLaurent
      rw [Polynomial.toLaurent_C, laurentFrobSection_C,
        laurentFrobCoefficientSection_rightInverse]
    · change etaleFrobeniusMap R p (laurentFrobChart R d φ)
        (laurentFrobSection R p d φ Polynomial.X.toLaurent) = Polynomial.X.toLaurent
      rw [Polynomial.toLaurent_X, laurentFrobSection_T,
        EtaleFrobTensor.includeRight_apply, etaleFrobeniusMap_tmul, map_one, one_mul,
        laurentFrobChart_last]
  exact RingHom.congr_fun hs a

lemma laurentFrobSection_chart (a : MvPolynomial (Fin (d + 1)) R) :
    laurentFrobSection R p d φ (laurentFrobChart R d φ a) =
      EtaleFrobTensor.includeRight R p (laurentFrobChart R d φ) a := by
  have hs : (laurentFrobSection R p d φ).comp (laurentFrobChart R d φ).toRingHom =
      EtaleFrobTensor.includeRight R p (laurentFrobChart R d φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change laurentFrobSection R p d φ (laurentFrobChart R d φ (MvPolynomial.C a)) = _
      rw [show laurentFrobChart R d φ (MvPolynomial.C a) = algebraMap R L[T;T⁻¹] a from
        MvPolynomial.aeval_C _ _]
      change laurentFrobSection R p d φ (LaurentPolynomial.C (algebraMap R L a)) = _
      rw [laurentFrobSection_C, ← φ.commutes a, laurentFrobCoefficientSection_chart]
      rw [AlgHom.commutes]
      rfl
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change laurentFrobSection R p d φ
          (laurentFrobChart R d φ (MvPolynomial.X (Fin.last d))) = _
        rw [laurentFrobChart_last, laurentFrobSection_T]
      · change laurentFrobSection R p d φ
          (laurentFrobChart R d φ (MvPolynomial.X j.castSucc)) = _
        rw [laurentFrobChart_castSucc, laurentFrobSection_C,
          laurentFrobCoefficientSection_chart, MvPolynomial.rename_X]
  exact RingHom.congr_fun hs a

/-- Appending an invertible coordinate preserves the polynomial Frobenius square. -/
instance hasEtaleFrobSquare_laurent : HasEtaleFrobSquare R p (laurentFrobChart R d φ) :=
  hasEtaleFrobSquare_of_section R p (laurentFrobChart R d φ) (laurentFrobSection R p d φ)
    (laurentFrobSection_rightInverse R p d φ) (laurentFrobSection_chart R p d φ)

end LaurentFrobeniusChart

section LaurentFormResidue

open scoped LaurentPolynomial

/-- The wedge index obtained by appending the final Laurent differential. -/
def laurentWedgeIndex {d r : ℕ} (S : Set.powersetCard (Fin d) r) :
    Set.powersetCard (Fin (d + 1)) (r + 1) :=
  ⟨insert (Fin.last d) (S.val.map Fin.castSuccEmb), by
    change (insert (Fin.last d) (S.val.map Fin.castSuccEmb)).card = r + 1
    rw [Finset.card_insert_of_notMem, Finset.card_map, S.property]
    simp⟩

@[simp]
lemma laurentWedgeIndex_castSucc_mem {d r : ℕ} (S : Set.powersetCard (Fin d) r)
    (i : Fin d) : i.castSucc ∈ (laurentWedgeIndex S).val ↔ i ∈ S.val := by
  simp [laurentWedgeIndex]

lemma laurentWedgeIndex_injective {d r : ℕ} :
    Function.Injective (@laurentWedgeIndex d r) := by
  intro S T h
  apply Subtype.ext
  apply Finset.ext
  intro i
  rw [← laurentWedgeIndex_castSucc_mem S i, ← laurentWedgeIndex_castSucc_mem T i, h]

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

/-- Coefficient extraction of `T⁻¹ dT` from actual Kähler forms in the appended chart. -/
def laurentFormRes (r : ℕ) :
    deRhamModule R L[T;T⁻¹] (r + 1) →ₗ[L] deRhamModule R L r := by
  classical
  exact ∑ S : Set.powersetCard (Fin d) r,
    LinearMap.smulRight
      ((laurentPolyRes L).comp
        (((etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)).coord
          (laurentWedgeIndex S)).restrictScalars L))
      (etaleFormBasis R p d φ r S)

lemma laurentFormRes_apply (r : ℕ) (ω : deRhamModule R L[T;T⁻¹] (r + 1)) :
    laurentFormRes R p d φ r ω = ∑ S : Set.powersetCard (Fin d) r,
      laurentPolyRes L ((etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)).repr
        ω (laurentWedgeIndex S)) • etaleFormBasis R p d φ r S := by
  classical
  simp only [laurentFormRes, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, Module.Basis.coord_apply]

/-- On a vertical coordinate wedge this is exactly the previously defined Laurent residue. -/
lemma laurentFormRes_basis (r : ℕ) (S : Set.powersetCard (Fin d) r) (f : L[T;T⁻¹]) :
    laurentFormRes R p d φ r
      (f • etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)
        (laurentWedgeIndex S)) =
      laurentPolyRes L f • etaleFormBasis R p d φ r S := by
  classical
  rw [laurentFormRes_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    laurentWedgeIndex_injective.eq_iff]
  simp [apply_ite]

end LaurentFormResidue

section EtaleCoordinateDifferentiation

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra R A]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]

/-- The derivation dual to one coordinate differential. -/
def etaleCoordinateDerivation (i : Fin n) : Derivation R A A :=
  ((etaleKaehlerBasis R p n φ).coord i).compDer (KaehlerDifferential.D R A)

lemma etaleFormBasis_closed (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamDiff R A r (etaleFormBasis R p n φ r S) = 0 := by
  rw [← etaleFormBasis_map, ← deRhamMap_diff, polyFormBasis_closed, map_zero]

lemma etaleFormBasis_coordinate_mul (r : ℕ) (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∈ S.val) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A (φ (MvPolynomial.X i))) *
      (etaleFormBasis R p n φ r S).val = 0 := by
  have h := congrArg (deRhamAlgMap φ) (polyFormBasis_coordinate_mul R n r S i hi)
  simpa only [map_mul, deRhamAlgMap_ι, kaehlerMap_D, ← deRhamMap_coe,
    etaleFormBasis_map, map_zero] using h

lemma etaleFormBasis_insert {r : ℕ} (S : Set.powersetCard (Fin n) r)
    (i : Fin n) (hi : i ∉ S.val) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A (φ (MvPolynomial.X i))) *
      (etaleFormBasis R p n φ r S).val =
        polyWedgeSign R S.val i •
          (etaleFormBasis R p n φ (r + 1) (polyInsertIndex S i hi)).val := by
  have h := congrArg (deRhamAlgMap φ) (polyFormBasis_insert R S i hi)
  simpa only [map_mul, deRhamAlgMap_ι, kaehlerMap_D, map_smul, ← deRhamMap_coe,
    etaleFormBasis_map] using h

/-- Differentiation in the wedge basis of an arbitrary verified Frobenius chart. -/
lemma etaleFormBasis_diff {r : ℕ} (S : Set.powersetCard (Fin n) r) (a : A) :
    deRhamDiff R A r (a • etaleFormBasis R p n φ r S) =
      ∑ i : Fin n, if hi : i ∈ S.val then 0 else
        etaleCoordinateDerivation R p n φ i a •
          (polyWedgeSign R S.val i • etaleFormBasis R p n φ (r + 1)
            (polyInsertIndex S i hi)) := by
  classical
  apply Subtype.ext
  change deRhamTotalDiff R A (a • (etaleFormBasis R p n φ r S).val) = _
  have hc := congrArg Subtype.val (etaleFormBasis_closed R p n φ r S)
  change deRhamTotalDiff R A (etaleFormBasis R p n φ r S).val = 0 at hc
  rw [Algebra.smul_def, deRhamTotalDiff_mul, hc, mul_zero, add_zero,
    deRhamTotalDiff_algebraMap, ← (etaleKaehlerBasis R p n φ).sum_repr
      (KaehlerDifferential.D R A a), map_sum, Finset.sum_mul, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_mul_assoc, etaleKaehlerBasis_apply]
  split_ifs with hi
  · rw [etaleFormBasis_coordinate_mul R p n φ r S i hi, smul_zero]
    rfl
  · rw [etaleFormBasis_insert R p n φ S i hi]
    rfl

end EtaleCoordinateDifferentiation

section LaurentCoordinateDerivations

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

lemma kaehlerMap_laurentBasis (i : Fin d) :
    kaehlerMap (Algebra.algHom R L L[T;T⁻¹]) (etaleKaehlerBasis R p d φ i) =
      etaleKaehlerBasis R p (d + 1) (laurentFrobChart R d φ) i.castSucc := by
  rw [etaleKaehlerBasis_apply, kaehlerMap_D, etaleKaehlerBasis_apply,
    laurentFrobChart_castSucc]
  rfl

lemma kaehlerD_laurent_C (a : L) :
    KaehlerDifferential.D R L[T;T⁻¹] (LaurentPolynomial.C a) =
      ∑ i : Fin d, LaurentPolynomial.C (etaleCoordinateDerivation R p d φ i a) •
        etaleKaehlerBasis R p (d + 1) (laurentFrobChart R d φ) i.castSucc := by
  have h := congrArg (kaehlerMap (Algebra.algHom R L L[T;T⁻¹]))
    ((etaleKaehlerBasis R p d φ).sum_repr (KaehlerDifferential.D R L a))
  rw [map_sum] at h
  simp only [kaehlerMap_smul, kaehlerMap_laurentBasis, kaehlerMap_D] at h
  exact h.symm

lemma laurentCoordinateDerivation_castSucc_C (i : Fin d) (a : L) :
    etaleCoordinateDerivation R p (d + 1) (laurentFrobChart R d φ) i.castSucc
      (LaurentPolynomial.C a) = LaurentPolynomial.C (etaleCoordinateDerivation R p d φ i a) := by
  change (etaleKaehlerBasis R p (d + 1) (laurentFrobChart R d φ)).coord i.castSucc
    (KaehlerDifferential.D R L[T;T⁻¹] (LaurentPolynomial.C a)) = _
  rw [kaehlerD_laurent_C R p d φ]
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    Fin.castSucc_inj]
  simp

lemma laurentCoordinateDerivation_last_C (a : L) :
    etaleCoordinateDerivation R p (d + 1) (laurentFrobChart R d φ) (Fin.last d)
      (LaurentPolynomial.C a) = 0 := by
  change (etaleKaehlerBasis R p (d + 1) (laurentFrobChart R d φ)).coord (Fin.last d)
    (KaehlerDifferential.D R L[T;T⁻¹] (LaurentPolynomial.C a)) = _
  rw [kaehlerD_laurent_C R p d φ]
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    Fin.castSucc_ne_last, ite_false, smul_zero, Finset.sum_const_zero]

lemma laurentCoordinateDerivation_T (i : Fin (d + 1)) :
    etaleCoordinateDerivation R p (d + 1) (laurentFrobChart R d φ) i
      (LaurentPolynomial.T 1) = if Fin.last d = i then 1 else 0 := by
  change (etaleKaehlerBasis R p (d + 1) (laurentFrobChart R d φ)).repr
    (KaehlerDifferential.D R L[T;T⁻¹] (LaurentPolynomial.T 1)) i = _
  rw [← laurentFrobChart_last R d φ, ← etaleKaehlerBasis_apply R p (d + 1)
    (laurentFrobChart R d φ), Module.Basis.repr_self_apply]

end LaurentCoordinateDerivations

section LaurentDerivationResidue

open scoped LaurentPolynomial

variable {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]

/-- A derivation killing the Laurent coordinate kills all of its integral powers. -/
lemma derivation_laurent_T_eq_zero (D : Derivation R L[T;T⁻¹] L[T;T⁻¹])
    (hT : D (LaurentPolynomial.T 1) = 0) (n : ℤ) : D (LaurentPolynomial.T n) = 0 := by
  have hp (m : ℕ) : D (LaurentPolynomial.T (m : ℤ)) = 0 := by
    have h := D.leibniz_pow (LaurentPolynomial.T 1) m
    simpa only [LaurentPolynomial.T_pow, mul_one, hT, smul_zero] using h
  cases n with
  | ofNat n => exact hp n
  | negSucc n =>
    have h := D.leibniz_invOf (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ))
    have hn : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := by omega
    simpa only [LaurentPolynomial.invOf_T, hp, smul_zero, hn] using h

/-- Horizontal coefficient derivations commute with Laurent residue. -/
lemma laurentPolyRes_horizontal_derivation (D : Derivation R L[T;T⁻¹] L[T;T⁻¹])
    (δ : Derivation R L L) (hC : ∀ a, D (LaurentPolynomial.C a) = LaurentPolynomial.C (δ a))
    (hT : D (LaurentPolynomial.T 1) = 0) (f : L[T;T⁻¹]) :
    laurentPolyRes L (D f) = δ (laurentPolyRes L f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [Derivation.leibniz, derivation_laurent_T_eq_zero D hT, smul_zero, zero_add, hC]
    change laurentPolyRes L (LaurentPolynomial.T n * LaurentPolynomial.C (δ a)) = _
    rw [mul_comm]
    change (LaurentPolynomial.C (δ a) * LaurentPolynomial.T n).coeff (-1) =
      δ ((LaurentPolynomial.C a * LaurentPolynomial.T n).coeff (-1))
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> simp

/-- Differentiating a Laurent monomial allows arbitrary integral exponents. -/
lemma derivation_laurent_T (D : Derivation R L[T;T⁻¹] L[T;T⁻¹]) (n : ℤ) :
    D (LaurentPolynomial.T n) =
      (n : L[T;T⁻¹]) * LaurentPolynomial.T (n - 1) * D (LaurentPolynomial.T 1) := by
  have hn : D (LaurentPolynomial.T (-1)) =
      -LaurentPolynomial.T (-2) * D (LaurentPolynomial.T 1) := by
    simpa [LaurentPolynomial.invOf_T, LaurentPolynomial.T_pow, smul_eq_mul] using
      D.leibniz_invOf (LaurentPolynomial.T 1)
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro m hm
    rw [LaurentPolynomial.T_add, Derivation.leibniz, hm]
    simp only [smul_eq_mul]
    have ht : (LaurentPolynomial.T 1 : L[T;T⁻¹]) *
        LaurentPolynomial.T ((m : ℤ) - 1) = LaurentPolynomial.T (m : ℤ) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      omega
    calc
      _ = (LaurentPolynomial.T (m : ℤ) + (m : L[T;T⁻¹]) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T ((m : ℤ) - 1))) *
          D (LaurentPolynomial.T 1) := by push_cast; ring_nf
      _ = _ := by rw [ht]; push_cast; ring_nf
  · intro m hm
    rw [LaurentPolynomial.T_sub, Derivation.leibniz, hn, hm]
    simp only [smul_eq_mul]
    have ht₁ : (LaurentPolynomial.T (-(m : ℤ)) : L[T;T⁻¹]) * LaurentPolynomial.T (-2) =
        LaurentPolynomial.T (-(m : ℤ) - 2) := by
      rw [← LaurentPolynomial.T_add]
      rfl
    have ht₂ : (LaurentPolynomial.T (-1) : L[T;T⁻¹]) *
        LaurentPolynomial.T (-(m : ℤ) - 1) = LaurentPolynomial.T (-(m : ℤ) - 2) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      omega
    have he : -(m : ℤ) - 1 - 1 = -(m : ℤ) - 2 := by omega
    calc
      _ = -(LaurentPolynomial.T (-(m : ℤ)) * LaurentPolynomial.T (-2)) *
          D (LaurentPolynomial.T 1) + (-(m : L[T;T⁻¹])) *
            (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-(m : ℤ) - 1)) *
              D (LaurentPolynomial.T 1) := by push_cast; ring_nf
      _ = _ := by rw [ht₁, ht₂, he]; push_cast; ring_nf

/-- The Laurent-variable derivative has no residue, including at negative exponents. -/
lemma laurentPolyRes_vertical_derivation (D : Derivation R L[T;T⁻¹] L[T;T⁻¹])
    (hC : ∀ a, D (LaurentPolynomial.C a) = 0)
    (hT : D (LaurentPolynomial.T 1) = 1) (f : L[T;T⁻¹]) :
    laurentPolyRes L (D f) = 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | C_mul_T n a =>
    rw [Derivation.leibniz, hC, smul_zero, add_zero, derivation_laurent_T, hT, mul_one]
    have hc : (n : L[T;T⁻¹]) = LaurentPolynomial.C (n : L) := (map_intCast _ n).symm
    change laurentPolyRes L (LaurentPolynomial.C a *
      ((n : L[T;T⁻¹]) * LaurentPolynomial.T (n - 1))) = 0
    rw [hc, ← mul_assoc, ← map_mul]
    change (LaurentPolynomial.C (a * (n : L)) * LaurentPolynomial.T (n - 1)).coeff (-1) = 0
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with hn
    · have : n = 0 := by omega
      simp [this]
    · rfl

end LaurentDerivationResidue

section LaurentWedgeCombinatorics

/-- Horizontal indices of a wedge in the appended-coordinate chart. -/
def laurentBaseIndices {d : ℕ} (S : Finset (Fin (d + 1))) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ i.castSucc ∈ S

lemma laurentBaseIndices_map {d : ℕ} (S : Finset (Fin (d + 1))) :
    (laurentBaseIndices S).map Fin.castSuccEmb = S.erase (Fin.last d) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [laurentBaseIndices]

/-- Removing the final differential from a vertical wedge. -/
def laurentEraseLast {d r : ℕ} (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (hS : Fin.last d ∈ S.val) : Set.powersetCard (Fin d) r :=
  ⟨laurentBaseIndices S.val, by
    change (laurentBaseIndices S.val).card = r
    rw [← Finset.card_map Fin.castSuccEmb, laurentBaseIndices_map,
      Finset.card_erase_of_mem hS, S.property, Nat.add_sub_cancel]⟩

lemma laurentWedgeIndex_eraseLast {d r : ℕ} (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (hS : Fin.last d ∈ S.val) : laurentWedgeIndex (laurentEraseLast S hS) = S := by
  apply Subtype.ext
  change insert (Fin.last d) ((laurentBaseIndices S.val).map Fin.castSuccEmb) = S.val
  rw [laurentBaseIndices_map, Finset.insert_erase hS]

lemma laurentWedgeIndex_last_mem {d r : ℕ} (S : Set.powersetCard (Fin d) r) :
    Fin.last d ∈ (laurentWedgeIndex S).val := Finset.mem_insert_self _ _

lemma laurentWedgeIndex_insert {d r : ℕ} (S : Set.powersetCard (Fin d) r)
    (i : Fin d) (hi : i ∉ S.val) :
    polyInsertIndex (laurentWedgeIndex S) i.castSucc
      (by simpa only [laurentWedgeIndex_castSucc_mem] using hi) =
        laurentWedgeIndex (polyInsertIndex S i hi) := by
  apply Subtype.ext
  change insert i.castSucc (insert (Fin.last d) (S.val.map Fin.castSuccEmb)) =
    insert (Fin.last d) ((insert i S.val).map Fin.castSuccEmb)
  rw [Finset.map_insert, Finset.insert_comm]
  rfl

lemma polyWedgeSign_laurentWedgeIndex (R : Type u) [CommRing R] {d r : ℕ}
    (S : Set.powersetCard (Fin d) r) (i : Fin d) :
    polyWedgeSign R (laurentWedgeIndex S).val i.castSucc = polyWedgeSign R S.val i := by
  unfold polyWedgeSign
  have hf : ((laurentWedgeIndex S).val.filter (fun j ↦ j < i.castSucc)) =
      (S.val.filter (fun j ↦ j < i)).map Fin.castSuccEmb := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [laurentWedgeIndex, Fin.le_last]
  rw [hf, Finset.card_map]

end LaurentWedgeCombinatorics

section LaurentResidueDifferential

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

lemma laurentPolyRes_coordinate_castSucc (i : Fin d) (f : L[T;T⁻¹]) :
    laurentPolyRes L (etaleCoordinateDerivation R p (d + 1) (laurentFrobChart R d φ)
      i.castSucc f) = etaleCoordinateDerivation R p d φ i (laurentPolyRes L f) :=
  laurentPolyRes_horizontal_derivation _ _
    (laurentCoordinateDerivation_castSucc_C R p d φ i)
    (by rw [laurentCoordinateDerivation_T, ite_eq_right (Fin.castSucc_ne_last i).symm]) f

lemma laurentPolyRes_coordinate_last (f : L[T;T⁻¹]) :
    laurentPolyRes L (etaleCoordinateDerivation R p (d + 1) (laurentFrobChart R d φ)
      (Fin.last d) f) = 0 :=
  laurentPolyRes_vertical_derivation _ (laurentCoordinateDerivation_last_C R p d φ)
    (by simp [laurentCoordinateDerivation_T]) f

/-- Horizontal wedges have no `dT` component and therefore no Laurent residue. -/
lemma laurentFormRes_no_last (r : ℕ) (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (hS : Fin.last d ∉ S.val) (f : L[T;T⁻¹]) :
    laurentFormRes R p d φ r
      (f • etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1) S) = 0 := by
  classical
  rw [laurentFormRes_apply]
  apply Finset.sum_eq_zero
  intro T _
  have hne : S ≠ laurentWedgeIndex T := by
    intro h
    apply hS
    rw [h]
    exact laurentWedgeIndex_last_mem T
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, hne, ite_false,
    smul_zero, map_zero, zero_smul]

/-- Laurent residue is a degree-minus-one map commuting with the de Rham differential. -/
lemma laurentFormRes_diff (r : ℕ) (ω : deRhamModule R L[T;T⁻¹] (r + 1)) :
    laurentFormRes R p d φ (r + 1) (deRhamDiff R L[T;T⁻¹] (r + 1) ω) =
      deRhamDiff R L r (laurentFormRes R p d φ r ω) := by
  classical
  obtain ⟨x, rfl⟩ :=
    (etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single S f =>
    rw [Module.Basis.repr_symm_single]
    by_cases hS : Fin.last d ∈ S.val
    · obtain ⟨T, hT⟩ : ∃ T, laurentWedgeIndex T = S :=
        ⟨laurentEraseLast S hS, laurentWedgeIndex_eraseLast S hS⟩
      subst S
      rw [etaleFormBasis_diff, map_sum, laurentFormRes_basis, etaleFormBasis_diff,
        Fin.sum_univ_castSucc]
      simp only [laurentWedgeIndex_last_mem, dite_true, map_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T.val
      · simp only [hi, laurentWedgeIndex_castSucc_mem, dite_true, map_zero]
      · simp only [hi, laurentWedgeIndex_castSucc_mem, dite_false]
        rw [laurentWedgeIndex_insert, polyWedgeSign_laurentWedgeIndex,
          smul_comm, LinearMap.map_smul_of_tower, laurentFormRes_basis,
          laurentPolyRes_coordinate_castSucc, smul_comm]
    · rw [laurentFormRes_no_last R p d φ r S hS, map_zero, etaleFormBasis_diff, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · exact map_zero _
      · by_cases hilast : i = Fin.last d
        · subst i
          let T := polyInsertIndex S (Fin.last d) hi
          have hT : Fin.last d ∈ T.val := Finset.mem_insert_self _ _
          have he := laurentWedgeIndex_eraseLast T hT
          change laurentFormRes R p d φ (r + 1)
            (_ • (_ • etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 2) T)) = 0
          rw [← he, smul_comm, LinearMap.map_smul_of_tower, laurentFormRes_basis,
            laurentPolyRes_coordinate_last, zero_smul, smul_zero]
        · have hT : Fin.last d ∉ (polyInsertIndex S i hi).val := by
            simp only [polyInsertIndex, Finset.mem_insert, not_or]
            exact ⟨Ne.symm hilast, hS⟩
          rw [smul_comm, LinearMap.map_smul_of_tower,
            laurentFormRes_no_last R p d φ (r + 1) _ hT, smul_zero]

/-- Closed forms have closed Laurent residues. -/
lemma laurentFormRes_closed (r : ℕ) (ω : deRhamModule R L[T;T⁻¹] (r + 1))
    (hω : deRhamDiff R L[T;T⁻¹] (r + 1) ω = 0) :
    deRhamDiff R L r (laurentFormRes R p d φ r ω) = 0 := by
  rw [← laurentFormRes_diff, hω, map_zero]

/-- Exact forms have exact Laurent residues. -/
lemma laurentFormRes_exact (r : ℕ) (η : deRhamModule R L[T;T⁻¹] (r + 1)) :
    ∃ ξ : deRhamModule R L r,
      deRhamDiff R L r ξ = laurentFormRes R p d φ (r + 1)
        (deRhamDiff R L[T;T⁻¹] (r + 1) η) :=
  ⟨laurentFormRes R p d φ r η, (laurentFormRes_diff R p d φ r η).symm⟩

end LaurentResidueDifferential

namespace FrobTwist

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (A : Type u) [CommRing A] [Algebra R A]

/-- Canonical base change of Kähler differentials along coefficient Frobenius. -/
def kaehlerBaseChange :
    letI := leftAlgebra R p A
    TensorProduct A (FrobTwist R p A) (KaehlerDifferential R A) ≃ₗ[FrobTwist R p A]
      KaehlerDifferential R (FrobTwist R p A) := by
  letI := leftAlgebra R p A
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := FrobScalar R p)
  exact KaehlerDifferential.tensorKaehlerEquiv R (FrobScalar R p) A
    (TensorProduct R A (FrobScalar R p))

lemma kaehlerBaseChange_tmul_D (c : FrobTwist R p A) (a : A) :
    letI := leftAlgebra R p A
    kaehlerBaseChange R p A (TensorProduct.tmul A c (KaehlerDifferential.D R A a)) =
      c • KaehlerDifferential.D R (FrobTwist R p A) (includeLeft R p A a) := by
  let := leftAlgebra R p A
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := FrobScalar R p)
  exact KaehlerDifferential.tensorKaehlerEquiv_tmul_D R (FrobScalar R p) A
    (TensorProduct R A (FrobScalar R p)) c a

end FrobTwist

section LaurentResidueCohomology

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

/-- A differential of a Laurent function has zero residue. -/
lemma laurentFormRes_diff_zero (η : deRhamModule R L[T;T⁻¹] 0) :
    laurentFormRes R p d φ 0 (deRhamDiff R L[T;T⁻¹] 0 η) = 0 := by
  classical
  obtain ⟨x, rfl⟩ :=
    (etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) 0).repr.symm.surjective η
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single S f =>
    have hS : S.val = ∅ := Finset.card_eq_zero.mp S.property
    rw [Module.Basis.repr_symm_single, etaleFormBasis_diff, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · exact map_zero _
    · by_cases hilast : i = Fin.last d
      · subst i
        let T := polyInsertIndex S (Fin.last d) hi
        have hT : Fin.last d ∈ T.val := Finset.mem_insert_self _ _
        have he := laurentWedgeIndex_eraseLast T hT
        change laurentFormRes R p d φ 0
          (_ • (_ • etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) 1 T)) = 0
        rw [← he, smul_comm, LinearMap.map_smul_of_tower, laurentFormRes_basis,
          laurentPolyRes_coordinate_last, zero_smul, smul_zero]
      · have hT : Fin.last d ∉ (polyInsertIndex S i hi).val := by
          simp only [polyInsertIndex, hS, Finset.mem_insert, Finset.notMem_empty, or_false]
          exact Ne.symm hilast
        rw [smul_comm, LinearMap.map_smul_of_tower,
          laurentFormRes_no_last R p d φ 0 _ hT, smul_zero]

/-- Residue on closed representatives, linear for the original base scalars. -/
def laurentFormResFrobClosed (r : ℕ) :
    (deRhamFrobComplex R p L[T;T⁻¹]).cycles (Int.ofNat (r + 1)) →ₗ[R]
      (deRhamFrobComplex R p L).cycles (Int.ofNat r) where
  toFun ω := ⟨laurentFormRes R p d φ r ω.val, laurentFormRes_closed R p d φ r ω.val ω.property⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' a ω := by
    apply Subtype.ext
    change laurentFormRes R p d φ r (a • ω).val =
      (a • (⟨laurentFormRes R p d φ r ω.val,
        laurentFormRes_closed R p d φ r ω.val ω.property⟩ :
        (deRhamFrobComplex R p L).cycles (Int.ofNat r))).val
    rw [deRhamFrobCycles_base_smul_val, deRhamFrobCycles_base_smul_val]
    exact (laurentFormRes R p d φ r).map_smul_of_tower a ω.val

/-- The actual Laurent form residue descends to local de Rham cohomology. -/
def laurentFormResH (r : ℕ) :
    H_dR_local (p := p) R L[T;T⁻¹] (r + 1) →ₗ[R] H_dR_local (p := p) R L r :=
  (((deRhamFrobComplex R p L[T;T⁻¹]).boundariesInCycles (Int.ofNat (r + 1))).restrictScalars R).mapQ
    (((deRhamFrobComplex R p L).boundariesInCycles (Int.ofNat r)).restrictScalars R)
    (laurentFormResFrobClosed R p d φ r) (by
      intro ω hω
      obtain ⟨η, hη⟩ := ((deRhamFrobComplex R p L[T;T⁻¹]).mem_boundaries_succ_iff
        (Int.ofNat r) ω.val).mp hω
      cases r with
      | zero =>
        have hz : laurentFormRes R p d φ 0 ω.val = 0 :=
          (congrArg (laurentFormRes R p d φ 0) hη).symm.trans
            (laurentFormRes_diff_zero R p d φ η)
        change laurentFormRes R p d φ 0 ω.val ∈ (deRhamFrobComplex R p L).boundaries 0
        rw [hz]
        exact Submodule.zero_mem _
      | succ r =>
        apply ((deRhamFrobComplex R p L).mem_boundaries_succ_iff (Int.ofNat r) _).mpr
        exact ⟨laurentFormRes R p d φ r η,
          (laurentFormRes_diff R p d φ r η).symm.trans
            (congrArg (laurentFormRes R p d φ (r + 1)) hη)⟩)

@[simp]
lemma laurentFormResH_mkH (r : ℕ) (ω : deRhamModule R L[T;T⁻¹] (r + 1))
    (hω : deRhamDiff R L[T;T⁻¹] (r + 1) ω = 0) :
    laurentFormResH R p d φ r
      ((deRhamFrobComplex R p L[T;T⁻¹]).mkH (Int.ofNat (r + 1)) ω hω) =
        (deRhamFrobComplex R p L).mkH (Int.ofNat r) (laurentFormRes R p d φ r ω)
          (laurentFormRes_closed R p d φ r ω hω) := rfl

end LaurentResidueCohomology

section TwistedCoordinateBases

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra R A]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]

/-- Base change of the coordinate differential basis along Frobenius. -/
def twistedEtaleKaehlerBasis :
    Module.Basis (Fin n) (FrobTwist R p A) (KaehlerDifferential R (FrobTwist R p A)) := by
  letI := FrobTwist.leftAlgebra R p A
  exact (Algebra.TensorProduct.basis (FrobTwist R p A) (etaleKaehlerBasis R p n φ)).map
    (FrobTwist.kaehlerBaseChange R p A)

lemma twistedEtaleKaehlerBasis_apply (i : Fin n) :
    twistedEtaleKaehlerBasis R p n φ i = KaehlerDifferential.D R (FrobTwist R p A)
      (FrobTwist.includeLeft R p A (φ (MvPolynomial.X i))) := by
  simp only [twistedEtaleKaehlerBasis, Module.Basis.map_apply,
    Algebra.TensorProduct.basis_apply, etaleKaehlerBasis_apply,
    FrobTwist.kaehlerBaseChange_tmul_D, one_smul]

/-- Coordinate wedge basis on the actual Frobenius twist. -/
def twistedEtaleFormBasis (r : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) r) (FrobTwist R p A)
      (deRhamModule R (FrobTwist R p A) r) :=
  (twistedEtaleKaehlerBasis R p n φ).exteriorPower r

lemma twistedEtaleFormBasis_map (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamMap (FrobTwist.map φ) r
      (polynomialTwistFormEquiv R p n r (polyFormBasis R n r S)) =
        twistedEtaleFormBasis R p n φ r S := by
  apply Subtype.ext
  change deRhamAlgMap (FrobTwist.map φ)
    ((deRhamMap (polynomialTwistEquiv R p (Fin n)).toAlgHom r
      (polyFormBasis R n r S)).val) = _
  rw [deRhamMap_coe, polyFormBasis_coe, deRhamAlgMap_ιMulti, deRhamAlgMap_ιMulti]
  simp only [twistedEtaleFormBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family,
    Function.comp_def, kaehlerMap_D,
    twistedEtaleKaehlerBasis_apply, FrobTwist.includeLeft_apply]
  apply congrArg (ExteriorAlgebra.ιMulti (FrobTwist R p A) r)
  funext i
  change KaehlerDifferential.D R (FrobTwist R p A)
    (FrobTwist.map φ ((polynomialTwistEquiv R p (Fin n))
      (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S i)))) = _
  rw [polynomialTwistEquiv_X, FrobTwist.map_tmul]

end TwistedCoordinateBases

namespace FrobTwist

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Scalar base change of a linear map, with the external right-factor base action. -/
def mapLinear (f : A →ₗ[R] B) : FrobTwist R p A →ₗ[R] FrobTwist R p B where
  toFun := TensorProduct.map f (LinearMap.id : FrobScalar R p →ₗ[R] FrobScalar R p)
  map_add' := (TensorProduct.map f LinearMap.id).map_add
  map_smul' r x := by
    induction x using FrobTwist.induction_on with
    | pure a s =>
      change TensorProduct.map f LinearMap.id (r • tmul R p A a s) =
        r • tmul R p B (f a) s
      rw [smul_tmul, smul_tmul]
      rfl
    | add x y hx hy =>
      let t := TensorProduct.map f (LinearMap.id : FrobScalar R p →ₗ[R] FrobScalar R p)
      exact ((congrArg t (smul_add r x y)).trans (t.map_add (r • x) (r • y))).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((smul_add (A := FrobTwist R p B) r (t x) (t y)).symm.trans
          (congrArg (fun z : FrobTwist R p B ↦ r • z) (t.map_add x y).symm)))

@[simp]
lemma mapLinear_tmul (f : A →ₗ[R] B) (a : A) (r : R) :
    mapLinear R p f (tmul R p A a r) = tmul R p B (f a) r := rfl

end FrobTwist

section TwistedLaurentResidue

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

/-- Laurent coefficient residue after actual scalar base change along Frobenius. -/
def laurentPolyResTwist : FrobTwist R p L[T;T⁻¹] →ₗ[R] FrobTwist R p L :=
  FrobTwist.mapLinear R p ((laurentPolyRes L).restrictScalars R)

/-- Residue on the Frobenius-twisted Kähler form modules, using the base-changed wedge bases. -/
def laurentFormResTwist (r : ℕ) :
    deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1) →ₗ[R]
      deRhamModule R (FrobTwist R p L) r := by
  classical
  exact ∑ S : Set.powersetCard (Fin d) r,
    ((LinearMap.toSpanSingleton (FrobTwist R p L) _
      (twistedEtaleFormBasis R p d φ r S)).restrictScalars R).comp
        ((laurentPolyResTwist R p).comp
          (((twistedEtaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)).coord
            (laurentWedgeIndex S)).restrictScalars R))

lemma laurentFormResTwist_apply (r : ℕ)
    (ω : deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1)) :
    laurentFormResTwist R p d φ r ω = ∑ S : Set.powersetCard (Fin d) r,
      laurentPolyResTwist R p ((twistedEtaleFormBasis R p (d + 1)
        (laurentFrobChart R d φ) (r + 1)).repr ω (laurentWedgeIndex S)) •
          twistedEtaleFormBasis R p d φ r S := by
  classical
  simp only [laurentFormResTwist, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply]

lemma laurentFormResTwist_basis (r : ℕ) (S : Set.powersetCard (Fin d) r)
    (f : FrobTwist R p L[T;T⁻¹]) :
    laurentFormResTwist R p d φ r
      (f • twistedEtaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1)
        (laurentWedgeIndex S)) =
      laurentPolyResTwist R p f • twistedEtaleFormBasis R p d φ r S := by
  classical
  rw [laurentFormResTwist_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    laurentWedgeIndex_injective.eq_iff]
  simp [apply_ite]

end TwistedLaurentResidue

section InverseCartierCoordinateRepresentatives

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {A : Type u} [CommRing A] [Algebra R A]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] A) [HasEtaleFrobSquare R p φ]

/-- The coordinate coefficient in the inverse-Cartier representative of a wedge. -/
def etaleInvCartierWeight (S : Finset (Fin n)) : A := ∏ i ∈ S, φ (MvPolynomial.X i) ^ (p - 1)

omit [CharP R p] [Fact p.Prime] [HasEtaleFrobSquare R p φ] in
lemma etaleInvCartierWeight_polynomial (S : Finset (Fin n)) :
    φ (polyCoefficientInvCartier R p S 1) = etaleInvCartierWeight R p n φ S := by
  classical
  have h : polyCoefficientInvCartier R p S 1 =
      ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (p - 1) := by
    rw [polyCoefficientInvCartier_one, MvPolynomial.prod_X_pow]
    apply congrArg (fun e : Fin n →₀ ℕ ↦ MvPolynomial.monomial e (1 : R))
    ext i
    simp [polyInvCartierExponent_apply, Finsupp.indicator_apply]
  rw [h]
  simp only [etaleInvCartierWeight, map_prod, map_pow]

lemma etaleInvCartier_basis_representative (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamMap φ r (polyInvCartierRepresentative R p n r (polyFormBasis R n r S)) =
      etaleInvCartierWeight R p n φ S.val • etaleFormBasis R p n φ r S := by
  rw [polyInvCartierRepresentative_basis, deRhamMap_smul,
    etaleInvCartierWeight_polynomial, etaleFormBasis_map]

lemma etaleInvCartier_basis_closed (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamDiff R A r
      (etaleInvCartierWeight R p n φ S.val • etaleFormBasis R p n φ r S) = 0 := by
  rw [← etaleInvCartier_basis_representative, ← deRhamMap_diff,
    polyInvCartierRepresentative_closed, map_zero]

/-- Inverse Cartier on the base-changed wedge basis, with its actual closed representative. -/
lemma invCartier_twistedEtaleFormBasis (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    invCartier R p A r (twistedEtaleFormBasis R p n φ r S) =
      (deRhamFrobComplex R p A).mkH (Int.ofNat r)
        (etaleInvCartierWeight R p n φ S.val • etaleFormBasis R p n φ r S)
          (etaleInvCartier_basis_closed R p n φ r S) := by
  rw [← twistedEtaleFormBasis_map, ← invCartier_natural, invCartier_polynomial_basis]
  unfold polyInvCartierClass
  rw [H_dR_local.map_mkH]
  exact congrArg (fun ω : (deRhamFrobComplex R p A).cycles (Int.ofNat r) ↦
    ((deRhamFrobComplex R p A).boundariesInCycles (Int.ofNat r)).mkQ ω)
      (Subtype.ext (etaleInvCartier_basis_representative R p n φ r S))

end InverseCartierCoordinateRepresentatives

section LaurentInverseCartierCoefficients

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]

lemma laurentPolyRes_C_mul (a : L) (f : L[T;T⁻¹]) :
    laurentPolyRes L (LaurentPolynomial.C a * f) = a * laurentPolyRes L f := by
  rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul]
  rfl

include R in
/-- The scalar Laurent residue identity underlying inverse Cartier. -/
lemma laurentPolyRes_pow_mul_T (f : L[T;T⁻¹]) :
    laurentPolyRes L (f ^ p * LaurentPolynomial.T ((p - 1 : ℕ) : ℤ)) =
      (laurentPolyRes L f) ^ p := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    change laurentPolyRes L (algebraFrobenius R p L[T;T⁻¹] (f + g) * _) =
      algebraFrobenius R p L (laurentPolyRes L (f + g))
    rw [map_add, add_mul, map_add]
    exact (congrArg₂ (· + ·) hf hg).trans (by rw [map_add, map_add]; rfl)
  | C_mul_T n a =>
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.mul_T_assoc]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have he : (p : ℤ) * n + ((p - 1 : ℕ) : ℤ) = laurentInvCartierExponent p n := by
      rw [Nat.cast_sub hp, Nat.cast_one]
      unfold laurentInvCartierExponent
      ring
    change (LaurentPolynomial.C (a ^ p) *
      LaurentPolynomial.T ((p : ℤ) * n + ((p - 1 : ℕ) : ℤ))).coeff (-1) =
        ((LaurentPolynomial.C a * LaurentPolynomial.T n).coeff (-1)) ^ p
    rw [he]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, laurentInvCartierExponent_eq_neg_one_iff]
    split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

/-- Residue commutes with relative Frobenius after the inverse-Cartier Laurent shift. -/
lemma laurentPolyRes_relFrob_mul_T (c : FrobTwist R p L[T;T⁻¹]) :
    laurentPolyRes L (relFrob R p L[T;T⁻¹] c * LaurentPolynomial.T ((p - 1 : ℕ) : ℤ)) =
      relFrob R p L (laurentPolyResTwist R p c) := by
  induction c using FrobTwist.induction_on with
  | pure f b =>
    rw [laurentPolyResTwist, FrobTwist.mapLinear_tmul]
    simp only [LinearMap.restrictScalars_apply, relFrob, FrobTwist.relFrob_tmul]
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower, laurentPolyRes_pow_mul_T R p]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

omit [CharP R p] [Fact p.Prime] [HasEtaleFrobSquare R p φ] in
lemma etaleInvCartierWeight_laurent (r : ℕ) (S : Set.powersetCard (Fin d) r) :
    etaleInvCartierWeight R p (d + 1) (laurentFrobChart R d φ) (laurentWedgeIndex S).val =
      LaurentPolynomial.C (etaleInvCartierWeight R p d φ S.val) *
        LaurentPolynomial.T ((p - 1 : ℕ) : ℤ) := by
  classical
  simp only [etaleInvCartierWeight, laurentWedgeIndex]
  rw [Finset.prod_insert (by simp)]
  simp only [Finset.prod_map, Fin.castSuccEmb_apply,
    laurentFrobChart_castSucc, laurentFrobChart_last, LaurentPolynomial.T_pow,
    mul_one, map_prod, map_pow]
  rw [mul_comm]

omit [HasEtaleFrobSquare R p φ] in
lemma laurentPolyRes_invCartier_weight (r : ℕ) (S : Set.powersetCard (Fin d) r)
    (c : FrobTwist R p L[T;T⁻¹]) :
    laurentPolyRes L (relFrob R p L[T;T⁻¹] c *
      etaleInvCartierWeight R p (d + 1) (laurentFrobChart R d φ) (laurentWedgeIndex S).val) =
        relFrob R p L (laurentPolyResTwist R p c) * etaleInvCartierWeight R p d φ S.val := by
  rw [etaleInvCartierWeight_laurent]
  rw [← mul_assoc, mul_comm (relFrob R p L[T;T⁻¹] c), mul_assoc, laurentPolyRes_C_mul,
    laurentPolyRes_relFrob_mul_T, mul_comm]

end LaurentInverseCartierCoefficients

section CartierLaurentCompatibility

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

lemma deRhamFrob_mkH_smul {A : Type u} [CommRing A] [Algebra R A]
    (r : ℕ) (c : FrobTwist R p A) (ω : deRhamModule R A r)
    (hω : deRhamDiff R A r ω = 0) :
    c • (deRhamFrobComplex R p A).mkH (Int.ofNat r) ω hω =
      (deRhamFrobComplex R p A).mkH (Int.ofNat r) (c • ω)
        (by
          change deRhamFrobDiff R p A r (c • ω) = 0
          exact ((deRhamFrobDiff R p A r).map_smul c ω).trans
            ((congrArg (c • ·) hω).trans (smul_zero c))) := rfl

variable {L : Type u} [CommRing L] [Algebra R L]
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]

lemma laurentFormResTwist_no_last (r : ℕ) (S : Set.powersetCard (Fin (d + 1)) (r + 1))
    (hS : Fin.last d ∉ S.val) (f : FrobTwist R p L[T;T⁻¹]) :
    laurentFormResTwist R p d φ r
      (f • twistedEtaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1) S) = 0 := by
  classical
  rw [laurentFormResTwist_apply]
  apply Finset.sum_eq_zero
  intro T _
  have hne : S ≠ laurentWedgeIndex T := by
    intro h
    apply hS
    rw [h]
    exact laurentWedgeIndex_last_mem T
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, hne, ite_false,
    smul_zero, map_zero, zero_smul]

/-- Inverse Cartier commutes with actual Laurent coefficient residue on local cohomology. -/
theorem invCartier_laurentFormRes (r : ℕ)
    (η : deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1)) :
    laurentFormResH R p d φ r (invCartier R p L[T;T⁻¹] (r + 1) η) =
      invCartier R p L r (laurentFormResTwist R p d φ r η) := by
  classical
  obtain ⟨x, rfl⟩ := (twistedEtaleFormBasis R p (d + 1)
    (laurentFrobChart R d φ) (r + 1)).repr.symm.surjective η
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single S c =>
    rw [Module.Basis.repr_symm_single]
    by_cases hS : Fin.last d ∈ S.val
    · obtain ⟨T, hT⟩ : ∃ T, laurentWedgeIndex T = S :=
        ⟨laurentEraseLast S hS, laurentWedgeIndex_eraseLast S hS⟩
      subst S
      rw [laurentFormResTwist_basis,
        (invCartier R p L[T;T⁻¹] (r + 1)).map_smul,
        (invCartier R p L r).map_smul, invCartier_twistedEtaleFormBasis,
        invCartier_twistedEtaleFormBasis, deRhamFrob_mkH_smul, deRhamFrob_mkH_smul]
      apply congrArg (fun ω : (deRhamFrobComplex R p L).cycles (Int.ofNat r) ↦
        ((deRhamFrobComplex R p L).boundariesInCycles (Int.ofNat r)).mkQ ω)
      apply Subtype.ext
      change laurentFormRes R p d φ r
        (relFrob R p L[T;T⁻¹] c • (_ • etaleFormBasis R p (d + 1)
          (laurentFrobChart R d φ) (r + 1) (laurentWedgeIndex T))) =
        relFrob R p L (laurentPolyResTwist R p c) •
          (etaleInvCartierWeight R p d φ T.val • etaleFormBasis R p d φ r T)
      rw [← mul_smul, laurentFormRes_basis, laurentPolyRes_invCartier_weight, mul_smul]
    · rw [laurentFormResTwist_no_last R p d φ r S hS, map_zero, map_smul,
        invCartier_twistedEtaleFormBasis, deRhamFrob_mkH_smul]
      have hz : laurentFormRes R p d φ r
          (c • (etaleInvCartierWeight R p (d + 1) (laurentFrobChart R d φ) S.val •
            etaleFormBasis R p (d + 1) (laurentFrobChart R d φ) (r + 1) S)) = 0 := by
        change laurentFormRes R p d φ r (relFrob R p L[T;T⁻¹] c • (_ • _)) = 0
        rw [← mul_smul, laurentFormRes_no_last R p d φ r S hS]
      exact congrArg ((deRhamFrobComplex R p L).boundariesInCycles (Int.ofNat r)).mkQ
        (Subtype.ext hz) |>.trans (map_zero _)

/-- Cartier on closed Laurent forms commutes with the actual form residue. -/
theorem etaleCartier_laurentFormRes (r : ℕ)
    (ω : deRhamModule R L[T;T⁻¹] (r + 1))
    (hω : deRhamDiff R L[T;T⁻¹] (r + 1) ω = 0) :
    etaleCartier R p d φ r
      ⟨laurentFormRes R p d φ r ω, laurentFormRes_closed R p d φ r ω hω⟩ =
        laurentFormResTwist R p d φ r
          (etaleCartier R p (d + 1) (laurentFrobChart R d φ) (r + 1) ⟨ω, hω⟩) := by
  apply (invCartier_bijective_of_frobSquare R p d φ r).injective
  rw [invCartier_etaleCartier, ← invCartier_laurentFormRes, invCartier_etaleCartier]
  rfl

end CartierLaurentCompatibility

section CartierCechPullback

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {X Y : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
variable {f : Y ⟶ X} (hf : f ≫ sX = sY)

/-- Pullback preserves closed section forms. -/
def closedDeRhamSecPullback {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : ℕ) :
    closedDeRhamSec sX U r →ₗ[R] closedDeRhamSec sY V r where
  toFun ω := ⟨deRhamMap (secPullback hf h) r ω.val, by
    change deRhamDiff R (Sec sY V) r (deRhamMap (secPullback hf h) r ω.val) = 0
    rw [← deRhamMap_diff, ω.property, map_zero]⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' a ω := Subtype.ext (map_smul _ a ω.val)

/-- Intrinsic Cartier commutes with a morphism of section rings, with independently chosen charts. -/
lemma closedDeRhamSecCartier_pullback {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (chartX : CartierFrobChart (R := R) p (Sec sX U))
    (chartY : CartierFrobChart (R := R) p (Sec sY V))
    (r : ℕ) (ω : closedDeRhamSec sX U r) :
    closedDeRhamSecCartier sY p V chartY r (closedDeRhamSecPullback hf h r ω) =
      deRhamMap (FrobTwist.map (secPullback hf h)) r
        (closedDeRhamSecCartier sX p U chartX r ω) := by
  let := chartX.square
  let := chartY.square
  exact etaleCartier_natural R p chartX.dimension chartX.coordinates
    chartY.dimension chartY.coordinates (secPullback hf h) r ⟨ω.val, ω.property⟩

variable (V : FinAffineCover X) (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ V.open_ i))

lemma cechPullback_inter_le (q : ℕ) (α : Fin (q + 1) → Fin V.m) :
    (V.pullbackOfAffine f hV).inter α ≤ f ⁻¹ᵁ V.inter α := by
  intro y hy
  apply (mem_opensInter V.open_ α (f.base y)).mpr
  intro k
  exact (opensInter_le (V.pullbackOfAffine f hV).open_ α k) hy

/-- Pullback on Čech cochains of closed forms, on the inverse-image affine cover. -/
def closedFormCechPullback (r q : ℕ) :
    closedFormCechObj sX V r q →ₗ[R]
      closedFormCechObj sY (V.pullbackOfAffine f hV) r q where
  toFun c := ⟨cechPullback hf (fun _ ↦ le_rfl) r q c.val, by
    funext α
    exact (closedDeRhamSecPullback hf (cechPullback_inter_le V hV q α) r
      (closedCechComponent sX c α)).property⟩
  map_add' c e := Subtype.ext (map_add _ c.val e.val)
  map_smul' a c := Subtype.ext (map_smul _ a c.val)

/-- Pullback on the Frobenius-twisted Čech coefficient system. -/
def frobCechPullback (r q : ℕ) :
    frobCechObj sX p V r q →ₗ[R] frobCechObj sY p (V.pullbackOfAffine f hV) r q where
  toFun c α := deRhamMap (FrobTwist.map
    (secPullback hf (cechPullback_inter_le V hV q α))) r (c α)
  map_add' c e := by funext α; exact map_add _ (c α) (e α)
  map_smul' a c := by funext α; exact map_smul _ a (c α)

/-- Componentwise Čech Cartier commutes with geometric pullback. -/
lemma cechCartierCochainOfEtale_pullback
    (CX : EtaleCartierCover sX p V)
    (CY : EtaleCartierCover sY p (V.pullbackOfAffine f hV))
    (r q : ℕ) (c : closedFormCechObj sX V r q) :
    cechCartierCochainOfEtale sY p (V.pullbackOfAffine f hV) r q (CY.chart q)
      (closedFormCechPullback hf V hV r q c) =
        frobCechPullback p hf V hV r q
          (cechCartierCochainOfEtale sX p V r q (CX.chart q) c) := by
  funext α
  exact closedDeRhamSecCartier_pullback p hf (cechPullback_inter_le V hV q α)
    (CX.chart q α) (CY.chart q α) r (closedCechComponent sX c α)

end CartierCechPullback

section FiniteLaurentTraceCompatibility

open scoped LaurentPolynomial

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [CommRing L] [Algebra R L]
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]
variable (d nF nE : ℕ) (φL : MvPolynomial (Fin d) R →ₐ[R] L)
variable (φF : MvPolynomial (Fin nF) R →ₐ[R] F)
variable (φE : MvPolynomial (Fin nE) R →ₐ[R] E)
variable [HasEtaleFrobSquare R p φL] [HasEtaleFrobSquare R p φF]
variable [HasEtaleFrobSquare R p φE]

include φF φE in
/-- The local finite-trace/residue square when the traced forms extend to the Laurent overlap.
The two extension equations record regularity, while injectivity identifies their Cartier images. -/
theorem etaleCartier_finiteDiffTrace_laurentFormRes (r : ℕ)
    (j : L[T;T⁻¹] →ₐ[R] F)
    (hinj : Function.Injective (deRhamMap (FrobTwist.map j) (r + 1)))
    (ω : deRhamModule R E (r + 1)) (hω : deRhamDiff R E (r + 1) ω = 0)
    (η : deRhamModule R L[T;T⁻¹] (r + 1))
    (hη : deRhamDiff R L[T;T⁻¹] (r + 1) η = 0)
    (htrace : deRhamMap j (r + 1) η = finiteDiffTrace R F E (r + 1) ω) :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    letI := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
    ∀ η' : deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1),
      deRhamMap (FrobTwist.map j) (r + 1) η' =
        finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) (r + 1)
          (etaleCartier R p nE φE (r + 1) ⟨ω, hω⟩) →
      etaleCartier R p d φL r
        ⟨laurentFormRes R p d φL r η, laurentFormRes_closed R p d φL r η hη⟩ =
          laurentFormResTwist R p d φL r η' := by
  let := FrobTwist.fieldOfFrobSquare R p F nF φF
  let := FrobTwist.fieldOfFrobSquare R p E nE φE
  let := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
  intro η' htrace'
  have he : etaleCartier R p (d + 1) (laurentFrobChart R d φL) (r + 1) ⟨η, hη⟩ = η' := by
    apply hinj
    calc
      _ = etaleCartier R p nF φF (r + 1)
          (closedFrobMap R p L[T;T⁻¹] j (r + 1) ⟨η, hη⟩) :=
        (etaleCartier_natural R p (d + 1) (laurentFrobChart R d φL)
          nF φF j (r + 1) ⟨η, hη⟩).symm
      _ = etaleCartier R p nF φF (r + 1)
          ⟨finiteDiffTrace R F E (r + 1) ω, finiteDiffTrace_closed R F E (r + 1) ω hω⟩ :=
        congrArg (etaleCartier R p nF φF (r + 1)) (Subtype.ext htrace)
      _ = _ := (etaleCartier_finiteDiffTrace R p F E nF nE φF φE (r + 1) ω hω).trans
        htrace'.symm
  exact (etaleCartier_laurentFormRes R p d φL r η hη).trans
    (congrArg (laurentFormResTwist R p d φL r) he)

end FiniteLaurentTraceCompatibility

section ClosedTwoOpenDescent

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of R)}
variable {U₀ Uinf : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {r : ℕ}

/-- An overlap lift whose overlap form and both affine splittings are closed. -/
structure ClosedTwoOpenLift (sX : X ⟶ Spec (CommRingCat.of R))
    (U₀ Uinf : X.Opens) {m : ℕ} (W : Fin m → X.Opens) (r : ℕ)
    (c : cechObj sX W r 1) extends TwoOpenLift sX U₀ Uinf W r c where
  closed₀ : cechFormDiff sX (fun i ↦ W i ⊓ U₀) r 0 b₀ = 0
  closedInf : cechFormDiff sX (fun i ↦ W i ⊓ Uinf) r 0 binf = 0
  closedOverlap : deRhamDiff R (Sec sX (U₀ ⊓ Uinf)) r θ₀inf = 0

/-- Vanishing in the next degree makes every ordinary overlap lift a closed lift.
The hypotheses include the opens supporting the affine splitting cochains. -/
def TwoOpenLift.closedOfTopDegree {c : cechObj sX W r 1}
    (a : TwoOpenLift sX U₀ Uinf W r c)
    (h₀ : ∀ α : Fin 1 → Fin m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ W i ⊓ U₀) α) (r + 1)))
    (hinf : ∀ α : Fin 1 → Fin m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ W i ⊓ Uinf) α) (r + 1)))
    [Subsingleton (deRhamSec sX (U₀ ⊓ Uinf) (r + 1))] :
    ClosedTwoOpenLift sX U₀ Uinf W r c where
  toTwoOpenLift := a
  closed₀ := by funext α; exact @Subsingleton.elim _ (h₀ α) _ _
  closedInf := by funext α; exact @Subsingleton.elim _ (hinf α) _ _
  closedOverlap := Subsingleton.elim _ _

/-- Affine Čech splitting supplies closed overlap lifts in top degree. -/
theorem exists_closedTwoOpenLift_of_topDegree [X.IsSeparated]
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X)
    (c : ClosedCechOne sX V r)
    (h₀ : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ U₀) α) (r + 1)))
    (hinf : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ Uinf) α) (r + 1)))
    [Subsingleton (deRhamSec sX (U₀ ⊓ Uinf) (r + 1))] :
    Nonempty (ClosedTwoOpenLift sX U₀ Uinf V.open_ r c.val) := by
  obtain ⟨a⟩ := exists_twoOpen_overlap_form sX hU₀ hUinf
    V.open_ V.isAffine V.covers r c.val c.cech_closed
  exact ⟨a.closedOfTopDegree h₀ hinf⟩

end ClosedTwoOpenDescent

section FrobeniusSectionRealization

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of R))
variable (sY : Y ⟶ Spec (CommRingCat.of R))

/-- A realization of the twisted section rings on a scheme. The open correspondence
and the section isomorphisms record the geometric Frobenius base change; no Cartier
or trace compatibility is part of this data. -/
structure FrobSectionModel where
  opens : X.Opens ≃o Y.Opens
  affine : ∀ U, IsAffineOpen U → IsAffineOpen (opens U)
  sections : ∀ U, FrobTwist R p (Sec sX U) ≃ₐ[R] Sec sY (opens U)
  natural : ∀ {U W : X.Opens} (h : W ≤ U),
    (sections W).toAlgHom.comp (FrobTwist.map (secRes sX h)) =
      (secRes sY (opens.monotone h)).comp (sections U).toAlgHom

namespace FrobSectionModel

variable {p sX sY} (B : FrobSectionModel p sX sY)

/-- The corresponding finite affine cover on the realized twist. -/
abbrev cover (V : FinAffineCover X) : FinAffineCover Y where
  m := V.m
  open_ i := B.opens (V.open_ i)
  isAffine i := B.affine _ (V.isAffine i)
  covers := by rw [← B.opens.map_iSup, V.covers, B.opens.map_top]

/-- Transport twisted forms, with an optional further open restriction. -/
def formMap {U : X.Opens} {W : Y.Opens} (h : W ≤ B.opens U) (r : ℕ) :
    frobDeRhamSec sX p U r →ₗ[R] deRhamSec sY W r :=
  (deRhamSecRes sY h r).comp (deRhamMap (B.sections U).toAlgHom r)

lemma formMap_res {U U' : X.Opens} {W : Y.Opens}
    (h : U' ≤ U) (hW : W ≤ B.opens U') (r : ℕ) (ω : frobDeRhamSec sX p U r) :
    B.formMap hW r (frobDeRhamSecRes sX p h r ω) =
      B.formMap (hW.trans (B.opens.monotone h)) r ω := by
  have he : deRhamMap (B.sections U').toAlgHom r
      (deRhamMap (FrobTwist.map (secRes sX h)) r ω) =
      deRhamSecRes sY (B.opens.monotone h) r
        (deRhamMap (B.sections U).toAlgHom r ω) := by
    calc
      _ = deRhamMap ((B.sections U').toAlgHom.comp (FrobTwist.map (secRes sX h))) r ω :=
        (LinearMap.congr_fun (deRhamMap_comp _ _ r) ω).symm
      _ = _ := (congrArg (fun f ↦ deRhamMap f r ω) (B.natural h)).trans
        (LinearMap.congr_fun (deRhamMap_comp _ _ r) ω)
  exact (congrArg (deRhamSecRes sY hW r) he).trans
    (deRhamSecRes_comp_apply sY _ _ r _)

lemma res_formMap {U : X.Opens} {W W' : Y.Opens}
    (h : W' ≤ W) (hW : W ≤ B.opens U) (r : ℕ) (ω : frobDeRhamSec sX p U r) :
    deRhamSecRes sY h r (B.formMap hW r ω) = B.formMap (h.trans hW) r ω := by
  change deRhamSecRes sY h r (deRhamSecRes sY hW r
    (deRhamMap (B.sections U).toAlgHom r ω)) = _
  exact deRhamSecRes_comp_apply sY h hW r (deRhamMap (B.sections U).toAlgHom r ω)

lemma inter_le {m : ℕ} {V : Fin m → X.Opens} {W : Fin m → Y.Opens}
    (h : ∀ i, W i ≤ B.opens (V i)) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter W α ≤ B.opens (opensInter V α) := by
  change (⨅ k, W (α k)) ≤ B.opens (⨅ k, V (α k))
  rw [B.opens.map_iInf]
  exact iInf_mono fun k ↦ h (α k)

/-- Transport on the actual twisted Čech coefficient complex. -/
def cochainMap (V : FinAffineCover X) (r q : ℕ) :
    frobCechObj sX p V r q →ₗ[R] cechObj sY (B.cover V).open_ r q where
  toFun c α := B.formMap (B.inter_le (fun _ ↦ le_rfl) α) r (c α)
  map_add' c d := by
    funext α
    exact (B.formMap (B.inter_le (fun _ ↦ le_rfl) α) r).map_add (c α) (d α)
  map_smul' a c := by
    funext α
    exact (B.formMap (B.inter_le (fun _ ↦ le_rfl) α) r).map_smul a (c α)

lemma cochainMap_diff (V : FinAffineCover X) (r q : ℕ)
    (c : frobCechObj sX p V r q) :
    cechDiff sY (B.cover V).open_ r q (B.cochainMap V r q c) =
      B.cochainMap V r (q + 1) (frobCechDiff sX p V r q c) := by
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamSecRes sY (opensInter_le_face (B.cover V).open_ α k) r
      (B.formMap (B.inter_le (fun _ ↦ le_rfl) (α ∘ k.succAbove)) r
        (c (α ∘ k.succAbove)))) =
      B.formMap (B.inter_le (fun _ ↦ le_rfl) α) r
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
          frobDeRhamSecRes sX p (opensInter_le_face V.open_ α k) r (c (α ∘ k.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, B.res_formMap, B.formMap_res]

/-- Realization of the twisted Čech complex as ordinary section cochains. -/
def complexMap (V : FinAffineCover X) (r : ℕ) :
    KChainMap (frobCechComplex sX p V r) (cechFormComplex sY (B.cover V) r) where
  f k := match k with
    | .ofNat q => B.cochainMap V r q
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat q => LinearMap.ext (B.cochainMap_diff V r q)
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Curve trace on twisted Čech cohomology, using the ordinary two-open descent
on the realized twist. Thus it is independent of all overlap lifts. -/
def trace [Y.IsSeparated] {U₀ Uinf : X.Opens}
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X) (r : ℕ)
    {T : Type u} [AddCommGroup T] [Module R T]
    (ρ : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) r T) :
    H_frobCech sX p V r 1 →ₗ[R] T :=
  (ρ.mapH (B.affine _ hU₀) (B.affine _ hUinf) (B.cover V)).comp
    ((B.complexMap V r).mapH 1)

lemma inf_le (U W : X.Opens) : B.opens U ⊓ B.opens W ≤ B.opens (U ⊓ W) :=
  le_of_eq (B.opens.map_inf U W).symm

/-- Cartier followed by realization and restriction. -/
def closedMap {r : ℕ} (C : ClosedCartierFamily sX p r)
    {U : X.Opens} {W : Y.Opens} (h : W ≤ B.opens U) :
    closedDeRhamSec sX U r →ₗ[R] deRhamSec sY W r :=
  (B.formMap h r).comp (C.onClosed U)

lemma closedMap_res {r : ℕ} (C : ClosedCartierFamily sX p r)
    {U U' : X.Opens} {W : Y.Opens} (h : U' ≤ U) (hW : W ≤ B.opens U')
    (ω : closedDeRhamSec sX U r) :
    B.closedMap C hW (closedDeRhamSecRes sX h r ω) =
      B.closedMap C (hW.trans (B.opens.monotone h)) ω := by
  change B.formMap hW r (C.onClosed _ (closedDeRhamSecRes sX h r ω)) = _
  rw [C.natural, B.formMap_res]
  rfl

lemma res_closedMap {r : ℕ} (C : ClosedCartierFamily sX p r)
    {U : X.Opens} {W W' : Y.Opens} (h : W' ≤ W) (hW : W ≤ B.opens U)
    (ω : closedDeRhamSec sX U r) :
    deRhamSecRes sY h r (B.closedMap C hW ω) = B.closedMap C (h.trans hW) ω :=
  B.res_formMap h hW r (C.onClosed U ω)

/-- A closed affine splitting remains a splitting after Cartier and realization. -/
lemma map_splitting {r m : ℕ} (C : ClosedCartierFamily sX p r)
    {W W' : Fin m → X.Opens} {Z Z' : Fin m → Y.Opens}
    (hW : ∀ i, W i ≤ W' i) (hZ : ∀ i, Z i ≤ Z' i)
    (h : ∀ i, Z i ≤ B.opens (W i)) (h' : ∀ i, Z' i ≤ B.opens (W' i))
    (b : cechObj sX W r 0) (c : cechObj sX W' r 1)
    (hb : cechFormDiff sX W r 0 b = 0) (hc : cechFormDiff sX W' r 1 c = 0)
    (he : cechDiff sX W r 0 b = cechRes sX hW r 1 c) :
    cechDiff sY Z r 0
      (fun α ↦ B.closedMap C (B.inter_le h α) ⟨b α, congrFun hb α⟩) =
        cechRes sY hZ r 1
          (fun α ↦ B.closedMap C (B.inter_le h' α) ⟨c α, congrFun hc α⟩) := by
  funext α
  have hs : (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
      closedDeRhamSecRes sX (opensInter_le_face W α k) r
        ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩) =
      closedDeRhamSecRes sX (iInf_mono fun k ↦ hW (α k)) r
        ⟨c α, congrFun hc α⟩ := by
    apply Subtype.ext
    calc
      _ = ∑ k : Fin 2, (closedDeRhamSec sX (opensInter W α) r).subtype
          ((-1 : ℤ) ^ k.val • closedDeRhamSecRes sX (opensInter_le_face W α k) r
            ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩) :=
        map_sum (closedDeRhamSec sX (opensInter W α) r).subtype _ Finset.univ
      _ = ∑ k : Fin 2, (-1 : ℤ) ^ k.val •
          deRhamSecRes sX (opensInter_le_face W α k) r (b (α ∘ k.succAbove)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact map_zsmul (closedDeRhamSec sX (opensInter W α) r).subtype
          ((-1 : ℤ) ^ k.val) (closedDeRhamSecRes sX (opensInter_le_face W α k) r
            ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩)
      _ = _ := congrFun he α
  let f := B.closedMap C (B.inter_le h α)
  have hterm (k : Fin 2) : deRhamSecRes sY (opensInter_le_face Z α k) r
      (B.closedMap C (B.inter_le h (α ∘ k.succAbove))
        ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩) =
      f (closedDeRhamSecRes sX (opensInter_le_face W α k) r
        ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩) :=
    (B.res_closedMap C (opensInter_le_face Z α k) (B.inter_le h (α ∘ k.succAbove)) _).trans
      (B.closedMap_res C (opensInter_le_face W α k) (B.inter_le h α) _).symm
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
      deRhamSecRes sY (opensInter_le_face Z α k) r
        (B.closedMap C (B.inter_le h (α ∘ k.succAbove))
          ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩)) =
    deRhamSecRes sY (iInf_mono fun k ↦ hZ (α k)) r
      (B.closedMap C (B.inter_le h' α) ⟨c α, congrFun hc α⟩)
  have hsum : (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
      deRhamSecRes sY (opensInter_le_face Z α k) r
        (B.closedMap C (B.inter_le h (α ∘ k.succAbove))
          ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩)) =
      ∑ k : Fin 2, f ((-1 : ℤ) ^ k.val •
        closedDeRhamSecRes sX (opensInter_le_face W α k) r
          ⟨b (α ∘ k.succAbove), congrFun hb (α ∘ k.succAbove)⟩) := by
    apply Finset.sum_congr rfl
    intro k _
    exact (congrArg (((-1 : ℤ) ^ k.val) • ·) (hterm k)).trans
      (map_zsmul f ((-1 : ℤ) ^ k.val) _).symm
  have hfinish := (B.closedMap_res C (iInf_mono fun k ↦ hW (α k)) (B.inter_le h α)
    ⟨c α, congrFun hc α⟩).trans
    (B.res_closedMap C (iInf_mono fun k ↦ hZ (α k)) (B.inter_le h' α)
      ⟨c α, congrFun hc α⟩).symm
  exact hsum.trans ((map_sum f _ Finset.univ).symm.trans ((congrArg f hs).trans hfinish))

end FrobSectionModel

variable {p sX sY}

/-- Cartier transports a closed overlap lift to an ordinary overlap lift on the twist.
The construction uses only naturality and the three equations of the original lift. -/
def ClosedTwoOpenLift.cartier (B : FrobSectionModel p sX sY)
    {r : ℕ} (C : ClosedCartierFamily sX p r) {U₀ Uinf : X.Opens}
    (V : FinAffineCover X) (c : ClosedCechOne sX V r)
    (a : ClosedTwoOpenLift sX U₀ Uinf V.open_ r c.val) :
    TwoOpenLift sY (B.opens U₀) (B.opens Uinf) (B.cover V).open_ r
      (B.cochainMap V r 1 (cechCartierCochain sX p C V 1 ⟨c.val, c.deRham_closed⟩)) where
  b₀ α := B.closedMap C (B.inter_le (fun i ↦ B.inf_le (V.open_ i) U₀) α)
    ⟨a.b₀ α, congrFun a.closed₀ α⟩
  binf α := B.closedMap C (B.inter_le (fun i ↦ B.inf_le (V.open_ i) Uinf) α)
    ⟨a.binf α, congrFun a.closedInf α⟩
  θ₀inf := B.closedMap C (B.inf_le U₀ Uinf) ⟨a.θ₀inf, a.closedOverlap⟩
  hb₀ := B.map_splitting C (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
    (fun i ↦ B.inf_le (V.open_ i) U₀) (fun _ ↦ le_rfl)
    a.b₀ c.val a.closed₀ c.deRham_closed a.hb₀
  hbinf := B.map_splitting C (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
    (fun i ↦ B.inf_le (V.open_ i) Uinf) (fun _ ↦ le_rfl)
    a.binf c.val a.closedInf c.deRham_closed a.hbinf
  hθ := by
    funext α
    have hs : closedDeRhamSecRes sX
        (opensInter_le_of_le (fun _ ↦ inf_le_right) α) r
        ⟨a.θ₀inf, a.closedOverlap⟩ =
      closedDeRhamSecRes sX
        (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_left) r
        ⟨a.b₀ α, congrFun a.closed₀ α⟩ -
      closedDeRhamSecRes sX
        (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_right) r
        ⟨a.binf α, congrFun a.closedInf α⟩ := Subtype.ext (congrFun a.hθ α)
    let hM := B.inter_le
      (fun i ↦ (inf_le_inf_left (B.opens (V.open_ i)) (B.inf_le U₀ Uinf)).trans
        (B.inf_le (V.open_ i) (U₀ ⊓ Uinf))) α
    let f := B.closedMap C hM
    have ht := (B.closedMap_res C
      (opensInter_le_of_le (V := fun i ↦ V.open_ i ⊓ (U₀ ⊓ Uinf))
        (fun _ ↦ inf_le_right) α) hM ⟨a.θ₀inf, a.closedOverlap⟩).trans
      (B.res_closedMap C
        (opensInter_le_of_le (V := fun i ↦ B.opens (V.open_ i) ⊓
          (B.opens U₀ ⊓ B.opens Uinf)) (fun _ ↦ inf_le_right) α)
        (B.inf_le U₀ Uinf) ⟨a.θ₀inf, a.closedOverlap⟩).symm
    have h0 := (B.closedMap_res C
      (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_left) hM
      ⟨a.b₀ α, congrFun a.closed₀ α⟩).trans
      (B.res_closedMap C
        (iInf_mono fun k ↦ inf_le_inf_left (B.opens (V.open_ (α k))) inf_le_left)
        (B.inter_le (fun i ↦ B.inf_le (V.open_ i) U₀) α)
        ⟨a.b₀ α, congrFun a.closed₀ α⟩).symm
    have hi := (B.closedMap_res C
      (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_right) hM
      ⟨a.binf α, congrFun a.closedInf α⟩).trans
      (B.res_closedMap C
        (iInf_mono fun k ↦ inf_le_inf_left (B.opens (V.open_ (α k))) inf_le_right)
        (B.inter_le (fun i ↦ B.inf_le (V.open_ i) Uinf) α)
        ⟨a.binf α, congrFun a.closedInf α⟩).symm
    let x0 : closedDeRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ (U₀ ⊓ Uinf)) α) r :=
      closedDeRhamSecRes sX
      (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_left) r
      ⟨a.b₀ α, congrFun a.closed₀ α⟩
    let xi : closedDeRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ (U₀ ⊓ Uinf)) α) r :=
      closedDeRhamSecRes sX
      (iInf_mono fun k ↦ inf_le_inf_left (V.open_ (α k)) inf_le_right) r
      ⟨a.binf α, congrFun a.closedInf α⟩
    have hfsub : f (x0 - xi) = f x0 - f xi := map_sub f x0 xi
    exact ht.symm.trans ((congrArg f hs).trans
      (hfsub.trans (congrArg₂ (· - ·) h0 hi)))

namespace FrobSectionModel

variable (B : FrobSectionModel p sX sY)

/-- Evaluation of twisted curve trace on a Cartier cocycle using any closed lift. -/
lemma trace_cartierH [Y.IsSeparated] {r : ℕ} (C : ClosedCartierFamily sX p r)
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (V : FinAffineCover X) {T : Type u} [AddCommGroup T] [Module R T]
    (ρ : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) r T)
    (c : ClosedCechOne sX V r) (a : ClosedTwoOpenLift sX U₀ Uinf V.open_ r c.val) :
    B.trace hU₀ hUinf V r ρ (c.cartierH sX p C) =
      ρ.residue (B.closedMap C (B.inf_le U₀ Uinf) ⟨a.θ₀inf, a.closedOverlap⟩) := by
  let z := cechCartierCochain sX p C V 1 ⟨c.val, c.deRham_closed⟩
  have hz : cechDiff sY (B.cover V).open_ r 1 (B.cochainMap V r 1 z) = 0 :=
    (B.cochainMap_diff V r 1 z).trans
      ((congrArg (B.cochainMap V r 2) (cechCartier_closed sX p C c)).trans (map_zero _))
  exact ρ.mapH_mkH (B.affine _ hU₀) (B.affine _ hUinf) (B.cover V)
    (B.cochainMap V r 1 z) hz (a.cartier B C V c)

end FrobSectionModel

end FrobeniusSectionRealization

section CartierTwoOpenTrace

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra R L]
variable {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
variable (B : FrobSectionModel p sX sY) {U₀ Uinf : X.Opens}
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]
variable (r : ℕ) (C : ClosedCartierFamily sX p (r + 1))
variable (ρ : TwoOpenResidue sX U₀ Uinf (r + 1) (deRhamModule R L r))
variable (ρ' : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) (r + 1)
  (deRhamModule R (FrobTwist R p L) r))

/-- Local input for Cartier descent. The finite-trace/Laurent constructor below
proves these two properties from extension and coefficient-residue equations. -/
structure CartierResidueCompatibility : Prop where
  closed : ∀ θ : closedDeRhamSec sX (U₀ ⊓ Uinf) (r + 1),
    deRhamDiff R L r (ρ.residue θ.val) = 0
  commutes : ∀ θ : closedDeRhamSec sX (U₀ ⊓ Uinf) (r + 1),
    etaleCartier R p d φ r ⟨ρ.residue θ.val, closed θ⟩ =
      ρ'.residue (B.closedMap C (B.inf_le U₀ Uinf) θ)

variable {p B d φ r C ρ ρ'}

omit [Y.IsSeparated] in
/-- The output of the ordinary curve trace is closed whenever its overlap lift is closed. -/
lemma CartierResidueCompatibility.trace_closed
    (H : CartierResidueCompatibility p B d φ r C ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X)
    (c : ClosedCechOne sX V (r + 1))
    (a : ClosedTwoOpenLift sX U₀ Uinf V.open_ (r + 1) c.val) :
    deRhamDiff R L r (curveTrace sX hU₀ hUinf V r ρ c.toH_cech) = 0 := by
  exact (congrArg (deRhamDiff R L r)
    (ρ.mapH_mkH hU₀ hUinf V c.val c.cech_closed a.toTwoOpenLift)).trans
      (H.closed ⟨a.θ₀inf, a.closedOverlap⟩)

/-- Cartier commutes with the descended two-open curve trace for every closed overlap lift. -/
theorem etaleCartier_twoOpenResidue
    (H : CartierResidueCompatibility p B d φ r C ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X)
    (c : ClosedCechOne sX V (r + 1))
    (a : ClosedTwoOpenLift sX U₀ Uinf V.open_ (r + 1) c.val) :
    etaleCartier R p d φ r
      ⟨curveTrace sX hU₀ hUinf V r ρ c.toH_cech, H.trace_closed hU₀ hUinf V c a⟩ =
        B.trace hU₀ hUinf V (r + 1) ρ' (c.cartierH sX p C) := by
  have he := ρ.mapH_mkH hU₀ hUinf V c.val c.cech_closed a.toTwoOpenLift
  exact (congrArg (etaleCartier R p d φ r) (Subtype.ext he)).trans
    ((H.commutes ⟨a.θ₀inf, a.closedOverlap⟩).trans
      (B.trace_cartierH C hU₀ hUinf V ρ' c a).symm)

/-- In top degree no choice of a closed affine splitting is required. -/
theorem etaleCartier_twoOpenResidue_of_topDegree
    (H : CartierResidueCompatibility p B d φ r C ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X)
    (c : ClosedCechOne sX V (r + 1))
    (h₀ : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ U₀) α) (r + 1 + 1)))
    (hinf : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX (opensInter (fun i ↦ V.open_ i ⊓ Uinf) α) (r + 1 + 1)))
    [Subsingleton (deRhamSec sX (U₀ ⊓ Uinf) (r + 1 + 1))] :
    ∃ hclosed : deRhamDiff R L r (curveTrace sX hU₀ hUinf V r ρ c.toH_cech) = 0,
      etaleCartier R p d φ r ⟨curveTrace sX hU₀ hUinf V r ρ c.toH_cech, hclosed⟩ =
        B.trace hU₀ hUinf V (r + 1) ρ' (c.cartierH sX p C) := by
  obtain ⟨a⟩ := exists_closedTwoOpenLift_of_topDegree hU₀ hUinf V c h₀ hinf
  exact ⟨H.trace_closed hU₀ hUinf V c a, etaleCartier_twoOpenResidue H hU₀ hUinf V c a⟩

end CartierTwoOpenTrace

section FiniteLaurentTwoOpenTrace

open CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra R L]
variable {X Y : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of R)} {sY : Y ⟶ Spec (CommRingCat.of R)}
variable (B : FrobSectionModel p sX sY) {U₀ Uinf : X.Opens}
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]
variable (r : ℕ) (C : ClosedCartierFamily sX p (r + 1))
variable (ρ : TwoOpenResidue sX U₀ Uinf (r + 1) (deRhamModule R L r))
variable (ρ' : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) (r + 1)
  (deRhamModule R (FrobTwist R p L) r))
variable (F E : Type u) [Field F] [Field E]
variable [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
variable [Module.Finite F E] [Algebra.IsSeparable F E]
variable (nF nE : ℕ) (φF : MvPolynomial (Fin nF) R →ₐ[R] F)
variable (φE : MvPolynomial (Fin nE) R →ₐ[R] E)
variable [HasEtaleFrobSquare R p φF] [HasEtaleFrobSquare R p φE]

include φF φE in
/-- Construct the local input for curve-trace descent from finite differential trace
and actual Laurent forms. The hypotheses describe extension to the Laurent overlap
and identification of the two residues; none asserts Cartier compatibility. -/
theorem CartierResidueCompatibility.ofFiniteLaurentTrace
    (chart : CartierFrobChart (R := R) p (Sec sX (U₀ ⊓ Uinf)))
    (hC : C.onClosed (U₀ ⊓ Uinf) = closedDeRhamSecCartier sX p (U₀ ⊓ Uinf) chart (r + 1))
    (generic : Sec sX (U₀ ⊓ Uinf) →ₐ[R] E) (j : L[T;T⁻¹] →ₐ[R] F)
    (hinj : Function.Injective (deRhamMap (FrobTwist.map j) (r + 1)))
    (extend : deRhamSec sX (U₀ ⊓ Uinf) (r + 1) →ₗ[R]
      deRhamModule R L[T;T⁻¹] (r + 1))
    (hclosed : ∀ θ : closedDeRhamSec sX (U₀ ⊓ Uinf) (r + 1),
      deRhamDiff R L[T;T⁻¹] (r + 1) (extend θ.val) = 0)
    (htrace : ∀ θ, deRhamMap j (r + 1) (extend θ) =
      finiteDiffTrace R F E (r + 1) (deRhamMap generic (r + 1) θ))
    (hres : ∀ θ, ρ.residue θ = laurentFormRes R p d φ r (extend θ)) :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    letI := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
    ∀ extend' : frobDeRhamSec sX p (U₀ ⊓ Uinf) (r + 1) →ₗ[R]
      deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1),
    (∀ θ, deRhamMap (FrobTwist.map j) (r + 1) (extend' θ) =
      finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) (r + 1)
        (deRhamMap (FrobTwist.map generic) (r + 1) θ)) →
    (∀ θ, ρ'.residue (B.formMap (B.inf_le U₀ Uinf) (r + 1) θ) =
      laurentFormResTwist R p d φ r (extend' θ)) →
    CartierResidueCompatibility p B d φ r C ρ ρ' := by
  let := FrobTwist.fieldOfFrobSquare R p F nF φF
  let := FrobTwist.fieldOfFrobSquare R p E nE φE
  let := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
  let := chart.square
  intro extend' htrace' hres'
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hres]
    exact laurentFormRes_closed R p d φ r (extend θ.val) (hclosed θ)
  · have hω : deRhamDiff R E (r + 1) (deRhamMap generic (r + 1) θ.val) = 0 := by
      rw [← deRhamMap_diff, θ.property, map_zero]
    have hn : etaleCartier R p nE φE (r + 1)
        ⟨deRhamMap generic (r + 1) θ.val, hω⟩ =
      deRhamMap (FrobTwist.map generic) (r + 1) (C.onClosed (U₀ ⊓ Uinf) θ) := by
      rw [hC]
      exact etaleCartier_natural R p chart.dimension chart.coordinates nE φE generic
        (r + 1) ⟨θ.val, θ.property⟩
    have ht : deRhamMap (FrobTwist.map j) (r + 1)
        (extend' (C.onClosed (U₀ ⊓ Uinf) θ)) =
      finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) (r + 1)
        (etaleCartier R p nE φE (r + 1) ⟨deRhamMap generic (r + 1) θ.val, hω⟩) := by
      rw [hn]
      exact htrace' _
    have he := etaleCartier_finiteDiffTrace_laurentFormRes R p F E d nF nE φ φF φE
      r j hinj (deRhamMap generic (r + 1) θ.val) hω (extend θ.val) (hclosed θ)
      (htrace θ.val) (extend' (C.onClosed (U₀ ⊓ Uinf) θ)) ht
    exact (congrArg (etaleCartier R p d φ r) (Subtype.ext (hres θ.val))).trans
      (he.trans (hres' (C.onClosed (U₀ ⊓ Uinf) θ)).symm)

include φF φE in
/-- Specialization to the finite-differential-trace residue used by `CurveTrace`.
The expansion hypothesis identifies its coefficient residue with the Laurent-form residue. -/
theorem CartierResidueCompatibility.ofFiniteDiffTrace
    (chart : CartierFrobChart (R := R) p (Sec sX (U₀ ⊓ Uinf)))
    (hC : C.onClosed (U₀ ⊓ Uinf) = closedDeRhamSecCartier sX p (U₀ ⊓ Uinf) chart (r + 1))
    (generic : Sec sX (U₀ ⊓ Uinf) →ₐ[R] E) (j : L[T;T⁻¹] →ₐ[R] F)
    (hinj : Function.Injective (deRhamMap (FrobTwist.map j) (r + 1)))
    (extend : deRhamSec sX (U₀ ⊓ Uinf) (r + 1) →ₗ[R]
      deRhamModule R L[T;T⁻¹] (r + 1))
    (hclosed : ∀ θ : closedDeRhamSec sX (U₀ ⊓ Uinf) (r + 1),
      deRhamDiff R L[T;T⁻¹] (r + 1) (extend θ.val) = 0)
    (htrace : ∀ θ, deRhamMap j (r + 1) (extend θ) =
      finiteDiffTrace R F E (r + 1) (deRhamMap generic (r + 1) θ))
    (expand : deRhamModule R F (r + 1) →ₗ[R] LaurentSeries (deRhamModule R L r))
    (h₀ : ∀ (θ : deRhamSec sX U₀ (r + 1)) (n : ℤ), n < 0 →
      (expand (finiteDiffTrace R F E (r + 1)
        (deRhamMap generic (r + 1) (deRhamSecRes sX inf_le_left (r + 1) θ)))).coeff n = 0)
    (hinf : ∀ (θ : deRhamSec sX Uinf (r + 1)) (n : ℤ), -2 < n →
      (expand (finiteDiffTrace R F E (r + 1)
        (deRhamMap generic (r + 1) (deRhamSecRes sX inf_le_right (r + 1) θ)))).coeff n = 0)
    (hres : ∀ θ, laurentResModule R (deRhamModule R L r)
      (expand (finiteDiffTrace R F E (r + 1) (deRhamMap generic (r + 1) θ))) =
        laurentFormRes R p d φ r (extend θ)) :
    letI := FrobTwist.fieldOfFrobSquare R p F nF φF
    letI := FrobTwist.fieldOfFrobSquare R p E nE φE
    letI := FrobTwist.isSeparable_of_frobSquares R p F E nF nE φF φE
    ∀ extend' : frobDeRhamSec sX p (U₀ ⊓ Uinf) (r + 1) →ₗ[R]
      deRhamModule R (FrobTwist R p L[T;T⁻¹]) (r + 1),
    (∀ θ, deRhamMap (FrobTwist.map j) (r + 1) (extend' θ) =
      finiteDiffTrace R (FrobTwist R p F) (FrobTwist R p E) (r + 1)
        (deRhamMap (FrobTwist.map generic) (r + 1) θ)) →
    (∀ θ, ρ'.residue (B.formMap (B.inf_le U₀ Uinf) (r + 1) θ) =
      laurentFormResTwist R p d φ r (extend' θ)) →
    CartierResidueCompatibility p B d φ r C
      (TwoOpenResidue.ofFiniteDiffTrace sX U₀ Uinf r generic expand h₀ hinf) ρ' :=
  CartierResidueCompatibility.ofFiniteLaurentTrace p B d φ r C
    (TwoOpenResidue.ofFiniteDiffTrace sX U₀ Uinf r generic expand h₀ hinf) ρ'
    F E nF nE φF φE chart hC generic j hinj extend hclosed htrace hres

end FiniteLaurentTwoOpenTrace

section CartierCurveTracePullback

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {X Z : Scheme.{u}}
variable {sX : X ⟶ Spec (CommRingCat.of R)} {sZ : Z ⟶ Spec (CommRingCat.of R)}
variable {g : X ⟶ Z} (hg : g ≫ sZ = sX)
variable (V : FinAffineCover Z) (hV : ∀ i, IsAffineOpen (g ⁻¹ᵁ V.open_ i))

/-- Pullback of a cocycle closed for both the Čech and de Rham differentials. -/
def ClosedCech.pullback {r q : ℕ} (c : ClosedCech sZ V r q) :
    ClosedCech sX (V.pullbackOfAffine g hV) r q where
  val := cechPullback hg (fun _ ↦ le_rfl) r q c.val
  cech_closed :=
    (cechDiff_cechPullback hg (V := fun i ↦ g ⁻¹ᵁ V.open_ i)
      (W := V.open_) (fun _ ↦ le_rfl) r q c.val).trans
        (by rw [c.cech_closed, map_zero]; rfl)
  deRham_closed := (closedFormCechPullback hg V hV r q ⟨c.val, c.deRham_closed⟩).property

/-- The existing geometric trace pullback theorem applied to a closed Čech representative. -/
lemma TwoOpenResidue.mapH_closed_pullback [Z.IsSeparated] [X.IsSeparated]
    {U₀ Uinf : Z.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (h₀ : IsAffineOpen (g ⁻¹ᵁ U₀)) (hinf : IsAffineOpen (g ⁻¹ᵁ Uinf))
    {r : ℕ} {T T' : Type u} [AddCommGroup T] [Module R T]
    [AddCommGroup T'] [Module R T']
    (ρ : TwoOpenResidue sZ U₀ Uinf r T)
    (ρ' : TwoOpenResidue sX (g ⁻¹ᵁ U₀) (g ⁻¹ᵁ Uinf) r T') (j : T →ₗ[R] T')
    (hj : ∀ θ, ρ'.residue (deRhamMap (secPullback hg
      (U := U₀ ⊓ Uinf) (V := g ⁻¹ᵁ U₀ ⊓ g ⁻¹ᵁ Uinf) (fun _ hx ↦ hx)) r θ) =
        j (ρ.residue θ)) (c : ClosedCechOne sZ V r) :
    ρ'.mapH h₀ hinf (V.pullbackOfAffine g hV) (c.pullback hg V hV).toH_cech =
      j (ρ.mapH hU₀ hUinf V c.toH_cech) := by
  obtain ⟨_, he⟩ := ρ.mapH_pullback hU₀ hUinf V hg h₀ hinf hV ρ' j hj c.val c.cech_closed
  exact he

/-- The pulled-back Cartier cocycle is closed in the twisted Čech complex. -/
lemma frobCechPullback_cartier_closed
    (chartsZ : ∀ U, CartierFrobChart (R := R) p (Sec sZ U))
    (chartsX : ∀ U, CartierFrobChart (R := R) p (Sec sX U))
    {r q : ℕ} (c : ClosedCech sZ V r q) :
    frobCechDiff sX p (V.pullbackOfAffine g hV) r q
      (frobCechPullback p hg V hV r q
        (cechCartierCochain sZ p (ClosedCartierFamily.ofEtale sZ p chartsZ r)
          V q ⟨c.val, c.deRham_closed⟩)) = 0 := by
  let CZ : EtaleCartierCover sZ p V := ⟨fun _ α ↦ chartsZ (V.inter α)⟩
  let CX : EtaleCartierCover sX p (V.pullbackOfAffine g hV) :=
    ⟨fun _ α ↦ chartsX ((V.pullbackOfAffine g hV).inter α)⟩
  have he := cechCartierCochainOfEtale_pullback p hg V hV CZ CX r q
    ⟨c.val, c.deRham_closed⟩
  exact (congrArg (frobCechDiff sX p (V.pullbackOfAffine g hV) r q) he).symm.trans
    (cechCartier_closed sX p (ClosedCartierFamily.ofEtale sX p chartsX r)
      (c.pullback hg V hV))

/-- Pullback naturality for the actual twisted Čech class of Cartier. -/
lemma ClosedCech.cartierH_pullback
    (chartsZ : ∀ U, CartierFrobChart (R := R) p (Sec sZ U))
    (chartsX : ∀ U, CartierFrobChart (R := R) p (Sec sX U))
    {r q : ℕ} (c : ClosedCech sZ V r q) :
    (c.pullback hg V hV).cartierH sX p (ClosedCartierFamily.ofEtale sX p chartsX r) =
      (frobCechComplex sX p (V.pullbackOfAffine g hV) r).mkH (Int.ofNat q)
        (frobCechPullback p hg V hV r q
          (cechCartierCochain sZ p (ClosedCartierFamily.ofEtale sZ p chartsZ r)
            V q ⟨c.val, c.deRham_closed⟩))
        (frobCechPullback_cartier_closed p hg V hV chartsZ chartsX c) := by
  apply congrArg ((frobCechComplex sX p (V.pullbackOfAffine g hV) r).boundariesInCycles
    (Int.ofNat q)).mkQ
  apply Subtype.ext
  exact cechCartierCochainOfEtale_pullback p hg V hV
    ⟨fun _ α ↦ chartsZ (V.inter α)⟩
    ⟨fun _ α ↦ chartsX ((V.pullbackOfAffine g hV).inter α)⟩ r q
    ⟨c.val, c.deRham_closed⟩

variable {L : Type u} [Field L] [Algebra R L]
variable {Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
variable {sY : Y ⟶ Spec (CommRingCat.of R)}
variable (B : FrobSectionModel p sX sY) {U₀ Uinf : X.Opens}
variable (d : ℕ) (φ : MvPolynomial (Fin d) R →ₐ[R] L) [HasEtaleFrobSquare R p φ]
variable (r : ℕ)
variable (chartsZ : ∀ U, CartierFrobChart (R := R) p (Sec sZ U))
variable (chartsX : ∀ U, CartierFrobChart (R := R) p (Sec sX U))
variable (ρ : TwoOpenResidue sX U₀ Uinf (r + 1) (deRhamModule R L r))
variable (ρ' : TwoOpenResidue sY (B.opens U₀) (B.opens Uinf) (r + 1)
  (deRhamModule R (FrobTwist R p L) r))

/-- Curve-trace Cartier compatibility after pullback, with the right-hand side
represented by the Frobenius-twisted pullback of the Cartier cocycle on the source. -/
theorem etaleCartier_curveTrace_pullback
    (H : CartierResidueCompatibility p B d φ r
      (ClosedCartierFamily.ofEtale sX p chartsX (r + 1)) ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (β : ClosedCechOne sZ V (r + 1))
    (a : ClosedTwoOpenLift sX U₀ Uinf (V.pullbackOfAffine g hV).open_ (r + 1)
      (β.pullback hg V hV).val) :
    ∃ hclosed : deRhamDiff R L r
      (curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) r ρ
        (β.pullback hg V hV).toH_cech) = 0,
      etaleCartier R p d φ r
        ⟨curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) r ρ
          (β.pullback hg V hV).toH_cech, hclosed⟩ =
        B.trace hU₀ hUinf (V.pullbackOfAffine g hV) (r + 1) ρ'
          ((frobCechComplex sX p (V.pullbackOfAffine g hV) (r + 1)).mkH 1
            (frobCechPullback p hg V hV (r + 1) 1
              (cechCartierCochain sZ p (ClosedCartierFamily.ofEtale sZ p chartsZ (r + 1))
                V 1 ⟨β.val, β.deRham_closed⟩))
            (frobCechPullback_cartier_closed p hg V hV chartsZ chartsX β)) := by
  refine ⟨H.trace_closed hU₀ hUinf _ _ a, ?_⟩
  exact (etaleCartier_twoOpenResidue H hU₀ hUinf _ _ a).trans
    (congrArg (B.trace hU₀ hUinf (V.pullbackOfAffine g hV) (r + 1) ρ')
      (β.cartierH_pullback p hg V hV chartsZ chartsX))

/-- The pullback form of `(CT)` in top degree, with affine splitting constructed automatically. -/
theorem etaleCartier_curveTrace_pullback_of_topDegree
    (H : CartierResidueCompatibility p B d φ r
      (ClosedCartierFamily.ofEtale sX p chartsX (r + 1)) ρ ρ')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (β : ClosedCechOne sZ V (r + 1))
    (h₀ : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX
        (opensInter (fun i ↦ g ⁻¹ᵁ V.open_ i ⊓ U₀) α) (r + 1 + 1)))
    (hinf : ∀ α : Fin 1 → Fin V.m,
      Subsingleton (deRhamSec sX
        (opensInter (fun i ↦ g ⁻¹ᵁ V.open_ i ⊓ Uinf) α) (r + 1 + 1)))
    [Subsingleton (deRhamSec sX (U₀ ⊓ Uinf) (r + 1 + 1))] :
    ∃ hclosed : deRhamDiff R L r
      (curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) r ρ
        (β.pullback hg V hV).toH_cech) = 0,
      etaleCartier R p d φ r
        ⟨curveTrace sX hU₀ hUinf (V.pullbackOfAffine g hV) r ρ
          (β.pullback hg V hV).toH_cech, hclosed⟩ =
        B.trace hU₀ hUinf (V.pullbackOfAffine g hV) (r + 1) ρ'
          ((frobCechComplex sX p (V.pullbackOfAffine g hV) (r + 1)).mkH 1
            (frobCechPullback p hg V hV (r + 1) 1
              (cechCartierCochain sZ p (ClosedCartierFamily.ofEtale sZ p chartsZ (r + 1))
                V 1 ⟨β.val, β.deRham_closed⟩))
            (frobCechPullback_cartier_closed p hg V hV chartsZ chartsX β)) := by
  obtain ⟨a⟩ := exists_closedTwoOpenLift_of_topDegree hU₀ hUinf
    (V.pullbackOfAffine g hV) (β.pullback hg V hV) h₀ hinf
  exact etaleCartier_curveTrace_pullback p hg V hV B d φ r chartsZ chartsX ρ ρ'
    H hU₀ hUinf β a

end CartierCurveTracePullback

section PerfectFrobeniusSectionModel

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of R))

/-- Changing the structure morphism changes the scalar action by composition. -/
lemma secStrHom_comp_specMap (f : R →+* R) (U : X.Opens) :
    secStrHom (sX ≫ Spec.map (CommRingCat.ofHom f)) U = (secStrHom sX U).comp f := by
  have hc : (sX ≫ Spec.map (CommRingCat.ofHom f)).appLE ⊤ U
      (le_preimage_top (sX ≫ Spec.map (CommRingCat.ofHom f)) U) =
      (Spec.map (CommRingCat.ofHom f)).appTop ≫ sX.appLE ⊤ U (le_preimage_top sX U) :=
    Scheme.Hom.comp_appLE sX (Spec.map (CommRingCat.ofHom f)) ⊤ U _
  exact congrArg CommRingCat.Hom.hom
    ((congrArg (fun h ↦ (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ h) hc).trans
      ((Category.assoc (Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Spec.map (CommRingCat.ofHom f)).appTop (sX.appLE ⊤ U (le_preimage_top sX U))).symm.trans
        (congrArg (fun h ↦ h ≫ sX.appLE ⊤ U (le_preimage_top sX U))
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm)))

variable (σ : R ≃+* R) (hσ : ∀ a, σ a = a ^ p)

/-- Over a perfect base, the twist is realized on the same scheme with the
structure morphism composed with inverse Frobenius. -/
def perfectSectionEquiv (U : X.Opens) :
    FrobTwist R p (Sec sX U) ≃ₐ[R]
      Sec (sX ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) U where
  __ := FrobTwist.perfectRingEquiv R p σ hσ (Sec sX U)
  commutes' a := by
    change FrobTwist.perfectUntwist R p σ hσ (Sec sX U) (FrobTwist.tmul R p _ 1 a) =
      secStrHom (sX ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) U a
    rw [FrobTwist.perfectUntwist_tmul, one_mul, secStrHom_comp_specMap]
    rfl

/-- A concrete Frobenius section model, requiring no chosen geometric realization
when the scalar Frobenius is an automorphism. -/
def FrobSectionModel.ofPerfectBase :
    FrobSectionModel p sX (sX ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) where
  opens := OrderIso.refl _
  affine _ h := h
  sections := perfectSectionEquiv p sX σ hσ
  natural {U W} h := by
    ext x
    induction x using FrobTwist.induction_on with
    | pure a b =>
      change FrobTwist.perfectUntwist R p σ hσ (Sec sX W)
          (FrobTwist.map (secRes sX h) (FrobTwist.tmul R p (Sec sX U) a b)) =
        secRes sX h (FrobTwist.perfectUntwist R p σ hσ (Sec sX U)
          (FrobTwist.tmul R p (Sec sX U) a b))
      rw [FrobTwist.map_tmul, FrobTwist.perfectUntwist_tmul,
        FrobTwist.perfectUntwist_tmul, map_mul, (secRes sX h).commutes]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end PerfectFrobeniusSectionModel

end HodgeComputer.CechDeRham
