import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Finite differential traces and Laurent residues

The field trace construction is extracted from `FptCurveDvrTrace.lean`.
It uses étale base change, rather than a choice of differential basis, and
has no restriction on the characteristic. The trace is linear over the intermediate
field, commutes with the exterior derivative, is transitive in towers, and has a
normal-closure embedding formula. Residues are coefficient maps on Laurent series
and horizontal tensor factors. Polynomial chart regularity and the zero/infinity
residue identity are proved directly over an arbitrary commutative ring.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section DeRhamTrace

variable (K F M : Type u) [CommRing K] [Field F] [Field M]
variable [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

/-- Canonical `F`-linear field-trace pushforward `Tr_{M/F} : Ω^p_{M/K} →ₗ[F] Ω^p_{F/K}` for a
finite separable field extension `M / F` over `K`. -/
def finiteDiffTrace (p : ℕ) : deRhamModule K M p →ₗ[F] deRhamModule K F p := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e : M ⊗[F] deRhamModule K F p ≃ₗ[F] deRhamModule K M p :=
    (deRhamModuleBaseChange K F M p).restrictScalars F
  let trTen : M ⊗[F] deRhamModule K F p →ₗ[F] F ⊗[F] deRhamModule K F p :=
    TensorProduct.map (Algebra.trace F M) LinearMap.id
  exact (TensorProduct.lid F (deRhamModule K F p)).toLinearMap.comp
    (trTen.comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma finiteDiffTrace_smul_map (p : ℕ) (m : M) (ω : deRhamModule K F p) :
    finiteDiffTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      Algebra.trace F M m • ω := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [finiteDiffTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

lemma finiteDiffTrace_map (p : ℕ) (ω : deRhamModule K F p) :
    finiteDiffTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      (Module.finrank F M : F) • ω := by
  have h1 := finiteDiffTrace_smul_map K F M p 1 ω
  have htr : Algebra.trace F M 1 = (Module.finrank F M : F) := by
    have h := Algebra.trace_algebraMap (R := F) (S := M) (1 : F)
    simpa [map_one, nsmul_eq_mul, mul_one] using h
  rw [one_smul, htr] at h1
  exact h1

/-- Coordinate functional `Ω^p_{M/K} →ₗ[M] M` induced by a coordinate of an `F`-basis of
`Ω^p_{F/K}` via the étale base change `M ⊗[F] Ω^p_{F/K} ≃ₗ[M] Ω^p_{M/K}`. -/
def finiteDiffTraceCoord {ι : Type*} (p : ℕ) (bF : Module.Basis ι F (deRhamModule K F p))
    (i : ι) : deRhamModule K M p →ₗ[M] M := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e := deRhamModuleBaseChange K F M p
  exact ((Algebra.linearMap F M).liftBaseChange M).comp
    (((bF.coord i).baseChange M).comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma finiteDiffTraceCoord_smul_map {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (m : M) (ω : deRhamModule K F p) :
    finiteDiffTraceCoord K F M p bF i (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      m * algebraMap F M (bF.coord i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [finiteDiffTraceCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    Algebra.linearMap_apply, smul_eq_mul]

omit [FiniteDimensional F M] in
lemma coord_finiteDiffTrace_eq_trace_coord {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (ω : deRhamModule K M p) :
    bF.coord i (finiteDiffTrace K F M p ω) =
      Algebra.trace F M (finiteDiffTraceCoord K F M p bF i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F M p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul m η =>
    change bF.coord i (finiteDiffTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η)) =
      Algebra.trace F M (finiteDiffTraceCoord K F M p bF i
        (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η))
    rw [finiteDiffTrace_smul_map, finiteDiffTraceCoord_smul_map, map_smul, smul_eq_mul,
      mul_comm m, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The trace is also a `K`-linear map. -/
def finiteDiffTraceK (p : ℕ) : deRhamModule K M p →ₗ[K] deRhamModule K F p :=
  (finiteDiffTrace K F M p).restrictScalars K

omit [FiniteDimensional F M] in
/-- Pure base-changed forms characterize differential trace uniquely. -/
lemma finiteDiffTrace_unique (p : ℕ)
    (T : deRhamModule K M p →ₗ[F] deRhamModule K F p)
    (hT : ∀ m ω, T (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      Algebra.trace F M m • ω) : T = finiteDiffTrace K F M p := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  apply LinearMap.ext
  intro ω
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F M p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul m η => exact (hT m η).trans (finiteDiffTrace_smul_map K F M p m η).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end DeRhamTrace

/-- Pullback along a separable field extension is injective on absolute forms.
The proof splits scalar extension by a linear functional taking `1` to `1`. -/
lemma deRhamMap_injective_of_isSeparable
    (K F N : Type u) [CommRing K] [Field F] [Field N]
    [Algebra K F] [Algebra K N] [Algebra F N] [IsScalarTower K F N]
    [Algebra.IsSeparable F N] (p : ℕ) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom K F N) p) := by
  have : Algebra.FormallyEtale F N := Algebra.FormallyEtale.of_isSeparable F N
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : N) ≠ 0)
  let retraction : N ⊗[F] deRhamModule K F p →ₗ[F] deRhamModule K F p :=
    (TensorProduct.lid F _).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  intro ω η h
  have ht : (1 : N) ⊗ₜ[F] ω = (1 : N) ⊗ₜ[F] η :=
    (deRhamModuleBaseChange K F N p).injective (by simpa only [deRhamModuleBaseChange_tmul, one_smul] using h)
  have := congrArg retraction ht
  simpa [retraction, hl] using this

section Embeddings

variable (K F E N : Type u) [CommRing K] [Field F] [Field E] [Field N]
variable [Algebra K F] [Algebra K E] [Algebra K N] [Algebra F E] [Algebra F N]
variable [IsScalarTower K F E] [IsScalarTower K F N]
variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

omit [FiniteDimensional F E] in
/-- An embedding-sum description of scalar trace gives the same description on all forms. -/
lemma finiteDiffTrace_eq_sum_of_embeddings {ι : Type u} [Fintype ι]
    (σ : ι → E →ₐ[F] N)
    (htr : ∀ x : E, algebraMap F N (Algebra.trace F E x) = ∑ i, σ i x)
    (p : ℕ) (ω : deRhamModule K E p) :
    deRhamMap (IsScalarTower.toAlgHom K F N) p (finiteDiffTrace K F E p ω) =
      ∑ i, deRhamMap ((σ i).restrictScalars K) p ω := by
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have hcomp (i : ι) :
      ((σ i).restrictScalars K).comp (IsScalarTower.toAlgHom K F E) =
        IsScalarTower.toAlgHom K F N := by
    ext x
    exact (σ i).commutes x
  have hmap (i : ι) (η : deRhamModule K F p) :
      deRhamMap ((σ i).restrictScalars K) p
          (deRhamMap (IsScalarTower.toAlgHom K F E) p η) =
        deRhamMap (IsScalarTower.toAlgHom K F N) p η := by
    calc
      _ = deRhamMap (((σ i).restrictScalars K).comp
          (IsScalarTower.toAlgHom K F E)) p η :=
        (LinearMap.congr_fun (deRhamMap_comp ((σ i).restrictScalars K)
          (IsScalarTower.toAlgHom K F E) p) η).symm
      _ = _ := congrArg (fun f : F →ₐ[K] N ↦ deRhamMap f p η) (hcomp i)
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F E p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul x η =>
    change deRhamMap (IsScalarTower.toAlgHom K F N) p
        (finiteDiffTrace K F E p (x •
          deRhamMap (IsScalarTower.toAlgHom K F E) p η)) =
      ∑ i, deRhamMap ((σ i).restrictScalars K) p
        (x • deRhamMap (IsScalarTower.toAlgHom K F E) p η)
    rw [finiteDiffTrace_smul_map]
    simp only [deRhamMap_smul, hmap]
    change algebraMap F N (Algebra.trace F E x) •
        deRhamMap (IsScalarTower.toAlgHom K F N) p η =
      ∑ i, σ i x • deRhamMap (IsScalarTower.toAlgHom K F N) p η
    rw [htr, Finset.sum_smul]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

end Embeddings

/-- Scalar trace as the sum of embeddings into the canonical normal closure. -/
lemma trace_eq_sum_normalClosure (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (x : E) :
    algebraMap F (IntermediateField.normalClosure F E (AlgebraicClosure F))
        (Algebra.trace F E x) =
      ∑ σ : E →ₐ[F] IntermediateField.normalClosure F E (AlgebraicClosure F), σ x := by
  apply (algebraMap (IntermediateField.normalClosure F E (AlgebraicClosure F))
    (AlgebraicClosure F)).injective
  rw [map_sum, ← IsScalarTower.algebraMap_apply F
      (IntermediateField.normalClosure F E (AlgebraicClosure F)) (AlgebraicClosure F),
    _root_.trace_eq_sum_embeddings (AlgebraicClosure F)]
  exact (Fintype.sum_equiv
    (_root_.normalClosure.algHomEquiv F E (AlgebraicClosure F))
    (fun σ ↦ algebraMap _ (AlgebraicClosure F) (σ x)) (fun σ ↦ σ x)
    (fun _ ↦ rfl)).symm

/-- Differential trace is the sum of pullbacks to a separable normal closure. -/
lemma finiteDiffTrace_eq_sum_normalClosure (K F E : Type u)
    [CommRing K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [Algebra K (IntermediateField.normalClosure F E (AlgebraicClosure F))]
    [IsScalarTower K F (IntermediateField.normalClosure F E (AlgebraicClosure F))]
    (p : ℕ) (ω : deRhamModule K E p) :
    deRhamMap (IsScalarTower.toAlgHom K F
      (IntermediateField.normalClosure F E (AlgebraicClosure F))) p
        (finiteDiffTrace K F E p ω) =
      ∑ σ : E →ₐ[F] IntermediateField.normalClosure F E (AlgebraicClosure F),
        deRhamMap (σ.restrictScalars K) p ω :=
  finiteDiffTrace_eq_sum_of_embeddings K F E _
    (fun σ ↦ σ) (trace_eq_sum_normalClosure F E) p ω

/-- Differential trace commutes with the exterior derivative, in every characteristic.
Descent is through a separable normal closure, so pullback on forms is injective. -/
lemma finiteDiffTrace_diff (K F E : Type u) [CommRing K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (p : ℕ) (ω : deRhamModule K E p) :
    deRhamDiff K F p (finiteDiffTrace K F E p ω) =
      finiteDiffTrace K F E (p + 1) (deRhamDiff K E p ω) := by
  let N := IntermediateField.normalClosure F E (AlgebraicClosure F)
  let : Algebra K N := ((algebraMap F N).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply deRhamMap_injective_of_isSeparable K F N (p + 1)
  have htr := finiteDiffTrace_eq_sum_of_embeddings K F E N
    (fun σ : E →ₐ[F] N ↦ σ) (trace_eq_sum_normalClosure F E)
  rw [deRhamMap_diff, htr p ω, map_sum, htr (p + 1)]
  apply Finset.sum_congr rfl
  intro σ _
  exact (deRhamMap_diff (σ.restrictScalars K) p ω).symm

/-- Transitivity of differential trace in a tower of finite separable field extensions. -/
lemma finiteDiffTrace_trans (K F E M : Type u) [CommRing K]
    [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra K M]
    [Algebra F E] [Algebra F M] [Algebra E M]
    [IsScalarTower K F E] [IsScalarTower K F M] [IsScalarTower K E M]
    [IsScalarTower F E M]
    [FiniteDimensional F E] [FiniteDimensional E M] [FiniteDimensional F M]
    [Algebra.IsSeparable F E] [Algebra.IsSeparable E M] [Algebra.IsSeparable F M]
    (p : ℕ) (ω : deRhamModule K M p) :
    finiteDiffTrace K F E p (finiteDiffTrace K E M p ω) =
      finiteDiffTrace K F M p ω := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hcomp : (IsScalarTower.toAlgHom K E M).comp (IsScalarTower.toAlgHom K F E) =
      IsScalarTower.toAlgHom K F M := by ext x; exact (IsScalarTower.algebraMap_apply F E M x).symm
  have hmap (η : deRhamModule K F p) :
      deRhamMap (IsScalarTower.toAlgHom K F M) p η =
        deRhamMap (IsScalarTower.toAlgHom K E M) p
          (deRhamMap (IsScalarTower.toAlgHom K F E) p η) := by
    calc
      _ = deRhamMap ((IsScalarTower.toAlgHom K E M).comp
          (IsScalarTower.toAlgHom K F E)) p η :=
        congrArg (fun f : F →ₐ[K] M ↦ deRhamMap f p η) hcomp.symm
      _ = _ := LinearMap.congr_fun (deRhamMap_comp
        (IsScalarTower.toAlgHom K E M) (IsScalarTower.toAlgHom K F E) p) η
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F M p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul x η =>
    change finiteDiffTrace K F E p
      (finiteDiffTrace K E M p (x •
        deRhamMap (IsScalarTower.toAlgHom K F M) p η)) = _
    calc
      _ = finiteDiffTrace K F E p (finiteDiffTrace K E M p
          (x • deRhamMap (IsScalarTower.toAlgHom K E M) p
            (deRhamMap (IsScalarTower.toAlgHom K F E) p η))) :=
        congrArg (fun θ ↦ finiteDiffTrace K F E p
          (finiteDiffTrace K E M p (x • θ))) (hmap η)
      _ = Algebra.trace F M x • η := by
        rw [finiteDiffTrace_smul_map K E M p x,
          finiteDiffTrace_smul_map K F E p (Algebra.trace E M x), Algebra.trace_trace]
      _ = _ := (finiteDiffTrace_smul_map K F M p x η).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Differential trace packaged as a map of absolute de Rham complexes. -/
def finiteDiffTraceChainMap (K F E : Type u) [CommRing K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    KChainMap (deRhamComplex K E) (deRhamComplex K F) where
  f n := match n with
    | Int.ofNat p => finiteDiffTraceK K F E p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext (finiteDiffTrace_diff K F E p)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

section LaurentResidue

variable (L : Type u) [CommRing L]

/-- The Laurent residue of `f dt` is the coefficient of exponent `-1` in `f`. -/
def laurentRes : LaurentSeries L →ₗ[L] L where
  toFun f := f.coeff (-1)
  map_add' f g := by simp
  map_smul' a f := by simp

@[simp]
lemma laurentRes_apply (f : LaurentSeries L) : laurentRes L f = f.coeff (-1) := rfl

/-- Residue of a monomial, with no characteristic assumption. -/
@[simp]
lemma laurentRes_single (n : ℤ) (a : L) :
    laurentRes L (HahnSeries.single n a) = if n = -1 then a else 0 := by
  simp [laurentRes, HahnSeries.coeff_single, eq_comm]

/-- In particular the residue of `t^n dt` is `1` exactly when `n = -1`. -/
lemma laurentRes_monomial (n : ℤ) :
    laurentRes L (HahnSeries.single n 1) = if n = -1 then 1 else 0 :=
  laurentRes_single L n 1

/-- The coefficient at `-1` of a derivative is `0` in every characteristic. -/
@[simp]
lemma laurentRes_derivative (f : LaurentSeries L) :
    laurentRes L (LaurentSeries.derivative L f) = 0 := by
  simp [laurentRes, LaurentSeries.derivative]

/-- Residue with coefficients in any module of horizontal forms. -/
def laurentResTensor (W : Type u) [AddCommGroup W] [Module L W] :
    LaurentSeries L ⊗[L] W →ₗ[L] W :=
  (TensorProduct.lid L W).toLinearMap.comp
    (TensorProduct.map (laurentRes L) LinearMap.id)

@[simp]
lemma laurentResTensor_tmul {W : Type u} [AddCommGroup W] [Module L W]
    (f : LaurentSeries L) (ω : W) :
    laurentResTensor L W (f ⊗ₜ[L] ω) = laurentRes L f • ω := rfl

/-- Exact derivatives in the Laurent variable have zero horizontal-form residue. -/
lemma laurentResTensor_derivative (W : Type u) [AddCommGroup W] [Module L W]
    (θ : LaurentSeries L ⊗[L] W) :
    laurentResTensor L W
      (TensorProduct.map (LaurentSeries.derivative L) LinearMap.id θ) = 0 := by
  induction θ using TensorProduct.inductionOn with
  | tmul f ω => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- Scalar coefficient residue commutes with extension of the coefficient field. -/
lemma laurentRes_map {L' : Type u} [CommRing L'] (φ : L →+* L')
    (f : LaurentSeries L) :
    laurentRes L' (f.map φ) = φ (laurentRes L f) := rfl

/-- Residue is natural in the module of horizontal forms. -/
lemma laurentResTensor_map {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module L V] [Module L W] (j : V →ₗ[L] W) (θ : LaurentSeries L ⊗[L] V) :
    laurentResTensor L W (TensorProduct.map LinearMap.id j θ) =
      j (laurentResTensor L V θ) := by
  induction θ using TensorProduct.inductionOn with
  | tmul f ω => simp only [TensorProduct.map_tmul, LinearMap.id_apply,
      laurentResTensor_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end LaurentResidue

section LaurentPolynomialResidue

open scoped Polynomial LaurentPolynomial

variable (L : Type u) [CommRing L]

/-- Residue of a Laurent polynomial times `dt`. -/
def laurentPolyRes : L[T;T⁻¹] →ₗ[L] L where
  toFun P := P.coeff (-1)
  map_add' P Q := by simp
  map_smul' a P := by simp

/-- Polynomial forms are regular at zero and have zero residue there. -/
@[simp]
lemma laurentPolyRes_polynomial (P : L[X]) :
    laurentPolyRes L P.toLaurent = 0 := by
  change P.toLaurent.coeff (-1) = 0
  rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp only [Nat.castEmbedding_apply] at hn
  omega

private lemma coeff_C_mul (a : L) (P : L[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.C a * P).coeff n = a * P.coeff n := by
  have h : LaurentPolynomial.C a * P = a • P := by
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Change from the infinity parameter `s` to `t`, including `ds = -t⁻² dt`. -/
def polynomialFormAtInfinity : L[X] →ₗ[L] L[T;T⁻¹] where
  toFun P := Polynomial.aeval (LaurentPolynomial.T (-1) : L[T;T⁻¹]) P *
    -(LaurentPolynomial.T (-2))
  map_add' P Q := by rw [map_add, add_mul]
  map_smul' a P := by rw [map_smul, smul_mul_assoc]; rfl

/-- Infinity-regular forms have only exponents at most `-2` in the `dt` coefficient. -/
@[simp]
lemma laurentPolyRes_polynomialFormAtInfinity (P : L[X]) :
    laurentPolyRes L (polynomialFormAtInfinity L P) = 0 := by
  change (Polynomial.aeval (LaurentPolynomial.T (-1) : L[T;T⁻¹]) P *
    -(LaurentPolynomial.T (-2))).coeff (-1) = 0
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ, add_zero]
  | monomial n a =>
    have hmon : Polynomial.aeval (LaurentPolynomial.T (-1) : L[T;T⁻¹])
        (Polynomial.monomial n a) =
        LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ)) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, LaurentPolynomial.T_pow]
      simp only [← LaurentPolynomial.C_eq_algebraMap, mul_neg_one]
    rw [hmon, mul_neg, mul_assoc, ← LaurentPolynomial.T_add,
      AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_C_mul, LaurentPolynomial.T_apply]
    have hne : -(n : ℤ) + -2 ≠ -1 := by omega
    simp [hne]

/-- The elementary two-chart coboundary vanishing identity. -/
lemma laurentPolyRes_coboundary (P Q : L[X]) :
    laurentPolyRes L (polynomialFormAtInfinity L Q - P.toLaurent) = 0 := by
  rw [map_sub, laurentPolyRes_polynomialFormAtInfinity, laurentPolyRes_polynomial, sub_self]

/-- Residue at infinity after the change of variables `s = t⁻¹`. -/
lemma laurentPolyRes_infinity (P : L[T;T⁻¹]) :
    laurentPolyRes L (LaurentPolynomial.invert P * -(LaurentPolynomial.T (-2))) =
      -laurentPolyRes L P := by
  change (LaurentPolynomial.invert P * -(LaurentPolynomial.T (-2))).coeff (-1) =
    -P.coeff (-1)
  rw [mul_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    LaurentPolynomial.invert_apply]
  rfl

/-- The global residue identity for forms regular on the multiplicative group,
whose only possible poles on the projective line are zero and infinity. -/
lemma laurentPolyRes_zero_add_infinity (P : L[T;T⁻¹]) :
    laurentPolyRes L P +
      laurentPolyRes L (LaurentPolynomial.invert P * -(LaurentPolynomial.T (-2))) = 0 := by
  rw [laurentPolyRes_infinity, add_neg_cancel]

end LaurentPolynomialResidue

section ModuleResidue

variable (R : Type u) [CommRing R]
variable (V : Type u) [AddCommGroup V] [Module R V]

/-- Coefficient residue on module-valued Laurent series. -/
def laurentResModule : LaurentSeries V →ₗ[R] V := HahnSeries.coeff.linearMap (R := R) (-1)

@[simp]
lemma laurentResModule_apply (f : LaurentSeries V) : laurentResModule R V f = f.coeff (-1) :=
  rfl

/-- Exact Laurent derivatives have zero residue, also with module-valued coefficients. -/
@[simp]
lemma laurentResModule_derivative (f : LaurentSeries V) :
    laurentResModule R V (LaurentSeries.derivative R f) = 0 := by
  simp [LaurentSeries.derivative]

/-- Residue commutes with any linear map on horizontal coefficients. -/
lemma laurentResModule_map {W : Type u} [AddCommGroup W] [Module R W]
    (d : V →ₗ[R] W) (f : LaurentSeries V) :
    laurentResModule R W (f.map d) = d (laurentResModule R V f) := rfl

/-- The vertical derivative contributes no residue; horizontal differentiation commutes
with residue. This is the coefficient calculation for the last-`dt` convention. -/
lemma laurentResModule_totalDiff {W : Type u} [AddCommGroup W] [Module R W]
    (d : V →ₗ[R] W) (a : LaurentSeries W) (b : LaurentSeries V) (ε : R) :
    laurentResModule R W (ε • LaurentSeries.derivative R a + b.map d) =
      d (laurentResModule R V b) := by
  rw [map_add, map_smul, laurentResModule_derivative, smul_zero, zero_add]
  rfl

end ModuleResidue

/-- All forms in or above the top horizontal degree are closed. -/
lemma deRhamDiff_eq_zero_of_finrank (K L : Type u) [CommRing K] [Field L]
    [Algebra K L] [Module.Finite L (KaehlerDifferential K L)] (k : ℕ)
    (hk : Module.finrank L (KaehlerDifferential K L) ≤ k) : deRhamDiff K L k = 0 := by
  have : Subsingleton (deRhamModule K L (k + 1)) :=
    (Module.finrank_eq_zero_iff_of_free L _).mp (by
      rw [exteriorPower.finrank_eq]
      exact Nat.choose_eq_zero_of_lt (by omega))
  exact Subsingleton.elim _ _

end HodgeComputer.CechDeRham
