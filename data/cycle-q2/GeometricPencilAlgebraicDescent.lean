import Proposal.GeometricPencilGaloisDescent
import Proposal.GeometricGenericCoefficientField
import Proposal.GeometricProtectedPencilVertex
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Descent of rational de Rham primitives from algebraic extensions.
A single primitive uses only finitely many field coefficients in the étale base change of
differentials. In a Galois extension they lie in a common finite Galois intermediate field,
where normalized trace descends the primitive. -/

noncomputable section
namespace CycleQ2PencilAlgebraicDescent
open HodgeComputer.CechDeRham
open scoped TensorProduct

attribute [local instance] Algebra.FormallyEtale.of_isSeparable

variable (k A L : Type) [Field k] [Field A] [Field L]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]

private abbrev pull (p : ℕ) := deRhamMap (IsScalarTower.toAlgHom k A L) p

private theorem pull_injective [Algebra.IsSeparable A L] (p : ℕ) :
    Function.Injective (pull k A L p) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have e : deRhamModuleBaseChange k A L p ((1 : L) ⊗ₜ[A] x) = 0 := by
    simpa only [deRhamModuleBaseChange_tmul, one_smul] using hx
  have ht := (deRhamModuleBaseChange k A L p).map_eq_zero_iff.mp e
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff A _ x).mp ht

private theorem exact_of_galois [CharZero k] [IsGalois A L] (p : ℕ)
    (ω : deRhamModule k A (p+1)) (η : deRhamModule k L p)
    (h : deRhamDiff k L p η = pull k A L (p+1) ω) :
    ∃ ξ, deRhamDiff k A p ξ = ω := by
  classical
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange k A L p).surjective η
  obtain ⟨n, a, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  let G := FiniteGaloisIntermediateField.adjoin A (Set.range a)
  let B := G.toIntermediateField
  let : FiniteDimensional A B := G.finiteDimensional
  let : IsGalois A B := G.isGalois
  let : IsScalarTower k B L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois B L := IsGalois.tower_top_of_isGalois A B L
  let coeff (i : Fin n) : B := ⟨a i, FiniteGaloisIntermediateField.subset_adjoin A
    (Set.range a) (Set.mem_range_self i)⟩
  have comp (j : ℕ) (y : deRhamModule k A j) :
      pull k B L j (pull k A B j y) = pull k A L j y := by
    change ((pull k B L j).comp (pull k A B j)) y = _
    rw [pull, pull, ← deRhamMap_comp]
    rfl
  let ξ := ∑ i, coeff i • pull k A B p (x i)
  have hξ : pull k B L p ξ = deRhamModuleBaseChange k A L p (∑ i, a i ⊗ₜ[A] x i) := by
    simp only [ξ, map_sum, deRhamModuleBaseChange_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pull, deRhamMap_smul]
    exact congrArg (fun u => a i • u) (comp p (x i))
  apply (CycleQ2PencilGaloisDescent.exact_pull_iff k A B p ω).mp
  refine ⟨ξ, pull_injective k B L (p+1) ?_⟩
  rw [comp]
  exact (deRhamMap_diff _ _ _).trans ((congrArg (deRhamDiff k L p) hξ).trans h)

/-- A rational form over a characteristic-zero field is exact if its pullback
to any algebraic extension is exact. No normality or finiteness witness is needed. -/
theorem exact_algebraic_pull_iff [CharZero k] [Algebra.IsAlgebraic A L]
    (p : ℕ) (ω : deRhamModule k A (p+1)) :
    (∃ η, deRhamDiff k L p η = deRhamMap (IsScalarTower.toAlgHom k A L) (p+1) ω) ↔
      ∃ ξ, deRhamDiff k A p ξ = ω := by
  constructor
  · rintro ⟨η, h⟩
    let C := AlgebraicClosure A
    let : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
    let f : L →ₐ[A] C := IsAlgClosed.lift
    let fk := f.restrictScalars k
    apply exact_of_galois k A C p ω (deRhamMap fk p η)
    rw [← deRhamMap_diff, h]
    change ((deRhamMap fk (p+1)).comp (pull k A L (p+1))) ω = _
    rw [pull, ← deRhamMap_comp]
    have ef : fk.comp (IsScalarTower.toAlgHom k A L) = IsScalarTower.toAlgHom k A C := by
      ext a
      exact f.commutes a
    rw [ef]
  · rintro ⟨ξ, rfl⟩
    exact ⟨pull k A L p ξ, (deRhamMap_diff _ _ _).symm⟩

section Constants
variable (K : Type) [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

private abbrev relative (p : ℕ) :=
  exteriorPower.map p (KaehlerDifferential.map k K L L)

private theorem relative_bijective [Algebra.IsSeparable k K] (p : ℕ) :
    Function.Bijective (relative k L K p) := by
  let : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  have hinj : Function.Injective (KaehlerDifferential.map k K L L) := by
    apply LinearMap.ker_eq_bot.mp
    rw [← KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map k K L L)
    ⟨hinj, KaehlerDifferential.map_surjective k K L⟩
  exact ⟨exteriorPower.map_injective (n := p) e.symm.toLinearMap
    (by apply LinearMap.ext; intro x; exact e.symm_apply_apply x), exteriorPower.map_surjective (n := p) e.surjective⟩

private theorem relative_diff (p : ℕ) (η : deRhamModule k L p) :
    relative k L K (p+1) (deRhamDiff k L p η) =
      deRhamDiff K L p (relative k L K p η) := by
  apply Subtype.ext
  rw [relative, exteriorPower.coe_map, deRhamDiff_coe,
    CycleQ2PencilFiberBoundary.constants_diff, deRhamDiff_coe, relative, exteriorPower.coe_map]

/-- An algebraic extension of the constants also permits taking the exterior
differential relative to the new constant field. -/
theorem exact_geometric_pull_iff [CharZero k] [Algebra.IsAlgebraic A L]
    [Algebra.IsAlgebraic k K] (p : ℕ) (ω : deRhamModule k A (p+1)) :
    (∃ η, deRhamDiff K L p η = exteriorPower.map (p+1) (KaehlerDifferential.map k K L L)
      (deRhamMap (IsScalarTower.toAlgHom k A L) (p+1) ω)) ↔
      ∃ ξ, deRhamDiff k A p ξ = ω := by
  rw [← exact_algebraic_pull_iff k A L p ω]
  constructor
  · rintro ⟨η, h⟩
    obtain ⟨v, rfl⟩ := (relative_bijective k L K p).surjective η
    exact ⟨v, (relative_bijective k L K (p+1)).injective ((relative_diff k L K p v).trans h)⟩
  · rintro ⟨η, h⟩
    exact ⟨relative k L K p η, (relative_diff k L K p η).symm.trans (congrArg _ h)⟩

end Constants

open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2ProtectedWeightedResidue (E t weightedNormalSource jet Fnum)
open KaehlerDifferential (D)

/-- The protected residue as a spatial three-form in the extended fields. -/
def extendedSpatialForm (K L : Type) [Field K] [Field L] [Algebra E L] [Algebra K L] :
    deRhamModule K L 3 :=
  algebraMap E L (weightedNormalSource / (2 * jet 1 Fnum)) •
    exteriorPower.ιMulti L 3 (fun i => D K L (algebraMap E L (t (![1,2,3] i))))

attribute [local instance 2100] Algebra.toSMul

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option synthInstance.maxHeartbeats 350000 in
theorem certificate_of_geometric_boundary (K L : Type) [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra E L] [Algebra K L]
    [IsScalarTower F E L] [IsScalarTower F K L]
    [Algebra.IsAlgebraic E L] [Algebra.IsAlgebraic F K]
    (h : ∃ η, deRhamDiff K L 2 η = extendedSpatialForm K L) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  apply CycleQ2PencilFiberBoundary.certificate_of_fiber_boundary
  apply (exact_geometric_pull_iff F E L K 2 (spatialForm F)).mp
  convert h using 3
  unfold extendedSpatialForm CycleQ2PencilFiberBoundary.spatialForm
  rw [deRhamMap_smul, map_smul]
  congr 1
  apply Subtype.ext
  rw [exteriorPower.coe_map]
  change ExteriorAlgebra.map _ (deRhamAlgMap _ (ExteriorAlgebra.ιMulti E 3 _)) =
    ExteriorAlgebra.ιMulti L 3 _
  simp [ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D, KaehlerDifferential.map_D]
  rfl


section Chart
variable {M : Type} [Field M] [Algebra E M] [Algebra ℂ M]

/-- The four spatial coordinates on the chart x₀ = 1. -/
def spatialCoordinateField (M : Type) [Field M] [Algebra E M] [Algebra ℂ M] :
    IntermediateField ℂ M :=
  IntermediateField.adjoin ℂ (Set.range (fun i : Fin 4 => algebraMap E M (t i.castSucc)))

private theorem chart_mem (hc : ∀ a : F, ∃ c : ℂ,
    algebraMap E M (algebraMap F E a) = algebraMap ℂ M c) (a : E) :
    algebraMap E M a ∈ spatialCoordinateField M := by
  let S := spatialCoordinateField M
  have scalar (a : F) : algebraMap E M (algebraMap F E a) ∈ S := by
    obtain ⟨c, h⟩ := hc a
    rw [h]
    exact S.algebraMap_mem c
  refine IntermediateField.adjoin_induction (F := ℂ)
    (motive := fun x hx => algebraMap E M ⟨x, hx⟩ ∈ S) ?_ ?_ ?_ ?_ ?_ a.property
  · rintro _ ⟨i,rfl⟩
    change algebraMap E M (t i) ∈ S
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact scalar CycleQ2ProtectedPencilSmooth.parameter
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  · intro c
    exact scalar (algebraMap ℂ F c)
  · intro x y hx hy h₁ h₂
    exact (map_add (algebraMap E M) (⟨x,hx⟩ : E) ⟨y,hy⟩).symm ▸ S.add_mem h₁ h₂
  · intro x hx h
    exact (map_inv₀ (algebraMap E M) (⟨x,hx⟩ : E)).symm ▸ S.inv_mem h
  · intro x y hx hy h₁ h₂
    exact (map_mul (algebraMap E M) (⟨x,hx⟩ : E) ⟨y,hy⟩).symm ▸ S.mul_mem h₁ h₂

private def chartInclusion (hc : ∀ a : F, ∃ c : ℂ,
    algebraMap E M (algebraMap F E a) = algebraMap ℂ M c) :
    E →+* spatialCoordinateField M :=
  (algebraMap E M).codRestrict (spatialCoordinateField M) (chart_mem hc)

/-- Rational exactness over the complex field generated by the spatial coordinates. -/
def ChartBoundary (hc : ∀ a : F, ∃ c : ℂ,
    algebraMap E M (algebraMap F E a) = algebraMap ℂ M c) : Prop :=
  letI : Algebra E (spatialCoordinateField M) := (chartInclusion hc).toAlgebra
  ∃ η, deRhamDiff ℂ (spatialCoordinateField M) 2 η = extendedSpatialForm ℂ (spatialCoordinateField M)

private theorem boundary_at_point (hc : ∀ a : F, ∃ c : ℂ,
    algebraMap E M (algebraMap F E a) = algebraMap ℂ M c) (h : ChartBoundary hc) :
    ∃ η, deRhamDiff ℂ M 2 η = extendedSpatialForm ℂ M := by
  let S := spatialCoordinateField M
  let : Algebra E S := (chartInclusion hc).toAlgebra
  obtain ⟨η, hp⟩ := h
  refine ⟨deRhamMap S.val 2 η, ?_⟩
  rw [← deRhamMap_diff, hp]
  unfold extendedSpatialForm
  rw [deRhamMap_smul]
  congr 1
  apply Subtype.ext
  change deRhamAlgMap _ (ExteriorAlgebra.ιMulti S 3 _) = ExteriorAlgebra.ιMulti M 3 _
  have hd (a : E) : kaehlerMap S.val (D ℂ S (algebraMap E S a)) = D ℂ M (algebraMap E M a) :=
    kaehlerMap_D S.val _
  simp [ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, Matrix.vecTail]
  exact congrArg₂ (· * ·) (congrArg (ExteriorAlgebra.ι M) (hd (t 1)))
      (congrArg₂ (· * ·) (congrArg (ExteriorAlgebra.ι M) (hd (t 2))) (congrArg (ExteriorAlgebra.ι M) (hd (t 3))))

end Chart

open Cardinal
open scoped Cardinal

open CycleQ2ProtectedPencilSmooth (parameter parameter_transcendental)

private def parameterEmbedding {M : Type} [Field M] [Algebra ℚ M] (a : M) (ha : Transcendental ℚ a) :
    RatFunc ℚ →+* M :=
  RatFunc.liftRingHom (Polynomial.aeval a).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ha))

private theorem parameterEmbedding_X {M : Type} [Field M] [Algebra ℚ M] (a : M)
    (ha : Transcendental ℚ a) : parameterEmbedding a ha RatFunc.X = a := by
  simp [parameterEmbedding]

/-- The rational coefficients can be fixed while prescribing the complex value
of the protected pencil parameter arbitrarily among transcendental numbers. -/
theorem exists_complex_realization (z : ℂ) (hz : Transcendental ℚ z) :
    ∃ e : AlgebraicClosure F ≃ₐ[ℚ] ℂ, e (algebraMap F _ parameter) = z := by
  let : IsScalarTower ℚ ℂ F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ F (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let b := algebraMap F (AlgebraicClosure F) parameter
  have hb : Transcendental ℚ b := fun h => parameter_transcendental.of_tower_top ℚ
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ F (AlgebraicClosure F))
      (algebraMap F (AlgebraicClosure F)).injective).mp h)
  let : Algebra (RatFunc ℚ) (AlgebraicClosure F) := (parameterEmbedding b hb).toAlgebra
  let : Algebra (RatFunc ℚ) ℂ := (parameterEmbedding z hz).toAlgebra
  let : Countable (RatFunc ℚ) := Function.Injective.countable
    (f := fun (r : RatFunc ℚ) => (r.num, r.denom)) (by
      intro r s h
      rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s,
        show r.num = s.num from congrArg Prod.fst h,
        show r.denom = s.denom from congrArg Prod.snd h])
  have hf : #F = #ℂ := by
    apply le_antisymm
    · apply (IntermediateField.cardinalMk_adjoin_le ℂ ({t 4} : Set E)).trans
      simp only [mk_singleton, mk_complex, sup_le_iff]
      exact ⟨⟨le_rfl, one_le_aleph0.trans aleph0_lt_continuum.le⟩, aleph0_lt_continuum.le⟩
    · exact mk_le_of_injective (algebraMap ℂ F).injective
  have hc : #(AlgebraicClosure F) = #ℂ := by
    apply le_antisymm
    · refine (Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans ?_
      rw [hf, max_eq_left (aleph0_le_mk ℂ)]
    · rw [← hf]
      exact mk_le_of_injective (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨e⟩ := CycleQ2ComplexGenericCoefficientField.exists_algEquiv_of_card
    (RatFunc ℚ) (AlgebraicClosure F) ℂ (hc.symm ▸ (mk_complex.symm ▸ aleph0_lt_continuum)) hc
  refine ⟨e.toRingEquiv.toRatAlgEquiv, ?_⟩
  have he := e.commutes (RatFunc.X : RatFunc ℚ)
  change e (parameterEmbedding b hb RatFunc.X) = parameterEmbedding z hz RatFunc.X at he
  change e b = z
  simpa only [parameterEmbedding_X] using he

variable (z : ℂ) (hz : Transcendental ℚ z)

def complexRealization := (exists_complex_realization z hz).choose

theorem complexRealization_parameter :
    complexRealization z hz (algebraMap F _ parameter) = z :=
  (exists_complex_realization z hz).choose_spec

private def constantInclusion : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift

/-- Complex scalars in the geometric point, via the chosen realization of the pencil constants. -/
def complexScalars : ℂ →+* AlgebraicClosure E :=
  constantInclusion.toRingHom.comp (complexRealization z hz).symm.toRingHom

/-- The pencil coefficients as complex numbers in this realization. -/
def complexCoefficients : F →+* ℂ :=
  (complexRealization z hz).toRingHom.comp (algebraMap F (AlgebraicClosure F))

@[simp] theorem complexCoefficients_parameter : complexCoefficients z hz parameter = z :=
  complexRealization_parameter z hz

theorem complex_polynomials :
    MvPolynomial.map (complexCoefficients z hz) (CycleQ2ProtectedPencilQuotient.equation parameter) =
        CycleQ2ProtectedPencilQuotient.equation z ∧
    MvPolynomial.map (complexCoefficients z hz) (CycleQ2ProtectedPencilQuotient.numerator parameter) =
        CycleQ2ProtectedPencilQuotient.numerator z := by
  simp [CycleQ2ProtectedPencilQuotient.equation, CycleQ2ProtectedPencilQuotient.numerator, map_ofNat]

include hz in
/-- Each prescribed transcendental value gives a quasismooth complex threefold. -/
theorem complex_quasismooth (x : Fin 5 → ℂ) (hx : ∀ i,
    MvPolynomial.eval x (MvPolynomial.pderiv i (CycleQ2ProtectedPencilQuotient.equation z)) = 0) :
    ∀ i, x i = 0 := by
  let e := (complexRealization z hz).symm
  let j := IsScalarTower.toAlgHom ℂ F (AlgebraicClosure F)
  have he : e z = j parameter := by
    rw [← complexRealization_parameter z hz]
    exact AlgEquiv.symm_apply_apply _ _
  have eqn : MvPolynomial.map e.toRingHom (CycleQ2ProtectedPencilQuotient.equation z) =
      CycleQ2ProtectedPencilQuotient.equation (j parameter) := by
    simp [CycleQ2ProtectedPencilQuotient.equation, he, map_ofNat]
  have hu := CycleQ2ProtectedPencilSmooth.protected_generic_quasismooth j (e ∘ x)
    (fun i => by
      rw [← eqn, MvPolynomial.pderiv_map]
      exact (MvPolynomial.map_eval e.toRingHom x _).symm.trans ((congrArg e (hx i)).trans (map_zero e)))
  intro i
  exact e.injective ((hu i).trans (map_zero e).symm)

open MvPolynomial in
/-- On the complex fiber the cubic diagonal action fixes the sextic. On the residue,
the numerator character and the determinant of the weighted volume form cancel. -/
theorem complex_characters (z r : ℂ) (hr : r ^ 3 = 1) (x : Fin 5 → ℂ) :
    let gx := ![r^2 * x 0, r^2 * x 1, r * x 2, x 3, x 4]
    eval gx (CycleQ2ProtectedPencilQuotient.equation z) =
        eval x (CycleQ2ProtectedPencilQuotient.equation z) ∧
    (r^2 * r^2 * r) * eval gx (CycleQ2ProtectedPencilQuotient.numerator z) =
        eval x (CycleQ2ProtectedPencilQuotient.numerator z) := by
  have h (m : ℕ) : r^(3*m) = 1 := by rw [pow_mul, hr, one_pow]
  have h₆ : r^6 = 1 := h 2
  have h₉ : r^9 = 1 := h 3
  have h₁₂ : r^12 = 1 := h 4
  have h₁₅ : r^15 = 1 := h 5
  dsimp
  constructor <;> simp [CycleQ2ProtectedPencilQuotient.equation, CycleQ2ProtectedPencilQuotient.numerator]
    <;> ring_nf <;> simp [hr, h₆, h₉, h₁₂, h₁₅]
  ring

private theorem scalars_coefficients :
    (complexScalars z hz).comp (complexCoefficients z hz) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap F E) := by
  ext a
  change constantInclusion ((complexRealization z hz).symm
    (complexRealization z hz (algebraMap F _ a))) = _
  rw [AlgEquiv.symm_apply_apply, constantInclusion.commutes]
  rfl

/-- The transported coordinates lie on the complex hypersurface with parameter z. -/
theorem complex_equation_vanishes :
    MvPolynomial.eval₂Hom (complexScalars z hz)
      ((algebraMap E (AlgebraicClosure E)) ∘ CycleQ2ProtectedPencilVertex.homogeneousCoords)
      (CycleQ2ProtectedPencilQuotient.equation z) = 0 := by
  rw [← (complex_polynomials z hz).1, MvPolynomial.eval₂Hom_map_hom, scalars_coefficients]
  refine (MvPolynomial.map_eval₂Hom (algebraMap F E) CycleQ2ProtectedPencilVertex.homogeneousCoords
    (algebraMap E (AlgebraicClosure E)) _).symm.trans ?_
  exact (congrArg (algebraMap E (AlgebraicClosure E))
    CycleQ2ProtectedPencilVertex.equation_vanishes).trans (map_zero _)

/-- Exactness on the geometric point of the protected pencil, with the differential
taken over its reidentified complex constants. -/
def ComplexFiberBoundary : Prop :=
  letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  ∃ η, deRhamDiff ℂ (AlgebraicClosure E) 2 η = extendedSpatialForm ℂ (AlgebraicClosure E)

/-- A primitive over the complex realization of the protected generic fiber gives
the certificate in the original function field. -/
theorem certificate_of_complex_fiber_boundary (h : ComplexFiberBoundary z hz) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let e := complexRealization z hz
  let : Algebra F ℂ := (e.toRingHom.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let eF : AlgebraicClosure F ≃ₐ[F] ℂ := { e.toRingEquiv with commutes' := fun _ => rfl }
  let : Algebra.IsAlgebraic F ℂ := eF.isAlgebraic
  let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  have ht : IsScalarTower F ℂ (AlgebraicClosure E) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change _ = constantInclusion (e.symm (e (algebraMap F (AlgebraicClosure F) a)))
    rw [e.symm_apply_apply, constantInclusion.commutes]
  let : IsScalarTower F E (AlgebraicClosure E) := IsScalarTower.of_algebraMap_eq' rfl
  exact certificate_of_geometric_boundary ℂ (AlgebraicClosure E) h

private theorem complex_chart_constants :
    letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
    ∀ a : F, ∃ c : ℂ, algebraMap E (AlgebraicClosure E) (algebraMap F E a) = algebraMap ℂ _ c :=
  fun a => ⟨complexCoefficients z hz a, (RingHom.congr_fun (scalars_coefficients z hz) a).symm⟩

/-- A primitive in the field generated by the four affine coordinates at z. -/
def ComplexChartBoundary : Prop :=
  letI : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  ChartBoundary (complex_chart_constants z hz)

theorem certificate_of_complex_chart_boundary (h : ComplexChartBoundary z hz) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let : Algebra ℂ (AlgebraicClosure E) := (complexScalars z hz).toAlgebra
  exact certificate_of_complex_fiber_boundary z hz (boundary_at_point (complex_chart_constants z hz) h)

end CycleQ2PencilAlgebraicDescent

#print axioms CycleQ2PencilAlgebraicDescent.exact_algebraic_pull_iff

#print axioms CycleQ2PencilAlgebraicDescent.complex_quasismooth
#print axioms CycleQ2PencilAlgebraicDescent.complex_characters
#print axioms CycleQ2PencilAlgebraicDescent.complex_equation_vanishes
#print axioms CycleQ2PencilAlgebraicDescent.certificate_of_complex_chart_boundary
