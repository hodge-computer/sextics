import Proposal.GeometricSeedFamilyNormalized
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Proposal.GeometricLiteralAbelJacobiContraction
import Proposal.GeometricLiteralAmbientSmooth
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Base change of the normalized ambient charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Fiber of a normalized chart at the incidence coefficients

Specializing the cubic coefficients sends the defining relation of the normalized
ambient chart to `smoothF r Complex.I` and preserves the normalization
`X i.castSucc = 1`. The tensor-product equivalence below identifies the two
quotient algebras and tracks the specialization of every polynomial.
-/

section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAmbientChartBaseChange

open MvPolynomial CycleQ2IncidenceEquations CycleQ2SeedCubicFamily CycleQ2SeedFamilyNormalized
open scoped TensorProduct

/-- The complex coefficient field as an algebra at the incidence parameter. -/
@[instance_reducible] def incidenceAlgebra : Algebra ParameterRing ℂ :=
  (coefficientEvaluation incidenceCoefficients).toAlgebra

attribute [local instance] incidenceAlgebra

abbrev LiteralPolynomial := MvPolynomial (Fin 5) ℂ

def literalRelation (r : ℂ) (i : Fin 4) : Fin 2 → LiteralPolynomial :=
  ![smoothF r Complex.I, X i.castSucc - 1]

def literalIdeal (r : ℂ) (i : Fin 4) : Ideal LiteralPolynomial :=
  Ideal.span (Set.range (literalRelation r i))

theorem literalIdeal_eq_pair (r : ℂ) (i : Fin 4) :
    literalIdeal r i = Ideal.span {smoothF r Complex.I, X i.castSucc - 1} :=
  congrArg Ideal.span (Matrix.range_cons_cons_empty _ _ _)

abbrev LiteralRing (r : ℂ) (i : Fin 4) := LiteralPolynomial ⧸ literalIdeal r i
abbrev ChartFiber (r : ℂ) (i : Fin 4) := ℂ ⊗[ParameterRing] NormalizedRing r i

theorem map_normalizedRelation (r : ℂ) (i : Fin 4) (j : Fin 2) :
    MvPolynomial.map (coefficientEvaluation incidenceCoefficients) (normalizedRelation r i j) =
      literalRelation r i j := by
  fin_cases j
  · exact specialize_incidence r
  · change MvPolynomial.map _ (X i.castSucc - 1) = X i.castSucc - 1
    rw [map_sub, MvPolynomial.map_X, map_one]

theorem map_normalizedIdeal (r : ℂ) (i : Fin 4) :
    (normalizedIdeal r i).map (MvPolynomial.map (coefficientEvaluation incidenceCoefficients)) =
      literalIdeal r i := by
  unfold normalizedIdeal literalIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun f : Fin 2 → LiteralPolynomial => Ideal.span (Set.range f))
    (funext (map_normalizedRelation r i))

private abbrev TensorPolynomial := ℂ ⊗[ParameterRing] FamilyPolynomial

private def polynomialEquiv : TensorPolynomial ≃ₐ[ℂ] LiteralPolynomial :=
  MvPolynomial.algebraTensorAlgEquiv ParameterRing ℂ

private theorem polynomialEquiv_tmul (c : ℂ) (f : FamilyPolynomial) :
    polynomialEquiv (c ⊗ₜ[ParameterRing] f) =
      c • MvPolynomial.map (coefficientEvaluation incidenceCoefficients) f :=
  MvPolynomial.algebraTensorAlgEquiv_tmul ParameterRing ℂ c f

private def tensorIdeal (r : ℂ) (i : Fin 4) : Ideal TensorPolynomial :=
  (normalizedIdeal r i).map
    (Algebra.TensorProduct.includeRight (R := ParameterRing) (A := ℂ))

private theorem polynomialEquiv_includeRight :
    polynomialEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ParameterRing) (A := ℂ)
        (B := FamilyPolynomial)).toRingHom =
      MvPolynomial.map (coefficientEvaluation incidenceCoefficients) := by
  apply RingHom.ext
  intro f
  change polynomialEquiv (1 ⊗ₜ[ParameterRing] f) = _
  rw [polynomialEquiv_tmul, one_smul]

private theorem map_tensorIdeal (r : ℂ) (i : Fin 4) :
    (tensorIdeal r i).map polynomialEquiv.toRingHom = literalIdeal r i := by
  unfold tensorIdeal
  exact (Ideal.map_map (I := normalizedIdeal r i)
    (Algebra.TensorProduct.includeRight (R := ParameterRing) (A := ℂ)
      (B := FamilyPolynomial)).toRingHom polynomialEquiv.toRingHom).trans
    ((congrArg (fun f : FamilyPolynomial →+* LiteralPolynomial => (normalizedIdeal r i).map f)
      polynomialEquiv_includeRight).trans (map_normalizedIdeal r i))

/-- Base change of the normalized ambient chart to the literal incidence point. -/
def normalizedFiberEquiv (r : ℂ) (i : Fin 4) : ChartFiber r i ≃ₐ[ℂ] LiteralRing r i :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := ParameterRing)
    ℂ FamilyPolynomial ℂ (normalizedIdeal r i)).trans
    (Ideal.quotientEquivAlg (tensorIdeal r i) (literalIdeal r i) polynomialEquiv
      (map_tensorIdeal r i).symm)

@[simp] theorem normalizedFiberEquiv_tmul (r : ℂ) (i : Fin 4) (c : ℂ) (f : FamilyPolynomial) :
    normalizedFiberEquiv r i (c ⊗ₜ[ParameterRing] normalizedQuotient r i f) =
      c • Ideal.Quotient.mk (literalIdeal r i)
        (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) f) := by
  calc
    _ = Ideal.Quotient.mk (literalIdeal r i) (polynomialEquiv (c ⊗ₜ[ParameterRing] f)) := rfl
    _ = _ := by
      rw [polynomialEquiv_tmul]
      exact (Ideal.Quotient.mkₐ ℂ (literalIdeal r i)).toLinearMap.map_smul c _

theorem normalizedFiberEquiv_includeRight (r : ℂ) (i : Fin 4) (f : FamilyPolynomial) :
    normalizedFiberEquiv r i
      (Algebra.TensorProduct.includeRight (R := ParameterRing) (A := ℂ) (normalizedQuotient r i f)) =
      Ideal.Quotient.mk (literalIdeal r i)
        (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) f) := by
  change normalizedFiberEquiv r i (1 ⊗ₜ[ParameterRing] normalizedQuotient r i f) = _
  rw [normalizedFiberEquiv_tmul, one_smul]

@[simp] theorem normalizedFiberEquiv_coordinate (r : ℂ) (i : Fin 4) (j : Fin 5) :
    normalizedFiberEquiv r i (1 ⊗ₜ[ParameterRing] normalizedCoordinate r i j) =
      Ideal.Quotient.mk (literalIdeal r i) (X j) := by
  rw [normalizedCoordinate, normalizedFiberEquiv_tmul, MvPolynomial.map_X, one_smul]

end CycleQ2LiteralAmbientChartBaseChange

end

end

/-! The shifted affine coordinates of the literal incidence threefold on a weight-one chart.
-/

noncomputable section

namespace CycleQ2LiteralAmbientChartCoordinates

open MvPolynomial CycleQ2IncidenceEquations CycleQ2IncidenceDehomogenizedChart
  CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction

abbrev normalizedIdeal (i : Fin 4) : Ideal (MvPolynomial (Fin 5) ℂ) :=
  Ideal.span {smoothF (57 : ℂ) Complex.I, X i.castSucc - 1}

abbrev NormalizedRing (i : Fin 4) := MvPolynomial (Fin 5) ℂ ⧸ normalizedIdeal i

/-- Return to the five homogeneous variables on the section Xi = 1.
The fourth affine coordinate is the shifted weight-two variable. -/
def representative (i : Fin 4) : ChartPolynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
  aeval (fun j => match j with
    | none => X (Fin.last 4) + X (2 : Fin 4).castSucc ^ 2
    | some k => X (i.succAbove k).castSucc)

private theorem dehomogenize_representative (i : Fin 4) (p : ChartPolynomial ℂ) :
    dehomogenize i (representative i p) = p := by
  have h : (dehomogenize i).comp (representative i) = AlgHom.id ℂ (ChartPolynomial ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j with
    | none => simpa only [AlgHom.comp_apply, representative, aeval_X, AlgHom.id_apply] using
        dehomogenize_normal (S := ℂ) i
    | some k => simpa only [AlgHom.comp_apply, representative, aeval_X, AlgHom.id_apply] using
        dehomogenize_succAbove (S := ℂ) i k
  exact AlgHom.congr_fun h p

private theorem normalized_self (i : Fin 4) :
    Ideal.Quotient.mk (normalizedIdeal i) (X i.castSucc) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (Ideal.Quotient.mk (normalizedIdeal i)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem polynomial_recovery (i : Fin 4) (p : MvPolynomial (Fin 5) ℂ) :
    Ideal.Quotient.mk (normalizedIdeal i) (representative i (dehomogenize i p)) =
      Ideal.Quotient.mk (normalizedIdeal i) p := by
  let q := Ideal.Quotient.mkₐ ℂ (normalizedIdeal i)
  have hlin (j : Fin 4) : q (representative i (linearCoordinate i j)) = q (X j.castSucc) := by
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simpa only [linearCoordinate_self, map_one, q, Ideal.Quotient.mkₐ_eq_mk] using
        (normalized_self _).symm
    · simp [representative]
  have h : (q.comp (representative i)).comp (dehomogenize i) = q := by
    apply MvPolynomial.algHom_ext
    intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [AlgHom.comp_apply, dehomogenize_last, map_sub, map_pow, hlin]
      simp [representative]
    | cast j => simpa only [AlgHom.comp_apply, dehomogenize_castSucc] using hlin j
  exact AlgHom.congr_fun h p

private theorem dehomogenize_incidence (i : Fin 4) :
    dehomogenize i (smoothF (57 : ℂ) Complex.I) = seedF i := by
  unfold seedF
  rw [← CycleQ2IncidenceChartSeedFiber.literal_pointEquationF]

private def toFixed (i : Fin 4) : NormalizedRing i →ₐ[ℂ] T i :=
  Ideal.Quotient.liftₐ (normalizedIdeal i) ((Ideal.Quotient.mkₐ ℂ (fixedIdeal i)).comp
    (dehomogenize i)) (by
    change normalizedIdeal i ≤ RingHom.ker ((Ideal.Quotient.mkₐ ℂ (fixedIdeal i)).comp
      (dehomogenize i)).toRingHom
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · change Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i (smoothF (57 : ℂ) Complex.I)) = 0
      rw [dehomogenize_incidence]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · obtain rfl := Set.mem_singleton_iff.mp hp
      change Ideal.Quotient.mk _ (dehomogenize i (X i.castSucc - 1)) = 0
      simp)

private def fromFixed (i : Fin 4) : T i →ₐ[ℂ] NormalizedRing i :=
  Ideal.Quotient.liftₐ (fixedIdeal i) ((Ideal.Quotient.mkₐ ℂ (normalizedIdeal i)).comp
    (representative i)) (by
    change fixedIdeal i ≤ RingHom.ker ((Ideal.Quotient.mkₐ ℂ (normalizedIdeal i)).comp
      (representative i)).toRingHom
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change Ideal.Quotient.mk (normalizedIdeal i) (representative i (seedF i)) = 0
    rw [← dehomogenize_incidence, polynomial_recovery]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))

/-- The normalized incidence hypersurface and the fixed chart used for contraction
have the same complex coordinate algebra. -/
def normalizedEquiv (i : Fin 4) : NormalizedRing i ≃ₐ[ℂ] T i :=
  AlgEquiv.ofAlgHom (toFixed i) (fromFixed i) (by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (fixedIdeal i)) (dehomogenize_representative i p)) (by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact polynomial_recovery i p)

@[simp] theorem normalizedEquiv_mk (i : Fin 4) (p : MvPolynomial (Fin 5) ℂ) :
    normalizedEquiv i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i p) := rfl

@[simp] theorem normalizedEquiv_symm_mk (i : Fin 4) (p : ChartPolynomial ℂ) :
    (normalizedEquiv i).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (normalizedIdeal i) (representative i p) := rfl

end CycleQ2LiteralAmbientChartCoordinates

end

/-! The four fixed-sextic affine charts on the smooth proper incidence fiber.
Their coordinate rings are precisely those carrying the Kodaira–Spencer and
residue calculations. Their maps to the original family specialize cubic
coefficients and preserve the declared normalized polynomial coordinates.
-/

section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAmbientCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily CycleQ2SeedFamilyChart
  CycleQ2SeedFamilyNormalized CycleQ2LiteralAmbientSmooth CycleQ2LiteralAmbientChartBaseChange
  CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiContraction

attribute [local instance] incidenceAlgebra

abbrev fixedOpen (i : Fin 4) : (IncidenceFiber 57).Opens :=
  (pullback.snd incidenceParameter (familyToParameters 57)) ⁻¹ᵁ coordinateOpen 57 i

/-- These are the four weight-one opens in the same fixed smooth threefold. -/
theorem fixedOpen_cover : (⨆ i : Fin 4, fixedOpen i) = ⊤ := by
  apply top_unique
  intro z _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  exact exists_weightOne_of_over_incidence 57 (pullback.fst incidenceParameter (familyToParameters 57) z)
    (pullback.snd incidenceParameter (familyToParameters 57) z)
    (congrArg (fun g : IncidenceFiber 57 ⟶ parameterScheme => g z)
      (pullback.condition (f := incidenceParameter) (g := familyToParameters 57))).symm

/-- Base change of the normalized family chart followed by the actual triangular
change of variables, whose last coordinate is the normalized `w + x₂²`. -/
def fixedRingEquiv (i : Fin 4) : ChartFiber 57 i ≃ₐ[ℂ] T i :=
  (normalizedFiberEquiv 57 i).trans ((Ideal.quotientEquivAlgOfEq ℂ (literalIdeal_eq_pair 57 i)).trans
    (CycleQ2LiteralAmbientChartCoordinates.normalizedEquiv i))

def chartSpecialization (i : Fin 4) : NormalizedRing 57 i →+* T i :=
  (fixedRingEquiv i).toRingHom.comp (Algebra.TensorProduct.includeRight
    (R := ParameterRing) (A := ℂ) (B := NormalizedRing 57 i)).toRingHom

/-- Every normalized polynomial specializes by evaluating its coefficients and
using the dehomogenization in the moving-curve and residue models. -/
@[simp] theorem chartSpecialization_polynomial (i : Fin 4) (p : FamilyPolynomial) :
    chartSpecialization i (normalizedQuotient 57 i p) =
      Ideal.Quotient.mk (fixedIdeal i)
        (dehomogenize i (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p)) := by
  change (CycleQ2LiteralAmbientChartCoordinates.normalizedEquiv i)
    ((Ideal.quotientEquivAlgOfEq ℂ (literalIdeal_eq_pair 57 i))
      ((normalizedFiberEquiv 57 i) ((Algebra.TensorProduct.includeRight
        (R := ParameterRing) (A := ℂ) (B := NormalizedRing 57 i)) (normalizedQuotient 57 i p)))) = _
  rw [normalizedFiberEquiv_includeRight]
  rfl

private abbrev AffineFiber (i : Fin 4) := pullback incidenceParameter (normalizedToParameters 57 i)

private def affineIso (i : Fin 4) : AffineFiber i ≅ Spec (CommRingCat.of (T i)) :=
  pullbackSpecIso ParameterRing ℂ (NormalizedRing 57 i) ≪≫
    Scheme.Spec.mapIso (fixedRingEquiv i).toRingEquiv.toCommRingCatIso.symm.op

private def chartPullback (i : Fin 4) :=
  pullback incidenceParameter ((coordinateOpen 57 i).ι ≫ familyToParameters 57)

private def affineToProjective (i : Fin 4) : AffineFiber i ≅ chartPullback i :=
  asIso (pullback.map incidenceParameter (normalizedToParameters 57 i) incidenceParameter
    ((coordinateOpen 57 i).ι ≫ familyToParameters 57) (𝟙 _) (normalizedAffineChart 57 i).hom
    (𝟙 _) (by simp) (by
      simpa [normalizedChartToFamily, normalizedToParameters] using
        (normalizedChartToFamily_overParameters 57 i).symm))

private def projectiveToOpen (i : Fin 4) : chartPullback i ≅ (fixedOpen i).toScheme :=
  (pullbackLeftPullbackSndIso incidenceParameter (familyToParameters 57) (coordinateOpen 57 i).ι).symm ≪≫
    pullbackRestrictIsoRestrict (pullback.snd incidenceParameter (familyToParameters 57)) (coordinateOpen 57 i)

/-- The affine scheme supporting the local variation calculation is the native
weight-one open of the specialized threefold. -/
def fixedChart (i : Fin 4) : Spec (CommRingCat.of (T i)) ≅ (fixedOpen i).toScheme :=
  (affineIso i).symm ≪≫ affineToProjective i ≪≫ projectiveToOpen i

/-- Inclusion of the explicit local model into the fixed smooth proper threefold. -/
def chartInclusion (i : Fin 4) : Spec (CommRingCat.of (T i)) ⟶ IncidenceFiber 57 :=
  (fixedChart i).hom ≫ (fixedOpen i).ι

instance (i : Fin 4) : IsOpenImmersion (chartInclusion i) := by
  unfold chartInclusion
  infer_instance

private theorem affineIso_inv_fst (i : Fin 4) :
    (affineIso i).inv ≫ pullback.fst incidenceParameter (normalizedToParameters 57 i) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (T i))) := by
  change (Spec.map (CommRingCat.ofHom (fixedRingEquiv i).toRingHom) ≫
    (pullbackSpecIso ParameterRing ℂ (NormalizedRing 57 i)).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (fixedRingEquiv i).commutes

private theorem affineIso_inv_snd (i : Fin 4) :
    (affineIso i).inv ≫ pullback.snd incidenceParameter (normalizedToParameters 57 i) =
      Spec.map (CommRingCat.ofHom (chartSpecialization i)) := by
  change (Spec.map (CommRingCat.ofHom (fixedRingEquiv i).toRingHom) ≫
    (pullbackSpecIso ParameterRing ℂ (NormalizedRing 57 i)).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

@[reassoc, simp] theorem chartInclusion_overComplex (i : Fin 4) :
    chartInclusion i ≫ incidenceFiberToComplex 57 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (T i))) := by
  simp only [chartInclusion, fixedChart, projectiveToOpen, fixedOpen, affineToProjective,
    incidenceFiberToComplex, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRestrictIsoRestrict_hom_ι_assoc, pullbackLeftPullbackSndIso_inv_fst, asIso_hom,
    pullback.lift_fst, Category.comp_id, affineIso_inv_fst]

@[reassoc, simp] theorem chartInclusion_toFamily (i : Fin 4) :
    chartInclusion i ≫ pullback.snd incidenceParameter (familyToParameters 57) =
      Spec.map (CommRingCat.ofHom (chartSpecialization i)) ≫ normalizedChartToFamily 57 i := by
  simp only [chartInclusion, fixedChart, projectiveToOpen, fixedOpen, affineToProjective,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackRestrictIsoRestrict_hom_ι_assoc,
    pullbackLeftPullbackSndIso_inv_fst_snd, asIso_hom, pullback.lift_snd_assoc,
    ← affineIso_inv_snd, normalizedChartToFamily]

/-- The very affine ring used for contraction is smooth of relative dimension
three over ℂ on each coordinate chart. -/
theorem affine_smooth (i : Fin 4) : SmoothOfRelativeDimension 3
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (T i)))) := by
  rw [← chartInclusion_overComplex]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 3)
    literal_fiber_smooth (chartInclusion i)

end CycleQ2LiteralAmbientCharts

end

end
