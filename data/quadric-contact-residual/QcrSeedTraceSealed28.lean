import Proposal.QcrSeedTraceKernelCert

/-!
# Generic representation and the remaining arithmetic sealing interface

The frozen affine representation extends to the generic curve. Its cyclic
coordinate map is an equivalence, so the representation is faithful and its
matrix trace is the algebra trace. The closing results below remain conditional
on identification of the frozen Jacobian, numerator, and trace tables.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceSealed28

open QcrTraceFormInstance QcrSeedSpecialization QcrSeedTraceBinding QcrSeedTraceFinal
open QcrSeedTraceComplete QcrSeedTraceTheorem QcrSeedTraceCert28
open QcrSeedTraceKernelData QcrSeedTraceKernelCert QcrSeedTraceKernelCert.Model
open scoped BigOperators Matrix TensorProduct

abbrev K := SeedFunctionField
abbrev A := SeedGenericCurve
abbrev Mat := Matrix (Fin 80) (Fin 80) K

private theorem affine_commutes (p : Poly) :
    affineRepresentation (algebraMap Poly SeedCurveAffine0 p) = algebraMap Poly _ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      affineRepresentation_C, seedAffine_algebraMap_X]
    change _ * curveRepresentation seedEll0 ^ n = _
    simp only [curveRepresentation_ell0, map_mul, map_pow, Algebra.algebraMap_eq_smul_one]

def affineAlgRepresentation : SeedCurveAffine0 →ₐ[Poly] Matrix (Fin 80) (Fin 80) Poly :=
  { affineRepresentation with commutes' := affine_commutes }

def genericRepresentation : A →ₐ[K] Mat :=
  Algebra.TensorProduct.lift (Algebra.ofId K Mat)
    (((IsScalarTower.toAlgHom Poly Poly K).mapMatrix).comp affineAlgRepresentation)
    (fun x _ ↦ Algebra.commutes x _)

theorem genericRepresentation_affine (x : SeedCurveAffine0) :
    genericRepresentation (seedAffineToGeneric x) =
      (algebraMap Poly K).mapMatrix (affineRepresentation x) := by
  change (1 : Mat) * _ = _
  exact one_mul _

private theorem shift_unshift (p : QcrSeedTraceST.P) :
    QcrSeedTraceCert.shiftAlg (QcrSeedTraceCert.unshiftAlg p) = p := by
  have h : QcrSeedTraceCert.shiftAlg.comp QcrSeedTraceCert.unshiftAlg =
      AlgHom.id SeedField QcrSeedTraceST.P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [QcrSeedTraceCert.shiftAlg, QcrSeedTraceCert.unshiftAlg] <;> ring
  exact AlgHom.congr_fun h p

def basisElem (i : Fin 80) : SeedCurveAffine0 :=
  seedAffineMap (QcrSeedTraceST.curveMap (QcrSeedTraceCert.unshiftAlg (basisPolynomial i)))

theorem affine_basis (i : Fin 80) :
    affineRepresentation (basisElem i) *ᵥ Pi.single 79 1 = Pi.single i 1 := by
  change curveRepresentation (QcrSeedTraceST.curveMap _) *ᵥ _ = _
  rw [curveRepresentation_mk, shift_unshift, rhoShift_basis]

def coordinates : A →ₗ[K] (Fin 80 → K) where
  toFun x := genericRepresentation x *ᵥ Pi.single 79 1
  map_add' x y := by rw [map_add, Matrix.add_mulVec]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, Matrix.smul_mulVec]

theorem coordinates_basis (i : Fin 80) :
    coordinates (seedAffineToGeneric (basisElem i)) = Pi.single i 1 := by
  change genericRepresentation (seedAffineToGeneric (basisElem i)) *ᵥ Pi.single 79 1 = _
  rw [genericRepresentation_affine]
  have h := congrArg (fun v : Fin 80 → Poly ↦ fun j ↦ algebraMap Poly K (v j)) (affine_basis i)
  funext j
  have hj := congrFun h j
  simpa [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Pi.single_apply, apply_ite] using hj

private theorem coordinates_surjective : Function.Surjective coordinates := by
  intro v
  refine ⟨∑ i, v i • seedAffineToGeneric (basisElem i), ?_⟩
  simp only [map_sum, map_smul, coordinates_basis]
  funext j
  simp [Pi.single_apply]

private theorem coordinates_bijective : Function.Bijective coordinates := by
  apply OrzechProperty.bijective_of_surjective_of_finrank_le coordinates coordinates_surjective
  simp only [seedGenericCurve_finrank, Module.finrank_pi,
    Fintype.card_fin, le_refl]

def coordinateEquiv : A ≃ₗ[K] (Fin 80 → K) :=
  LinearEquiv.ofBijective coordinates coordinates_bijective

def genericBasis : Module.Basis (Fin 80) K A :=
  (Pi.basisFun K (Fin 80)).map coordinateEquiv.symm

theorem genericBasis_repr (x : A) (i : Fin 80) :
    genericBasis.repr x i = coordinates x i := by
  simp [genericBasis, coordinateEquiv]

theorem coordinates_mul (x y : A) :
    coordinates (x * y) = genericRepresentation x *ᵥ coordinates y := by
  change genericRepresentation (x * y) *ᵥ _ = _
  rw [map_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem genericBasis_coordinates (i : Fin 80) :
    coordinates (genericBasis i) = Pi.single i 1 := by
  change coordinateEquiv (coordinateEquiv.symm ((Pi.basisFun K (Fin 80)) i)) = _
  rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply]

theorem genericRepresentation_eq_leftMulMatrix (x : A) :
    genericRepresentation x = Algebra.leftMulMatrix genericBasis x := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, genericBasis_repr, coordinates_mul,
    genericBasis_coordinates]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem genericRepresentation_trace (x : A) :
    Algebra.trace K A x = (genericRepresentation x).trace := by
  rw [Algebra.trace_eq_matrix_trace genericBasis, genericRepresentation_eq_leftMulMatrix]

theorem genericBasis_affine (i : Fin 80) :
    genericBasis i = seedAffineToGeneric (basisElem i) := by
  apply coordinates_bijective.1
  rw [genericBasis_coordinates, coordinates_basis]

theorem genericRepresentation_injective : Function.Injective genericRepresentation := by
  intro x y h
  apply coordinates_bijective.1
  exact congrArg (fun M : Mat ↦ M *ᵥ Pi.single 79 1) h

theorem trace_coordinates (x : A) :
    Algebra.trace K A x =
      ∑ i, Algebra.trace K A (seedAffineToGeneric (basisElem i)) * coordinates x i := by
  conv_lhs => rw [← genericBasis.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, genericBasis_repr, genericBasis_affine]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem basis_trace_of_affine_identification
    (h : ∀ i, vector traces i = (affineRepresentation (basisElem i)).trace) (i : Fin 80) :
    functionFieldVector traces i = Algebra.trace K A (seedAffineToGeneric (basisElem i)) := by
  rw [genericRepresentation_trace, genericRepresentation_affine]
  exact congrArg (algebraMap Poly K) (h i) |>.trans
    (AddMonoidHom.map_trace (algebraMap Poly K) _)

private theorem first_functionField :
    functionFieldMatrix *ᵥ functionFieldVector w1 = functionFieldVector numerator := by
  funext i
  have h := congrArg (algebraMap Poly K) (congrFun first_identity i)
  rw [RingHom.map_mulVec] at h
  exact h

private theorem second_functionField :
    functionFieldMatrix *ᵥ functionFieldVector w2 = functionFieldVector w1 := by
  funext i
  have h := congrArg (algebraMap Poly K) (congrFun second_identity i)
  rw [RingHom.map_mulVec] at h
  exact h

/-- The three arithmetic identifications suffice to close the index-28 trace. -/
theorem candidate_identity_28_of_identifications
    (hJ : functionFieldMatrix = genericRepresentation seedChartJacobian.det)
    (hN : functionFieldVector numerator =
      coordinates (seedClearedDifferentialNumerator ⟨28, by decide⟩))
    (hT : ∀ i, functionFieldVector traces i =
      Algebra.trace K A (seedAffineToGeneric (basisElem i))) :
    algebraMap Poly K seedTraceCandidateNumerator =
      seedProjectionParameter ^ 9 * seedTraceScalar ⟨28, by decide⟩ := by
  let b : A := (↑(seedChartJacobianUnit⁻¹) : A) ^ 3 *
    seedClearedDifferentialNumerator ⟨28, by decide⟩
  have hb : seedChartJacobian.det ^ 3 * b =
      seedClearedDifferentialNumerator ⟨28, by decide⟩ := by
    dsimp only [b]
    rw [← mul_assoc, ← mul_pow, ← seedChartJacobianUnit_val, Units.mul_inv,
      one_pow, one_mul]
  have hb' : seedChartJacobian.det * (seedChartJacobian.det *
      (seedChartJacobian.det * b)) =
        seedClearedDifferentialNumerator ⟨28, by decide⟩ := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hb
  have hc := congrArg coordinates hb'
  simp only [coordinates_mul, ← hJ, ← hN] at hc
  have hunit : IsUnit functionFieldMatrix := by
    rw [hJ]
    exact seedChartJacobian_det_isUnit.map genericRepresentation.toMonoidHom
  have hi := Matrix.mulVec_injective_of_isUnit hunit
  have hx : functionFieldMatrix *ᵥ coordinates b = functionFieldVector w2 := by
    apply hi
    apply hi
    rw [hc, second_functionField, first_functionField]
  apply QcrSeedTraceFinalCert.candidate_identity_of_cleared_trace 1 b one_ne_zero
  · simpa only [map_one, one_mul] using hb
  · rw [one_mul, trace_coordinates]
    simp only [← hT]
    exact trace_of_matrix_preimage (coordinates b) hx

theorem jacobian_identification_to_functionField
    (h : jacobianMatrix = affineRepresentation
      (seedAffineMap (QcrSeedTraceST.curveMap seedJacobianPolynomialMatrix.det))) :
    functionFieldMatrix = genericRepresentation seedChartJacobian.det := by
  rw [seedChartJacobian_det_eq]
  change (algebraMap Poly K).mapMatrix jacobianMatrix =
    genericRepresentation (seedAffineToGeneric
      (seedAffineMap (QcrSeedTraceST.curveMap seedJacobianPolynomialMatrix.det)))
  rw [genericRepresentation_affine, h]

theorem exists_concreteSeedBinding_of_identifications
    (hJ : functionFieldMatrix = genericRepresentation seedChartJacobian.det)
    (hN : functionFieldVector numerator =
      coordinates (seedClearedDifferentialNumerator ⟨28, by decide⟩))
    (hT : ∀ i, functionFieldVector traces i =
      Algebra.trace K A (seedAffineToGeneric (basisElem i))) :
    ∃ B : QcrTraceFormInstance.ConcreteSeedBinding QcrSeedTraceTheorem.concreteSpreadModel,
      B.seedTraceValue = 58 :=
  QcrSeedTraceFinalCert.exists_concreteSeedBinding_of_candidate_identity
    (candidate_identity_28_of_identifications hJ hN hT)

theorem reducedTargetNonvanishing_of_identifications
    (hJ : functionFieldMatrix = genericRepresentation seedChartJacobian.det)
    (hN : functionFieldVector numerator =
      coordinates (seedClearedDifferentialNumerator ⟨28, by decide⟩))
    (hT : ∀ i, functionFieldVector traces i =
      Algebra.trace K A (seedAffineToGeneric (basisElem i))) :
    QcrCartierNonexact.ReducedTargetNonvanishing QcrSeedTraceTheorem.concreteSpreadModel :=
  QcrSeedTraceFinalCert.reducedTargetNonvanishing_of_binding
    (exists_concreteSeedBinding_of_identifications hJ hN hT)

end QcrSeedTraceSealed28
