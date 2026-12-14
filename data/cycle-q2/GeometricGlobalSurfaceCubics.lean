import Proposal.GeometricThirdSurfaceChart
import Proposal.GeometricSurfaceResidueSections
import Proposal.GeometricCrossChartResidueSections
import Proposal.GeometricSurfaceCoordinateSections
import Proposal.GeometricFullSurfaceResidueCover
import Proposal.GeometricSurfaceSecondThirdTransition

/-!
# Gluing cubic residue forms on the projective surface

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The actual first-to-third ambient coordinate change

The substitution is (z,a,b,c) ↦ (z/c²,a/c,1/c,b/c). Its Jacobian determinant
is positive c⁻⁶. Differentiating the original weighted equations before
passing to a quotient gives their conormal factors c⁻⁶ and c⁻³. The mixed
Jacobian identity is then proved for every actual ring map out of this
ambient localization which kills the two original first-chart equations.
-/

noncomputable section

namespace CycleQ2SurfaceFirstThirdTransition

open MvPolynomial Module
open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2ConormalJacobian
  CycleQ2CartierSurfaceGrading CycleQ2GeometricSurfaceAdjunction
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2ThirdSurfaceChart

namespace Ambient

abbrev AmbientOverlap := Localization.Away (X (some (2 : Fin 3)) : SurfacePoly)

def base : SurfacePoly →ₐ[ℂ] AmbientOverlap :=
  IsScalarTower.toAlgHom ℂ SurfacePoly AmbientOverlap

def ambientCoordinate (j : Option (Fin 3)) : AmbientOverlap := base (X j)

def ambientInverse : AmbientOverlap :=
  IsLocalization.Away.invSelf (X (some (2 : Fin 3)) : SurfacePoly)

theorem coordinate_mul_inverse : ambientCoordinate (some 2) * ambientInverse = 1 :=
  IsLocalization.Away.mul_invSelf (X (some (2 : Fin 3)) : SurfacePoly)

def coordinateUnit : AmbientOverlapˣ :=
  Units.mkOfMulEqOne (ambientCoordinate (some 2)) ambientInverse coordinate_mul_inverse

def ambientPartial (j : Option (Fin 3)) : Derivation ℂ AmbientOverlap AmbientOverlap :=
  CycleQ2GeometricFunctionalDifferentials.localizedDerivation
    (Submonoid.powers (X (some (2 : Fin 3)) : SurfacePoly)) AmbientOverlap
    ((KaehlerDifferential.mvPolynomialBasis ℂ (Option (Fin 3))).coord j)

theorem ambientPartial_base (j : Option (Fin 3)) (p : SurfacePoly) :
    ambientPartial j (base p) = base (pderiv j p) := by
  change CycleQ2GeometricFunctionalDifferentials.localizedDerivation
    (Submonoid.powers (X (some (2 : Fin 3)) : SurfacePoly)) AmbientOverlap
    ((KaehlerDifferential.mvPolynomialBasis ℂ (Option (Fin 3))).coord j)
      (algebraMap SurfacePoly AmbientOverlap p) = _
  rw [CycleQ2GeometricFunctionalDifferentials.localizedDerivation_algebraMap]
  simp only [Basis.coord_apply, KaehlerDifferential.mvPolynomialBasis_repr_apply]
  rfl

theorem ambientPartial_coordinate (j k : Option (Fin 3)) :
    ambientPartial j (ambientCoordinate k) = if k = j then 1 else 0 := by
  rw [ambientCoordinate, ambientPartial_base]
  by_cases h : k = j <;> simp [pderiv_X, h]

theorem ambientPartial_inverse (j : Option (Fin 3)) :
    ambientPartial j ambientInverse =
      -(ambientInverse ^ 2) * ambientPartial j (ambientCoordinate (some 2)) :=
  CycleQ2GeometricResidueFrames.derivation_unit_inverse (ambientPartial j) coordinateUnit

def ambientChangeCoordinate : Option (Fin 3) → AmbientOverlap :=
  fun j => match j with
    | none => ambientCoordinate none * ambientInverse ^ 2
    | some k => ![ambientCoordinate (some 0) * ambientInverse,
        ambientInverse, ambientCoordinate (some 1) * ambientInverse] k

def ambientChangeEvaluate : SurfacePoly →ₐ[ℂ] AmbientOverlap :=
  aeval ambientChangeCoordinate

private theorem thirdEvaluate_dehomogenize {R : Type*} [CommRing R] [Algebra ℂ R]
    (z a b c : R) (p : WeightedPoly) :
    CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate z a b c (thirdDehomogenize p) =
      aeval ![a,b,c,1,z-c^2] p := by
  have h : (CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate z a b c).comp
      thirdDehomogenize = aeval ![a,b,c,1,z-c^2] := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [thirdDehomogenize_eq]
    fin_cases j <;> simp [CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate]
  exact AlgHom.congr_fun h p

private theorem dehomogenize_scaling {R : Type*} [CommRing R] [Algebra ℂ R]
    (z a b c t : R) (ht : c*t = 1)
    (p : WeightedPoly) (n : ℕ) (hp : p.IsWeightedHomogeneous weight n) :
    CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate
        (z*t^2) (a*t) t (b*t) (thirdDehomogenize p) =
      t^n * CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate
        z a b c (firstSurfaceDehomogenize p) := by
  rw [thirdEvaluate_dehomogenize,
    CycleQ2GeometricSurfaceWeightedChange.firstEvaluate_dehomogenize]
  have hv : (![a*t,t,b*t,1,z*t^2-(b*t)^2] : Fin 5 → R) =
      fun j => t ^ weight j * (![a,1,b,c,z-b^2] : Fin 5 → R) j := by
    funext j
    fin_cases j
    · simp [weight, mul_comm]
    · simp [weight]
    · simp [weight, mul_comm]
    · simpa [weight, mul_comm] using ht.symm
    · change z*t^2-(b*t)^2 = t^2*(z-b^2)
      ring
  rw [hv]
  exact weighted_homogeneous_eval_scale (algebraMap ℂ R) ![a,1,b,c,z-b^2] t p n hp

private theorem base_evaluate (p : SurfacePoly) :
    CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate
        (ambientCoordinate none) (ambientCoordinate (some 0))
        (ambientCoordinate (some 1)) (ambientCoordinate (some 2)) p = base p := by
  have h : CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate
      (ambientCoordinate none) (ambientCoordinate (some 0))
      (ambientCoordinate (some 1)) (ambientCoordinate (some 2)) = base := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j with
    | none => simp [CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate, ambientCoordinate]
    | some j => fin_cases j <;>
      simp [CycleQ2GeometricSurfaceWeightedChange.surfaceEvaluate, ambientCoordinate]
  exact AlgHom.congr_fun h p

/-- The coefficient change is computed from the original weighted polynomial. -/
theorem homogeneous_change (p : WeightedPoly) {n : ℕ}
    (hp : p.IsWeightedHomogeneous weight n) :
    ambientChangeEvaluate (thirdDehomogenize p) =
      ambientInverse ^ n * base (firstSurfaceDehomogenize p) := by
  have h := dehomogenize_scaling (ambientCoordinate none) (ambientCoordinate (some 0))
    (ambientCoordinate (some 1)) (ambientCoordinate (some 2)) ambientInverse
    coordinate_mul_inverse p n hp
  rw [base_evaluate] at h
  exact h

def ambientJacobian : Matrix (Option (Fin 3)) (Option (Fin 3)) AmbientOverlap :=
  fun j k => ambientPartial k (ambientChangeCoordinate j)

theorem gradient_change (p : WeightedPoly) (n : ℕ)
    (hp : p.IsWeightedHomogeneous weight n) (i : Option (Fin 3)) :
    ambientPartial i (ambientChangeEvaluate (thirdDehomogenize p)) =
      ambientInverse ^ n * base (pderiv i (firstSurfaceDehomogenize p)) +
        base (firstSurfaceDehomogenize p) *
          (n • ambientInverse ^ (n-1) * ambientPartial i ambientInverse) := by
  rw [homogeneous_change p hp, Derivation.leibniz, ambientPartial_base,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_assoc]

private theorem derivative_mul_square {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (z c t : R) (ht : D t = -(t^2) * D c) :
    D (z*t^2) = t^2 * D z - (2*z*t^3) * D c := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ht]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul]
  ring

private theorem derivative_mul_linear {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (a c t : R) (ht : D t = -(t^2) * D c) :
    D (a*t) = t * D a - (a*t^2) * D c := by
  rw [Derivation.leibniz, ht]
  simp only [smul_eq_mul]
  ring

theorem ambientJacobian_none (j : Option (Fin 3)) :
    ambientJacobian none j = ambientInverse^2 * (if none=j then 1 else 0) -
      (2*ambientCoordinate none*ambientInverse^3) * (if some 2=j then 1 else 0) := by
  change ambientPartial j (ambientCoordinate none*ambientInverse^2) = _
  rw [derivative_mul_square (ambientPartial j) _ _ _ (ambientPartial_inverse j),
    ambientPartial_coordinate, ambientPartial_coordinate]

theorem ambientJacobian_some0 (j : Option (Fin 3)) :
    ambientJacobian (some 0) j = ambientInverse * (if some 0=j then 1 else 0) -
      (ambientCoordinate (some 0)*ambientInverse^2) * (if some 2=j then 1 else 0) := by
  change ambientPartial j (ambientCoordinate (some 0)*ambientInverse) = _
  rw [derivative_mul_linear (ambientPartial j) _ _ _ (ambientPartial_inverse j),
    ambientPartial_coordinate, ambientPartial_coordinate]

theorem ambientJacobian_some1 (j : Option (Fin 3)) :
    ambientJacobian (some 1) j = -(ambientInverse^2) * (if some 2=j then 1 else 0) := by
  change ambientPartial j ambientInverse = _
  rw [ambientPartial_inverse, ambientPartial_coordinate]

theorem ambientJacobian_some2 (j : Option (Fin 3)) :
    ambientJacobian (some 2) j = ambientInverse * (if some 1=j then 1 else 0) -
      (ambientCoordinate (some 1)*ambientInverse^2) * (if some 2=j then 1 else 0) := by
  change ambientPartial j (ambientCoordinate (some 1)*ambientInverse) = _
  rw [derivative_mul_linear (ambientPartial j) _ _ _ (ambientPartial_inverse j),
    ambientPartial_coordinate, ambientPartial_coordinate]

def jacobianFin : Matrix (Fin 4) (Fin 4) AmbientOverlap :=
  fun i j => ambientJacobian (_root_.finSuccEquiv 3 i) (_root_.finSuccEquiv 3 j)

private theorem coordinateIndex (i : Fin 4) :
    _root_.finSuccEquiv 3 i = (![none,some 0,some 1,some 2] : Fin 4 → Option (Fin 3)) i := by
  fin_cases i <;> rfl

theorem jacobianFin_eq :
    jacobianFin =
      !![ambientInverse^2, 0, 0, -2*ambientCoordinate none*ambientInverse^3;
         0, ambientInverse, 0, -ambientCoordinate (some 0)*ambientInverse^2;
         0, 0, 0, -ambientInverse^2;
         0, 0, ambientInverse, -ambientCoordinate (some 1)*ambientInverse^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianFin, coordinateIndex, ambientJacobian_none, ambientJacobian_some0,
      ambientJacobian_some1, ambientJacobian_some2]

private theorem succAbove_four (i : Fin 4) (j : Fin 3) :
    i.succAbove j = (!![(1 : Fin 4),2,3; 0,2,3; 0,1,3; 0,1,2] i j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The sign is positive for the first-to-third coordinate permutation. -/
theorem jacobianFin_det : jacobianFin.det = ambientInverse^6 := by
  rw [jacobianFin_eq]
  simp [Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.sum_univ_succ, succAbove_four]
  ring

/-- The actual Kähler module of the ambient localization has its coordinate basis. -/
def ambientKaehlerBasis :
    Basis (Option (Fin 3)) AmbientOverlap (KaehlerDifferential ℂ AmbientOverlap) := by
  letI : Algebra.FormallyEtale SurfacePoly AmbientOverlap :=
    Algebra.FormallyEtale.of_isLocalization
      (Rₘ := AmbientOverlap) (Submonoid.powers (X (some (2 : Fin 3)) : SurfacePoly))
  exact ((KaehlerDifferential.mvPolynomialBasis ℂ (Option (Fin 3))).baseChange AmbientOverlap).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ SurfacePoly AmbientOverlap)

theorem ambientKaehlerBasis_apply (j : Option (Fin 3)) :
    ambientKaehlerBasis j = KaehlerDifferential.D ℂ AmbientOverlap (ambientCoordinate j) := by
  letI : Algebra.FormallyEtale SurfacePoly AmbientOverlap :=
    Algebra.FormallyEtale.of_isLocalization
      (Rₘ := AmbientOverlap) (Submonoid.powers (X (some (2 : Fin 3)) : SurfacePoly))
  simp only [ambientKaehlerBasis, Basis.map_apply, Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

def ambientFunctional (j : Option (Fin 3)) :
    KaehlerDifferential ℂ AmbientOverlap →ₗ[AmbientOverlap] AmbientOverlap :=
  CycleQ2GeometricFunctionalDifferentials.localFunctional
    (Submonoid.powers (X (some (2 : Fin 3)) : SurfacePoly)) AmbientOverlap
    ((KaehlerDifferential.mvPolynomialBasis ℂ (Option (Fin 3))).coord j)

theorem ambientFunctional_D (j : Option (Fin 3)) (a : AmbientOverlap) :
    ambientFunctional j (KaehlerDifferential.D ℂ AmbientOverlap a) = ambientPartial j a := rfl

theorem ambientKaehlerBasis_coord (j : Option (Fin 3)) :
    ambientKaehlerBasis.coord j = ambientFunctional j := by
  apply ambientKaehlerBasis.ext
  intro k
  rw [Basis.coord_apply, Basis.repr_self, ambientKaehlerBasis_apply, ambientFunctional_D,
    ambientPartial_coordinate]
  simp only [Finsupp.single_apply]

theorem ambient_D_expand (p : AmbientOverlap) :
    KaehlerDifferential.D ℂ AmbientOverlap p =
      ∑ j : Option (Fin 3), ambientPartial j p •
        KaehlerDifferential.D ℂ AmbientOverlap (ambientCoordinate j) := by
  have h := ambientKaehlerBasis.sum_repr (KaehlerDifferential.D ℂ AmbientOverlap p)
  have hc (j : Option (Fin 3)) :
      ambientKaehlerBasis.repr (KaehlerDifferential.D ℂ AmbientOverlap p) j =
        ambientPartial j p := by
    change ambientKaehlerBasis.coord j _ = _
    rw [ambientKaehlerBasis_coord]
    rfl
  simpa only [hc, ambientKaehlerBasis_apply] using h.symm

end Ambient

open Ambient

variable {R : Type*} [CommRing R]

def firstGradient (φ : AmbientOverlap →+* R) (p : SurfacePoly) (j : Fin 4) : R :=
  φ (base (pderiv (_root_.finSuccEquiv 3 j) p))

def pulledGradient (φ : AmbientOverlap →+* R) (p : SurfacePoly) (j : Fin 4) : R :=
  φ (ambientPartial (_root_.finSuccEquiv 3 j) (ambientChangeEvaluate p))

def thirdGradient (φ : AmbientOverlap →+* R) (p : SurfacePoly) (j : Fin 4) : R :=
  φ (ambientChangeEvaluate (pderiv (_root_.finSuccEquiv 3 j) p))

def sourcePolynomialMap (φ : AmbientOverlap →+* R) : SurfacePoly →+* R :=
  φ.comp base.toRingHom

def targetPolynomialMap (φ : AmbientOverlap →+* R) : SurfacePoly →+* R :=
  φ.comp ambientChangeEvaluate.toRingHom

def mixedGradientMatrix (φ : AmbientOverlap →+* R) (r θ : ℂ)
    (p q : SurfacePoly) : Matrix (Fin 4) (Fin 4) R :=
  ![firstGradient φ (firstEquations r θ 0),
    firstGradient φ (firstEquations r θ 1), pulledGradient φ p, pulledGradient φ q]

def changedGradientMatrix (φ : AmbientOverlap →+* R) (r θ : ℂ)
    (p q : SurfacePoly) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => thirdGradient φ (augmentedPolynomialRows (thirdEquations r θ) p q i) j

theorem pulledGradient_chain (φ : AmbientOverlap →+* R) (p : SurfacePoly) (j : Fin 4) :
    pulledGradient φ p j = ∑ k : Fin 4,
      thirdGradient φ p k * φ (jacobianFin k j) := by
  unfold pulledGradient
  change φ (ambientPartial (_root_.finSuccEquiv 3 j) (aeval ambientChangeCoordinate p)) = _
  rw [CycleQ2GeometricSurfaceWeightedChange.derivation_aeval, map_sum]
  calc
    _ = ∑ k : Option (Fin 3), φ (ambientChangeEvaluate (pderiv k p)) *
        φ (ambientJacobian k (_root_.finSuccEquiv 3 j)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact map_mul φ _ _
    _ = _ := (Equiv.sum_comp (_root_.finSuccEquiv 3) _).symm

theorem pulledGradient_firstEquation (r θ : ℂ) (φ : AmbientOverlap →+* R)
    (hF : φ (base (firstEquations r θ 0)) = 0) (j : Fin 4) :
    pulledGradient φ (thirdEquations r θ 0) j =
      φ ambientInverse ^ 6 * firstGradient φ (firstEquations r θ 0) j := by
  have hf : firstSurfaceDehomogenize (actualSeedEquation r θ) = firstEquations r θ 0 := by
    simp only [firstEquations, Matrix.cons_val_zero]
    exact firstSurfaceDehomogenize_equation r θ
  have h := congrArg φ (gradient_change (actualSeedEquation r θ) 6
    (actualSeedEquation_homogeneous r θ) (_root_.finSuccEquiv 3 j))
  rw [hf] at h
  simpa only [thirdEquations, dehomogenizedEquations, Matrix.cons_val_zero,
    map_add, map_mul, map_pow, hF, zero_mul, add_zero,
    pulledGradient, firstGradient, thirdDehomogenize] using h

theorem pulledGradient_secondEquation (r θ : ℂ) (φ : AmbientOverlap →+* R)
    (hh : φ (base (firstEquations r θ 1)) = 0) (j : Fin 4) :
    pulledGradient φ (thirdEquations r θ 1) j =
      φ ambientInverse ^ 3 * firstGradient φ (firstEquations r θ 1) j := by
  have hf : firstSurfaceDehomogenize (thetaH θ) = firstEquations r θ 1 := by
    simp only [firstEquations, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact firstSurfaceDehomogenize_h θ
  have h := congrArg φ (gradient_change (thetaH θ) 3
    (thetaH_homogeneous θ) (_root_.finSuccEquiv 3 j))
  rw [hf] at h
  simpa only [thirdEquations, dehomogenizedEquations, Matrix.cons_val_one,
    Matrix.cons_val_zero, map_add, map_mul, map_pow, hh, zero_mul, add_zero,
    pulledGradient, firstGradient, thirdDehomogenize] using h

private theorem weightedDiagonal_det (t : R) :
    (Matrix.diagonal (![t^6,t^3,1,1] : Fin 4 → R)).det = t^9 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

/-- The actual positive first-to-third residue factor, before any choice
of surface section or cohomology class. -/
theorem mixedJacobian_transition (r θ : ℂ) (φ : AmbientOverlap →+* R)
    (hF : φ (base (firstEquations r θ 0)) = 0)
    (hh : φ (base (firstEquations r θ 1)) = 0) (p q : SurfacePoly) :
    Matrix.det ![firstGradient φ (firstEquations r θ 0),
      firstGradient φ (firstEquations r θ 1), pulledGradient φ p, pulledGradient φ q] =
      φ (ambientCoordinate (some 2)) ^ 3 *
        Matrix.det (fun i j : Fin 4 =>
          thirdGradient φ (augmentedPolynomialRows (thirdEquations r θ) p q i) j) := by
  let T : Matrix (Fin 4) (Fin 4) R := fun i j =>
    thirdGradient φ (augmentedPolynomialRows (thirdEquations r θ) p q i) j
  let J : Matrix (Fin 4) (Fin 4) R := fun i j => φ (jacobianFin i j)
  let B : Matrix (Fin 4) (Fin 4) R :=
    ![firstGradient φ (firstEquations r θ 0),
      firstGradient φ (firstEquations r θ 1), pulledGradient φ p, pulledGradient φ q]
  have hmul : T*J = Matrix.diagonal ![φ ambientInverse^6,φ ambientInverse^3,1,1]*B := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (∑ k : Fin 4, thirdGradient φ
      (augmentedPolynomialRows (thirdEquations r θ) p q i) k * φ (jacobianFin k j)) = _
    rw [← pulledGradient_chain]
    fin_cases i <;> simp only [augmentedPolynomialRows, B,
      Matrix.cons_val_zero', Matrix.cons_val_succ', one_mul]
    · exact pulledGradient_firstEquation r θ φ hF j
    · exact pulledGradient_secondEquation r θ φ hh j
  have hdetJ : J.det = φ ambientInverse^6 := by
    change (φ.mapMatrix jacobianFin).det = _
    rw [← RingHom.map_det, jacobianFin_det, map_pow]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdetJ, Matrix.det_mul, weightedDiagonal_det] at hdet
  have ht : φ (ambientCoordinate (some 2)) * φ ambientInverse = 1 := by
    rw [← map_mul, coordinate_mul_inverse, map_one]
  have hu : IsUnit (φ ambientInverse) :=
    isUnit_iff_exists_inv.mpr ⟨φ (ambientCoordinate (some 2)), (mul_comm _ _).trans ht⟩
  apply (hu.pow 9).mul_left_cancel
  have h3 : φ (ambientCoordinate (some 2))^3 * φ ambientInverse^3 = 1 := by
    rw [← mul_pow, ht, one_pow]
  calc
    φ ambientInverse^9 * B.det = T.det * φ ambientInverse^6 := hdet.symm
    _ = T.det * φ ambientInverse^6 *
        (φ (ambientCoordinate (some 2))^3 * φ ambientInverse^3) := by rw [h3, mul_one]
    _ = φ ambientInverse^9 * (φ (ambientCoordinate (some 2))^3 * T.det) := by ring

/-- The cubic coefficient cancels the actual positive residue factor. -/
theorem cubic_scalar_balance (φ : AmbientOverlap →+* R) (p : WeightedPoly)
    (hp : p.IsWeightedHomogeneous weight 3) :
    targetPolynomialMap φ (thirdDehomogenize p) *
        φ (ambientCoordinate (some 2))^3 =
      sourcePolynomialMap φ (firstSurfaceDehomogenize p) := by
  change φ (ambientChangeEvaluate (thirdDehomogenize p)) * _ = _
  rw [homogeneous_change p hp, map_mul, map_pow]
  have h3 : φ ambientInverse^3 * φ (ambientCoordinate (some 2))^3 = 1 := by
    rw [← mul_pow, ← map_mul, mul_comm ambientInverse, coordinate_mul_inverse,
      map_one, one_pow]
  calc
    _ = sourcePolynomialMap φ (firstSurfaceDehomogenize p) *
        (φ ambientInverse^3 * φ (ambientCoordinate (some 2))^3) := by
      change _ = φ (base (firstSurfaceDehomogenize p)) * _
      ring
    _ = _ := by rw [h3, mul_one]

end CycleQ2SurfaceFirstThirdTransition

end

/-!
## The actual first-to-third residue transition

The ambient localization maps to the actual common section ring using the
original homogeneous coordinate ratios. The positive mixed determinant and
actual Kähler differential expansion then identify the two original residue
sections. Their fixed degree-three coefficients cancel the transition factor.
-/

noncomputable section

namespace CycleQ2SurfaceFirstThirdTransition

open MvPolynomial Module
open CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceDehomogenizedCharts
open CycleQ2CartierSurfaceGrading CycleQ2ThirdSurfaceChart

section ActualSections

open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2CartierProjectiveCover CycleQ2GeometricAffineChartSections
open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
open CycleQ2GeometricExteriorSheaf
open CycleQ2GeometricSurfaceResidueSections CycleQ2SurfaceCommonOpen
open CycleQ2SurfaceResidueSheafOverlap CycleQ2GeometricSurfaceCoefficients
open CycleQ2CrossChartResidueSections
open Ambient

variable (r θ : ℂ) (n₁ t₁ n₃ t₃ : SurfacePoly)
  (V : (projectiveSurface r θ).Opens)
  (h₁ : V ≤ firstPatchOpen r θ n₁ t₁)
  (h₃ : V ≤ thirdPatchOpen r θ n₃ t₃)

def firstPolynomialSection : SurfacePoly →+* Γ(projectiveSurface r θ,V) :=
  (chartSection (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁))).comp
    (algebraMap SurfacePoly (AdjunctionPatch (firstEquations r θ) n₁ t₁))

def thirdPolynomialSection : SurfacePoly →+* Γ(projectiveSurface r θ,V) :=
  (chartSection (thirdPatchChart r θ n₃ t₃) (Over.mk (homOfLE h₃))).comp
    (algebraMap SurfacePoly (AdjunctionPatch (thirdEquations r θ) n₃ t₃))

theorem firstPolynomialSection_equation (j : Fin 2) :
    firstPolynomialSection r θ n₁ t₁ V h₁ (firstEquations r θ j) = 0 := by
  change chartSection _ _ (algebraMap SurfacePoly (AdjunctionPatch _ _ _)
    (firstEquations r θ j)) = 0
  rw [IsScalarTower.algebraMap_apply SurfacePoly (SurfaceChartRing (firstEquations r θ))
    (AdjunctionPatch (firstEquations r θ) n₁ t₁)]
  have hj : algebraMap SurfacePoly (SurfaceChartRing (firstEquations r θ))
      (firstEquations r θ j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
  rw [hj, map_zero, map_zero]

theorem firstPolynomialSection_base (p : SurfacePoly) :
    firstPolynomialSection r θ n₁ t₁ V h₁ p =
      chartSurfaceSectionMap (firstEquations r θ) n₁ t₁
        (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁))
        (Ideal.Quotient.mk (surfaceChartIdeal (firstEquations r θ)) p) := by
  change chartSection _ _ (algebraMap SurfacePoly (AdjunctionPatch _ _ _) p) = _
  rw [IsScalarTower.algebraMap_apply SurfacePoly (SurfaceChartRing (firstEquations r θ))
    (AdjunctionPatch (firstEquations r θ) n₁ t₁)]
  rfl

theorem thirdPolynomialSection_base (p : SurfacePoly) :
    thirdPolynomialSection r θ n₃ t₃ V h₃ p =
      chartSurfaceSectionMap (thirdEquations r θ) n₃ t₃
        (thirdPatchChart r θ n₃ t₃) (Over.mk (homOfLE h₃))
        (Ideal.Quotient.mk (surfaceChartIdeal (thirdEquations r θ)) p) := by
  change chartSection _ _ (algebraMap SurfacePoly (AdjunctionPatch _ _ _) p) = _
  rw [IsScalarTower.algebraMap_apply SurfacePoly (SurfaceChartRing (thirdEquations r θ))
    (AdjunctionPatch (thirdEquations r θ) n₃ t₃)]
  rfl

variable (φ : AmbientOverlap →+* Γ(projectiveSurface r θ,V))
  (hsource : ∀ p : SurfacePoly, φ (base p) =
    firstPolynomialSection r θ n₁ t₁ V h₁ p)
  (htarget : ∀ p : SurfacePoly, φ (ambientChangeEvaluate p) =
    thirdPolynomialSection r θ n₃ t₃ V h₃ p)

include hsource in
theorem ambientSectionMap_complex (c : ℂ) :
    φ (algebraMap ℂ AmbientOverlap c) =
      coefficientOn (projectiveSurface r θ).sheaf
        (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)) V c := by
  have hc : algebraMap ℂ AmbientOverlap c = base (C c) := by
    exact (base.commutes c).symm
  rw [hc, hsource]
  change chartSection (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁))
    (algebraMap SurfacePoly (AdjunctionPatch (firstEquations r θ) n₁ t₁) (C c)) = _
  have hC : algebraMap SurfacePoly (AdjunctionPatch (firstEquations r θ) n₁ t₁) (C c) =
      algebraMap ℂ (AdjunctionPatch (firstEquations r θ) n₁ t₁) c := by
    exact (IsScalarTower.algebraMap_apply ℂ SurfacePoly
      (AdjunctionPatch (firstEquations r θ) n₁ t₁) c).symm
  rw [hC]
  exact chartSection_complex (firstPatchChart r θ n₁ t₁)
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
    (firstPatchChart_overComplex r θ n₁ t₁) _ c

def ambientDifferentialSection : KaehlerDifferential ℂ AmbientOverlap →+
    (differentialSheaf (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))).val.obj (op V) :=
  sectionLift (projectiveSurface r θ).sheaf
    (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))
    (differentialSheaf (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    (universalDifferential (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    V φ (ambientSectionMap_complex r θ n₁ t₁ V h₁ φ hsource)

include hsource in
theorem ambientDifferentialSection_D (a : AmbientOverlap) :
    ambientDifferentialSection r θ n₁ t₁ V h₁ φ hsource
        (KaehlerDifferential.D ℂ AmbientOverlap a) =
      (universalDifferential (projectiveSurface r θ).sheaf
        (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))).d
        (X := op V) (φ a) :=
  sectionLift_D (projectiveSurface r θ).sheaf
    (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))
    (differentialSheaf (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    (universalDifferential (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    V φ (ambientSectionMap_complex r θ n₁ t₁ V h₁ φ hsource) a

include hsource in
theorem ambientDifferentialSection_smul (a : AmbientOverlap)
    (ω : KaehlerDifferential ℂ AmbientOverlap) :
    ambientDifferentialSection r θ n₁ t₁ V h₁ φ hsource (a • ω) =
      φ a • ambientDifferentialSection r θ n₁ t₁ V h₁ φ hsource ω :=
  sectionLift_smul (projectiveSurface r θ).sheaf
    (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))
    (differentialSheaf (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    (universalDifferential (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)))
    V φ (ambientSectionMap_complex r θ n₁ t₁ V h₁ φ hsource) a ω

include hsource htarget in
theorem thirdPolynomialDifferential_expansion (p : SurfacePoly) :
    polynomialDifferentialSection_common
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (thirdEquations r θ) n₃ t₃ (thirdPatchChart r θ n₃ t₃)
        (Over.mk (homOfLE h₃)) p =
      chartAmbientDifferential
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (firstEquations r θ) n₁ t₁ (firstPatchChart r θ n₁ t₁)
        (Over.mk (homOfLE h₁)) (pulledGradient φ p) := by
  let L := ambientDifferentialSection r θ n₁ t₁ V h₁ φ hsource
  have hsourceD (j : Option (Fin 3)) :
      L (KaehlerDifferential.D ℂ AmbientOverlap (ambientCoordinate j)) =
        polynomialDifferentialSection_common
          (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
          (firstEquations r θ) n₁ t₁ (firstPatchChart r θ n₁ t₁)
          (Over.mk (homOfLE h₁)) (X j) := by
    rw [ambientDifferentialSection_D]
    apply congrArg ((universalDifferential (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))).d
      (X := op V))
    exact hsource (X j)
  have htargetD : L (KaehlerDifferential.D ℂ AmbientOverlap (ambientChangeEvaluate p)) =
      polynomialDifferentialSection_common
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (thirdEquations r θ) n₃ t₃ (thirdPatchChart r θ n₃ t₃)
        (Over.mk (homOfLE h₃)) p := by
    rw [ambientDifferentialSection_D]
    apply congrArg ((universalDifferential (projectiveSurface r θ).sheaf
      (schemeCoefficient (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ))).d
      (X := op V))
    exact htarget p
  rw [← htargetD, ambient_D_expand, map_sum]
  simp only [L, ambientDifferentialSection_smul, hsourceD]
  symm
  exact Equiv.sum_comp (_root_.finSuccEquiv 3)
    (fun j : Option (Fin 3) => φ (ambientPartial j (ambientChangeEvaluate p)) •
      polynomialDifferentialSection_common
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (firstEquations r θ) n₁ t₁ (firstPatchChart r θ n₁ t₁)
        (Over.mk (homOfLE h₁)) (X j))

include hsource htarget in
theorem actual_mixed_determinant (p q : SurfacePoly) :
    Matrix.det ![
      chartEquationGradient (firstEquations r θ) n₁ t₁
        (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁)) 0,
      chartEquationGradient (firstEquations r θ) n₁ t₁
        (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁)) 1,
      pulledGradient φ p, pulledGradient φ q] =
      ((φ (ambientCoordinate (some 2)))^3) *
        (show Γ(projectiveSurface r θ,V) from
        chartSurfaceSectionMap (thirdEquations r θ) n₃ t₃
          (thirdPatchChart r θ n₃ t₃) (Over.mk (homOfLE h₃))
          (augmentedJacobian (thirdEquations r θ) p q)) := by
  have hF : sourcePolynomialMap φ (firstEquations r θ 0) = 0 :=
    (hsource _).trans (firstPolynomialSection_equation r θ n₁ t₁ V h₁ 0)
  have hh : sourcePolynomialMap φ (firstEquations r θ 1) = 0 :=
    (hsource _).trans (firstPolynomialSection_equation r θ n₁ t₁ V h₁ 1)
  have hleft : ![
      chartEquationGradient (firstEquations r θ) n₁ t₁
        (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁)) 0,
      chartEquationGradient (firstEquations r θ) n₁ t₁
        (firstPatchChart r θ n₁ t₁) (Over.mk (homOfLE h₁)) 1,
      pulledGradient φ p, pulledGradient φ q] = mixedGradientMatrix φ r θ p q := by
    ext i j
    fin_cases i <;> simp only [mixedGradientMatrix, Matrix.cons_val_zero', Matrix.cons_val_succ']
    · exact ((hsource _).trans (firstPolynomialSection_base r θ n₁ t₁ V h₁ _)).symm
    · exact ((hsource _).trans (firstPolynomialSection_base r θ n₁ t₁ V h₁ _)).symm
  have hright : (changedGradientMatrix φ r θ p q).det =
      chartSurfaceSectionMap (thirdEquations r θ) n₃ t₃
        (thirdPatchChart r θ n₃ t₃) (Over.mk (homOfLE h₃))
        (augmentedJacobian (thirdEquations r θ) p q) := by
    rw [augmentedJacobian_polynomial, RingHom.map_det]
    congr 1
    ext i j
    exact (htarget _).trans (thirdPolynomialSection_base r θ n₃ t₃ V h₃ _)
  calc
    _ = (mixedGradientMatrix φ r θ p q).det := congrArg Matrix.det hleft
    _ = (φ (ambientCoordinate (some 2)))^3 * (changedGradientMatrix φ r θ p q).det :=
      mixedJacobian_transition r θ φ hF hh p q
    _ = _ := congrArg (fun d : Γ(projectiveSurface r θ,V) =>
      (φ (ambientCoordinate (some 2)))^3 * d) hright

include hsource htarget in
/-- The determinant calculation is now an equality of the genuine
exterior-sheaf sections on the actual projective overlap. -/
theorem residueSheafSection_transition_of_maps :
    chartResidueSheafSection
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (thirdEquations r θ) n₃ t₃ (thirdPatchChart r θ n₃ t₃)
        (thirdPatchChart_overComplex r θ n₃ t₃) (Over.mk (homOfLE h₃)) =
      ((φ (ambientCoordinate (some 2)))^3) •
        chartResidueSheafSection
          (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
          (firstEquations r θ) n₁ t₁ (firstPatchChart r θ n₁ t₁)
          (firstPatchChart_overComplex r θ n₁ t₁) (Over.mk (homOfLE h₁)) :=
  CycleQ2CrossChartResidueSections.residueSheafSection_transition
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
    (firstEquations r θ) (thirdEquations r θ) n₁ t₁ n₃ t₃
    (firstPatchChart r θ n₁ t₁) (thirdPatchChart r θ n₃ t₃)
    (firstPatchChart_overComplex r θ n₁ t₁) (thirdPatchChart_overComplex r θ n₃ t₃)
    V h₁ h₃ (pulledGradient φ) (((φ (ambientCoordinate (some 2)))^3))
    (thirdPolynomialDifferential_expansion r θ n₁ t₁ n₃ t₃ V h₁ h₃ φ hsource htarget)
    (actual_mixed_determinant r θ n₁ t₁ n₃ t₃ V h₁ h₃ φ hsource htarget)

include hsource htarget in
theorem orientedCubicSections_agree_of_maps (p : MvPolynomial (Fin 5) ℂ)
    (hp : p.IsWeightedHomogeneous weight 3) :
    (show (surfaceExteriorSheaf r θ).val.obj (op V) from
      firstCubicSection r θ n₁ t₁ p (Over.mk (homOfLE h₁))) =
      (show (surfaceExteriorSheaf r θ).val.obj (op V) from
        thirdCubicSection r θ n₃ t₃ p (Over.mk (homOfLE h₃))) := by
  have hcoeff : thirdPolynomialSection r θ n₃ t₃ V h₃ (thirdDehomogenize p) *
      ((φ (ambientCoordinate (some 2)))^3) =
      firstPolynomialSection r θ n₁ t₁ V h₁ (firstSurfaceDehomogenize p) := by
    rw [← htarget, ← hsource]
    exact cubic_scalar_balance φ p hp
  let a : Γ(projectiveSurface r θ,V) :=
    firstPolynomialSection r θ n₁ t₁ V h₁ (firstSurfaceDehomogenize p)
  let b : Γ(projectiveSurface r θ,V) :=
    thirdPolynomialSection r θ n₃ t₃ V h₃ (thirdDehomogenize p)
  let c : Γ(projectiveSurface r θ,V) := (φ (ambientCoordinate (some 2)))^3
  let u : (surfaceExteriorSheaf r θ).val.obj (op V) :=
    chartResidueSheafSection (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ) (firstEquations r θ) n₁ t₁
      (firstPatchChart r θ n₁ t₁) (firstPatchChart_overComplex r θ n₁ t₁)
      (Over.mk (homOfLE h₁))
  let v : (surfaceExteriorSheaf r θ).val.obj (op V) :=
    chartResidueSheafSection (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ) (thirdEquations r θ) n₃ t₃
      (thirdPatchChart r θ n₃ t₃) (thirdPatchChart_overComplex r θ n₃ t₃)
      (Over.mk (homOfLE h₃))
  have hv : v = c • u :=
    residueSheafSection_transition_of_maps r θ n₁ t₁ n₃ t₃ V h₁ h₃ φ hsource htarget
  have hab : b*c = a := hcoeff
  change a • u = b • v
  calc
    _ = (b*c) • u := congrArg (fun s : Γ(projectiveSurface r θ,V) => s • u) hab.symm
    _ = b • (c • u) := mul_smul b c u
    _ = b • v := congrArg (fun w : (surfaceExteriorSheaf r θ).val.obj (op V) => b • w) hv.symm

end ActualSections

section LiteralMapBinding

open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2CartierProjectiveCover CycleQ2GeometricAffineChartSections
open CycleQ2GeometricSurfaceJacobianCharts CycleQ2GeometricPrincipalChartSections
open CycleQ2SurfaceCommonOpen CycleQ2SurfaceResidueSheafOverlap
open CycleQ2SurfaceCoordinateSections CycleQ2SeedTrace
open Ambient

variable (r θ : ℂ) (n₁ t₁ n₃ t₃ : SurfacePoly)
  (V : (projectiveSurface r θ).Opens)
  (h₁ : V ≤ firstPatchOpen r θ n₁ t₁)
  (h₃ : V ≤ thirdPatchOpen r θ n₃ t₃)

/-- An arbitrary augmented patch uses the unchanged first chart's
actual homogeneous coefficient sections. -/
theorem firstPolynomialSection_homogeneous (n : ℕ) (p : MvPolynomial (Fin 5) ℂ)
    (hp : p.IsWeightedHomogeneous weight n) :
    firstPolynomialSection r θ n₁ t₁ V h₁ (firstSurfaceDehomogenize p) =
      coordinatePolynomialSection r θ 1 V (h₁.trans (firstPatchOpen_le r θ n₁ t₁)) p := by
  calc
    _ = chartSection (firstAffineChart r θ)
        (Over.mk (homOfLE (h₁.trans (firstPatchOpen_le r θ n₁ t₁))))
        (algebraMap SurfacePoly (SurfaceChartRing (firstEquations r θ))
          (firstSurfaceDehomogenize p)) := by
      change chartSection
        (principalChart (firstAffineChart r θ) (augmentedJacobian (firstEquations r θ) n₁ t₁))
        (Over.mk (homOfLE h₁))
        (algebraMap SurfacePoly (AdjunctionPatch (firstEquations r θ) n₁ t₁)
          (firstSurfaceDehomogenize p)) = _
      rw [IsScalarTower.algebraMap_apply SurfacePoly (SurfaceChartRing (firstEquations r θ))
        (AdjunctionPatch (firstEquations r θ) n₁ t₁)]
      simpa only [Over.mk_hom, homOfLE_comp] using
        (principal_chartSection (firstAffineChart r θ)
          (augmentedJacobian (firstEquations r θ) n₁ t₁) (Over.mk (homOfLE h₁))
          (algebraMap SurfacePoly (SurfaceChartRing (firstEquations r θ))
            (firstSurfaceDehomogenize p)))
    _ = _ := first_chart_polynomial_section r θ V
      (h₁.trans (firstPatchOpen_le r θ n₁ t₁)) n p hp

/-- On the third chart the generic coordinate map is the literal map. -/
theorem thirdPolynomialSection_weighted (p : MvPolynomial (Fin 5) ℂ) :
    thirdPolynomialSection r θ n₃ t₃ V h₃ (thirdDehomogenize p) =
      coordinatePolynomialSection r θ 3 V (h₃.trans (thirdPatchOpen_le r θ n₃ t₃)) p := by
  calc
    _ = chartSection (thirdAffineChart r θ)
        (Over.mk (homOfLE (h₃.trans (thirdPatchOpen_le r θ n₃ t₃))))
        (algebraMap SurfacePoly (ThirdChartRing r θ) (thirdDehomogenize p)) := by
      change chartSection
        (principalChart (thirdAffineChart r θ) (augmentedJacobian (thirdEquations r θ) n₃ t₃))
        (Over.mk (homOfLE h₃))
        (algebraMap SurfacePoly (AdjunctionPatch (thirdEquations r θ) n₃ t₃)
          (thirdDehomogenize p)) = _
      rw [IsScalarTower.algebraMap_apply SurfacePoly (ThirdChartRing r θ)
        (AdjunctionPatch (thirdEquations r θ) n₃ t₃)]
      simpa only [Over.mk_hom, homOfLE_comp] using
        (principal_chartSection (thirdAffineChart r θ)
          (augmentedJacobian (thirdEquations r θ) n₃ t₃) (Over.mk (homOfLE h₃))
          (algebraMap SurfacePoly (ThirdChartRing r θ) (thirdDehomogenize p)))
    _ = _ := rfl

/-- The inverse ratio and every coefficient are actual structure-sheaf
sections; this is the projective weighted identity on the given open. -/
theorem homogeneous_section_change (n : ℕ) (p : MvPolynomial (Fin 5) ℂ)
    (hp : p.IsWeightedHomogeneous weight n) :
    thirdPolynomialSection r θ n₃ t₃ V h₃ (thirdDehomogenize p) =
      (thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 1)))^n *
        firstPolynomialSection r θ n₁ t₁ V h₁ (firstSurfaceDehomogenize p) := by
  have h := coordinatePolynomialSection_change r θ 1 3 V
    (h₁.trans (firstPatchOpen_le r θ n₁ t₁))
    (h₃.trans (thirdPatchOpen_le r θ n₃ t₃)) n p hp
  change coordinatePolynomialSection r θ 3 V
      (h₃.trans (thirdPatchOpen_le r θ n₃ t₃)) p =
    coordinatePolynomialSection r θ 3 V (h₃.trans (thirdPatchOpen_le r θ n₃ t₃))
      (X (1 : Fin 5)) ^ n *
    coordinatePolynomialSection r θ 1 V (h₁.trans (firstPatchOpen_le r θ n₁ t₁)) p at h
  rw [← thirdPolynomialSection_weighted r θ n₃ t₃ V h₃ p,
    ← thirdPolynomialSection_weighted r θ n₃ t₃ V h₃ (X (1 : Fin 5)),
    ← firstPolynomialSection_homogeneous r θ n₁ t₁ V h₁ n p hp] at h
  have hX : thirdDehomogenize (X (1 : Fin 5)) = X (some 1) := by
    rw [thirdDehomogenize_eq, aeval_X]
    rfl
  rw [hX] at h
  exact h

theorem literal_ratio_inverse :
    firstPolynomialSection r θ n₁ t₁ V h₁ (X (some 2)) *
      thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 1)) = 1 := by
  have hX : (X (3 : Fin 5) : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous weight 1 := by
    exact isWeightedHomogeneous_X ℂ weight (3 : Fin 5)
  have h := coordinateRatio_inverse r θ 1 3 V
    (h₁.trans (firstPatchOpen_le r θ n₁ t₁))
    (h₃.trans (thirdPatchOpen_le r θ n₃ t₃))
  change coordinatePolynomialSection r θ 1 V
      (h₁.trans (firstPatchOpen_le r θ n₁ t₁)) (X (3 : Fin 5)) *
    coordinatePolynomialSection r θ 3 V
      (h₃.trans (thirdPatchOpen_le r θ n₃ t₃)) (X (1 : Fin 5)) = 1 at h
  rw [← firstPolynomialSection_homogeneous r θ n₁ t₁ V h₁ 1 (X (3 : Fin 5)) hX,
    ← thirdPolynomialSection_weighted r θ n₃ t₃ V h₃ (X (1 : Fin 5))] at h
  have hfirst : firstSurfaceDehomogenize (X (3 : Fin 5)) = X (some 2) := by
    rw [firstSurfaceDehomogenize, aeval_X]
    rfl
  have hthird : thirdDehomogenize (X (1 : Fin 5)) = X (some 1) := by
    rw [thirdDehomogenize_eq, aeval_X]
    rfl
  rw [hfirst, hthird] at h
  exact h

include h₃ in
theorem source_last_isUnit :
    IsUnit (firstPolynomialSection r θ n₁ t₁ V h₁ (X (some 2))) :=
  isUnit_iff_exists_inv.mpr ⟨thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 1)),
    literal_ratio_inverse r θ n₁ t₁ n₃ t₃ V h₁ h₃⟩

/-- The actual ambient map into the common section ring. Its inverse
coordinate is justified by the actual projective ratio identity. -/
def literalAmbientSectionMap : AmbientOverlap →+* Γ(projectiveSurface r θ,V) :=
  Localization.awayLift (firstPolynomialSection r θ n₁ t₁ V h₁)
    (X (some (2 : Fin 3))) (source_last_isUnit r θ n₁ t₁ n₃ t₃ V h₁ h₃)

theorem literalAmbientSectionMap_source (p : SurfacePoly) :
    literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃ (base p) =
      firstPolynomialSection r θ n₁ t₁ V h₁ p :=
  IsLocalization.Away.lift_eq _ (source_last_isUnit r θ n₁ t₁ n₃ t₃ V h₁ h₃) p

theorem literalAmbientSectionMap_inverse :
    literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃ ambientInverse =
      thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 1)) := by
  apply (source_last_isUnit r θ n₁ t₁ n₃ t₃ V h₁ h₃).mul_left_cancel
  have h := congrArg (literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃)
    coordinate_mul_inverse
  rw [map_mul, ambientCoordinate, literalAmbientSectionMap_source, map_one] at h
  exact h.trans (literal_ratio_inverse r θ n₁ t₁ n₃ t₃ V h₁ h₃).symm

/-- The ambient substitution agrees with the actual third chart on
every polynomial, proved from the four homogeneous coordinate sections. -/
theorem literalAmbientSectionMap_target (p : SurfacePoly) :
    literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃ (ambientChangeEvaluate p) =
      thirdPolynomialSection r θ n₃ t₃ V h₃ p := by
  have hmaps :
      (literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃).comp ambientChangeEvaluate.toRingHom =
        thirdPolynomialSection r θ n₃ t₃ V h₃ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := homogeneous_section_change r θ n₁ t₁ n₃ t₃ V h₁ h₃
        0 (C c) (isWeightedHomogeneous_C weight c)
      have hC : ambientChangeEvaluate (C c) = base (C c) := by simp
      change literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃
        (ambientChangeEvaluate (C c)) = _
      rw [hC, literalAmbientSectionMap_source]
      simp only [thirdDehomogenize, dehomogenize, firstSurfaceDehomogenize,
        aeval_C, pow_zero, one_mul] at h
      change thirdPolynomialSection r θ n₃ t₃ V h₃ (C c) =
        firstPolynomialSection r θ n₁ t₁ V h₁ (C c) at h
      exact h.symm
    · intro j
      change literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃
        (ambientChangeEvaluate (X j)) = _
      cases j with
      | none =>
          have h := homogeneous_section_change r θ n₁ t₁ n₃ t₃ V h₁ h₃
            2 originalF2 originalF2_homogeneous
          have hthird : thirdDehomogenize originalF2 = X none := dehomogenize_f2 3
          rw [hthird, firstSurfaceDehomogenize_f2] at h
          simp only [ambientChangeEvaluate, aeval_X, ambientChangeCoordinate,
            map_mul, map_pow, literalAmbientSectionMap_inverse, ambientCoordinate,
            literalAmbientSectionMap_source]
          exact (mul_comm _ _).trans h.symm
      | some j =>
          fin_cases j
          · have hX : (X (0 : Fin 5) : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous weight 1 := by
              exact isWeightedHomogeneous_X ℂ weight (0 : Fin 5)
            have h := homogeneous_section_change r θ n₁ t₁ n₃ t₃ V h₁ h₃ 1 (X (0 : Fin 5)) hX
            simp only [thirdDehomogenize_eq, firstSurfaceDehomogenize, aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, pow_one] at h
            rw [ambientChangeEvaluate, aeval_X]
            change literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃
              (base (X (some 0)) * ambientInverse) =
                thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 0))
            rw [map_mul, literalAmbientSectionMap_source, literalAmbientSectionMap_inverse]
            exact (mul_comm _ _).trans h.symm
          · rw [ambientChangeEvaluate, aeval_X]
            change literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃ ambientInverse =
              thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 1))
            exact literalAmbientSectionMap_inverse r θ n₁ t₁ n₃ t₃ V h₁ h₃
          · have hX : (X (2 : Fin 5) : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous weight 1 := by
              exact isWeightedHomogeneous_X ℂ weight (2 : Fin 5)
            have h := homogeneous_section_change r θ n₁ t₁ n₃ t₃ V h₁ h₃ 1 (X (2 : Fin 5)) hX
            simp only [thirdDehomogenize_eq, firstSurfaceDehomogenize, aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, pow_one] at h
            rw [ambientChangeEvaluate, aeval_X]
            change literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃
              (base (X (some 1)) * ambientInverse) =
                thirdPolynomialSection r θ n₃ t₃ V h₃ (X (some 2))
            rw [map_mul, literalAmbientSectionMap_source, literalAmbientSectionMap_inverse]
            exact (mul_comm _ _).trans h.symm
  exact RingHom.congr_fun hmaps p

/-- The raw positive residue transition on the actual common subopen,
with its coefficient fixed by the original first-chart coordinate. -/
theorem literal_residueSheafSection_transition :
    CycleQ2GeometricExteriorSheaf.chartResidueSheafSection
        (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
        (thirdEquations r θ) n₃ t₃ (thirdPatchChart r θ n₃ t₃)
        (thirdPatchChart_overComplex r θ n₃ t₃) (Over.mk (homOfLE h₃)) =
      (firstPolynomialSection r θ n₁ t₁ V h₁ (X (some 2)))^3 •
        CycleQ2GeometricExteriorSheaf.chartResidueSheafSection
          (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex r θ)
          (firstEquations r θ) n₁ t₁ (firstPatchChart r θ n₁ t₁)
          (CycleQ2SurfaceResidueSheafOverlap.firstPatchChart_overComplex r θ n₁ t₁)
          (Over.mk (homOfLE h₁)) := by
  have h := residueSheafSection_transition_of_maps r θ n₁ t₁ n₃ t₃ V h₁ h₃
    (literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃)
    (literalAmbientSectionMap_source r θ n₁ t₁ n₃ t₃ V h₁ h₃)
    (literalAmbientSectionMap_target r θ n₁ t₁ n₃ t₃ V h₁ h₃)
  simpa only [ambientCoordinate, literalAmbientSectionMap_source] using h

/-- Closed signed cubic compatibility on every actual common subopen.
There is no supplied extension or residue compatibility premise. -/
theorem orientedCubicSections_agree_on_open (p : MvPolynomial (Fin 5) ℂ)
    (hp : p.IsWeightedHomogeneous weight 3) :
    (show (surfaceExteriorSheaf r θ).val.obj (op V) from
      firstCubicSection r θ n₁ t₁ p (Over.mk (homOfLE h₁))) =
      (show (surfaceExteriorSheaf r θ).val.obj (op V) from
        thirdCubicSection r θ n₃ t₃ p (Over.mk (homOfLE h₃))) :=
  orientedCubicSections_agree_of_maps r θ n₁ t₁ n₃ t₃ V h₁ h₃
    (literalAmbientSectionMap r θ n₁ t₁ n₃ t₃ V h₁ h₃)
    (literalAmbientSectionMap_source r θ n₁ t₁ n₃ t₃ V h₁ h₃)
    (literalAmbientSectionMap_target r θ n₁ t₁ n₃ t₃ V h₁ h₃) p hp

end LiteralMapBinding

section OverCompatibility

open CategoryTheory Opposite AlgebraicGeometry
open CycleQ2CartierProjectiveCover CycleQ2SurfaceCommonOpen
open CycleQ2SurfaceResidueSheafOverlap

variable (r θ : ℂ) (n₁ t₁ n₃ t₃ : SurfacePoly)

def firstCommonSubopen (V : Over (firstPatchOpen r θ n₁ t₁ ⊓ thirdPatchOpen r θ n₃ t₃)) :
    Over (firstPatchOpen r θ n₁ t₁) :=
  Over.mk (V.hom ≫ homOfLE inf_le_left)

def thirdCommonSubopen (V : Over (firstPatchOpen r θ n₁ t₁ ⊓ thirdPatchOpen r θ n₃ t₃)) :
    Over (thirdPatchOpen r θ n₃ t₃) :=
  Over.mk (V.hom ≫ homOfLE inf_le_right)

/-- The exact overlap API consumed by global cubic gluing. The first and third
charts both carry the existing positive orientation. -/
theorem orientedCubicSections_agree (p : MvPolynomial (Fin 5) ℂ)
    (hp : p.IsWeightedHomogeneous weight 3)
    (V : Over (firstPatchOpen r θ n₁ t₁ ⊓ thirdPatchOpen r θ n₃ t₃)) :
    (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
      firstCubicSection r θ n₁ t₁ p (firstCommonSubopen r θ n₁ t₁ n₃ t₃ V)) =
      (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
        thirdCubicSection r θ n₃ t₃ p (thirdCommonSubopen r θ n₁ t₁ n₃ t₃ V)) := by
  have eleft : V.hom ≫ homOfLE inf_le_left =
      homOfLE ((leOfHom V.hom).trans inf_le_left) := Subsingleton.elim _ _
  have eright : V.hom ≫ homOfLE inf_le_right =
      homOfLE ((leOfHom V.hom).trans inf_le_right) := Subsingleton.elim _ _
  calc
    _ = (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
        firstCubicSection r θ n₁ t₁ p
          (Over.mk (homOfLE ((leOfHom V.hom).trans inf_le_left)))) :=
      congrArg (fun f : V.left ⟶ firstPatchOpen r θ n₁ t₁ =>
        (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
          firstCubicSection r θ n₁ t₁ p (Over.mk f))) eleft
    _ = (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
        thirdCubicSection r θ n₃ t₃ p
          (Over.mk (homOfLE ((leOfHom V.hom).trans inf_le_right)))) :=
      orientedCubicSections_agree_on_open r θ n₁ t₁ n₃ t₃ V.left
        ((leOfHom V.hom).trans inf_le_left) ((leOfHom V.hom).trans inf_le_right) p hp
    _ = _ := congrArg (fun f : V.left ⟶ thirdPatchOpen r θ n₃ t₃ =>
      (show (surfaceExteriorSheaf r θ).val.obj (op V.left) from
        thirdCubicSection r θ n₃ t₃ p (Over.mk f))) eright.symm

end OverCompatibility

end CycleQ2SurfaceFirstThirdTransition

end

/-!
## Global cubic two-forms on the actual literal projective surface

Cubic residue sections are glued over
the complete three-coordinate augmented-Jacobian cover. Their restrictions
are the original normal-neighborhood sections, with the same orientation.
There is no global-section extension hypothesis in the construction.
-/

noncomputable section

namespace CycleQ2GlobalSurfaceCubics

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial
open CycleQ2SeedTrace CycleQ2CartierProjectiveCover
  CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceDehomogenizedCharts
  CycleQ2GeometricSurfaceCoefficients CycleQ2GeometricAffineChartSections
  CycleQ2GeometricExteriorSheaf CycleQ2ChartExteriorBinding
  CycleQ2SurfaceResidueSheafOverlap CycleQ2SurfaceCommonOpen
  CycleQ2SurfaceSameChartResidueSections CycleQ2ThirdSurfaceChart
  CycleQ2FullSurfaceResidueCover

abbrev WeightedCubic := CycleQ2SurfaceCubicGluing.WeightedCubic
abbrev CanonicalForms := surfaceExteriorSheaf (57 : ℂ) 1
abbrev AdditiveForms := CycleQ2SurfaceCubicGluing.additiveExteriorSheaf (57 : ℂ) 1

local instance sectionModule (O : Surface.Opens) :
    Module Γ(Surface, O) (CanonicalForms.val.obj (op O)) :=
  (CanonicalForms.val.obj (op O)).isModule

private theorem thirdCubicSection_restrict (n t : SurfacePoly) (p : WeightedPoly)
    {V W : Over (thirdPatchOpen (57 : ℂ) 1 n t)} (k : V ⟶ W) :
    CanonicalForms.val.map k.left.op (thirdCubicSection 57 1 n t p W) =
      thirdCubicSection 57 1 n t p V := by
  have hres : CanonicalForms.val.map k.left.op
      (chartResidueSheafSection (projectiveToComplex 57 1) (thirdEquations 57 1) n t
        (thirdPatchChart 57 1 n t) (thirdPatchChart_overComplex 57 1 n t) W) =
    chartResidueSheafSection (projectiveToComplex 57 1) (thirdEquations 57 1) n t
      (thirdPatchChart 57 1 n t) (thirdPatchChart_overComplex 57 1 n t) V :=
    (congrArg (CanonicalForms.val.map k.left.op)
      (chartResidueSheafSection_eq_canonical (projectiveToComplex 57 1)
        (thirdEquations 57 1) n t (thirdPatchChart 57 1 n t)
        (thirdPatchChart_overComplex 57 1 n t) W)).trans
      ((chartExteriorSheafSection_restrict (thirdPatchChart 57 1 n t)
        (projectiveToComplex 57 1) (thirdPatchChart_overComplex 57 1 n t) k 2
        (localSurfaceResidueForm (thirdEquations 57 1) n t)).trans
        (chartResidueSheafSection_eq_canonical (projectiveToComplex 57 1)
          (thirdEquations 57 1) n t (thirdPatchChart 57 1 n t)
          (thirdPatchChart_overComplex 57 1 n t) V).symm)
  unfold thirdCubicSection
  rw [CanonicalForms.val.map_smul, hres]
  exact congrArg (fun a : Γ(Surface,V.left) => a •
    chartResidueSheafSection (projectiveToComplex 57 1) (thirdEquations 57 1) n t
      (thirdPatchChart 57 1 n t) (thirdPatchChart_overComplex 57 1 n t) V)
    (chartSection_naturality (thirdPatchChart 57 1 n t) k _)

/-- The original first and second sections, with the positive third-chart
residue added on every augmented Jacobian pair. -/
def localSectionOn (p : WeightedPoly) : (a : PatchIndex) → (O : Surface.Opens) →
    O ≤ patchOpen a → CanonicalForms.val.obj (op O)
  | (0,n,t), O, hO => firstCubicSection 57 1 n t p (Over.mk (homOfLE hO))
  | (1,n,t), O, hO => secondCubicSection 57 1 n t p (Over.mk (homOfLE hO))
  | (2,n,t), O, hO => thirdCubicSection 57 1 n t p (Over.mk (homOfLE hO))

def localSection (p : WeightedPoly) (a : PatchIndex) :=
  localSectionOn p a (patchOpen a) le_rfl

theorem localSectionOn_restrict (p : WeightedPoly) (a : PatchIndex)
    {O P : Surface.Opens} (hPO : P ≤ O) (hO : O ≤ patchOpen a) :
    CanonicalForms.val.map (homOfLE hPO).op (localSectionOn p a O hO) =
      localSectionOn p a P (hPO.trans hO) := by
  rcases a with ⟨i,n,t⟩
  fin_cases i
  · exact CycleQ2SurfaceCubicGluing.firstCubicSection_restrict 57 1 n t p
      (V := Over.mk (homOfLE (hPO.trans hO))) (W := Over.mk (homOfLE hO))
      (Over.homMk (homOfLE hPO))
  · exact CycleQ2SurfaceCubicGluing.secondCubicSection_restrict 57 1 n t p
      (V := Over.mk (homOfLE (hPO.trans hO))) (W := Over.mk (homOfLE hO))
      (Over.homMk (homOfLE hPO))
  · exact thirdCubicSection_restrict n t p
      (V := Over.mk (homOfLE (hPO.trans hO))) (W := Over.mk (homOfLE hO))
      (Over.homMk (homOfLE hPO))

/-- All nine chart-pair cases are the actual residue comparisons. -/
theorem localSectionOn_pairwise (p : WeightedCubic)
    (a b : PatchIndex) (O : Surface.Opens)
    (ha : O ≤ patchOpen a) (hb : O ≤ patchOpen b) :
    localSectionOn p.val a O ha = localSectionOn p.val b O hb := by
  rcases a with ⟨i,n₁,t₁⟩
  rcases b with ⟨j,n₂,t₂⟩
  fin_cases i <;> fin_cases j
  · exact (first_coefficient_section_independent 57 1 n₁ t₁ n₂ t₂
      (firstSurfaceDehomogenize p.val) (Over.mk (homOfLE (le_inf ha hb)))).symm
  · exact CycleQ2SurfaceResidueSheafOverlap.orientedCubicSections_agree
      57 1 n₁ t₁ n₂ t₂ p.val p.property (Over.mk (homOfLE (le_inf ha hb)))
  · exact CycleQ2SurfaceFirstThirdTransition.orientedCubicSections_agree_on_open
      57 1 n₁ t₁ n₂ t₂ O ha hb p.val p.property
  · exact (CycleQ2SurfaceResidueSheafOverlap.orientedCubicSections_agree
      57 1 n₂ t₂ n₁ t₁ p.val p.property (Over.mk (homOfLE (le_inf hb ha)))).symm
  · exact congrArg (fun s : CanonicalForms.val.obj (op O) => -s)
      (second_coefficient_section_independent 57 1 n₁ t₁ n₂ t₂
        (secondSurfaceDehomogenize p.val) (Over.mk (homOfLE (le_inf ha hb)))).symm
  · exact CycleQ2SurfaceSecondThirdTransition.orientedCubicSections_agree_on_open
      57 1 n₁ t₁ n₂ t₂ O ha hb p.val p.property
  · exact (CycleQ2SurfaceFirstThirdTransition.orientedCubicSections_agree_on_open
      57 1 n₂ t₂ n₁ t₁ O hb ha p.val p.property).symm
  · exact (CycleQ2SurfaceSecondThirdTransition.orientedCubicSections_agree_on_open
      57 1 n₂ t₂ n₁ t₁ O hb ha p.val p.property).symm
  · exact (coefficient_section_independent (thirdEquations 57 1) n₁ t₁ n₂ t₂
      (thirdAffineChart 57 1) (projectiveToComplex 57 1) (thirdAffineChart_overComplex 57 1)
      (Over.mk (homOfLE (le_inf ha hb))) (thirdDehomogenize p.val)).symm

theorem localSections_compatible (p : WeightedCubic) :
    TopCat.Presheaf.IsCompatible AdditiveForms.obj patchOpen (localSection p.val) := by
  intro a b
  exact (localSectionOn_restrict p.val a inf_le_left le_rfl).trans
    ((localSectionOn_pairwise p a b _ inf_le_left inf_le_right).trans
      (localSectionOn_restrict p.val b inf_le_right le_rfl).symm)

/-- Existence is actual sheaf gluing over the proved full surface cover. -/
theorem existsUnique_globalCubicSection (p : WeightedCubic) :
    ∃! s : CanonicalForms.val.obj (op (⊤ : Surface.Opens)), ∀ a : PatchIndex,
      CanonicalForms.val.map (homOfLE (show patchOpen a ≤ ⊤ from le_top)).op s =
        localSection p.val a := by
  change ∃! s : AdditiveForms.obj.obj (op (⊤ : Surface.Opens)), ∀ a : PatchIndex,
    AdditiveForms.obj.map (homOfLE (show patchOpen a ≤ ⊤ from le_top)).op s =
      localSection p.val a
  exact AdditiveForms.existsUnique_gluing' patchOpen ⊤ (fun _ => homOfLE le_top)
    patchOpen_cover.ge (localSection p.val) (localSections_compatible p)

def globalCubicSection (p : WeightedCubic) : CanonicalForms.val.obj (op (⊤ : Surface.Opens)) :=
  Classical.choose (existsUnique_globalCubicSection p)

theorem globalCubicSection_restrict_patch (p : WeightedCubic) (a : PatchIndex) :
    CanonicalForms.val.map (homOfLE (show patchOpen a ≤ ⊤ from le_top)).op
      (globalCubicSection p) = localSection p.val a :=
  (Classical.choose_spec (existsUnique_globalCubicSection p)).1 a

theorem globalCubicSection_restrict_subopen (p : WeightedCubic) (a : PatchIndex)
    (O : Surface.Opens) (hO : O ≤ patchOpen a) :
    CanonicalForms.val.map (homOfLE (show O ≤ ⊤ from le_top)).op
      (globalCubicSection p) = localSectionOn p.val a O hO := by
  have h := CanonicalForms.val.map_comp_apply
    (homOfLE (show patchOpen a ≤ ⊤ from le_top)).op (homOfLE hO).op (globalCubicSection p)
  exact h.trans ((congrArg (fun s => CanonicalForms.val.map (homOfLE hO).op s)
    (globalCubicSection_restrict_patch p a)).trans
    (localSectionOn_restrict p.val a hO le_rfl))

/-- The full global form restricts to the unchanged original local section. -/
theorem globalCubicSection_restrict_original (p : WeightedCubic)
    (a : CycleQ2SurfaceCubicGluing.PatchIndex) (O : Surface.Opens)
    (hO : O ≤ CycleQ2SurfaceCubicGluing.patchOpen 57 1 a) :
    CanonicalForms.val.map (homOfLE (show O ≤ ⊤ from le_top)).op
      (globalCubicSection p) = CycleQ2SurfaceCubicGluing.localSectionOn 57 1 p.val a O hO := by
  have hO' : O ≤ patchOpen (originalIndex a) := hO.trans (patchOpen_originalIndex a).ge
  have h := globalCubicSection_restrict_subopen p (originalIndex a) O hO'
  cases a <;> exact h

/-- Uniqueness of the original neighborhood gluing fixes the normalization
of the extension, rather than choosing a new cubic section near the curve. -/
theorem globalCubicSection_restrict_neighborhood (p : WeightedCubic) :
    CanonicalForms.val.map
      (homOfLE (show CycleQ2SurfaceCubicGluing.neighborhood 57 1 ≤ ⊤ from le_top)).op
      (globalCubicSection p) = CycleQ2SurfaceCubicGluing.gluedCubicSection 57 1 p := by
  apply CycleQ2SurfaceCubicGluing.gluedCubicSection_unique 57 1 p
  intro a
  rw [← PresheafOfModules.map_comp_apply]
  exact globalCubicSection_restrict_original p a
    (CycleQ2SurfaceCubicGluing.patchOpen 57 1 a) le_rfl

end CycleQ2GlobalSurfaceCubics

end
