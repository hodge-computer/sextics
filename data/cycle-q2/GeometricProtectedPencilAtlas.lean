import Proposal.GeometricProtectedPencilVertex
import Proposal.GeometricCartierOrbit
import Proposal.GeometricTriplePoleCech
import Proposal.GeometricWeightedChartSectionAlgebra
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The global pole-three residue on the actual projective generic fiber. -/
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ProtectedPencilAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2IncidenceNormalForm
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2WeightedChartTransition
open CycleQ2GenericDoublePoleAtlas (indices chartIndex normalIndex)

abbrev f := CycleQ2ProtectedPencilQuotient.equation parameter
abbrev p := CycleQ2ProtectedPencilQuotient.numerator parameter

private theorem pencil_homogeneous : f.IsWeightedHomogeneous fullGrading (6,0) := by
  have h0 : (X 0 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (1, 2) :=
    isWeightedHomogeneous_X F fullGrading 0
  have h1 : (X 1 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (1, 2) :=
    isWeightedHomogeneous_X F fullGrading 1
  have h2 : (X 2 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (1, 1) :=
    isWeightedHomogeneous_X F fullGrading 2
  have h3 : (X 3 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (1, 0) :=
    isWeightedHomogeneous_X F fullGrading 3
  have h4 : (X 4 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (2, 0) :=
    isWeightedHomogeneous_X F fullGrading 4
  have hs0 : (X 0 ^ 6 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (6, 0) := by
    convert h0.pow 6 using 1
    decide
  have hs1 : (X 1 ^ 6 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (6, 0) := by
    convert h1.pow 6 using 1
    decide
  have hs2 : (X 2 ^ 6 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (6, 0) := by
    convert h2.pow 6 using 1
    decide
  have hs3 : (X 3 ^ 6 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (6, 0) := by
    convert h3.pow 6 using 1
    decide
  have hw : (X 4 ^ 3 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous fullGrading (6, 0) := by
    convert h4.pow 3 using 1
    decide
  have hm0 : (X 0 ^ 3 * X 1 * X 2 * X 3 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous
      fullGrading (6, 0) := by
    convert (((h0.pow 3).mul h1).mul h2).mul h3 using 1
    decide
  have hm1 : (X 1 ^ 3 * X 3 * X 4 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous
      fullGrading (6, 0) := by
    convert ((h1.pow 3).mul h3).mul h4 using 1
    decide
  have hm2 : (X 0 * X 2 * X 4 ^ 2 : MvPolynomial (Fin 5) F).IsWeightedHomogeneous
      fullGrading (6, 0) := by
    convert (h0.mul h2).mul (h4.pow 2) using 1
    decide
  simpa only [f,CycleQ2ProtectedPencilQuotient.equation, mul_assoc] using
    ((((hs0.add hs1).add hs2).add hs3).add (hw.C_mul (1 + parameter ^ 6))).add
      (((hm0.add (hm1.C_mul parameter)).add (hm2.C_mul parameter)).C_mul (algebraMap ℂ F (1 / 2)))

def coefficients : CoeffRing →+* F :=
  (aeval fun e : FullInvariantIndex 6 => f.coeff (fullExponentOf e.val)).toRingHom

theorem equation_eq : CycleQ2GeometricHodgeThreefold.equation coefficients = f := by
  rw [CycleQ2GeometricHodgeThreefold.equation, universalF, map_fullInvariantPolynomial]
  simpa [coefficients,Function.comp_def] using fullInvariantPolynomial_of_homogeneous pencil_homogeneous

/-- The equation is fixed and the numerator character cancels the determinant of
the projective diagonal action on the weighted volume form. -/
theorem projective_characters (z : F) (hz : z^3 = 1) :
    CycleQ2SeedCyclicAction.polynomialAction z f = f ∧
    C (z^2 * z^2 * z) * CycleQ2SeedCyclicAction.polynomialAction z p = p := by
  constructor
  · simpa using CycleQ2SeedCyclicAction.polynomialAction_homogeneous z hz f 6 0 pencil_homogeneous
  · have h (i : Fin 5) := isWeightedHomogeneous_X F fullGrading i
    have hn : p.IsWeightedHomogeneous fullGrading (12,1) := by
      convert ((((((isWeightedHomogeneous_C fullGrading parameter).mul ((h 0).pow 2)).mul
        ((h 1).pow 2)).mul ((h 2).pow 2)).mul ((h 3).pow 2)).mul ((h 4).pow 2)) using 1 <;> rfl
    have hp : CycleQ2SeedCyclicAction.polynomialAction z p = C z * p := by
      simpa only [show (1 : ZMod 3).val = 1 from rfl, pow_one] using
        CycleQ2SeedCyclicAction.polynomialAction_homogeneous z hz p 12 1 hn
    rw [hp,← mul_assoc,← map_mul,show z^2*z^2*z*z = 1 by linear_combination (z^3+1)*hz,map_one,one_mul]

private theorem leading : IsUnit (coefficients CycleQ2GeometricHodgeThreefold.vertexCoefficient) := by
  have h : coefficients CycleQ2GeometricHodgeThreefold.vertexCoefficient = 1 + parameter^6 := by
    change aeval _ (X fullSexticLeadingIndex) = _
    rw [aeval_X,fullSexticLeadingIndex_exponent]
    unfold f CycleQ2ProtectedPencilQuotient.equation
    generalize 1 + parameter ^ 6 = b
    simp [X,monomial_pow,C_mul_monomial,monomial_mul_monomial,coeff_monomial]
    norm_num [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

  rw [h, isUnit_iff_ne_zero]
  intro hz
  apply CycleQ2ProtectedPencilSmooth.parameter_transcendental
  exact ⟨1+Polynomial.X^6, by intro he; simpa using congrArg (Polynomial.eval (0:ℂ)) he,
    by simpa using hz⟩

theorem numerator_homogeneous : p.IsWeightedHomogeneous geometricWeight 12 := by
  have h (i : Fin 5) := isWeightedHomogeneous_X F geometricWeight i
  exact ((((((isWeightedHomogeneous_C geometricWeight parameter).mul ((h 0).pow 2)).mul
    ((h 1).pow 2)).mul ((h 2).pow 2)).mul ((h 3).pow 2)).mul ((h 4).pow 2))

open CycleQ2HodgeEuler (chartMap chart conePartial partial_succAbove radial_equation radial_self dehom)
private theorem gradient_test {L : Type} [Field L] [IsAlgClosed L]
    (φ : MvPolynomial (Fin 5) F →+* L) (hzero : ∀ k, φ (pderiv k f) = 0) :
    ∀ i, φ (X i) = 0 := by
  let j := φ.comp (C : F →+* MvPolynomial (Fin 5) F)
  let : Algebra F L := j.toAlgebra
  let : Algebra ℂ L := (j.comp (algebraMap ℂ F)).toAlgebra
  let : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq' rfl
  let ρ : MvPolynomial (Fin 5) F →ₐ[F] L := { φ with commutes' := fun _ => rfl }
  let point := fun n => ρ (X n)
  let j₀ := IsScalarTower.toAlgHom ℂ F L
  have he (k : Fin 5) : eval point (pderiv k (CycleQ2ProtectedPencilQuotient.equation (j₀ parameter))) = 0 := by
    have hm' : CycleQ2ProtectedPencilQuotient.equation (j₀ parameter) =
        MvPolynomial.map (algebraMap F L) f := by
      simp [f,CycleQ2ProtectedPencilQuotient.equation, j₀, ← IsScalarTower.algebraMap_apply ℂ F L]
    rw [hm',pderiv_map,eval_map, ← aeval_def]
    exact (AlgHom.congr_fun (aeval_unique ρ) _).symm.trans (hzero k)
  exact CycleQ2ProtectedPencilSmooth.protected_generic_quasismooth j₀ point he

/-- The actual sixteen projective chart derivatives generate the unit ideal on their
respective affine charts. Evaluate a putative common zero in an algebraic closure
of the residue field of a maximal ideal. -/
private theorem gradient_span (i : Fin 4) :
    Ideal.span (Set.range (fun j : Fin 4 => chartMap coefficients i (pderiv j (CycleQ2HodgeEuler.F coefficients i)))) = ⊤ := by
  by_contra hn
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn
  let : m.IsMaximal := hm
  let R := chart coefficients i ⧸ m
  let : Field R := Ideal.Quotient.field m
  let L := AlgebraicClosure R
  let φ := ((algebraMap R L).comp (Ideal.Quotient.mk m)).comp
    ((chartMap coefficients i).comp (dehom i)).toRingHom
  have hret (j : Fin 4) : conePartial coefficients i (i.castSucc.succAbove j) ∈ m := by
    rw [partial_succAbove]
    exact hle (Ideal.subset_span (Set.mem_range_self j))
  have hall (j : Fin 5) : conePartial coefficients i j ∈ m := by
    refine Fin.succAboveCases i.castSucc ?_ hret j
    have h := radial_equation coefficients i
    rw [Fin.sum_univ_succAbove _ i.castSucc, radial_self, mul_one] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact m.neg_mem (m.sum_mem fun j _ => m.mul_mem_right _ (hret j))
  have hzero (j : Fin 5) : φ (pderiv j f) = 0 := by
    rw [← equation_eq]
    change algebraMap R L (Ideal.Quotient.mk m (conePartial coefficients i j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hall j), map_zero]
  have hbad := gradient_test φ hzero i.castSucc
  simp [φ] at hbad

abbrev T := threefold coefficients
abbrev structureMap := toBase coefficients
def patch (i : Fin 16) : T.Opens := gradientOpen coefficients (chartIndex i) (indices i).2

def cover : FinAffineCover T where
  m := 16
  open_ := patch
  isAffine _ := gradientOpen_affine _ _ _
  covers := by
    rw [← gradientOpen_cover coefficients leading gradient_span]
    apply le_antisymm
    · exact iSup_le fun i => (le_iSup_of_le (chartIndex i) (le_iSup _ (indices i).2))
    · refine iSup_le fun a => iSup_le fun b => ?_
      apply le_iSup_of_le (indices.symm (a,b))
      simp [patch, chartIndex, indices.apply_symm_apply]

private def coordinates (a : Fin 4) (W : T.Opens) (ha : W ≤ coordinateOpen coefficients a) :
    Fin 5 → Sec structureMap W := fun k => evaluateAlg coefficients a W ha (X k)

private theorem coordinate_evaluation (a : Fin 4) (W : T.Opens) (ha : W ≤ coordinateOpen coefficients a) :
    aeval (coordinates a W ha) = evaluateAlg coefficients a W ha := (aeval_unique _).symm

def atlas : CycleQ2TriplePoleAtlas.Atlas structureMap cover (CycleQ2GeometricHodgeThreefold.equation coefficients) where
  chart := chartIndex
  normal := normalIndex
  chartOpen := coordinateOpen coefficients
  le_chart i := gradientOpen_le _ _ _
  distinct _ := (Fin.succAbove_ne _ _).symm
  x := coordinates
  u a W ha j := Ring.inverse (evaluateAlg coefficients a W ha (pderiv j (CycleQ2GeometricHodgeThreefold.equation coefficients)))
  one a W ha := evaluate_frame coefficients a W ha
  equation_zero a W ha := by
    rw [coordinate_evaluation]
    exact evaluate_equation _ _ _ _
  inverse i a W ha h := by
    rw [coordinate_evaluation]
    apply Ring.inverse_mul_cancel
    exact normal_unit_in_frame coefficients (chartIndex i) a (indices i).2 W ha h
  transition a b W ha hb := CycleQ2HodgeTwistRatios.transition coefficients a b W ha hb
  changeFrame a b W U ha hb h := by
    funext j
    exact (evaluate_restrict coefficients a W ha U h (X j)).trans
      (coordinates_change coefficients a b U (h.trans ha) hb j)

local instance : T.IsSeparated := by change (Proj _).IsSeparated; infer_instance

/-- The homogeneous pole-three class on the actual projective threefold over ℂ(λ). -/
def projectiveResidue : H_dR structureMap ⟨cover⟩ 3 :=
  atlas.residueClass (CycleQ2GeometricHodgeThreefold.equation_homogeneous coefficients) p numerator_homogeneous

end CycleQ2ProtectedPencilAtlas
#print axioms CycleQ2ProtectedPencilAtlas.projectiveResidue
