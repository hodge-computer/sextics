import Proposal.JacobianDomain
import Proposal.JacobianSeedBinding
import HodgeComputer.Constructions.PolynomialCurves.WeierstrassJacobian
import Mathlib.Tactic.ComputeDegree

/-! The polynomial source predicted by the cubic-to-Jacobian calculation and
its Weierstrass-conic residue primitive via the shared `WeierstrassJacobian`
pipeline. The derivative identity and its residue primitive are proved here;
PhysicalCubicJets and PhysicalPrimitive perform the covariant transport.
The normalization follows the earlier exact algebraic research packet, with
classical cubic invariant credit to Tom Fisher and the sources cited there.
Prepared with OpenAI Codex assistance for hodgepodgeconjecture. -/
noncomputable section
namespace CycleJacobianSource
open HoldoutConstruction CycleJacobianDomain CycleJacobianIncidence CycleJacobianSeedBinding
open WeierstrassJacobian Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "v" => (MvPolynomial.X : Fin 6 → Ambient)

def genericEquations : Fin 13 → MvPolynomial (Fin 13) ParameterRing :=
  equations (parameter 0) (parameter 1) WeierstrassJacobian.endpoints

def seedMap : ParameterRing →+* ZMod 5 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 5)) ![2, 3, 1, 3]

private lemma seedMap_parameter (i : Fin 4) :
    seedMap (parameter i) = (![2, 3, 1, 3] : Fin 4 → ZMod 5) i := by
  simp [seedMap, parameter]

private lemma seed_curve_binding : curveEval WeierstrassJacobian.endpoints seedMap seed = seedCurve := by
  rw [curveEval_eq_valueCurve, ← curveEval_seed, curveEval_eq_valueCurve]
  congr 1
  funext i
  fin_cases i <;>
    simp [WeierstrassJacobian.endpoints, seedMap_parameter, CycleJacobianSeedBinding.endpoints]

def conicLift : ConicLift :=
  ConicLift.ofSeed genericEquations seedMap seed
    (fun i => by
      change MvPolynomial.eval₂Hom seedMap seed
        (equations (parameter 0) (parameter 1) WeierstrassJacobian.endpoints i) = 0
      rw [equations_eval, seed_curve_binding, seedMap_parameter, seedMap_parameter]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat,
        Polynomial.coeff_zero] using
        congrArg (fun p : Polynomial (ZMod 5) => p.coeff i.val) seed_incidence)
    (by
      have hm : (fun i j : Fin 13 => MvPolynomial.eval₂Hom seedMap seed
          (MvPolynomial.pderiv i (genericEquations j))) = gradientJacobian.transpose := by
        funext i j
        change MvPolynomial.eval₂Hom seedMap seed
          (MvPolynomial.pderiv i
            (equations (parameter 0) (parameter 1) WeierstrassJacobian.endpoints j)) = _
        rw [equations_pderiv_eval, seed_curve_binding, seedMap_parameter, seedMap_parameter]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat,
          seed_gradient, gradientJacobian, Matrix.transpose_apply]
      rw [hm, Matrix.det_transpose]
      exact gradientJacobian_unit)

private lemma target_hypersurface_eq :
    target.hypersurface = v 0 ^ 2 - v 5 ^ 3 -
      MvPolynomial.C (1 / 8 : ℂ) * CycleJacobian.a8 (v 2) (v 3) 1 (v 4) (v 1) * v 5 -
      MvPolynomial.C (1 / 256 : ℂ) * CycleJacobian.b256 (v 2) (v 3) 1 (v 4) (v 1) := by
  have ha : MvPolynomial.rename Fin.succ
      (CycleJacobian.a8 (MvPolynomial.X 1) (MvPolynomial.X 2) 1 (MvPolynomial.X 3)
        (MvPolynomial.X 0)) =
      CycleJacobian.a8 (v 2) (v 3) 1 (v 4) (v 1) := by
    simp only [CycleJacobian.a8, map_add, map_mul, map_pow, map_one, MvPolynomial.rename_X]
    rfl
  have hb : MvPolynomial.rename Fin.succ
      (CycleJacobian.b256 (MvPolynomial.X 1) (MvPolynomial.X 2) 1 (MvPolynomial.X 3)
        (MvPolynomial.X 0)) =
      CycleJacobian.b256 (v 2) (v 3) 1 (v 4) (v 1) := by
    simp only [CycleJacobian.b256, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      MvPolynomial.rename_X]
    rfl
  have h4 : (Fin.succ 4 : Fin 6) = 5 := rfl
  simp only [WeierstrassJacobian.Target.hypersurface, target, rhs, map_add, map_mul, map_pow,
    MvPolynomial.rename_X, MvPolynomial.rename_C, h4, ha, hb]
  ring

private lemma integral_hypersurface :
    256 * target.hypersurface = H (v 2) (v 3) (v 1) ![v 4, v 5, v 0] := by
  rw [target_hypersurface_eq]
  exact CycleJacobianDomain.integral_scaling MvPolynomial.C (v 2) (v 3) (v 4) (v 1) (v 5) (v 0)

private lemma selected_partial (j : Fin 3) :
    256 * MvPolynomial.pderiv (selectedCoordinate j) target.hypersurface =
      gradient (v 2) (v 3) (v 1) ![v 4, v 5, v 0] j := by
  have h := congrArg (MvPolynomial.pderiv (selectedCoordinate j)) integral_hypersurface
  simp only [MvPolynomial.pderiv_mul, pderiv_ofNat, zero_mul, zero_add] at h
  rw [h]
  fin_cases j <;>
    simp [selectedCoordinate, H, CycleJacobian.equation, CycleJacobian.a8, CycleJacobian.b256,
      gradient, a8r, b256r, MvPolynomial.pderiv_X, Fin.ext_iff] <;> ring

private lemma conic_equation :
    H (C (conicLift.scalarParameter 0)) (C (conicLift.scalarParameter 1)) X
      conicLift.conicCurve = 0 := by
  apply conicLift.poly_eq_zero_of_coeffs
  · intro i
    change _ = MvPolynomial.eval₂Hom (algebraMap ParameterRing conicLift.CoefficientField)
      conicLift.coefficients
        (equations (parameter 0) (parameter 1) WeierstrassJacobian.endpoints i)
    rw [equations_eval]
    rfl
  · have he : (H (cp (parameter 0)) (cp (parameter 1)) X
        (curve WeierstrassJacobian.endpoints)).map
        (MvPolynomial.eval₂Hom (algebraMap ParameterRing conicLift.CoefficientField)
          conicLift.coefficients) =
        H (C (conicLift.scalarParameter 0)) (C (conicLift.scalarParameter 1)) X
          conicLift.conicCurve := by
      change (Polynomial.mapRingHom
        (MvPolynomial.eval₂Hom (algebraMap ParameterRing conicLift.CoefficientField)
          conicLift.coefficients))
        (H (cp (parameter 0)) (cp (parameter 1)) X (curve WeierstrassJacobian.endpoints)) = _
      convert (CycleJacobianIncidence.H_map
        (Polynomial.mapRingHom
          (MvPolynomial.eval₂Hom (algebraMap ParameterRing conicLift.CoefficientField)
            conicLift.coefficients))
        (cp (parameter 0)) (cp (parameter 1)) X (curve WeierstrassJacobian.endpoints)) using 1
      simp only [Polynomial.coe_mapRingHom, cp, Polynomial.map_C, Polynomial.map_X,
        MvPolynomial.eval₂Hom_C, WeierstrassJacobian.ConicLift.scalarParameter,
        WeierstrassJacobian.ConicLift.conicCurve]
      rfl
    rw [← he]
    exact Polynomial.natDegree_map_le.trans (H_natDegree_le _ _ _)

private lemma polynomialEval_selected_vec :
    (fun i => conicLift.polynomialEval ((![v 4, v 5, v 0] : Fin 3 → Ambient) i)) =
      conicLift.conicCurve := by
  funext i
  fin_cases i <;> simp [WeierstrassJacobian.ConicLift.fullCurve]

private lemma conic_root : conicLift.polynomialEval target.hypersurface = 0 := by
  apply conicLift.eq_zero_of_nat_mul_eq_zero 256 (by norm_num)
  rw [Nat.cast_ofNat]
  have h := congrArg conicLift.polynomialEval integral_hypersurface
  rw [map_mul, map_ofNat, H_map, polynomialEval_selected_vec] at h
  rw [h]
  simpa [WeierstrassJacobian.ConicLift.fullCurve] using conic_equation

private lemma polynomialEval_selected_partial (j : Fin 3) :
    ((256 : ℕ) : Polynomial conicLift.CoefficientField) *
      conicLift.polynomialEval (MvPolynomial.pderiv (selectedCoordinate j) target.hypersurface) =
      gradient (C (conicLift.scalarParameter 0)) (C (conicLift.scalarParameter 1)) X
        conicLift.conicCurve j := by
  rw [Nat.cast_ofNat]
  have h := congrArg conicLift.polynomialEval (selected_partial j)
  rw [map_mul, map_ofNat, gradient_map, polynomialEval_selected_vec] at h
  simpa [WeierstrassJacobian.ConicLift.fullCurve] using h

/-- 36864 times the polynomial source, in coordinate order Y,T,c1,c2,R,X. -/
def sourceNumerator : Ambient :=
  32*v 4^2*v 1*v 2^2*v 3^3*v 5-
  3456*(v 4+v 1)*(v 4+v 2^6*v 1)^2*(v 4+v 3^6*v 1)^2-
  32*v 4^2*v 1*(2*v 2^3*v 3^3*(v 4+v 1)*(v 4+v 3^6*v 1)+v 3^3*(v 4+v 2^6*v 1)^2)-
  48*v 4^2*v 1*v 2^2*v 3^2*(v 4+v 2^6*v 1)*(v 4+v 3^6*v 1)
def source : Ambient := MvPolynomial.C (1/36864 : ℂ)*sourceNumerator
/-- The auxiliary parameter is only differentiated and then set to one. -/
def alphaModel : Polynomial Ambient :=
  CycleJacobian.equation (C (v 2)) (C (v 3)) X (C (v 4)) (C (v 1)) (C (v 5)) (C (v 0))
lemma source_scale : 36864*source=sourceNumerator := by
  have h : (36864 : Ambient)*MvPolynomial.C (1/36864 : ℂ)=1 := by
    calc
      _ = MvPolynomial.C ((36864 : ℂ)*(1/36864)) := by simp only [map_mul,map_ofNat]
      _ = 1 := by norm_num
  rw [source,← mul_assoc,h,one_mul]
lemma alpha_derivative : alphaModel.derivative.eval 1= -v 4*sourceNumerator := by
  simp [alphaModel,CycleJacobian.equation,CycleJacobian.a8,CycleJacobian.b256,
    Polynomial.derivative_mul,Polynomial.derivative_pow,sourceNumerator]
  ring
lemma alpha_source_identity : alphaModel.derivative.eval 1= -36864*v 4*source := by
  rw [alpha_derivative,← source_scale]
  ring

/-- The proposed Jacobian source has a rational primitive with no remaining assumptions. -/
theorem source_residue_solution :
    ∃ w : Fin 5 → target.Field,
      residueDivergence target.tangent (target.residueMap (MvPolynomial.pderiv 0 target.hypersurface)) w =
        -(target.residueMap (MvPolynomial.pderiv 0 source) /
            target.residueMap (MvPolynomial.pderiv 0 target.hypersurface) -
          target.residueMap source *
            target.residueMap (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 target.hypersurface)) /
            (target.residueMap (MvPolynomial.pderiv 0 target.hypersurface)) ^ 2) :=
  WeierstrassJacobian.target_residue_solution target conicLift 256 (by norm_num) conic_root
    (fun i j => by
      rw [polynomialEval_selected_partial]
      change MvPolynomial.eval₂Hom (algebraMap ParameterRing conicLift.CoefficientField)
        conicLift.coefficients
        (MvPolynomial.pderiv j
          (equations (parameter 0) (parameter 1) WeierstrassJacobian.endpoints i)) = _
      rw [equations_pderiv_eval]
      rfl)
    (fun j => by
      rw [polynomialEval_selected_partial]
      unfold WeierstrassJacobian.ConicLift.conicCurve
      rw [curveEval_eq_valueCurve]
      fin_cases j <;> dsimp [slotCoordinate, slotDegree, gradient, a8r, b256r,
        CycleJacobian.a8, valueCurve]
      all_goals (compute_degree; norm_num))
    source

end CycleJacobianSource
