import Proposal.QcrSeedTraceTableNDet

/-!
# Scalar evaluation of the index-28 numerator

Evaluation commutes with the spatial expression action. A degree bound and
scalar comparisons therefore suffice to identify the frozen numerator table.
The concrete scalar comparisons are not supplied here.
-/

set_option autoImplicit false

namespace QcrSeedTraceTableNEval

open QcrSeedTraceST QcrSeedTraceTableN QcrSeedTraceTableNDet
open QcrSeedTraceKernelCert QcrSeedRegularPair QcrSeedSpecialization
open scoped BigOperators Matrix

abbrev ScalarVector := Fin 80 → SeedField

noncomputable def evaluateVector (c : SeedField) (v : Fin 80 → Poly) : ScalarVector :=
  fun r ↦ (v r).eval c

noncomputable def spatialAt (c : SeedField) (i : Fin 6) (v : ScalarVector) : ScalarVector :=
  let U := fun j ↦ (Polynomial.evalRingHom c).mapMatrix (SeedData.U j)
  ![c • v - U 0 *ᵥ v - U 2 *ᵥ v,
    v - U 1 *ᵥ v - U 3 *ᵥ v,
    U 0 *ᵥ v, U 1 *ᵥ v, U 2 *ᵥ v, U 3 *ᵥ v] i

noncomputable def evalAction (c : SeedField) : Expr → ScalarVector → ScalarVector
  | .num n, v => (n : SeedField) • v
  | .var i, v => spatialAt c i v
  | .add a b, v => evalAction c a v + evalAction c b v
  | .mul a b, v => evalAction c a (evalAction c b v)
  | .neg a, v => -evalAction c a v
  | .pow a n, v => (evalAction c a)^[n] v

theorem evaluateVector_mulVec (c : SeedField)
    (M : Matrix (Fin 80) (Fin 80) Poly) (v : Fin 80 → Poly) :
    evaluateVector c (M *ᵥ v) =
      (Polynomial.evalRingHom c).mapMatrix M *ᵥ evaluateVector c v := by
  funext r
  exact RingHom.map_mulVec (Polynomial.evalRingHom c) M v r

theorem evaluateVector_spatial (c : SeedField) (i : Fin 6) (v : Fin 80 → Poly) :
    evaluateVector c (spatialAction i v) = spatialAt c i (evaluateVector c v) := by
  fin_cases i <;> funext r <;>
    simp [spatialAction, spatialAt, evaluateVector, Matrix.mulVec, dotProduct,
      Polynomial.eval_finsetSum]

theorem evalAction_spec (c : SeedField) (e : Expr) (v : Fin 80 → Poly) :
    evaluateVector c (expressionAction e v) = evalAction c e (evaluateVector c v) := by
  induction e generalizing v with
  | num n =>
    funext r
    simp [expressionAction, evalAction, evaluateVector]
  | var i => exact evaluateVector_spatial c i v
  | add a b ha hb =>
    funext r
    simpa [expressionAction, evalAction, evaluateVector] using
      congrArg₂ (· + ·) (congrFun (ha v) r) (congrFun (hb v) r)
  | mul a b ha hb =>
    exact (ha (expressionAction b v)).trans (congrArg (evalAction c a) (hb v))
  | neg a ha =>
    funext r
    simpa [expressionAction, evalAction, evaluateVector] using
      congrArg Neg.neg (congrFun (ha v) r)
  | pow a n ha =>
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      change evaluateVector c (((expressionAction a)^[n + 1]) v) =
        ((evalAction c a)^[n + 1]) (evaluateVector c v)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (ha _).trans (congrArg (evalAction c a) (ih v))

/-- Distinct scalar evaluations detect polynomials of degree at most `D < 109`. -/
theorem polynomial_eq_of_scalar_evaluations (D : Nat) (hD : D < 109)
    (p q : Poly) (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (he : ∀ c : Fin (D + 1), p.eval (c.val : SeedField) = q.eval (c.val : SeedField)) :
    p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q
    (f := fun c : Fin (D + 1) ↦ (c.val : SeedField))
  · intro a b hab
    apply Fin.ext
    have ha : a.val < 109 := lt_of_lt_of_le a.isLt (by omega)
    have hb : b.val < 109 := lt_of_lt_of_le b.isLt (by omega)
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using
      congrArg ZMod.val hab
  · exact he
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le hp hq)

private theorem numerator_short : ∀ r : Fin 80,
    (QcrSeedTraceKernelData.numerator r).large < 2 ^ (40 * (46 + 1)) := by
  decide +kernel

/-- The frozen table has no coefficients above degree 46. -/
theorem frozen_numerator_degree (r : Fin 80) :
    (vector QcrSeedTraceKernelData.numerator r).natDegree ≤ 46 := by
  exact Polynomial.natDegree_map_le.trans
    (BinaryPacked.degree_decode_of_lt 40 200 _ 46 (numerator_short r))

/-- The twenty Laplace blocks, evaluated entirely over the scalar field. -/
noncomputable def numeratorAt (c : SeedField) : ScalarVector :=
  ∑ k : Fin 20, evalAction c (signedTopExpr k)
    (evalAction c (bottomMinorExpr k) (Pi.single 79 1))

theorem numeratorAt_spec (c : SeedField) :
    evaluateVector c numeratorVector = numeratorAt c := by
  have hu : evaluateVector c (Pi.single 79 (1 : Poly)) = Pi.single 79 (1 : SeedField) := by
    funext r
    simp [evaluateVector, Pi.single_apply, apply_ite]
  have hs (v : Fin 20 → Fin 80 → Poly) :
      evaluateVector c (∑ k, v k) = ∑ k, evaluateVector c (v k) := by
    funext r
    simp [evaluateVector, Polynomial.eval_finsetSum]
  rw [numeratorVector_eq_blocks, hs]
  simp only [evalAction_spec, hu, numeratorAt]

/-- Degree bounds and finitely many scalar comparisons close the geometric interface. -/
theorem numerator_identification_of_scalar_evaluations (D : Nat)
    (h46 : 46 ≤ D) (hD : D < 109)
    (hd : ∀ r : Fin 80, (numeratorVector r).natDegree ≤ D)
    (he : ∀ c : Fin (D + 1),
      evaluateVector (c.val : SeedField) (vector QcrSeedTraceKernelData.numerator) =
        numeratorAt (c.val : SeedField)) :
    QcrSeedTraceKernelCert.functionFieldVector QcrSeedTraceKernelData.numerator =
      QcrSeedTraceSealed28.coordinates
        (QcrSeedTraceCert28.seedClearedDifferentialNumerator ⟨28, by decide⟩) := by
  apply numerator_identification_of_vector
  funext r
  apply polynomial_eq_of_scalar_evaluations D hD _ _
    ((frozen_numerator_degree r).trans h46) (hd r)
  intro c
  exact (congrFun (he c) r).trans
    (congrFun (numeratorAt_spec (c.val : SeedField)) r).symm

end QcrSeedTraceTableNEval
