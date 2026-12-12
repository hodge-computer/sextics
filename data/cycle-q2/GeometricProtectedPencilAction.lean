import Proposal.GeometricPencilFiberBoundary

/-! The diagonal cubic action on the generic fiber of the protected pencil. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CycleQ2ProtectedPencilAction
open HodgeComputer HodgeComputer.CechDeRham MvPolynomial CycleQ2ProtectedWeightedResidue
open CycleQ2AffineHypersurface CycleQ2AffineClearing
open CycleQ2AffineWeightedTransfer (z u v parameter)
open CycleQ2PencilFiberBoundary (F spatialForm)
private abbrev P := AmbientPoly 4
private abbrev K := AffineFunctionField

private def weight : Fin 5 → ℕ := ![0,1,2,1,1]
private def scale (s : ℂ) : P →ₐ[ℂ] P := aeval fun i => C (s ^ weight i) * X i

private theorem scale_X (s : ℂ) (i : Fin 5) : scale s (X i) = C (s ^ weight i) * X i := aeval_X _ _

private theorem scale_twice (s b : ℂ) (hb : b * s = 1) :
    (scale s).comp (scale b) = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  change scale s (scale b (X i)) = X i
  rw [scale_X, map_mul, scale_X, show scale s (C (b ^ weight i)) = C (b ^ weight i) from (scale s).commutes _, ← mul_assoc, ← map_mul, ← mul_pow, hb, one_pow, map_one, one_mul]

private def scaleEquiv (s : ℂ) (hs : s ^ 3 = 1) : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (scale s) (scale (s^2))
    (scale_twice _ _ (by linear_combination hs)) (scale_twice _ _ (by linear_combination hs))

private theorem scale_equation (s : ℂ) (hs : s ^ 3 = 1) : scale s affineF = affineF := by
  let a : P := C s
  have h3 : a ^ 3 = 1 := by rw [show a = C s from rfl, ← map_pow, hs, map_one]
  have h6 : a ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, h3, one_pow]
  have h12 : a ^ 12 = 1 := by rw [show 12 = 3 * 4 by decide, pow_mul, h3, one_pow]
  rw [CycleQ2AffineGeometry.affineF_formula]
  simp [scale, weight, map_pow]
  ring_nf
  simp_all [a]
  ring

private def coordAction (s : ℂ) (hs : s ^ 3 = 1) : AffineCoordinateRing ≃ₐ[ℂ] AffineCoordinateRing :=
  Ideal.quotientEquivAlg _ _ (scaleEquiv s hs) (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun f : P => Ideal.span {f}) (scale_equation s hs).symm)

private def fieldAction (s : ℂ) (hs : s ^ 3 = 1) : K ≃ₐ[ℂ] K :=
  IsFractionRing.algEquivOfAlgEquiv (coordAction s hs)

private theorem fieldAction_z (s : ℂ) (hs : s ^ 3 = 1) (i : Fin 5) :
    fieldAction s hs (z i) = (algebraMap ℂ K s)^weight i * z i := by
  change IsFractionRing.algEquivOfAlgEquiv _ (algebraMap AffineCoordinateRing K (affineProjection (X i))) = _
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  change affineMap (scale s (X i)) = _
  simp [scale, CycleQ2AffineDifferentials.affineMap_constant, z]

private def weightedWeight : Fin 5 → ℕ := ![0,2,2,1,0]

private theorem fieldAction_coordinates (s : ℂ) (hs : s ^ 3 = 1) (i : Fin 5) :
    fieldAction s hs (coordinates i) = (algebraMap ℂ K s)^weightedWeight i * coordinates i := by
  have hn : (algebraMap ℂ K s) ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr
    (fun h => by simp [h] at hs)
  fin_cases i <;>
    simp [coordinates, u, v, parameter, weightedWeight, weight, fieldAction_z, mul_pow, hn,
      mul_div_mul_left]

private theorem stable (s : ℂ) (hs : s ^ 3 = 1) :
    weightedField ≤ weightedField.comap (fieldAction s hs).toAlgHom := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  change fieldAction s hs (coordinates i) ∈ weightedField
  rw [fieldAction_coordinates]
  exact weightedField.mul_mem (weightedField.pow_mem (weightedField.algebraMap_mem s) (weightedWeight i))
    (t i).property

def action (s : ℂ) (hs : s ^ 3 = 1) : E →ₐ[ℂ] E :=
  ((fieldAction s hs).toAlgHom.comp includeE).codRestrict weightedField.toSubalgebra
    (fun x => stable s hs x.property)

theorem action_t (s : ℂ) (hs : s ^ 3 = 1) (i : Fin 5) :
    action s hs (t i) = (algebraMap ℂ E s)^weightedWeight i * t i :=
  Subtype.ext (fieldAction_coordinates s hs i)

private theorem fixes_base (s : ℂ) (hs : s ^ 3 = 1) (r : F) :
    action s hs (r : E) = (r : E) := by
  refine IntermediateField.adjoin_induction (F := ℂ) (s := {t 4})
    (motive := fun x _ => action s hs x = x) ?_ ?_ ?_ ?_ ?_ r.property
  · rintro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    simp [action_t, weightedWeight]
  · exact (action s hs).commutes
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro x _ hx; rw [map_inv₀, hx]
  · intro x y _ _ hx hy; rw [map_mul, hx, hy]

def fiberAction (s : ℂ) (hs : s ^ 3 = 1) : E →ₐ[F] E :=
  { (action s hs).toRingHom with commutes' := fixes_base s hs }

private abbrev c (s : ℂ) : E := algebraMap ℂ E s
private theorem cube (s : ℂ) (hs : s ^ 3 = 1) : c s ^ 3 = 1 := by
  rw [c, ← map_pow, hs, map_one]

private theorem eqn_poly (s : ℂ) (hs : s ^ 3 = 1) :
    Fnum.map (action s hs).toRingHom = Fnum := by
  rw [Fnum, map_normalEquation]
  let a := Polynomial.C (c s)
  have h3 : a^3 = 1 := by rw [show a = Polynomial.C (c s) from rfl, ← map_pow, cube s hs, map_one]
  have h6 : a^6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, h3, one_pow]
  have h12 : a^12 = 1 := by rw [show 12 = 3 * 4 by decide, pow_mul, h3, one_pow]
  simp [normalPolynomial, CycleQ2ProtectedPencilQuotient.equation, action_t,
    weightedWeight, map_pow, map_mul]
  ring_nf
  simp_all [a,c]
  ring

private theorem num_poly (s : ℂ) (hs : s ^ 3 = 1) :
    Anum.map (action s hs).toRingHom = Polynomial.C (c s) * Anum := by
  rw [Anum, map_normalNumerator]
  let a := Polynomial.C (c s)
  have h3 : a ^ 3 = 1 := by rw [show a = Polynomial.C (c s) from rfl, ← map_pow, cube s hs, map_one]
  have h10 : a ^ 10 = a := by rw [show 10 = 3*3+1 by decide, pow_succ, pow_mul, h3, one_pow, one_mul]
  simp [normalPolynomial, CycleQ2ProtectedPencilQuotient.numerator, action_t,
    weightedWeight, map_pow, map_mul]
  ring_nf
  simp_all [a,c]

private theorem on_jet (s : ℂ) (hs : s ^ 3 = 1) (n : ℕ) (P : Polynomial E) :
    action s hs (jet n P) = jet n (P.map (action s hs).toRingHom) := by
  change (action s hs).toRingHom ((Polynomial.derivative^[n] P).eval (t 0)) = _
  rw [← Polynomial.eval_map_apply]
  have he (m : ℕ) : (Polynomial.derivative^[m] P).map (action s hs).toRingHom =
      Polynomial.derivative^[m] (P.map (action s hs).toRingHom) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', Polynomial.derivative_map, ← ih]
  change _ = (Polynomial.derivative^[n] _).eval _
  rw [he]
  congr 1
  exact show action s hs (t 0) = t 0 by simp [action_t, weightedWeight]

private theorem jet_scale (b : E) (n : ℕ) (p : Polynomial E) :
    jet n (Polynomial.C b * p) = b * jet n p := by
  have he (m : ℕ) : Polynomial.derivative^[m] (Polynomial.C b * p) =
      Polynomial.C b * Polynomial.derivative^[m] p := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
  simp [jet, he]

private theorem source_character (s : ℂ) (hs : s ^ 3 = 1) :
    action s hs weightedNormalSource = c s * weightedNormalSource := by
  simp only [weightedNormalSource, SplitHigherResidue.normalSourceTwo, map_mul, map_add,
    map_sub, map_div₀, map_pow, map_ofNat, map_one, on_jet, eqn_poly, num_poly, jet_scale]
  ring

private def vol (x y z : E) : deRhamModule F E 3 :=
  let d := KaehlerDifferential.D F E
  exteriorPower.ιMulti E 3 ![d x,d y,d z]

private theorem vol_map (g : E →ₐ[F] E) (x y z : E) :
    deRhamMap g 3 (vol x y z) = vol (g x) (g y) (g z) := by
  apply Subtype.ext
  simp [vol, ExteriorAlgebra.ιMulti_apply, deRhamAlgMap_ι, kaehlerMap_D]

private theorem vol_scale (s : ℂ) (x y z : E) :
    vol (c s ^ 2 * x) (c s ^ 2 * y) (c s * z) = c s ^ 5 • vol x y z := by
  let d := KaehlerDifferential.D F E
  have hd : d (c s) = 0 := by
    change d (algebraMap ℂ E s) = 0
    rw [IsScalarTower.algebraMap_apply ℂ F E, Derivation.map_algebraMap]
  have hd2 : d (c s ^ 2) = 0 := by rw [pow_two, d.leibniz, hd, smul_zero, add_zero]
  have he (r v : E) (hr : d r = 0) : d (r*v) = r • d v := by
    rw [d.leibniz, hr, smul_zero, add_zero]
  apply Subtype.ext
  simp only [vol, SetLike.val_smul, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  change ExteriorAlgebra.ι E (d (c s ^ 2 * x)) * (ExteriorAlgebra.ι E (d (c s ^ 2 * y)) *
    ExteriorAlgebra.ι E (d (c s * z))) = c s ^ 5 •
    (ExteriorAlgebra.ι E (d x) * (ExteriorAlgebra.ι E (d y) * ExteriorAlgebra.ι E (d z)))
  rw [he _ _ hd2, he _ _ hd2, he _ _ hd]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- On the actual generic threefold the character of the normal coefficient cancels the
character of the tangent volume, giving equality of forms before passing to cohomology. -/
theorem spatialForm_invariant (s : ℂ) (hs : s ^ 3 = 1) :
    deRhamMap (fiberAction s hs) 3 (spatialForm F) = spatialForm F := by
  change deRhamMap _ 3 ((_ / (2 * jet 1 Fnum)) • vol (t 1) (t 2) (t 3)) = _
  rw [deRhamMap_smul, vol_map]
  change action s hs (_ / _) • vol (action s hs _) (action s hs _) (action s hs _) = _
  simp only [map_div₀, map_mul, map_ofNat, source_character, on_jet, eqn_poly, action_t]
  change ((c s * weightedNormalSource) / _) •
    vol (c s ^ 2 * t 1) (c s ^ 2 * t 2) (c s ^ 1 * t 3) = _
  rw [pow_one, vol_scale, smul_smul]
  change _ • _ = (weightedNormalSource / (2 * jet 1 Fnum)) • _
  congr 1
  have h6 : c s ^ 6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, cube s hs, one_pow]
  calc
    _ = c s ^ 6 * (weightedNormalSource / (2 * jet 1 Fnum)) := by ring
    _ = _ := by rw [h6, one_mul]

end CycleQ2ProtectedPencilAction

#print axioms CycleQ2ProtectedPencilAction.spatialForm_invariant
