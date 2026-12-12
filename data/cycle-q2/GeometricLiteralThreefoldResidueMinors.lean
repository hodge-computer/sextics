import Proposal.GeometricLiteralAbelJacobiContraction
import Proposal.GeometricSurfaceResidueFunctoriality
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Proposal.GenericSignedOmitted
import Mathlib.LinearAlgebra.Alternating.Curry
import Proposal.GeometricSurfaceResidueOverlap

/-!
# Residue three-forms on the gradient opens of the fixed sextic

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Threefold Kähler frames on the gradient opens of the fixed sextic

On the open where the chosen partial of the fixed equation is invertible,
the differentials of the three other coordinates form a basis. Thus their
signed wedge divided by the partial generates the top exterior power.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldResidueFrame

open Module MvPolynomial CycleQ2LiteralAbelJacobiMovingNormal
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
  CycleQ2ExteriorTopBaseChange

abbrev gradient (i j : Fin 4) := (Ideal.Quotient.mkₐ ℂ (fixedIdeal i))
    (pderiv ((_root_.finSuccEquiv 3) j) (seedF i))
abbrev Patch (i j : Fin 4) := Localization.Away (gradient i j)

private def equationPresentation (i j : Fin 4) :
    Algebra.PreSubmersivePresentation ℂ (T i) (Option (Fin 3)) Unit where
  toPresentation :=
    { toGenerators := Algebra.Generators.naive (I := fixedIdeal i)
      relation := fun _ => seedF i
      span_range_relation_eq_ker := by rw [Algebra.Generators.ker_naive, Set.range_const] }
  map := fun _ => (_root_.finSuccEquiv 3) j
  map_inj := fun _ _ _ => Subsingleton.elim _ _

private theorem equationPresentation_jacobian (i j : Fin 4) :
    (equationPresentation i j).jacobian = gradient i j := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

private def localizedPresentation (i j : Fin 4) :
    Algebra.PreSubmersivePresentation ℂ (Patch i j) (Unit ⊕ Option (Fin 3)) (Unit ⊕ Unit) :=
  (Algebra.PreSubmersivePresentation.localizationAway (Patch i j) (gradient i j)).comp
    (equationPresentation i j)

private def smoothPresentation (i j : Fin 4) :
    Algebra.SubmersivePresentation ℂ (Patch i j) (Unit ⊕ Option (Fin 3)) (Unit ⊕ Unit) where
  toPreSubmersivePresentation := localizedPresentation i j
  jacobian_isUnit := by
    rw [localizedPresentation, Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      equationPresentation_jacobian, Algebra.PreSubmersivePresentation.localizationAway_jacobian,
      Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Patch i j) _).mul
      (IsLocalization.Away.algebraMap_isUnit (S := Patch i j) _)

private def omitted (j : Fin 4) (k : Fin 3) : Unit ⊕ Option (Fin 3) :=
  Sum.inr ((_root_.finSuccEquiv 3) (j.succAbove k))

private theorem omitted_injective (j : Fin 4) : Function.Injective (omitted j) :=
  Sum.inr_injective.comp ((_root_.finSuccEquiv 3).injective.comp j.succAbove_right_injective)

private theorem complement (i j : Fin 4) :
    IsCompl (Set.range (omitted j)) (Set.range (smoothPresentation i j).map) := by
  classical
  have hs : Set.range (smoothPresentation i j).map = {Sum.inl (), Sum.inr ((_root_.finSuccEquiv 3) j)} := by
    ext x
    change (∃ q : Unit ⊕ Unit, Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr ((_root_.finSuccEquiv 3) j)) q = x) ↔ _
    simp [Sum.exists, eq_comm]
  rw [hs]
  apply IsCompl.of_eq
  all_goals
    ext x
    cases x with
    | inl u => simp [omitted]
    | inr a =>
        obtain ⟨n, rfl⟩ := (_root_.finSuccEquiv 3).surjective a
        have h : (∃ k, j.succAbove k = n) ↔ n ≠ j := by
          change n ∈ Set.range j.succAbove ↔ _
          rw [Fin.range_succAbove]
          rfl
        simp [omitted, Set.mem_range, (_root_.finSuccEquiv 3).injective.eq_iff, h] <;> exact em _

/-- The complementary derivatives of the chosen presentation. -/
def basis (i j : Fin 4) :
    Basis (Fin 3) (Patch i j) (KaehlerDifferential ℂ (Patch i j)) :=
  (smoothPresentation i j).basisKaehlerOfIsCompl (omitted_injective j) (complement i j)

theorem basis_apply (i j : Fin 4) (k : Fin 3) :
    basis i j k = KaehlerDifferential.D ℂ (Patch i j)
      (algebraMap (T i) (Patch i j) (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove k))))) := by
  rw [basis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  rfl

/-- Scaling the wedge of the three retained coordinate differentials by a
unit gives a frame of the actual localized exterior cube. -/
theorem unique_scaled_wedge (i j : Fin 4) (u : (Patch i j)ˣ)
    (w : ⋀[Patch i j]^3 (KaehlerDifferential ℂ (Patch i j))) :
    ∃! c : Patch i j, c • ((u : Patch i j) • exteriorPower.ιMulti _ 3 (basis i j)) = w := by
  let e := (LinearEquiv.smulOfUnit u : Patch i j ≃ₗ[Patch i j] Patch i j).trans
    (topCoordinateEquiv (basis i j)).symm
  have he (a : Patch i j) :
      e a = a • ((u : Patch i j) • exteriorPower.ιMulti _ 3 (basis i j)) := by
    change ((u : Patch i j) * a) • exteriorPower.ιMulti _ 3 (basis i j) = _
    rw [smul_smul, mul_comm]
  simpa only [he] using e.bijective.existsUnique w

/-- Every localized three-form has a unique coefficient in the oriented
Jacobian residue frame. -/
theorem residue_frame (i j : Fin 4) (w : ⋀[Patch i j]^3 (KaehlerDifferential ℂ (Patch i j))) :
    ∃! c : Patch i j, c •
      ((↑((IsLocalization.Away.algebraMap_isUnit (S := Patch i j) (gradient i j)).unit⁻¹) : Patch i j) •
        ((-1 : Patch i j) ^ j.val • exteriorPower.ιMulti _ 3 (fun k : Fin 3 =>
          KaehlerDifferential.D ℂ (Patch i j) (algebraMap (T i) (Patch i j)
            (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove k)))))))) = w := by
  let u := (IsLocalization.Away.algebraMap_isUnit (S := Patch i j) (gradient i j)).unit
  have hb : (basis i j : Fin 3 → _) = fun k => KaehlerDifferential.D ℂ (Patch i j)
      (algebraMap (T i) (Patch i j)
        (Ideal.Quotient.mk _ (X ((_root_.finSuccEquiv 3) (j.succAbove k))))) :=
    funext (basis_apply i j)
  simpa only [u, hb, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    mul_smul] using unique_scaled_wedge i j (u⁻¹ * (-1 : (Patch i j)ˣ) ^ j.val) w

end CycleQ2LiteralThreefoldResidueFrame
end

/-!
## Residue three-forms on the gradient opens of the fixed sextic

In the four affine variables of each original weight-one chart, the
residue divided by a Jacobian partial is the signed wedge of the other
three coordinate differentials. The hypersurface equation identifies
these forms on double gradient opens.
-/

noncomputable section
namespace CycleQ2LiteralThreefoldResidueMinors

open MvPolynomial CycleQ2LiteralAbelJacobiEquations CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralAbelJacobiMovingNormal CycleQ2GeometricAffineOverlap
  CycleQ2ExteriorSectionNaturality CycleQ2LiteralThreefoldResidueFrame

variable {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℂ S] [Algebra ℂ S']

/-- The order is the normal coordinate z followed by the remaining three linear coordinates. -/
abbrev coordIndex := _root_.finSuccEquiv 3

def coord (i j : Fin 4) : T i := Ideal.Quotient.mk _ (X (coordIndex j))

theorem differential_polynomial (f : P →ₐ[ℂ] S) (p : P) :
    KaehlerDifferential.D ℂ S (f p) =
      ∑ j : Option (Fin 3), f (pderiv j p) • KaehlerDifferential.D ℂ S (f (X j)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X q j hq =>
      simp only [map_mul, Derivation.leibniz, hq, smul_eq_mul, map_add,
        pderiv_X, add_smul, Finset.sum_add_distrib, mul_smul]
      simp [Pi.single_apply, Finset.smul_sum]

def coordinateForm (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 4) :=
  KaehlerDifferential.D ℂ S (f (coord i j))

theorem gradient_relation (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    ∑ j, f (gradient i j) • coordinateForm i f j = 0 := by
  let g := f.comp (Ideal.Quotient.mkₐ ℂ (fixedIdeal i))
  have h : g (seedF i) = 0 := by
    change f (Ideal.Quotient.mk (fixedIdeal i) (seedF i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  calc
    _ = ∑ j : Option (Fin 3), g (pderiv j (seedF i)) • KaehlerDifferential.D ℂ S (g (X j)) :=
      Equiv.sum_comp coordIndex _
    _ = KaehlerDifferential.D ℂ S (g (seedF i)) := (differential_polynomial g _).symm
    _ = 0 := by rw [h, map_zero]

/-- The hypersurface residue on a gradient patch. -/
def residue (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 4) (h : IsUnit (f (gradient i j))) :
    ⋀[S]^3 (KaehlerDifferential ℂ S) :=
  (↑h.unit⁻¹ : S) • signedOmitted S (coordinateForm i f) j

theorem gradient_smul_residue (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 4)
    (h : IsUnit (f (gradient i j))) :
    f (gradient i j) • residue i f j h = signedOmitted S (coordinateForm i f) j := by
  unfold residue
  have hu : f (gradient i j) * (↑h.unit⁻¹ : S) = 1 := by
    simpa only [h.unit_spec] using h.unit.mul_inv
  rw [smul_smul, hu, one_smul]

theorem residue_natural (i : Fin 4) (f : T i →ₐ[ℂ] S) (g : S →ₐ[ℂ] S') (j : Fin 4)
    (h : IsUnit (f (gradient i j))) :
    exteriorDifferentialMap g 3 (residue i f j h) =
      residue i (g.comp f) j (h.map g.toMonoidHom) := by
  apply (IsUnit.smul_left_cancel (h.map g.toMonoidHom)).mp
  calc
    _ = exteriorDifferentialMap g 3 (f (gradient i j) • residue i f j h) :=
      ((exteriorDifferentialMap g 3).map_smulₛₗ _ _).symm
    _ = signedOmitted S' (coordinateForm i (g.comp f)) j := by
      rw [gradient_smul_residue, signedOmitted, map_smulₛₗ, exteriorDifferentialMap_wedge]
      simp only [RingHom.map_pow, map_neg, map_one]
      unfold signedOmitted coordinateForm
      simp only [Function.comp_apply, differentialMap_D, AlgHom.comp_apply]
      rfl
    _ = _ := (gradient_smul_residue i (g.comp f) j _).symm

def patchResidue (i j : Fin 4) := residue i (IsScalarTower.toAlgHom ℂ (T i) (Patch i j)) j
  (IsLocalization.Away.algebraMap_isUnit (S := Patch i j) (gradient i j))

/-- The normalized choice is independent of the chosen invertible partial. -/
theorem residue_eq (i : Fin 4) (f : T i →ₐ[ℂ] S) (j k : Fin 4)
    (hj : IsUnit (f (gradient i j))) (hk : IsUnit (f (gradient i k))) :
    residue i f j hj = residue i f k hk := by
  apply (IsUnit.smul_left_cancel hj).mp
  apply (IsUnit.smul_left_cancel hk).mp
  rw [gradient_smul_residue, smul_comm (f (gradient i k)) (f (gradient i j)),
    gradient_smul_residue]
  exact signedOmitted_cross _ _ (gradient_relation i f) j k

/-- Every three-form on the literal principal open has a unique coefficient in this frame. -/
theorem patchResidue_frame (i j : Fin 4)
    (w : ⋀[Patch i j]^3 (KaehlerDifferential ℂ (Patch i j))) :
    ∃! c : Patch i j, c • patchResidue i j = w := residue_frame i j w

abbrev DoublePatch (i j k : Fin 4) := Localization.Away (gradient i j * gradient i k)

private def doubleMap (i j k : Fin 4) : T i →ₐ[ℂ] DoublePatch i j k :=
  IsScalarTower.toAlgHom ℂ (T i) _

private theorem doubleLeftUnit (i j k : Fin 4) :
    IsUnit (doubleMap i j k (gradient i j)) :=
  IsLocalization.Away.isUnit_of_dvd (gradient i j * gradient i k) (dvd_mul_right _ _)

private theorem doubleRightUnit (i j k : Fin 4) :
    IsUnit (doubleMap i j k (gradient i k)) :=
  IsLocalization.Away.isUnit_of_dvd (gradient i j * gradient i k) (dvd_mul_left _ _)

/-- Canonical restriction from a gradient patch along a chart map inverting its gradient. -/
def patchLift (i j : Fin 4) (f : T i →ₐ[ℂ] S) (h : IsUnit (f (gradient i j))) :
    Patch i j →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom _ h

theorem patchLift_residue (i j : Fin 4) (f : T i →ₐ[ℂ] S) (h : IsUnit (f (gradient i j))) :
    exteriorDifferentialMap (patchLift i j f h) 3 (patchResidue i j) = residue i f j h := by
  let l := IsScalarTower.toAlgHom ℂ (T i) (Patch i j)
  have hl : (patchLift i j f h).comp l = f := by
    ext x
    exact IsLocalization.Away.lift_eq (gradient i j) h x
  unfold patchResidue
  rw [residue_natural]
  change residue i ((patchLift i j f h).comp l) j _ = residue i f j h
  congr 1

/-- The actual restrictions from both gradient patches coincide on their intersection. -/
theorem patchResidue_overlap (i j k : Fin 4) :
    exteriorDifferentialMap (patchLift i j (doubleMap i j k) (doubleLeftUnit i j k)) 3
      (patchResidue i j) =
    exteriorDifferentialMap (patchLift i k (doubleMap i j k) (doubleRightUnit i j k)) 3
      (patchResidue i k) := by
  rw [patchLift_residue, patchLift_residue]
  exact residue_eq i _ j k _ _

end CycleQ2LiteralThreefoldResidueMinors
end
