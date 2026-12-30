import HodgeComputer.Constructions.EllipticPoints.ReflectionClass
import HodgeComputer.Constructions.EllipticPoints.BettiCriterion

/-!
# Reflection on the complex points and the singular class

The map of complex projective lines is given by the same six signs.
Naturality transfers the algebraic invariance to the singular class.
-/

noncomputable section
namespace EllipticPoints.Projective.Reflection
open AlgebraicGeometry CategoryTheory Analytic Singular HodgeComputer.CechDeRham

theorem ne_zero (z : Points) : changeSign z.val.rep ≠ 0 := by
  intro h
  apply z.val.rep_ne_zero
  rw [← twice z.val.rep,h]
  funext i
  simp [changeSign]

def signedLine (z : Points) : Points where
  val := Projectivization.mk ℂ (changeSign z.val.rep) (ne_zero z)
  property := by
    obtain ⟨t,ht⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (changeSign z.val.rep) (ne_zero z)
    rw [← ht, Units.smul_def, ← eval_F, eval_scale homogeneous, eval_F, fixed_F,
      z.property,mul_zero]

theorem signedLine_center (z : Points) : pointOf (signedLine z) = ι (pointOf z) := by
  apply eq_of_patches
  intro n p hp
  change (signedLine z ∈ complexOpen (patch (q p))) ↔ pointOf z ∈ patch (g (q p))
  rw [complex_patch _ hp, show g (q p) = _ from τ_q p]
  change MvPolynomial.aeval _ _ ≠ 0 ↔ z ∈ complexOpen (patch (q (reflect p)))
  rw [complex_patch z (signed_homogeneous hp),eval_reflect]
  exact eval_rep_ne hp _ (ne_zero z)

theorem realize_signedLine (z : Points) :
    realize (signedLine z) = Analytic.map overBase (realize z) := by
  apply center_injective
  change (realize _).center = (Pt.push overBase _).center
  rw [realize_center,Pt.center_push,realize_center,signedLine_center]

def reflection : C(Points,Points) :=
  ⟨signedLine,by
    have e : signedLine = fun z => lines (Analytic.map overBase (realization z)) := by
      funext z
      apply pointsHomeo.injective
      exact (realize_signedLine z).trans (pointsHomeo.apply_symm_apply _).symm
    rw [e]
    exact lines.continuous.comp ((Analytic.map overBase).continuous.comp realization.continuous)⟩

theorem reflection_twice (z : Points) : reflection (reflection z) = z := by
  apply pointOf_injective
  change pointOf (signedLine (signedLine z)) = _
  rw [signedLine_center,signedLine_center,← Scheme.Hom.comp_apply,involution]
  rfl

theorem realize_reflection :
    realization.comp reflection = (Analytic.map overBase).comp realization :=
  ContinuousMap.ext realize_signedLine

theorem betti_fixed (C : DeRhamComparison) :
    pull reflection 4 (bettiResidue C) = bettiResidue C := by
  change pull reflection 4 (pull realization 4 (C.iso base covered smooth_X residue)) =
    pull realization 4 (C.iso base covered smooth_X residue)
  rw [← pull_comp, realize_reflection, pull_comp,
    C.natural overBase covered covered smooth_X smooth_X residue, fixed_residue]

end EllipticPoints.Projective.Reflection
