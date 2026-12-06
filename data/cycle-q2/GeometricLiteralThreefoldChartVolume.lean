import Proposal.GeometricLiteralThreefoldChartLift
import Proposal.FormalNormalChartResidue
import Proposal.GeometricLiteralThreefoldResidueMinors

/-!
# A regular three-form on the entire fixed sextic chart

A Bézout identity for the four partial derivatives assembles the signed
coordinate wedges into one regular three-form on the affine chart. Its
restriction to any gradient open is the normalized hypersurface residue.
The equations for all four gradients uniquely characterize the form after
every complex-algebra restriction.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralThreefoldChartVolume

open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAmbientChartJacobian
  CycleQ2LiteralThreefoldResidueFrame CycleQ2LiteralThreefoldResidueMinors
  CycleQ2ExteriorSectionNaturality CycleQ2GeometricAffineOverlap

/-- A partition of one written in the order of the affine coordinates. -/
theorem chartBezout (i : Fin 4) : ∃ c : Fin 4 → T i, ∑ j, c j * gradient i j = 1 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp (derivatives_span_top i))
  refine ⟨fun j => c (coordIndex j), ?_⟩
  exact (Equiv.sum_comp coordIndex (fun j => c j * derivative i j)).trans hc

private def coefficient (i : Fin 4) := Classical.choose (chartBezout i)

private theorem coefficient_identity (i : Fin 4) : ∑ j, coefficient i j * gradient i j = 1 :=
  Classical.choose_spec (chartBezout i)

/-- The regular affine hypersurface residue, without inverting a gradient. -/
def chartVolume (i : Fin 4) : ⋀[T i]^3 (KaehlerDifferential ℂ (T i)) :=
  ∑ j, coefficient i j • signedOmitted (T i) (coordinateForm i (AlgHom.id ℂ (T i))) j

variable {S : Type} [CommRing S] [Algebra ℂ S]

private theorem map_coefficient_identity (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    ∑ j, f (coefficient i j) * f (gradient i j) = 1 := by
  simpa only [map_sum, map_mul, map_one] using congrArg f (coefficient_identity i)

private theorem map_signedOmitted (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 4) :
    exteriorDifferentialMap f 3 (signedOmitted (T i) (coordinateForm i (AlgHom.id ℂ (T i))) j) =
      signedOmitted S (coordinateForm i f) j := by
  rw [signedOmitted, map_smulₛₗ, exteriorDifferentialMap_wedge]
  simp only [RingHom.map_pow, map_neg, map_one]
  unfold signedOmitted coordinateForm
  simp only [Function.comp_apply, differentialMap_D, AlgHom.id_apply]
  rfl

/-- Multiplying the restricted volume by any chart partial recovers its
signed omitted-coordinate wedge, even when that partial is a zero divisor. -/
theorem gradient_smul_chartVolume (i : Fin 4) (f : T i →ₐ[ℂ] S) (k : Fin 4) :
    f (gradient i k) • exteriorDifferentialMap f 3 (chartVolume i) =
      signedOmitted S (coordinateForm i f) k := by
  let z := signedOmitted S (coordinateForm i f)
  have hdiff (j : Fin 4) : f (gradient i k) • z j = f (gradient i j) • z k :=
    signedOmitted_cross _ _ (gradient_relation i f) j k
  rw [chartVolume, map_sum]
  simp only [map_smulₛₗ, map_signedOmitted, Finset.smul_sum]
  change ∑ j, f (gradient i k) • (f (coefficient i j) • z j) = z k
  calc
    _ = ∑ j, (f (coefficient i j) * f (gradient i j)) • z k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (f (gradient i k)), hdiff, mul_smul]
    _ = z k := by rw [← Finset.sum_smul, map_coefficient_identity, one_smul]

/-- The gradient equations determine the restriction uniquely. -/
theorem chartVolume_unique (i : Fin 4) (f : T i →ₐ[ℂ] S)
    (ω : ⋀[S]^3 (KaehlerDifferential ℂ S))
    (hω : ∀ j, f (gradient i j) • ω = signedOmitted S (coordinateForm i f) j) :
    ω = exteriorDifferentialMap f 3 (chartVolume i) := by
  let v := exteriorDifferentialMap f 3 (chartVolume i)
  calc
    ω = (∑ j, f (coefficient i j) * f (gradient i j)) • ω := by
      rw [map_coefficient_identity, one_smul]
    _ = (∑ j, f (coefficient i j) * f (gradient i j)) • v := by
      simp only [Finset.sum_smul, mul_smul]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (fun x => f (coefficient i j) • x)
          ((hω j).trans (gradient_smul_chartVolume i f j).symm)
    _ = _ := by rw [map_coefficient_identity, one_smul]

theorem chartVolume_eq_residue (i : Fin 4) (f : T i →ₐ[ℂ] S) (j : Fin 4)
    (hj : IsUnit (f (gradient i j))) :
    exteriorDifferentialMap f 3 (chartVolume i) = residue i f j hj :=
  (IsUnit.smul_left_cancel hj).mp ((gradient_smul_chartVolume i f j).trans
    (gradient_smul_residue i f j hj).symm)

theorem chartVolume_on_patch (i j : Fin 4) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (T i) (Patch i j)) 3 (chartVolume i) =
      patchResidue i j :=
  chartVolume_eq_residue i _ j _

namespace Relative

open MvPolynomial CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldChartLift.RelativeLift (Index)
open CycleQ2LiteralThreefoldChartLift.RelativeTaylor

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (F : MvPolynomial Index R) (f : RelativeLift.P) (c : Index → RelativeLift.T f)
variable (σ : R →ₐ[ℂ] ℂ) (hf : map σ.toRingHom F = f)
  (hc : ∑ a, c a * RelativeLift.q f (pderiv a f) = 1)

private theorem evalClosed_scalar (r : R) :
    evalClosed F f c σ hf hc (algebraMap R (ClosedChart F f c) r) =
      algebraMap ℂ (RelativeLift.T f) (σ r) := by
  have h := chartTaylor_seed_fst F f 1 c σ hf hc (C r)
  rw [map_C] at h
  exact h

/-- Specialization of relative Kähler forms along a square of coefficient and chart maps. -/
def baseChangeWithD {T : Type} [CommRing T] [Algebra ℂ T] (σ : R →ₐ[ℂ] T)
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra T B]
    (π : A →+* B) (hπ : ∀ r, π (algebraMap R A r) = algebraMap T B (σ r)) :
    {d : KaehlerDifferential R A →ₛₗ[π] KaehlerDifferential T B //
      ∀ a, d (KaehlerDifferential.D R A a) = KaehlerDifferential.D T B (π a)} := by
  letI : Algebra R T := σ.toRingHom.toAlgebra
  letI : Algebra R B := ((algebraMap T B).comp σ.toRingHom).toAlgebra
  letI : Algebra A B := π.toAlgebra
  letI : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun x => (hπ x).symm)
  let m := KaehlerDifferential.map R T A B
  refine ⟨{ toFun := m, map_add' := m.map_add,
            map_smul' := fun a x => (m.map_smul a x).trans
              (IsScalarTower.algebraMap_smul B a (m x)).symm }, ?_⟩
  exact KaehlerDifferential.map_D R T A B

/-- Pullback of relative differentials along the marked coefficient and chart maps. -/
def seedOne : KaehlerDifferential R (ClosedChart F f c) →ₛₗ[evalClosed F f c σ hf hc]
    KaehlerDifferential ℂ (RelativeLift.T f) :=
  (baseChangeWithD σ _ (evalClosed_scalar F f c σ hf hc)).val

theorem seedOne_D (a : ClosedChart F f c) :
    seedOne F f c σ hf hc (KaehlerDifferential.D R (ClosedChart F f c) a) =
      KaehlerDifferential.D ℂ (RelativeLift.T f) (evalClosed F f c σ hf hc a) :=
  (baseChangeWithD σ _ (evalClosed_scalar F f c σ hf hc)).property a

/-- Specialization of relative exterior forms on the marked chart. -/
def seedExterior (n : ℕ) :
    (⋀[ClosedChart F f c]^n (KaehlerDifferential R (ClosedChart F f c))) →ₛₗ[evalClosed F f c σ hf hc]
      (⋀[RelativeLift.T f]^n (KaehlerDifferential ℂ (RelativeLift.T f))) :=
  CycleQ2GeometricExteriorSheaf.exteriorMap _ (seedOne F f c σ hf hc) n

theorem seedExterior_wedge (n : ℕ) (w : Fin n → KaehlerDifferential R (ClosedChart F f c)) :
    seedExterior F f c σ hf hc n (exteriorPower.ιMulti (ClosedChart F f c) n w) =
      exteriorPower.ιMulti (RelativeLift.T f) n (fun j => seedOne F f c σ hf hc (w j)) :=
  CycleQ2GeometricExteriorSheaf.exteriorMap_wedge _ _ _ _

end Relative

namespace Relative

open MvPolynomial
open CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldChartLift.RelativeLift (Index)
open CycleQ2LiteralThreefoldChartLift.RelativeTaylor
open CycleQ2LiteralThreefoldResidueMinors (coordIndex signedOmitted signedOmitted_cross)
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (F : MvPolynomial Index R) (f : RelativeLift.P) (c : Index → RelativeLift.T f)

/-- Relative coordinate differentials, ordered with the normal coordinate first. -/
def coordinate (j : Fin 4) := KaehlerDifferential.D R (ClosedChart F f c)
  (basePoint F f c (X (coordIndex j)))

/-- The residue form of the varying hypersurface on the marked principal chart. -/
def volume : ⋀[ClosedChart F f c]^3 (KaehlerDifferential R (ClosedChart F f c)) :=
  ∑ j : Fin 4, closedWeight F f c (coordIndex j) • signedOmitted _ (coordinate F f c) j

/-- Each relative partial times the residue is the corresponding signed coordinate wedge. -/
theorem gradient_smul_volume (k : Fin 4) :
    basePoint F f c (pderiv (coordIndex k) F) • volume F f c =
      signedOmitted _ (coordinate F f c) k := by
  let g := fun j : Fin 4 => basePoint F f c (pderiv (coordIndex j) F)
  let z := signedOmitted (ClosedChart F f c) (coordinate F f c)
  have he : ∑ j, g j • coordinate F f c j = 0 := by
    rw [show (∑ j, g j • coordinate F f c j) =
        ∑ a : Index, basePoint F f c (pderiv a F) •
          KaehlerDifferential.D R (ClosedChart F f c) (basePoint F f c (X a)) from
      Equiv.sum_comp coordIndex (fun a => basePoint F f c (pderiv a F) •
        KaehlerDifferential.D R (ClosedChart F f c) (basePoint F f c (X a)))]
    have hd := CycleQ2PolynomialChainRule.apply (basePointAlg F f c)
      (KaehlerDifferential.D R (ClosedChart F f c)) F
    simpa only [basePointAlg_apply, basePoint_equation, map_zero] using hd.symm
  have hsum : ∑ j : Fin 4, closedWeight F f c (coordIndex j) * g j = 1 :=
    (Equiv.sum_comp coordIndex _).trans (closedWeight_pairing F f c)
  change g k • (∑ j, closedWeight F f c (coordIndex j) • z j) = z k
  rw [Finset.smul_sum]
  calc
    _ = ∑ j, (closedWeight F f c (coordIndex j) * g j) • z k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (g k), show g k • z j = g j • z k from signedOmitted_cross _ _ he j k, mul_smul]
    _ = (∑ j : Fin 4, closedWeight F f c (coordIndex j) * g j) • z k :=
      (Finset.sum_smul (R := ClosedChart F f c)
        (M := ⋀[ClosedChart F f c]^3 (KaehlerDifferential R (ClosedChart F f c)))
        (f := fun j : Fin 4 => closedWeight F f c (coordIndex j) * g j) (s := Finset.univ) (x := z k)).symm
    _ = _ := by rw [hsum, one_smul]

end Relative

namespace Relative

open MvPolynomial CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralThreefoldChartLift.RelativeLift (Index)
open CycleQ2LiteralThreefoldChartLift.RelativeTaylor
open CycleQ2LiteralThreefoldResidueMinors (coordIndex signedOmitted)
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (F : MvPolynomial Index R) (f : RelativeLift.P) (c : Index → RelativeLift.T f)
variable (σ : R →ₐ[ℂ] ℂ) (hf : map σ.toRingHom F = f)
  (hc : ∑ a, c a * RelativeLift.q f (pderiv a f) = 1)

/-- After base change, the residue agrees with the formula for any Bézout
partition on the seed. The two independently chosen partitions may differ. -/
theorem volume_seed (b : Fin 4 → RelativeLift.T f)
    (hb : ∑ j, b j * RelativeLift.q f (pderiv (coordIndex j) f) = 1) :
    seedExterior F f c σ hf hc 3 (volume F f c) =
      ∑ j, b j • signedOmitted (RelativeLift.T f)
        (fun k => KaehlerDifferential.D ℂ _ (RelativeLift.q f (X (coordIndex k)))) j := by
  let ω := seedExterior F f c σ hf hc 3 (volume F f c)
  let e := fun k : Fin 4 => KaehlerDifferential.D ℂ (RelativeLift.T f) (RelativeLift.q f (X (coordIndex k)))
  have he (j : Fin 4) : seedOne F f c σ hf hc (coordinate F f c j) = e j := by
    rw [coordinate, seedOne_D, evalClosed_basePoint, MvPolynomial.map_X]
  have hg (j : Fin 4) : evalClosed F f c σ hf hc (basePoint F f c (pderiv (coordIndex j) F)) =
      RelativeLift.q f (pderiv (coordIndex j) f) := by
    rw [evalClosed_basePoint, ← pderiv_map, hf]
  have hω (j : Fin 4) : RelativeLift.q f (pderiv (coordIndex j) f) • ω = signedOmitted _ e j := by
    have h := congrArg (seedExterior F f c σ hf hc 3) (gradient_smul_volume F f c j)
    rw [map_smulₛₗ, hg, signedOmitted, map_smulₛₗ, map_pow, map_neg, map_one, seedExterior_wedge] at h
    refine h.trans (congrArg ((-1 : RelativeLift.T f)^j.val • ·) ?_)
    exact congrArg (exteriorPower.ιMulti _ 3) (funext fun k => he (j.succAbove k))
  change ω = ∑ j, b j • signedOmitted _ e j
  calc
    ω = (∑ j, b j * RelativeLift.q f (pderiv (coordIndex j) f)) • ω := by rw [hb, one_smul]
    _ = _ := by simp only [Finset.sum_smul, mul_smul, hω]
end Relative

open CycleQ2LiteralThreefoldChartLift.MarkedSpread
open CycleQ2IncidenceEtaleParameter (ParameterAlgebra)
open CycleQ2IncidenceSeedFiber (seedAlgHom)
open CycleQ2LiteralAbelJacobiEquations (seedF)

/-- The regular relative residue on the marked principal chart of the original incidence sextic. -/
abbrev familyChartVolume (i : Fin 4) :
    ⋀[FamilyChart i]^3 (KaehlerDifferential ParameterAlgebra (FamilyChart i)) :=
  Relative.volume (familyEquation i) (seedF i) (seedWeights i)

/-- Specialization of relative exterior forms through the marked coefficient and chart homomorphisms. -/
abbrev familyExteriorSpecialization (i : Fin 4) (n : ℕ) :
    (⋀[FamilyChart i]^n (KaehlerDifferential ParameterAlgebra (FamilyChart i))) →ₛₗ[closedSeedMap i]
      (⋀[T i]^n (KaehlerDifferential ℂ (T i))) :=
  Relative.seedExterior (familyEquation i) (seedF i) (seedWeights i) seedAlgHom
    (equation_seed i) (seedWeights_identity i) n

theorem familyGradient_smul_volume (i j : Fin 4) :
    familyBasePoint i (MvPolynomial.pderiv (coordIndex j) (familyEquation i)) • familyChartVolume i =
      signedOmitted (FamilyChart i)
        (fun a => KaehlerDifferential.D ParameterAlgebra _ (familyBasePoint i (MvPolynomial.X (coordIndex a)))) j :=
  Relative.gradient_smul_volume (familyEquation i) (seedF i) (seedWeights i) j

/-- The relative residue specializes to the original fixed chart volume, including its signs. -/
theorem familyChartVolume_seed (i : Fin 4) :
    familyExteriorSpecialization i 3 (familyChartVolume i) = chartVolume i :=
  Relative.volume_seed (familyEquation i) (seedF i) (seedWeights i) seedAlgHom
    (equation_seed i) (seedWeights_identity i) (coefficient i) (coefficient_identity i)

end CycleQ2LiteralThreefoldChartVolume

end

#print axioms CycleQ2LiteralThreefoldChartVolume.gradient_smul_chartVolume
#print axioms CycleQ2LiteralThreefoldChartVolume.chartVolume_unique
#print axioms CycleQ2LiteralThreefoldChartVolume.chartVolume_on_patch

#print axioms CycleQ2LiteralThreefoldChartVolume.familyGradient_smul_volume
#print axioms CycleQ2LiteralThreefoldChartVolume.familyChartVolume_seed
