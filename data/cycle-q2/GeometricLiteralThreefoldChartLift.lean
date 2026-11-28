import Proposal.GeometricLiteralThreefoldKodairaSpencer
import Proposal.GeometricLiteralAmbientChartJacobian
import Proposal.GeometricLiteralThreefoldResidueCoordinates

/-!
# Lifts of the test deformation across weight-one charts

Each entire affine chart of the fixed threefold admits a lift to the
deformation F − ε B*, by the unit ideal identity for the original four
partial derivatives. Normalizing a lifted point by any other invertible
weight-one coordinate preserves this same first-order equation.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralThreefoldChartLift

open MvPolynomial CycleQ2GeometricLiteralDirection CycleQ2IncidenceDehomogenizedChart
  CycleQ2GeometricIncidenceProj CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAmbientChartJacobian
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldKodairaSpencer

abbrev Jet (S : Type*) := TrivSqZeroExt S S
abbrev q (i : Fin 4) := Ideal.Quotient.mkₐ ℂ (fixedIdeal i)

theorem test_homogeneous : ambientTest.IsWeightedHomogeneous geometricWeight 6 := by
  exact ((isWeightedHomogeneous_X ℂ geometricWeight (2 : Fin 5)).mul
    ((isWeightedHomogeneous_X ℂ geometricWeight (3 : Fin 5)).pow 3)).mul
      (isWeightedHomogeneous_X ℂ geometricWeight (4 : Fin 5))

private theorem bezout (i : Fin 4) : ∃ c : Index → T i, ∑ j, c j * derivative i j = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp (derivatives_span_top i))

/-- A single lift of the normal test on the entire affine chart. -/
def chartDerivative (i : Fin 4) : Derivation ℂ P (T i) :=
  ∑ j, ((q i (test i)) * (bezout i).choose j) •
    ((Algebra.ofId P (T i)).toLinearMap.compDer (pderiv j))

theorem chartDerivative_on_F (i : Fin 4) : chartDerivative i (seedF i) = q i (test i) := by
  let ds := fun j : Index => (q i (test i) * (bezout i).choose j) •
    ((Algebra.ofId P (T i)).toLinearMap.compDer (pderiv j))
  have hs : (∑ j, ds j) (seedF i) = ∑ j, ds j (seedF i) := by
    simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using
      congrFun (map_sum Derivation.coeFnAddMonoidHom ds Finset.univ) (seedF i)
  rw [show chartDerivative i = ∑ j, ds j by rfl, hs]
  change ∑ j, (q i (test i) * (bezout i).choose j) * derivative i j = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, (bezout i).choose_spec, mul_one]

variable {S : Type*} [CommRing S] [Algebra ℂ S]

/-- First-order affine coordinates satisfying the original deformed equation. -/
structure Lift (i : Fin 4) (S : Type*) [CommRing S] [Algebra ℂ S] where
  x : Index → Jet S
  equation : aeval x (seedF i) = (TrivSqZeroExt.inr 1 : Jet S) * aeval x (test i)

private def chartTaylor (i : Fin 4) (f : T i →ₐ[ℂ] S) : P →ₐ[ℂ] Jet S where
  toFun p := (f (q i p), f (chartDerivative i p))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p r := by apply TrivSqZeroExt.ext <;> simp
  map_mul' p r := by
    apply TrivSqZeroExt.ext
    · simp
    · change f (chartDerivative i (p*r)) = f (q i p) * f (chartDerivative i r) +
        f (chartDerivative i p) * f (q i r)
      rw [Derivation.leibniz]
      change f (q i p * chartDerivative i r + q i r * chartDerivative i p) = _
      simp [mul_comm]
  commutes' c := by
    apply TrivSqZeroExt.ext
    · change f (q i (algebraMap ℂ P c)) = algebraMap ℂ S c
      rw [AlgHom.commutes, AlgHom.commutes]
    · change f (chartDerivative i (algebraMap ℂ P c)) = 0
      rw [Derivation.map_algebraMap, map_zero]

private theorem aeval_chartTaylor (i : Fin 4) (f : T i →ₐ[ℂ] S) :
    aeval (fun a => chartTaylor i f (X a)) = chartTaylor i f := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [aeval_X]

/-- The point of the actual deformation lifting any point of the fixed affine chart. -/
def canonical (i : Fin 4) (f : T i →ₐ[ℂ] S) : Lift i S where
  x a := chartTaylor i f (X a)
  equation := by
    rw [aeval_chartTaylor]
    apply TrivSqZeroExt.ext
    · change f (q i (seedF i)) = 0 * _
      rw [zero_mul, show q i (seedF i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    · change f (chartDerivative i (seedF i)) = 0 * _ + 1 * f (q i (test i))
      rw [chartDerivative_on_F, zero_mul, one_mul, zero_add]

@[simp] theorem canonical_fst (i : Fin 4) (f : T i →ₐ[ℂ] S) (a : Index) :
    ((canonical i f).x a).fst = f (q i (X a)) := rfl

/-- Change to the target chart by the inverse of its actual lifted coordinate. -/
def change {i : Fin 4} (x : Lift i S) (j : Fin 4) (u : Jet S)
    (hu : u * linearValues i x.x j = 1) : Lift j S where
  x := changedCoordinate i j x.x u
  equation := by
    rw [show aeval (changedCoordinate i j x.x u) (seedF j) =
      u^6 * aeval x.x (seedF i) from seedF_change i j x.x u hu,
      x.equation, show aeval (changedCoordinate i j x.x u) (test j) =
      u^6 * aeval x.x (test i) from homogeneous_change i j x.x u hu ambientTest test_homogeneous]
    ring

namespace RelativeLift

open MvPolynomial
abbrev Index := Option (Fin 3)
abbrev P := MvPolynomial Index ℂ
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (σ : R →ₐ[ℂ] ℂ) (F : MvPolynomial Index R) (f B : P)
abbrev T (f : P) := P ⧸ Ideal.span ({f} : Set P)
abbrev q (f : P) := Ideal.Quotient.mkₐ ℂ (Ideal.span ({f} : Set P))
variable (c : Index → T f)
private def rep (a : Index) : P := Classical.choose (Ideal.Quotient.mk_surjective (c a))
private theorem rep_spec (a : Index) : q f (rep f c a) = c a :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective (c a))

/-- Coefficientwise lift of a polynomial representative in the seed chart. -/
private def coeff (a : Index) : MvPolynomial Index R := map (algebraMap ℂ R) (rep f c a)
/-- The gradient pairing of the lifted tuple on the varying equation. -/
def denominator : MvPolynomial Index R := ∑ a, coeff (R := R) f c a * pderiv a F
private def evalSeed : MvPolynomial Index R →+* T f := (q f).toRingHom.comp (map σ.toRingHom)

private theorem evalSeed_constants (p : P) :
    evalSeed σ f (map (algebraMap ℂ R) p) = q f p := by
  change q f (map σ.toRingHom (map (algebraMap ℂ R) p)) = _
  rw [map_map, show σ.toRingHom.comp (algebraMap ℂ R) = RingHom.id ℂ from
    RingHom.ext fun x => σ.commutes x, map_id]

theorem denominator_seed (hf : map σ.toRingHom F = f)
    (hc : ∑ a, c a * q f (pderiv a f) = 1) :
    evalSeed σ f (denominator F f c) = 1 := by
  unfold denominator
  rw [map_sum, ← hc]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul]
  change evalSeed σ f (map (algebraMap ℂ R) (rep f c a)) *
    q f (map σ.toRingHom (pderiv a F)) = _
  rw [evalSeed_constants, rep_spec, ← pderiv_map, hf]

abbrev Loc := Localization.Away (denominator F f c)
/-- Lift of the external test direction to the open where the pairing is invertible. -/
def liftD : Derivation R (MvPolynomial Index R) (Loc F f c) :=
  ∑ a, (algebraMap _ (Loc F f c) (map (algebraMap ℂ R) B * coeff f c a) *
     IsLocalization.Away.invSelf (denominator F f c)) •
       ((Algebra.ofId (MvPolynomial Index R) (Loc F f c)).toLinearMap.compDer (pderiv a))

omit [Algebra ℂ R] in
private theorem sum_apply {S : Type} [CommRing S] [Algebra (MvPolynomial Index R) S]
    [Algebra R S] [IsScalarTower R (MvPolynomial Index R) S]
    (ds : Index → Derivation R (MvPolynomial Index R) S) (p : MvPolynomial Index R) :
    (∑ a, ds a) p = ∑ a, ds a p := by
  simpa only [FunLike.coeAddMonoidHom_apply, Finset.sum_apply] using
    congrFun (map_sum (FunLike.coeAddMonoidHom (Derivation R (MvPolynomial Index R) S) _ _) ds Finset.univ) p

private theorem liftD_apply (p : MvPolynomial Index R) :
    liftD F f B c p = algebraMap _ (Loc F f c)
      (map (algebraMap ℂ R) B * ∑ a, coeff f c a * pderiv a p) *
      IsLocalization.Away.invSelf (denominator F f c) := by
  unfold liftD
  rw [sum_apply, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  change (_ * _) * algebraMap _ (Loc F f c) (pderiv a p) = _
  simp only [map_mul]
  ring

/-- Polynomial numerators of the localized test velocity. -/
def numerator (a : Index) : MvPolynomial Index R :=
  map (algebraMap ℂ R) B * coeff f c a

theorem liftD_coordinate (a : Index) :
    liftD F f B c (X a) = algebraMap _ (Loc F f c) (numerator (R := R) f B c a) *
      IsLocalization.Away.invSelf (denominator F f c) := by
  classical
  rw [liftD_apply]
  simp [numerator, pderiv_X, Pi.single_apply]

theorem numerator_pairing :
    ∑ a, numerator (R := R) f B c a * pderiv a F =
      map (algebraMap ℂ R) B * denominator F f c := by
  simp only [numerator, denominator, Finset.mul_sum, mul_assoc]

theorem liftD_on_F :
    liftD F f B c F = algebraMap _ (Loc F f c) (map (algebraMap ℂ R) B) := by
  rw [liftD_apply, map_mul, mul_assoc]
  change _ * (algebraMap _ _ (denominator F f c) * _) = _
  rw [IsLocalization.Away.mul_invSelf, mul_one]

variable (hf : map σ.toRingHom F = f) (hc : ∑ a, c a * q f (pderiv a f) = 1)

def evalLoc : Loc F f c →+* T f := IsLocalization.Away.lift _ <|
  show IsUnit (evalSeed σ f (denominator F f c)) by
    rw [denominator_seed σ F f c hf hc]; exact isUnit_one

private theorem evalLoc_algebraMap (p : MvPolynomial Index R) :
    evalLoc σ F f c hf hc (algebraMap _ (Loc F f c) p) = evalSeed σ f p :=
  IsLocalization.Away.lift_eq _ _ _

theorem liftD_seed (p : MvPolynomial Index R) :
    evalLoc σ F f c hf hc (liftD F f B c p) =
      ∑ a, (q f B * c a) * q f (pderiv a (map σ.toRingHom p)) := by
  have hi := congrArg (evalLoc σ F f c hf hc)
    (IsLocalization.Away.mul_invSelf (S := Loc F f c) (denominator F f c))
  rw [map_mul, evalLoc_algebraMap, denominator_seed σ F f c hf hc, one_mul, map_one] at hi
  rw [liftD_apply, map_mul, hi, mul_one, evalLoc_algebraMap, map_mul, evalSeed_constants,
    map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, ← mul_assoc]
  change (q f B * evalSeed σ f (map (algebraMap ℂ R) (rep f c a))) *
    q f (map σ.toRingHom (pderiv a p)) = _
  rw [evalSeed_constants, rep_spec, pderiv_map]


/-- Identity with the chosen seed derivation, including its action on coefficients. -/
theorem liftD_seed_derivation (p : MvPolynomial Index R) :
    evalLoc σ F f c hf hc (liftD F f B c p) =
      (∑ a, (q f B * c a) •
        ((Algebra.ofId P (T f)).toLinearMap.compDer (pderiv a))) (MvPolynomial.map σ.toRingHom p) := by
  rw [liftD_seed]
  let ds := fun a : Index => (q f B * c a) •
    ((Algebra.ofId P (T f)).toLinearMap.compDer (pderiv a))
  have hsum : (∑ a, ds a) (MvPolynomial.map σ.toRingHom p) =
      ∑ a, ds a (MvPolynomial.map σ.toRingHom p) := by
    simpa only [FunLike.coeAddMonoidHom_apply, Finset.sum_apply] using
      congrFun (map_sum (FunLike.coeAddMonoidHom (Derivation ℂ P (T f)) _ _) ds Finset.univ)
        (MvPolynomial.map σ.toRingHom p)
  exact hsum.symm

/-- The coordinate ring of the entire varying hypersurface chart. -/
abbrev Hyp (F : MvPolynomial Index R) := MvPolynomial Index R ⧸ Ideal.span ({F} : Set _)
abbrev quotientF (F : MvPolynomial Index R) := Ideal.Quotient.mk (Ideal.span ({F} : Set _))

/-- Restriction of a regular function on the whole chart to its marked fiber. -/
def hypSeed : Hyp F →+* T f := Ideal.Quotient.lift _ (evalSeed σ f) (by
  change Ideal.span {F} ≤ RingHom.ker (evalSeed σ f)
  apply Ideal.span_le.mpr
  rintro _ ⟨⟩
  change q f (map σ.toRingHom F) = 0
  rw [hf]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

include hc in
/-- Correct a lift of the chosen seed weights by a relative Bézout solution.
The resulting test derivation is defined on the entire affine hypersurface. -/
theorem exists_whole_lift (hspan : Ideal.span (Set.range (fun a => quotientF F (pderiv a F))) = ⊤) :
    ∃ D : Derivation R (MvPolynomial Index R) (Hyp F),
      D F = quotientF F (map (algebraMap ℂ R) B) ∧ ∀ p,
        hypSeed σ F f hf (D p) = (∑ a, (q f B * c a) •
          ((Algebra.ofId P (T f)).toLinearMap.compDer (pderiv a))) (map σ.toRingHom p) := by
  classical
  let π := quotientF F
  let d := fun a => π (pderiv a F)
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hspan)
  let c₀ := fun a => π (coeff (R := R) f c a)
  let w := ∑ a, c₀ a * d a
  let z := fun a => c₀ a + (1 - w) * b a
  let H := hypSeed σ F f hf
  have hπ (p) : H (π p) = evalSeed σ f p := rfl
  have hw : H w = 1 := by
    have hwπ : w = π (denominator F f c) := by simp only [w, c₀, d, denominator, map_sum, map_mul]
    rw [hwπ, hπ, denominator_seed σ F f c hf hc]
  have hz (a : Index) : H (z a) = c a := by
    simp only [z, map_add, map_sub, map_one, hw, sub_self, map_mul, zero_mul, add_zero]
    exact (evalSeed_constants σ f _).trans (rep_spec f c a)
  have hzd : ∑ a, z a * d a = 1 := by
    simp only [z, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    change w + (1 - w) * (∑ a, b a * quotientF F (pderiv a F)) = 1
    rw [hb, mul_one]; ring
  let D := ∑ a, (π (map (algebraMap ℂ R) B) * z a) •
    ((Algebra.ofId (MvPolynomial Index R) (Hyp F)).toLinearMap.compDer (pderiv a))
  have hD (p) : D p = π (map (algebraMap ℂ R) B) * ∑ a, z a * π (pderiv a p) := by
    unfold D
    rw [sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_assoc _ _ _
  refine ⟨D, ?_, ?_⟩
  · rw [hD]; change _ * (∑ a, z a * d a) = _
    rw [hzd, mul_one]
  · intro p
    rw [hD, map_mul, hπ, evalSeed_constants, map_sum, Finset.mul_sum]
    refine Eq.trans ?_ ((liftD_seed σ F f B c hf hc p).symm.trans
      (liftD_seed_derivation σ F f B c hf hc p))
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, hz, hπ, ← mul_assoc]
    change _ * q f (map σ.toRingHom (pderiv a p)) = _
    rw [← pderiv_map]

end RelativeLift

namespace RelativeLift
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (σ : R →ₐ[ℂ] ℂ) (s : R) (hs : σ s = 1)

include hs in
private theorem seed_unit : IsUnit (σ.toRingHom s) := by
  rw [show σ.toRingHom s = 1 from hs]
  exact isUnit_one

def localSeed : Localization.Away s →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom s (f := σ) (seed_unit σ s hs)

open MvPolynomial
variable {ι : Type}
theorem localSeed_equation (F : MvPolynomial ι R) :
    MvPolynomial.map (localSeed σ s hs).toRingHom
      (MvPolynomial.map (algebraMap R (Localization.Away s)) F) = MvPolynomial.map σ.toRingHom F := by
  rw [MvPolynomial.map_map]
  exact congrArg (fun (g : R →+* ℂ) => MvPolynomial.map g F)
    (IsLocalization.Away.lift_comp (S := Localization.Away s) s (seed_unit σ s hs))
end RelativeLift

namespace RelativeTaylor

open MvPolynomial
open RelativeLift (Loc liftD liftD_on_F evalLoc liftD_seed_derivation)
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (F : MvPolynomial Index R) (f B : RelativeLift.P) (c : Index → RelativeLift.T f)

abbrev equationIdeal : Ideal (Loc F f c) :=
  Ideal.span {algebraMap _ (Loc F f c) F}
abbrev ClosedChart := Loc F f c ⧸ equationIdeal F f c
abbrev quotientMap := Ideal.Quotient.mk (equationIdeal F f c)
abbrev basePoint : MvPolynomial Index R →+* ClosedChart F f c := (quotientMap F f c).comp (algebraMap _ (Loc F f c))

def basePointAlg : MvPolynomial Index R →ₐ[R] ClosedChart F f c where
  toRingHom := basePoint F f c
  commutes' _ := rfl

@[simp] theorem basePointAlg_apply (p : MvPolynomial Index R) :
    basePointAlg F f c p = basePoint F f c p := rfl

theorem basePoint_equation : basePoint F f c F = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The actual map to dual numbers over the principal open of the varying hypersurface. -/
def chartTaylor : MvPolynomial Index R →ₐ[R] TrivSqZeroExt (ClosedChart F f c) (ClosedChart F f c) where
  toFun p := (basePoint F f c p, quotientMap F f c (liftD F f B c p))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change quotientMap F f c (liftD F f B c (p+q)) = quotientMap F f c _ + quotientMap F f c _
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change quotientMap F f c (liftD F f B c (p*q)) = _ * _ + _ * _
      rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
      change quotientMap F f c (algebraMap _ _ p * liftD F f B c q +
        algebraMap _ _ q * liftD F f B c p) = _
      simp [mul_comm, basePoint]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · rfl
    · change quotientMap F f c (liftD F f B c (algebraMap _ _ r)) = 0
      rw [Derivation.map_algebraMap, map_zero]

theorem chartTaylor_equation :
    chartTaylor F f B c F =
      (TrivSqZeroExt.inr 1 : TrivSqZeroExt (ClosedChart F f c) _) *
        chartTaylor F f B c (map (algebraMap ℂ R) B) := by
  apply TrivSqZeroExt.ext
  · change quotientMap F f c (algebraMap _ (Loc F f c) F) = 0 * _
    rw [zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  · change quotientMap F f c (liftD F f B c F) = 0 * _ + 1 * _
    rw [liftD_on_F, zero_mul, one_mul, zero_add]
    rfl

/-- The lifted Bézout numerator divided by the gradient pairing, on the varying hypersurface. -/
def closedWeight (a : Index) : ClosedChart F f c :=
  quotientMap F f c (liftD F f 1 c (X a))

theorem closedWeight_eq (a : Index) :
    closedWeight F f c a =
      basePoint F f c (RelativeLift.numerator (R := R) f 1 c a) *
        quotientMap F f c (IsLocalization.Away.invSelf (RelativeLift.denominator F f c)) := by
  rw [closedWeight, RelativeLift.liftD_coordinate, map_mul]
  rfl

theorem closedWeight_pairing :
    ∑ a, closedWeight F f c a * basePoint F f c (pderiv a F) = 1 := by
  let π := basePoint F f c
  let u := quotientMap F f c (IsLocalization.Away.invSelf (RelativeLift.denominator F f c))
  have hu : π (RelativeLift.denominator F f c) * u = 1 := by
    exact ((map_mul (quotientMap F f c) _ _).symm.trans
      (congrArg (quotientMap F f c) (IsLocalization.Away.mul_invSelf (S := Loc F f c)
        (RelativeLift.denominator F f c)))).trans (map_one _)
  calc
    _ = (∑ a, π (RelativeLift.numerator (R := R) f 1 c a * pderiv a F)) * u := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [closedWeight_eq, map_mul]
      exact mul_right_comm _ _ _
    _ = π (RelativeLift.denominator F f c) * u := by
      rw [← map_sum, RelativeLift.numerator_pairing, map_one, one_mul]
    _ = 1 := hu

variable (σ : R →ₐ[ℂ] ℂ) (hf : map σ.toRingHom F = f)
  (hc : ∑ a, c a * RelativeLift.q f (pderiv a f) = 1)

/-- Specialization of the localized hypersurface chart to the marked fiber. -/
def evalClosed : ClosedChart F f c →+* RelativeLift.T f :=
  Ideal.Quotient.lift _ (evalLoc σ F f c hf hc) (by
    change equationIdeal F f c ≤ RingHom.ker (evalLoc σ F f c hf hc)
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change evalLoc σ F f c hf hc (algebraMap _ (Loc F f c) F) = 0
    rw [evalLoc, IsLocalization.Away.lift_eq]
    change RelativeLift.q f (map σ.toRingHom F) = 0
    rw [hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

theorem chartTaylor_seed_fst (p : MvPolynomial Index R) :
    evalClosed F f c σ hf hc (chartTaylor F f B c p).fst = RelativeLift.q f (map σ.toRingHom p) := by
  change evalLoc σ F f c hf hc (algebraMap _ (Loc F f c) p) = _
  exact IsLocalization.Away.lift_eq _ _ _

theorem chartTaylor_seed_snd (p : MvPolynomial Index R) :
    evalClosed F f c σ hf hc (chartTaylor F f B c p).snd =
      (∑ a, (RelativeLift.q f B * c a) • ((Algebra.ofId RelativeLift.P (RelativeLift.T f)).toLinearMap.compDer (pderiv a)))
        (map σ.toRingHom p) :=
  liftD_seed_derivation σ F f B c hf hc p

theorem evalClosed_basePoint (p : MvPolynomial Index R) :
    evalClosed F f c σ hf hc (basePoint F f c p) = RelativeLift.q f (map σ.toRingHom p) :=
  chartTaylor_seed_fst F f 1 c σ hf hc p

theorem closedWeight_seed (a : Index) : evalClosed F f c σ hf hc (closedWeight F f c a) = c a := by
  classical
  change evalLoc σ F f c hf hc (liftD F f 1 c (X a)) = _
  rw [RelativeLift.liftD_seed]
  simp [pderiv_X, Pi.single_apply, apply_ite]

end RelativeTaylor

namespace MarkedSpread

open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceChartSeedFiber CycleQ2IncidenceSeedFiber

/-- The varying sextic equation on the original shifted incidence chart. -/
abbrev familyEquation (i : Fin 4) : ChartPolynomial ParameterAlgebra :=
  dehomogenizedEquations incidencePoint i 0

theorem equation_seed (i : Fin 4) :
    MvPolynomial.map seedAlgHom.toRingHom (familyEquation i) = seedF i :=
  dehomogenizedEquations_seed i 0

/-- This principal open uses the same Bézout coefficients that define
the native lift on the marked chart. It contains the entire seed chart. -/
def denominator (i : Fin 4) : ChartPolynomial ParameterAlgebra :=
  RelativeLift.denominator (familyEquation i) (seedF i) (bezout i).choose

theorem denominator_seed (i : Fin 4) :
    q i (MvPolynomial.map seedMap (denominator i)) = 1 :=
  RelativeLift.denominator_seed seedAlgHom (familyEquation i) (seedF i)
    (bezout i).choose (equation_seed i) (bezout i).choose_spec

/-- Relative chart lift of the independent test deformation. -/
def testLift (i : Fin 4) :
    Derivation ParameterAlgebra (ChartPolynomial ParameterAlgebra) (Localization.Away (denominator i)) :=
  RelativeLift.liftD (familyEquation i) (seedF i) (test i) (bezout i).choose

/-- The chosen marked Bézout weights used in the canonical chart lift. -/
abbrev seedWeights (i : Fin 4) := (bezout i).choose

theorem seedWeights_identity (i : Fin 4) :
    ∑ a, seedWeights i a * q i (pderiv a (seedF i)) = 1 := (bezout i).choose_spec

/-- Ambient polynomial numerators for all four coordinates of the chart lift. -/
abbrev velocityNumerator (i : Fin 4) :=
  RelativeLift.numerator (R := ParameterAlgebra) (seedF i) (test i) (seedWeights i)

theorem testLift_equation (i : Fin 4) :
    testLift i (familyEquation i) =
      algebraMap _ (Localization.Away (denominator i))
        (MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test i)) :=
  RelativeLift.liftD_on_F (familyEquation i) (seedF i) (test i) (bezout i).choose

def seedRestriction (i : Fin 4) : Localization.Away (denominator i) →+* T i :=
  RelativeLift.evalLoc seedAlgHom (familyEquation i) (seedF i) (bezout i).choose
    (equation_seed i) (bezout i).choose_spec

/-- Specializing the relative test lift recovers the actual fixed-chart
derivation on every polynomial, including all four coordinates of its jet. -/
theorem testLift_seed (i : Fin 4) (p : ChartPolynomial ParameterAlgebra) :
    seedRestriction i (testLift i p) = chartDerivative i (MvPolynomial.map seedMap p) :=
  RelativeLift.liftD_seed_derivation seedAlgHom (familyEquation i) (seedF i) (test i)
    (bezout i).choose (equation_seed i) (bezout i).choose_spec p

/-- The infinitesimal coordinate of the original canonical test point is the
specialization of the same coordinate on the varying chart. -/
theorem testLift_seed_coordinate (i : Fin 4) (a : Index) :
    seedRestriction i (testLift i (X a)) = ((canonical i (AlgHom.id ℂ (T i))).x a).snd := by
  rw [testLift_seed, MvPolynomial.map_X]
  rfl

/-- Coordinate ring of the varying hypersurface restricted to the marked principal open. -/
abbrev FamilyChart (i : Fin 4) :=
  RelativeTaylor.ClosedChart (familyEquation i) (seedF i) (bezout i).choose

/-- The first-order point of the varying hypersurface on the marked principal open. -/
abbrev familyTaylor (i : Fin 4) :=
  RelativeTaylor.chartTaylor (familyEquation i) (seedF i) (test i) (bezout i).choose

theorem familyTaylor_equation (i : Fin 4) :
    familyTaylor i (familyEquation i) =
      TrivSqZeroExt.inr 1 * familyTaylor i (MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (test i)) :=
  RelativeTaylor.chartTaylor_equation _ _ _ _

abbrev closedSeedMap (i : Fin 4) :=
  RelativeTaylor.evalClosed (familyEquation i) (seedF i) (bezout i).choose seedAlgHom
    (equation_seed i) (bezout i).choose_spec

abbrev familyBasePoint (i : Fin 4) : ChartPolynomial ParameterAlgebra →+* FamilyChart i :=
  RelativeTaylor.basePoint (familyEquation i) (seedF i) (seedWeights i)

abbrev familyBasePointAlg (i : Fin 4) : ChartPolynomial ParameterAlgebra →ₐ[ParameterAlgebra] FamilyChart i :=
  RelativeTaylor.basePointAlg (familyEquation i) (seedF i) (seedWeights i)

@[simp] theorem familyBasePointAlg_apply (i : Fin 4) (p : ChartPolynomial ParameterAlgebra) :
    familyBasePointAlg i p = familyBasePoint i p := rfl

theorem familyBasePoint_equation (i : Fin 4) : familyBasePoint i (familyEquation i) = 0 :=
  RelativeTaylor.basePoint_equation (familyEquation i) (seedF i) (seedWeights i)

/-- The four normalized weights on the actual marked hypersurface chart. -/
abbrev familyWeight (i : Fin 4) : Index → FamilyChart i :=
  RelativeTaylor.closedWeight (familyEquation i) (seedF i) (seedWeights i)

theorem familyWeight_pairing (i : Fin 4) :
    ∑ a, familyWeight i a * familyBasePoint i (pderiv a (familyEquation i)) = 1 :=
  RelativeTaylor.closedWeight_pairing (familyEquation i) (seedF i) (seedWeights i)

theorem closedSeedMap_basePoint (i : Fin 4) (p : ChartPolynomial ParameterAlgebra) :
    closedSeedMap i (familyBasePoint i p) = q i (MvPolynomial.map seedMap p) :=
  RelativeTaylor.evalClosed_basePoint (familyEquation i) (seedF i) (seedWeights i) seedAlgHom
    (equation_seed i) (seedWeights_identity i) p

theorem familyWeight_seed (i : Fin 4) (a : Index) :
    closedSeedMap i (familyWeight i a) = seedWeights i a :=
  RelativeTaylor.closedWeight_seed (familyEquation i) (seedF i) (seedWeights i) seedAlgHom
    (equation_seed i) (seedWeights_identity i) a

/-- Both coordinates of the relative first-order point specialize to the
coordinates of the canonical marked lift. -/
theorem familyTaylor_seed_coordinate (i : Fin 4) (a : Index) :
    ((closedSeedMap i (familyTaylor i (X a)).fst, closedSeedMap i (familyTaylor i (X a)).snd) :
      Jet (T i)) = (canonical i (AlgHom.id ℂ (T i))).x a := by
  apply TrivSqZeroExt.ext
  · change closedSeedMap i (familyTaylor i (X a)).fst = q i (X a)
    calc
      _ = q i (MvPolynomial.map seedMap (X a)) :=
        RelativeTaylor.chartTaylor_seed_fst (familyEquation i) (seedF i) (test i)
          (bezout i).choose seedAlgHom (equation_seed i) (bezout i).choose_spec (X a)
      _ = _ := by rw [MvPolynomial.map_X]
  · exact testLift_seed_coordinate i a

open CycleQ2IncidenceEquations CycleQ2IncidenceNormalForm CycleQ2IncidenceImageLine CycleQ2MarkedGradientOpen

/-- One seed-containing principal open of the actual étale coefficient base
makes the four partials of the varying sextic generate on every whole chart. -/
theorem exists_whole_chart_gradient_open :
    ∃ s : ParameterAlgebra, seedAlgHom s = 1 ∧
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (φ : ParameterAlgebra →+* S), IsUnit (φ s) → ∀ i : Fin 4,
        let f := MvPolynomial.map φ (familyEquation i)
        let J := Ideal.span ({f} : Set (ChartPolynomial S))
        Ideal.span (Set.range (fun a => Ideal.Quotient.mk J (pderiv a f))) = ⊤ := by
  have hg : HG (pointEquationF incidencePoint) (6,0) := by
    rw [pointEquationF, pointMap_familyF]
    exact fullInvariantPolynomial_homogeneous _ _
  obtain ⟨s,n,hs,hopen⟩ := exists_coordinate_power_open seedAlgHom _ hg
    CycleQ2EtaleIncidenceCurve.seed_sextic
  refine ⟨s,hs,?_⟩
  intro S _ _ φ hu i
  dsimp only [familyEquation, dehomogenizedEquations, Matrix.cons_val_zero]
  rw [map_dehomogenize]
  exact chart_span_of_coordinate_power _
    (homogeneous_of_character (CycleQ2HomogeneousIdealArithmetic.homogeneous_map φ hg))
    i n (hopen S φ hu i)

/-- On one marked coefficient localization, the native test derivation extends
on each entire shifted chart and restricts to the chosen seed lift on all polynomials. -/
theorem exists_whole_chart_test_lift :
    ∃ (s : ParameterAlgebra) (hs : seedAlgHom s = 1), ∀ i : Fin 4,
      let A := Localization.Away s
      let σ := RelativeLift.localSeed seedAlgHom s hs
      let F := map (algebraMap ParameterAlgebra A) (familyEquation i)
      ∃ (hf : map σ.toRingHom F = seedF i) (D : Derivation A (MvPolynomial Index A) (RelativeLift.Hyp F)),
        D F = RelativeLift.quotientF F (map (algebraMap ℂ A) (test i)) ∧ ∀ p,
          RelativeLift.hypSeed σ F (seedF i) hf (D p) = chartDerivative i (map σ.toRingHom p) := by
  obtain ⟨s,hs,hopen⟩ := exists_whole_chart_gradient_open
  refine ⟨s,hs,?_⟩
  intro i
  let A := Localization.Away s
  let σ := RelativeLift.localSeed seedAlgHom s hs
  let F := map (algebraMap ParameterAlgebra A) (familyEquation i)
  have hf : map σ.toRingHom F = seedF i :=
    (RelativeLift.localSeed_equation seedAlgHom s hs _).trans (equation_seed i)
  refine ⟨hf, ?_⟩
  exact RelativeLift.exists_whole_lift σ F (seedF i) (test i) (bezout i).choose hf (bezout i).choose_spec
    (hopen A (algebraMap ParameterAlgebra A) (IsLocalization.Away.algebraMap_isUnit s) i)

end MarkedSpread

end CycleQ2LiteralThreefoldChartLift
end

#print axioms CycleQ2LiteralThreefoldChartLift.chartDerivative_on_F
#print axioms CycleQ2LiteralThreefoldChartLift.canonical
#print axioms CycleQ2LiteralThreefoldChartLift.change

#print axioms CycleQ2LiteralThreefoldChartLift.MarkedSpread.testLift_seed

#print axioms CycleQ2LiteralThreefoldChartLift.MarkedSpread.exists_whole_chart_gradient_open

#print axioms CycleQ2LiteralThreefoldChartLift.MarkedSpread.exists_whole_chart_test_lift
