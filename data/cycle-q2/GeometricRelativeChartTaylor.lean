import Proposal.GeometricSurfaceBindings
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Local lifts of a varying hypersurface equation and their first-order coordinates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralThreefoldChartLift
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
open RelativeLift (Index Loc liftD liftD_on_F evalLoc liftD_seed_derivation)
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

end CycleQ2LiteralThreefoldChartLift
