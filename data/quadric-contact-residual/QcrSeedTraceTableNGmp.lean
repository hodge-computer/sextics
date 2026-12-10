import Proposal.QcrSeedTraceTableNAlg

/-!
# Univariate quotient models for the scalar numerator checks

The quotient bridge uses the actual affine seed algebra specialized at a scalar.
It does not require squarefreeness of the univariate modulus.
The architecture and packed arithmetic layout are due to Astra's Table N blueprint.
The scalar packet interpreter and its binding to these sources remain to be supplied.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceTableNGmp

open QcrSeedSpecialization QcrSeedTraceKernelCert QcrSeedTraceKernelCert.Model
open QcrSeedTraceBinding QcrSeedTraceFinal QcrSeedTraceTheorem QcrSeedRegularPair
open QcrTraceFormInstance
open scoped BigOperators Matrix TensorProduct

abbrev K := SeedField
abbrev P := QcrSeedTraceST.P
abbrev V := Fin 80 → K

/-- Abstract data to be certified by a scalar packet. -/
structure QuotientModel (c : K) where
  modulus : Polynomial K
  generator : Fin 4 → Polynomial K
  monic : modulus.Monic
  degree : modulus.natDegree = 80
  last_generator : generator 3 = Polynomial.X
  relations : ∀ j : Fin 6,
    MvPolynomial.aeval
      (![algebraMap K (AdjoinRoot modulus) c, 1,
        AdjoinRoot.mk modulus (generator 0), AdjoinRoot.mk modulus (generator 1),
        AdjoinRoot.mk modulus (generator 2), AdjoinRoot.mk modulus (generator 3)])
      (shiftedGenerators j) = 0

namespace QuotientModel

variable {c : K} (m : QuotientModel c)

def quotientMap : P →ₐ[K] AdjoinRoot m.modulus :=
  MvPolynomial.aeval
    ![algebraMap K (AdjoinRoot m.modulus) c, 1,
      AdjoinRoot.mk m.modulus (m.generator 0), AdjoinRoot.mk m.modulus (m.generator 1),
      AdjoinRoot.mk m.modulus (m.generator 2), AdjoinRoot.mk m.modulus (m.generator 3)]

theorem modulus_monic : m.modulus.Monic := m.monic

theorem modulus_degree : m.modulus.natDegree = 80 := m.degree

theorem quotientMap_X5 :
    m.quotientMap (MvPolynomial.X 5) = AdjoinRoot.root m.modulus := by
  simp only [quotientMap, MvPolynomial.aeval_X, m.last_generator]
  rfl

theorem quotientMap_generators (j : Fin 6) :
    m.quotientMap (shiftedGenerators j) = 0 := m.relations j

def curveMap : QcrSeedTraceST.SeedCurve →ₐ[K] AdjoinRoot m.modulus :=
  (Ideal.Quotient.liftₐ _ m.quotientMap (by
    intro p hp
    have hle : Ideal.span (Set.range shiftedGenerators) ≤
        RingHom.ker m.quotientMap.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact m.quotientMap_generators j
    exact hle hp)).comp shiftedQuotientEquiv.symm.toAlgHom

theorem curveMap_polynomial (p : P) :
    m.curveMap (QcrSeedTraceST.curveMap p) =
      m.quotientMap (QcrSeedTraceCert.shiftAlg p) := rfl

theorem curveMap_ell1 : m.curveMap seedEll1 = 1 := by
  rw [seedEll1, curveMap_polynomial]
  have he : QcrSeedTraceCert.shiftAlg (QcrSeedTrace.ell1 : P) = MvPolynomial.X 1 := by
    simp [QcrSeedTraceCert.shiftAlg, QcrSeedTrace.ell1]
    ring
  rw [he]
  simp [quotientMap]

def affineMap : SeedCurveAffine0 →+* AdjoinRoot m.modulus :=
  Ideal.Quotient.lift seedAffineIdeal m.curveMap.toRingHom (by
    intro p hp
    have hle : seedAffineIdeal ≤ RingHom.ker m.curveMap.toRingHom := by
      rw [seedAffineIdeal_eq, Ideal.span_le]
      rintro _ ⟨⟩
      change m.curveMap (seedEll1 - 1) = 0
      rw [map_sub, map_one, curveMap_ell1, sub_self]
    exact hle hp)

theorem affineMap_polynomial (p : P) :
    m.affineMap (seedAffineMap (QcrSeedTraceST.curveMap p)) =
      m.quotientMap (QcrSeedTraceCert.shiftAlg p) := rfl

theorem affineMap_C (a : K) :
    m.affineMap (algebraMap Poly SeedCurveAffine0 (Polynomial.C a)) =
      algebraMap K (AdjoinRoot m.modulus) a := by
  rw [seedAffine_algebraMap_C, affineMap_polynomial]
  exact (congrArg m.quotientMap (QcrSeedTraceCert.shiftAlg.commutes a)).trans
    (m.quotientMap.commutes a)

theorem affineMap_X :
    m.affineMap (algebraMap Poly SeedCurveAffine0 Polynomial.X) =
      algebraMap K (AdjoinRoot m.modulus) c := by
  rw [seedAffine_algebraMap_X, seedEll0, affineMap_polynomial]
  have he : QcrSeedTraceCert.shiftAlg (QcrSeedTrace.ell0 : P) = MvPolynomial.X 0 := by
    simp [QcrSeedTraceCert.shiftAlg, QcrSeedTrace.ell0]
    ring
  rw [he]
  simp [quotientMap]

end QuotientModel

/-- A separate scalar type keeps specialization away from the function field. -/
def FiberField (_c : K) := K

instance (c : K) : Field (FiberField c) := inferInstanceAs (Field K)

instance (c : K) : Algebra Poly (FiberField c) :=
  (Polynomial.evalRingHom c).toAlgebra

def Fiber (c : K) := FiberField c ⊗[Poly] SeedCurveAffine0

instance (c : K) : CommRing (Fiber c) :=
  inferInstanceAs (CommRing (FiberField c ⊗[Poly] SeedCurveAffine0))

instance (c : K) : Algebra (FiberField c) (Fiber c) :=
  inferInstanceAs (Algebra (FiberField c) (FiberField c ⊗[Poly] SeedCurveAffine0))

def fiberBasis (c : K) : Module.Basis (Fin 80) (FiberField c) (Fiber c) :=
  seedAffineBasis80.baseChange (FiberField c)

instance (c : K) : Module.Finite (FiberField c) (Fiber c) :=
  Module.Finite.of_basis (fiberBasis c)

theorem fiber_finrank (c : K) : Module.finrank (FiberField c) (Fiber c) = 80 := by
  rw [Module.finrank_eq_card_basis (fiberBasis c), Fintype.card_fin]

def fiberInclude (c : K) (x : SeedCurveAffine0) : Fiber c := 1 ⊗ₜ[Poly] x

def fiberRepresentation (c : K) :
    Fiber c →ₐ[FiberField c] Matrix (Fin 80) (Fin 80) (FiberField c) :=
  AlgHom.liftEquiv Poly (FiberField c) SeedCurveAffine0
    (Matrix (Fin 80) (Fin 80) (FiberField c))
    (((Algebra.ofId Poly (FiberField c)).mapMatrix).comp
      QcrSeedTraceSealed28.affineAlgRepresentation)

theorem fiberRepresentation_include (c : K) (x : SeedCurveAffine0) :
    fiberRepresentation c (fiberInclude c x) =
      (Polynomial.evalRingHom c).mapMatrix (affineRepresentation x) := by
  have h := AlgHom.liftEquiv_tmul
    (((Algebra.ofId Poly (FiberField c)).mapMatrix).comp
      QcrSeedTraceSealed28.affineAlgRepresentation) (1 : FiberField c) x
  exact h.trans (one_smul (FiberField c) _)

def fiberCoordinates (c : K) : Fiber c →ₗ[FiberField c] (Fin 80 → FiberField c) where
  toFun x := fiberRepresentation c x *ᵥ Pi.single 79 1
  map_add' x y := by rw [map_add, Matrix.add_mulVec]
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, Matrix.smul_mulVec]

theorem fiberCoordinates_basis (c : K) (i : Fin 80) :
    fiberCoordinates c (fiberInclude c (QcrSeedTraceSealed28.basisElem i)) =
      Pi.single i 1 := by
  change fiberRepresentation c (fiberInclude c _) *ᵥ _ = _
  rw [fiberRepresentation_include]
  have h := congrArg (QcrSeedTraceTableNEval.evaluateVector c)
    (QcrSeedTraceSealed28.affine_basis i)
  have hu (j : Fin 80) :
      QcrSeedTraceTableNEval.evaluateVector c (Pi.single j (1 : Poly)) =
        Pi.single j 1 := by
    funext r
    simp only [QcrSeedTraceTableNEval.evaluateVector, Pi.single_apply, apply_ite,
      Polynomial.eval_one, Polynomial.eval_zero]
    split_ifs <;> rfl
  rw [QcrSeedTraceTableNEval.evaluateVector_mulVec, hu, hu] at h
  exact h

theorem fiberCoordinates_bijective (c : K) :
    Function.Bijective (fiberCoordinates c) := by
  apply OrzechProperty.bijective_of_surjective_of_finrank_le
    (fiberCoordinates c)
  · intro v
    refine ⟨∑ i, v i • fiberInclude c (QcrSeedTraceSealed28.basisElem i), ?_⟩
    simp only [map_sum, map_smul, fiberCoordinates_basis]
    funext r
    simp [Pi.single_apply]
  · rw [fiber_finrank, Module.finrank_pi, Fintype.card_fin]

/-- The root algebra carries the same polynomial specialization as the fiber. -/
def FiberRoot (_c : K) (f : Polynomial K) := AdjoinRoot f

instance (c : K) (f : Polynomial K) : CommRing (FiberRoot c f) :=
  inferInstanceAs (CommRing (AdjoinRoot f))

instance (c : K) (f : Polynomial K) : Algebra (FiberField c) (FiberRoot c f) :=
  inferInstanceAs (Algebra K (AdjoinRoot f))

instance (c : K) (f : Polynomial K) : Algebra Poly (FiberRoot c f) :=
  ((algebraMap K (AdjoinRoot f)).comp (Polynomial.evalRingHom c)).toAlgebra

instance (c : K) (f : Polynomial K) :
    IsScalarTower Poly (FiberField c) (FiberRoot c f) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

namespace QuotientModel

variable {c : K} (m : QuotientModel c)

theorem affineMap_parameter (p : Poly) :
    m.affineMap (algebraMap Poly SeedCurveAffine0 p) =
      algebraMap Poly (FiberRoot c m.modulus) p := by
  have he : m.affineMap.comp (algebraMap Poly SeedCurveAffine0) =
      algebraMap Poly (FiberRoot c m.modulus) := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa only [RingHom.comp_apply, algebraMap, Polynomial.coe_evalRingHom,
        Polynomial.eval_C] using m.affineMap_C a
    · simpa only [RingHom.comp_apply, algebraMap, Polynomial.coe_evalRingHom,
        Polynomial.eval_X] using m.affineMap_X
  exact RingHom.congr_fun he p

def affineAlgMap : SeedCurveAffine0 →ₐ[Poly] FiberRoot c m.modulus where
  toRingHom := m.affineMap
  commutes' := m.affineMap_parameter

def fiberMap : Fiber c →ₐ[FiberField c] FiberRoot c m.modulus :=
  AlgHom.liftEquiv Poly (FiberField c) SeedCurveAffine0 (FiberRoot c m.modulus)
    m.affineAlgMap

theorem fiberMap_include (x : SeedCurveAffine0) :
    m.fiberMap (fiberInclude c x) = m.affineMap x := by
  exact (AlgHom.liftEquiv_tmul m.affineAlgMap (1 : FiberField c) x).trans
    (one_smul (FiberField c) (m.affineAlgMap x))

theorem affineMap_surjective : Function.Surjective m.affineMap := by
  intro z
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective z
  let coeff : K →+* SeedCurveAffine0 :=
    (seedAffineMap.comp QcrSeedTraceST.curveMap.toRingHom).comp MvPolynomial.C
  let root := seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.X 5))
  refine ⟨p.eval₂ coeff root, ?_⟩
  rw [Polynomial.hom_eval₂]
  have hc : m.affineMap.comp coeff = algebraMap K (AdjoinRoot m.modulus) := by
    ext a
    change m.affineMap (seedAffineMap (QcrSeedTraceST.curveMap (MvPolynomial.C a))) = _
    rw [← seedAffine_algebraMap_C, affineMap_C]
  rw [hc]
  have hr : m.affineMap root = AdjoinRoot.root m.modulus := by
    rw [affineMap_polynomial]
    have he : QcrSeedTraceCert.shiftAlg (MvPolynomial.X 5 : P) = MvPolynomial.X 5 := by
      simp [QcrSeedTraceCert.shiftAlg]
    rw [he, quotientMap_X5]
  rw [hr]
  change Polynomial.aeval (AdjoinRoot.root m.modulus) p = z
  rw [AdjoinRoot.aeval_eq]
  exact hp

theorem fiberMap_bijective : Function.Bijective m.fiberMap := by
  let : Module.Finite (FiberField c) (FiberRoot c m.modulus) :=
    m.monic.finite_adjoinRoot
  apply OrzechProperty.bijective_of_surjective_of_finrank_le m.fiberMap.toLinearMap
  · intro z
    obtain ⟨x, hx⟩ := m.affineMap_surjective z
    exact ⟨fiberInclude c x, (m.fiberMap_include x).trans hx⟩
  · rw [fiber_finrank]
    change 80 ≤ Module.finrank K (AdjoinRoot m.modulus)
    rw [(AdjoinRoot.powerBasis m.monic.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, m.degree]

def imageVector (v : V) : AdjoinRoot m.modulus :=
  ∑ r : Fin 80, v r • m.quotientMap (basisPolynomial r)

private def reconstructFiber (c : K) (v : Fin 80 → FiberField c) : Fiber c :=
  ∑ r : Fin 80, v r •
    fiberInclude c (QcrSeedTraceSealed28.basisElem r)

private theorem reconstructFiber_coordinates (v : Fin 80 → FiberField c) :
    fiberCoordinates c (reconstructFiber c v) = v := by
  simp only [reconstructFiber, map_sum, map_smul, fiberCoordinates_basis]
  funext r
  simp [Pi.single_apply]

private theorem shift_unshift (p : P) :
    QcrSeedTraceCert.shiftAlg (QcrSeedTraceCert.unshiftAlg p) = p := by
  have h : QcrSeedTraceCert.shiftAlg.comp QcrSeedTraceCert.unshiftAlg = AlgHom.id K P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [QcrSeedTraceCert.unshiftAlg, QcrSeedTraceCert.shiftAlg] <;> ring
  exact AlgHom.congr_fun h p

private theorem fiberMap_basis (r : Fin 80) :
    m.fiberMap (fiberInclude c (QcrSeedTraceSealed28.basisElem r)) =
      m.quotientMap (basisPolynomial r) := by
  rw [fiberMap_include]
  change m.affineMap (seedAffineMap
    (QcrSeedTraceST.curveMap (QcrSeedTraceCert.unshiftAlg (basisPolynomial r)))) = _
  rw [affineMap_polynomial, shift_unshift]

private theorem imageVector_eq (v : V) :
    m.imageVector v = m.fiberMap (reconstructFiber c v) := by
  unfold reconstructFiber
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hs := map_smul (M := FiberField c) m.fiberMap (v r)
    (fiberInclude c (QcrSeedTraceSealed28.basisElem r))
  rw [fiberMap_basis] at hs
  exact hs.symm

theorem imageVector_injective : Function.Injective m.imageVector := by
  intro v w h
  rw [imageVector_eq, imageVector_eq] at h
  have he := congrArg (fiberCoordinates c) (m.fiberMap_bijective.1 h)
  have hvw := (reconstructFiber_coordinates (c := c) v).symm.trans
    (he.trans (reconstructFiber_coordinates (c := c) w))
  unfold FiberField at hvw
  exact hvw

private theorem fiberCoordinates_polynomial (p : P) :
    fiberCoordinates c (fiberInclude c (seedAffineMap
      (QcrSeedTraceST.curveMap (QcrSeedTraceCert.unshiftAlg p)))) =
      QcrSeedTraceTableNEval.evaluateVector c (rhoShift p *ᵥ Pi.single 79 1) := by
  change fiberRepresentation c (fiberInclude c _) *ᵥ _ = _
  rw [fiberRepresentation_include]
  change (Polynomial.evalRingHom c).mapMatrix
    (rhoShift (QcrSeedTraceCert.shiftAlg (QcrSeedTraceCert.unshiftAlg p))) *ᵥ _ = _
  rw [shift_unshift, QcrSeedTraceTableNEval.evaluateVector_mulVec]
  congr 1
  funext r
  simp only [QcrSeedTraceTableNEval.evaluateVector, Pi.single_apply, apply_ite,
    Polynomial.eval_one, Polynomial.eval_zero]
  split_ifs <;> rfl

theorem imageVector_polynomial (p : P) :
    m.imageVector
      (QcrSeedTraceTableNEval.evaluateVector c (rhoShift p *ᵥ Pi.single 79 1)) =
      m.quotientMap p := by
  rw [imageVector_eq]
  have he : reconstructFiber c
      (QcrSeedTraceTableNEval.evaluateVector c (rhoShift p *ᵥ Pi.single 79 1)) =
      fiberInclude c (seedAffineMap
        (QcrSeedTraceST.curveMap (QcrSeedTraceCert.unshiftAlg p))) := by
    apply (fiberCoordinates_bijective c).1
    exact (reconstructFiber_coordinates (c := c) _).trans
      (fiberCoordinates_polynomial (c := c) p).symm
  rw [he, fiberMap_include, affineMap_polynomial, shift_unshift]

/-- A quotient comparison closes a scalar evaluation once the model is certified. -/
theorem scalar_comparison_of_quotient
    (h : m.imageVector
      (QcrSeedTraceTableNEval.evaluateVector c (vector QcrSeedTraceKernelData.numerator)) =
        m.quotientMap (QcrSeedTraceCert.shiftAlg QcrSeedTraceTableN.numeratorPolynomial)) :
    QcrSeedTraceTableNEval.evaluateVector c (vector QcrSeedTraceKernelData.numerator) =
      QcrSeedTraceTableNEval.numeratorAt c := by
  rw [← QcrSeedTraceTableNEval.numeratorAt_spec]
  apply m.imageVector_injective
  exact h.trans (m.imageVector_polynomial
    (QcrSeedTraceCert.shiftAlg QcrSeedTraceTableN.numeratorPolynomial)).symm

end QuotientModel

open BinaryPacked

/-- Multiplication preserves both the zero clauses and the shifted degree bound. -/
theorem graded_mulVec
    (d : Fin 80 → Nat) (D E : Nat)
    (M : Matrix (Fin 80) (Fin 80) Poly) (v : Fin 80 → Poly)
    (hM : GradedMatrix d D M) (hv : GradedVector d E v) :
    GradedVector d (D + E) (M *ᵥ v) := by
  intro r
  constructor
  · intro hr
    change ∑ a : Fin 80, M r a * v a = 0
    apply Finset.sum_eq_zero
    intro a _
    by_cases hm : d a + D < d r
    · rw [(hM r a).1 hm, zero_mul]
    · rw [(hv a).1 (by omega), mul_zero]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro a _
    by_cases hm : d a + D < d r
    · simp only [(hM r a).1 hm, zero_mul, Polynomial.natDegree_zero, Nat.zero_le]
    by_cases he : E < d a
    · simp only [(hv a).1 he, mul_zero, Polynomial.natDegree_zero, Nat.zero_le]
    · exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (hM r a).2 (hv a).2).trans (by omega))

theorem graded_mono {d : Fin 80 → Nat} {D E : Nat} {v : Fin 80 → Poly}
    (hv : GradedVector d D v) (hDE : D ≤ E) : GradedVector d E v := by
  intro r
  exact ⟨fun hr ↦ (hv r).1 (by omega), (hv r).2.trans (by omega)⟩

theorem graded_add {d : Fin 80 → Nat} {D : Nat} {v w : Fin 80 → Poly}
    (hv : GradedVector d D v) (hw : GradedVector d D w) :
    GradedVector d D (v + w) := by
  intro r
  exact ⟨fun hr ↦ by simp [(hv r).1 hr, (hw r).1 hr],
    (Polynomial.natDegree_add_le _ _).trans (max_le (hv r).2 (hw r).2)⟩

theorem graded_neg {d : Fin 80 → Nat} {D : Nat} {v : Fin 80 → Poly}
    (hv : GradedVector d D v) : GradedVector d D (-v) := by
  intro r
  exact ⟨fun hr ↦ by simp [(hv r).1 hr], by simpa using (hv r).2⟩

theorem graded_smul {d : Fin 80 → Nat} {D E : Nat} {v : Fin 80 → Poly}
    (q : Poly) (hq : q.natDegree ≤ D) (hv : GradedVector d E v) :
    GradedVector d (D + E) (q • v) := by
  intro r
  constructor
  · intro hr
    simp only [Pi.smul_apply, smul_eq_mul, (hv r).1 (by omega), mul_zero]
  · change (q * v r).natDegree ≤ _
    by_cases hr : E < d r
    · simp only [(hv r).1 hr, mul_zero, Polynomial.natDegree_zero, Nat.zero_le]
    · exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add hq (hv r).2).trans (by omega))

theorem spatialAction_graded (i : Fin 6) (E : Nat) (v : Fin 80 → Poly)
    (hv : GradedVector SeedData.degrees E v) :
    GradedVector SeedData.degrees (1 + E) (QcrSeedTraceTableN.spatialAction i v) := by
  have hU (j : Fin 4) : GradedVector SeedData.degrees (1 + E) (SeedData.U j *ᵥ v) :=
    graded_mulVec _ 1 E _ _
      (univariateMatrix_graded SeedData.cols SeedData.degrees SeedData.bounds j) hv
  have hX : GradedVector SeedData.degrees (1 + E) ((Polynomial.X : Poly) • v) :=
    graded_smul Polynomial.X (by simp) hv
  have hI : GradedVector SeedData.degrees (1 + E) v := graded_mono hv (by omega)
  fin_cases i <;>
    simp only [QcrSeedTraceTableN.spatialAction, Matrix.cons_val_zero',
      Matrix.cons_val_succ', sub_eq_add_neg]
  · exact graded_add (graded_add hX (graded_neg (hU 0))) (graded_neg (hU 2))
  · exact graded_add (graded_add hI (graded_neg (hU 1))) (graded_neg (hU 3))
  · exact hU 0
  · exact hU 1
  · exact hU 2
  · exact hU 3

/-- Syntactic upper bound, used only on the small source expressions. -/
def expressionDegree : QcrSeedTraceST.Expr → Nat
  | .num _ => 0
  | .var _ => 1
  | .add a b => max (expressionDegree a) (expressionDegree b)
  | .mul a b => expressionDegree a + expressionDegree b
  | .neg a => expressionDegree a
  | .pow a n => expressionDegree a * n

theorem expressionAction_graded (e : QcrSeedTraceST.Expr) (E : Nat)
    (v : Fin 80 → Poly) (hv : GradedVector SeedData.degrees E v) :
    GradedVector SeedData.degrees (expressionDegree e + E)
      (QcrSeedTraceTableN.expressionAction e v) := by
  induction e generalizing E v with
  | num n => exact graded_smul (Polynomial.C (n : K)) (by simp) hv
  | var i => exact spatialAction_graded i E v hv
  | add a b ha hb =>
    exact graded_add (graded_mono (ha E v hv) (by simp [expressionDegree]))
      (graded_mono (hb E v hv) (by simp [expressionDegree]))
  | mul a b ha hb =>
    simpa only [expressionDegree, QcrSeedTraceTableN.expressionAction, Nat.add_assoc] using
      ha (expressionDegree b + E) _ (hb E v hv)
  | neg a ha => exact graded_neg (ha E v hv)
  | pow a n ha =>
    induction n generalizing E v with
    | zero => simpa [expressionDegree, QcrSeedTraceTableN.expressionAction] using hv
    | succ n ih =>
      change GradedVector _ (expressionDegree a * (n + 1) + E)
        (((QcrSeedTraceTableN.expressionAction a)^[n + 1]) v)
      rw [Function.iterate_succ_apply']
      simpa only [expressionDegree, QcrSeedTraceTableN.expressionAction,
        Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using ha _ _ (ih E v hv)

open QcrSeedTraceST

@[simp] theorem expressionDegree_add (a b : Expr) :
    expressionDegree (a + b) = max (expressionDegree a) (expressionDegree b) := rfl

@[simp] theorem expressionDegree_mul (a b : Expr) :
    expressionDegree (a * b) = expressionDegree a + expressionDegree b := rfl

@[simp] theorem expressionDegree_neg (a : Expr) :
    expressionDegree (-a) = expressionDegree a := rfl

@[simp] theorem expressionDegree_sub (a b : Expr) :
    expressionDegree (a - b) = max (expressionDegree a) (expressionDegree b) := rfl

@[simp] theorem expressionDegree_pow (a : Expr) (n : Nat) :
    expressionDegree (a ^ n) = expressionDegree a * n := rfl

open QcrSeedTraceTableNDet.Syntax

private theorem degree_smartAdd (a b : Expr) :
    expressionDegree (smartAdd a b) ≤ max (expressionDegree a) (expressionDegree b) := by
  fun_cases smartAdd a b <;> simp [expressionDegree]

private theorem degree_smartMul (a b : Expr) :
    expressionDegree (smartMul a b) ≤ expressionDegree a + expressionDegree b := by
  fun_cases smartMul a b <;> simp [expressionDegree]

private theorem degree_smartNeg (a : Expr) :
    expressionDegree (smartNeg a) ≤ expressionDegree a := by
  fun_cases smartNeg a <;> simp [expressionDegree]

private theorem degree_smartPow (a : Expr) (n : Nat) :
    expressionDegree (smartPow a n) ≤ expressionDegree a * n := by
  fun_cases smartPow a n <;> simp [expressionDegree]

private theorem degree_normalize (e : Expr) :
    expressionDegree (normalizeExpr e) ≤ expressionDegree e := by
  induction e with
  | num n => exact le_refl _
  | var i => exact le_refl _
  | add a b ha hb => exact (degree_smartAdd _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (degree_smartMul _ _).trans (Nat.add_le_add ha hb)
  | neg a ha => exact (degree_smartNeg _).trans ha
  | pow a n ha => exact (degree_smartPow _ _).trans (Nat.mul_le_mul_right n ha)

private theorem degree_sum (es : List Expr) (D : Nat)
    (h : ∀ e ∈ es, expressionDegree e ≤ D) : expressionDegree (sumExpr es) ≤ D := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    exact (degree_smartAdd _ _).trans
      (max_le (h e (by simp)) (ih (fun a ha ↦ h a (by simp [ha]))))

private theorem degree_finSum (n : Nat) (f : Fin n → Expr) (D : Nat)
    (h : ∀ i, expressionDegree (f i) ≤ D) : expressionDegree (finSumExpr n f) ≤ D := by
  apply degree_sum
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact h i

private theorem degree_det (n : Nat) (M : Fin n → Fin n → Expr) (d : Fin n → Nat)
    (h : ∀ i j, expressionDegree (M i j) ≤ d i) :
    expressionDegree (detExpr n M) ≤ ∑ i, d i := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    apply degree_finSum
    intro j
    have hs : expressionDegree (normalizeExpr ((-1 : Expr) ^ j.val)) ≤ 0 := by
      exact (degree_normalize _).trans (by simp [expressionDegree])
    have hb := ih (fun a b ↦ M a.succ (j.succAbove b)) (fun a ↦ d a.succ)
      (fun a b ↦ h a.succ (j.succAbove b))
    have ht := (degree_smartMul _ _).trans
      (Nat.add_le_add ((degree_smartMul _ _).trans (Nat.add_le_add hs (h 0 j))) hb)
    simpa only [Fin.sum_univ_succ, Nat.zero_add] using ht

private def jacobianRowDegree : Fin 4 → Nat := ![3, 3, 3, 1]

private def tangentExtra (i : Fin 3) : Nat := if i = 2 then 0 else 1

private theorem jacobian_degree : ∀ i j : Fin 4,
    expressionDegree (jacobianExpr i j) ≤ jacobianRowDegree i := by
  decide +kernel

namespace RhsBounds

private theorem param_degree : ∀ (k : Fin 4) (j : Fin 42),
    expressionDegree (parameterGradientExpr k j) ≤ jacobianRowDegree k + 1 := by decide +kernel
private theorem spatial_degree : ∀ k : Fin 4,
    expressionDegree (spatialGradientExpr k) ≤ jacobianRowDegree k + 1 ∧
    expressionDegree (normalizeExpr (spatialGradientExpr k)) ≤ jacobianRowDegree k := by decide +kernel
private theorem add_zero (a : Expr) : smartAdd a (.num 0) = a := by
  cases a with
  | num n => cases n <;> rfl
  | var i => rfl
  | add a b => rfl
  | mul a b => rfl
  | neg a => rfl
  | pow a n => rfl
private theorem zero_add (a : Expr) : smartAdd (.num 0) a = a := by
  cases a with
  | num n => cases n <;> simp [smartAdd]
  | var i => rfl
  | add a b => rfl
  | mul a b => rfl
  | neg a => rfl
  | pow a n => rfl
private theorem mul_zero (a : Expr) : smartMul a (.num 0) = .num 0 := by
  cases a with
  | num n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  | var i => rfl
  | add a b => rfl
  | mul a b => rfl
  | neg a => rfl
  | pow a n => rfl
private theorem mul_one (a : Expr) : smartMul a (.num 1) = a := by
  cases a with
  | num n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  | var i => rfl
  | add a b => rfl
  | mul a b => rfl
  | neg a => rfl
  | pow a n => rfl
private theorem add_num (n m : Nat) :
    smartAdd (.num n) (.num m) = .num (n + m) := by
  cases n <;> cases m <;> simp [smartAdd]
private theorem normalize_smartAdd (a b : Expr) :
    normalizeExpr (smartAdd a b) = smartAdd (normalizeExpr a) (normalizeExpr b) := by
  fun_cases smartAdd a b <;> simp only [normalizeExpr, add_zero, zero_add, add_num]
private theorem normalize_sum (es : List Expr)
    (h : ∀ e ∈ es, normalizeExpr e = 0) : normalizeExpr (sumExpr es) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [sumExpr, normalize_smartAdd, h e (by simp), ih (fun a ha ↦ h a (by simp [ha]))]
    rfl
private theorem direction_degree (i : Fin 3) (j : Fin 42) :
    expressionDegree (directionExpr i j) = 0 := by
  unfold directionExpr
  rfl
private theorem rhs_degree_coarse (i : Fin 3) (k : Fin 4) :
    expressionDegree (rhsExpr i k) ≤ jacobianRowDegree k + 1 := by
  simp only [rhsExpr, rhsExprTable, List.Vector.get_ofFn]
  apply (degree_normalize _).trans
  change max (expressionDegree (sumExpr (List.ofFn fun j : Fin 42 ↦
    parameterGradientExpr k j * directionExpr i j)))
    (expressionDegree (spatialGradientExpr k) +
      expressionDegree (if i = 2 then (1 : Expr) else 0)) ≤ _
  have hi : expressionDegree (if i = 2 then (1 : Expr) else 0) = 0 := by
    split_ifs <;> rfl
  rw [hi, Nat.add_zero]
  apply max_le _ (spatial_degree k).1
  apply degree_sum
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  simpa only [expressionDegree_mul, direction_degree, Nat.add_zero] using param_degree k j
private theorem rhs_degree_spatial (k : Fin 4) :
    expressionDegree (rhsExpr 2 k) ≤ jacobianRowDegree k := by
  have hz : normalizeExpr (sumExpr (List.ofFn fun j : Fin 42 ↦
      parameterGradientExpr k j * directionExpr 2 j)) = 0 := by
    apply normalize_sum
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    change smartMul (normalizeExpr (parameterGradientExpr k j)) 0 = 0
    exact mul_zero _
  simp only [rhsExpr, rhsExprTable, List.Vector.get_ofFn]
  change expressionDegree (smartAdd
    (smartNeg (normalizeExpr (sumExpr (List.ofFn fun j : Fin 42 ↦
      parameterGradientExpr k j * directionExpr 2 j))))
    (smartNeg (smartMul (normalizeExpr (spatialGradientExpr k)) 1))) ≤ _
  rw [hz]
  have hu : smartMul (normalizeExpr (spatialGradientExpr k)) (1 : Expr) =
      normalizeExpr (spatialGradientExpr k) := mul_one _
  rw [hu]
  change expressionDegree (smartNeg (normalizeExpr (spatialGradientExpr k))) ≤ _
  exact (degree_smartNeg _).trans (spatial_degree k).2
private theorem degree (i : Fin 3) (k : Fin 4) :
    expressionDegree (rhsExpr i k) ≤ jacobianRowDegree k + (if i = 2 then 0 else 1) := by
  by_cases hi : i = 2
  · subst i
    simpa using rhs_degree_spatial k
  · simpa only [hi, ↓reduceIte] using rhs_degree_coarse i k

end RhsBounds

private theorem rhs_degree (i : Fin 3) (j : Fin 4) :
    expressionDegree (rhsExpr i j) ≤ jacobianRowDegree j + tangentExtra i :=
  RhsBounds.degree i j

private theorem degree_prod (es : List Expr) :
    expressionDegree (prodExpr es) ≤ (es.map expressionDegree).sum := by
  induction es with
  | nil => exact le_refl 0
  | cons e es ih =>
    exact (degree_smartMul _ _).trans (Nat.add_le_add_left ih _)

private theorem degree_monomial (a : Fin 6 → Nat) :
    expressionDegree (monomialExpr a) ≤ ∑ i, a i := by
  apply (degree_prod _).trans
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  apply Finset.sum_le_sum
  intro i _
  exact (degree_smartPow _ _).trans (by simp [expressionDegree])

/-- A finite expression for a polynomial, used abstractly for homogeneous lifts. -/
def polynomialExpr (p : P) : Expr :=
  sumExpr (p.support.toList.map fun t ↦
    Expr.num (p.coeff t).val * monomialExpr (fun i ↦ t i))

theorem polynomialExpr_denote (p : P) : Expr.denote (polynomialExpr p) = p := by
  simp only [polynomialExpr, sumExpr_denote, List.map_map, Function.comp_def,
    Expr.denote_mul, Expr.denote_num, ZMod.natCast_zmod_val, monomialExpr_denote]
  rw [Finset.sum_map_toList]
  have ht (t : Fin 6 →₀ Nat) : QcrMonomials.toExp (fun i ↦ t i) = t := by
    ext i
    rfl
  simp only [ht, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.support_sum_monomial_coeff]

theorem polynomialExpr_degree (p : P) : expressionDegree (polynomialExpr p) ≤ p.totalDegree := by
  apply degree_sum
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have hd := MvPolynomial.le_totalDegree (Finset.mem_toList.mp ht)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
  simpa only [expressionDegree_mul, expressionDegree, Nat.zero_add] using
    (degree_monomial _).trans hd

private def liftSource0 (i : Fin 6) : Expr := polynomialExpr (hyperplaneLift0 i)

private def liftSource1 (i : Fin 6) : Expr := polynomialExpr (hyperplaneLift1 i)

private theorem lift_degree (i : Fin 6) :
    expressionDegree (liftSource0 i) ≤ 4 ∧ expressionDegree (liftSource1 i) ≤ 4 :=
  ⟨(polynomialExpr_degree _).trans (hyperplaneLift0_homogeneous i).totalDegree_le,
    (polynomialExpr_degree _).trans (hyperplaneLift1_homogeneous i).totalDegree_le⟩

private theorem jacobian_det_degree : expressionDegree (detExpr 4 jacobianExpr) ≤ 10 := by
  exact degree_det 4 jacobianExpr jacobianRowDegree jacobian_degree

private theorem adjugate_degree (i j : Fin 4) :
    expressionDegree (adjugateExpr i j) ≤ 10 - jacobianRowDegree j := by
  have hd := degree_det 3 (fun a b ↦ jacobianExpr (j.succAbove a) (i.succAbove b))
    (fun a ↦ jacobianRowDegree (j.succAbove a)) (fun a b ↦ jacobian_degree _ _)
  have hs : (∑ a : Fin 3, jacobianRowDegree (j.succAbove a)) =
      10 - jacobianRowDegree j := by
    fin_cases j <;> decide +kernel
  simpa [adjugateExpr, expressionDegree, hs] using hd

private theorem chartTangent_degree (i : Fin 3) (j : Fin 4) :
    expressionDegree (chartTangentExpr i j) ≤ 10 + tangentExtra i := by
  apply degree_finSum
  intro k
  have hd : jacobianRowDegree k ≤ 10 := by fin_cases k <;> decide +kernel
  have ha := adjugate_degree j k
  have hr := rhs_degree i k
  change expressionDegree (adjugateExpr j k) + expressionDegree (rhsExpr i k) ≤ _
  omega

private theorem tangent_degree (i : Fin 3) (j : Fin 6) :
    expressionDegree (rawTangentExpr i j) ≤ 10 + tangentExtra i := by
  have hd := jacobian_det_degree
  have hc := chartTangent_degree i
  fin_cases j <;>
    simp only [rawTangentExpr, Matrix.cons_val_zero', Matrix.cons_val_succ',
      expressionDegree_sub, expressionDegree_mul, expressionDegree_neg]
  · have hi : expressionDegree (if i = 2 then (1 : Expr) else 0) = 0 := by
      split_ifs <;> rfl
    rw [hi, Nat.add_zero]
    exact max_le (max_le (hd.trans (by omega)) (hc 0)) (hc 2)
  · exact max_le (hc 1) (hc 3)
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 3

/-- A small structural source for the whole bordered determinant. -/
def numeratorSource : Expr := orbitExpr * detExpr 6
  (![Expr.var, liftSource0, liftSource1, rawTangentExpr 0,
    rawTangentExpr 1, rawTangentExpr 2])

theorem numeratorSource_denote :
    Expr.denote numeratorSource = QcrSeedTraceTableN.numeratorPolynomial := by
  rw [numeratorSource, Expr.denote_mul, orbitExpr_denote, detExpr_denote,
    QcrSeedTraceTableNFinish.numeratorPolynomial_eq_determinant]
  congr 2
  funext i j
  fin_cases i <;>
    simp [QcrSeedTraceTableNFinish.numeratorMatrix,
      QcrSeedTraceTableNFinish.borderedMatrix, liftSource0, liftSource1, polynomialExpr_denote,
      rawTangentExpr_denote]

private theorem numeratorSource_degree : expressionDegree numeratorSource ≤ 47 := by
  have hd := degree_det 6
    (![Expr.var, liftSource0, liftSource1, rawTangentExpr 0,
      rawTangentExpr 1, rawTangentExpr 2]) (![1, 4, 4, 11, 11, 10]) (by
        intro i j
        fin_cases i
        · exact le_refl 1
        · exact (lift_degree j).1
        · exact (lift_degree j).2
        · exact tangent_degree 0 j
        · exact tangent_degree 1 j
        · exact tangent_degree 2 j)
  have hs : (∑ i : Fin 6, (![1, 4, 4, 11, 11, 10] : Fin 6 → Nat) i) = 41 := by
    decide +kernel
  change expressionDegree orbitExpr + _ ≤ 47
  have ho : expressionDegree orbitExpr = 6 := rfl
  omega

theorem numerator_graded47 :
    GradedVector SeedData.degrees 47 QcrSeedTraceTableN.numeratorVector := by
  have hu : GradedVector SeedData.degrees 0 (Pi.single 79 (1 : Poly)) := by
    intro r
    by_cases hr : r = 79
    · subst r
      exact ⟨by decide +kernel, by simp⟩
    · simp [hr]
  have he := expressionAction_graded numeratorSource 0 (Pi.single 79 1) hu
  rw [QcrSeedTraceTableN.expressionAction_spec, numeratorSource_denote] at he
  exact graded_mono he (by simpa using numeratorSource_degree)

theorem numerator_degree47 (r : Fin 80) :
    (QcrSeedTraceTableN.numeratorVector r).natDegree ≤ 47 :=
  (numerator_graded47 r).2.trans (Nat.sub_le 47 _)

-- The largest fixed mask uses 5120 bits.
set_option exponentiation.threshold 8192

namespace Packed

def low (n : Nat) : Nat := (1 <<< n) - 1

def lane (w i a : Nat) : Nat := (a >>> (w * i)) &&& low w

def sm64 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def sm32 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def sm16 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff

def sm8 : Nat := 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff

def sm4 : Nat := 0xffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff

def sm2 : Nat := 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff

def sm1 : Nat := 0xff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff

def force {α : Sort _} (a : Nat) (f : Nat → α) : α :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq {α : Sort _} (a : Nat) (f : Nat → α) : force a f = f a := by
  cases a <;> rfl

def spread (a : Nat) : Nat :=
  force ((a ||| (a <<< 2048)) &&& sm64) fun a ↦
  force ((a ||| (a <<< 1024)) &&& sm32) fun a ↦
  force ((a ||| (a <<< 512)) &&& sm16) fun a ↦
  force ((a ||| (a <<< 256)) &&& sm8) fun a ↦
  force ((a ||| (a <<< 128)) &&& sm4) fun a ↦
  force ((a ||| (a <<< 64)) &&& sm2) fun a ↦
  force ((a ||| (a <<< 32)) &&& sm1) fun a ↦
  a

end Packed

private def spreadStages : List (Nat × Nat) :=
  [(4, Packed.sm1), (8, Packed.sm2), (16, Packed.sm4), (32, Packed.sm8),
    (64, Packed.sm16), (128, Packed.sm32), (256, Packed.sm64)]

private def spreadSeq : List (Nat × Nat) → Nat → Nat
  | [], a => a
  | (s, m) :: ss, a =>
    let b := spreadSeq ss a
    (b ||| (b <<< (8 * s))) &&& m

private def byteSources : List (Nat × Nat) → Nat → List Nat
  | [], j => if j < 128 then [j] else []
  | (s, m) :: ss, j => if m.testBit (8 * j) then
      byteSources ss j ++ (if s ≤ j then byteSources ss (j - s) else []) else []

private theorem spread_eq (a : Nat) : Packed.spread a = spreadSeq spreadStages a := by
  simp only [Packed.spread, Packed.force_eq, spreadStages, spreadSeq]

private def FlatMask (m : Nat) : Prop :=
  m < 2 ^ 5120 ∧ ∀ j : Fin 640,
    (m / 2 ^ (8 * j.val)) % 256 = 0 ∨ (m / 2 ^ (8 * j.val)) % 256 = 255

private theorem flatMasks : ∀ t ∈ spreadStages, FlatMask t.2 := by
  unfold FlatMask
  decide +kernel

private theorem flatMask_bit (m : Nat) (hm : FlatMask m) (j b : Nat) (hb : b < 8) :
    m.testBit (8 * j + b) = m.testBit (8 * j) := by
  by_cases hj : j < 640
  · have h := hm.2 ⟨j, hj⟩
    have he (i : Nat) (hi : i < 8) :
        m.testBit (8 * j + i) = ((m / 2 ^ (8 * j)) % 256).testBit i := by
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show 256 = 2 ^ 8 by rfl, hi, decide_true, Bool.true_and, Nat.add_comm]
    have he0 := he 0 (by decide)
    simp only [Nat.add_zero] at he0
    rw [he b hb, he0]
    rcases h with h | h
    · simp [h]
    · simp only [h]
      change (2 ^ 8 - 1).testBit b = (2 ^ 8 - 1).testBit 0
      simp only [Nat.testBit_two_pow_sub_one, hb, decide_true]
      rfl
  · have hij : 5120 ≤ 8 * j := by clear hm; omega
    have h0 : m < 2 ^ (8 * j) := hm.1.trans_le
      (Nat.pow_le_pow_right (n := 2) (i := 5120) (j := 8 * j) (by decide) hij)
    have h1 : m < 2 ^ (8 * j + b) := h0.trans_le
      (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right _ _))
    rw [Nat.testBit_lt_two_pow h0, Nat.testBit_lt_two_pow h1]

private theorem spreadSeq_bit (ss : List (Nat × Nat))
    (hss : ∀ t ∈ ss, FlatMask t.2) (a : Nat) (ha : a < 2 ^ 1024)
    (j b : Nat) (hb : b < 8) :
    (spreadSeq ss a).testBit (8 * j + b) =
      (byteSources ss j).any (fun r ↦ a.testBit (8 * r + b)) := by
  induction ss generalizing j with
  | nil =>
    by_cases hj : j < 128
    · simp [spreadSeq, byteSources, hj]
    · have hindex : 1024 ≤ 8 * j + b := by clear ha; omega
      have hz : a.testBit (8 * j + b) = false := Nat.testBit_lt_two_pow
        (ha.trans_le (Nat.pow_le_pow_right (n := 2) (i := 1024) (j := 8 * j + b) (by decide) hindex))
      simp [spreadSeq, byteSources, hj, hz]
  | cons t ss ih =>
    rcases t with ⟨s, m⟩
    have hm := flatMask_bit m (hss (s, m) (by simp)) j b hb
    have hi := ih (fun t ht ↦ hss t (by simp [ht]))
    simp only [spreadSeq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hm]
    by_cases hs : s ≤ j
    · have hs' : 8 * s ≤ 8 * j + b := by omega
      have hd : 8 * j + b - 8 * s = 8 * (j - s) + b := by omega
      simp only [hs', decide_true, Bool.true_and, hd, hi]
      cases hmb : m.testBit (8 * j) <;> simp [byteSources, hmb, hs, List.any_append]
    · have hs' : ¬ 8 * s ≤ 8 * j + b := by omega
      simp only [hs', decide_false, Bool.false_and, Bool.or_false, hi]
      cases hmb : m.testBit (8 * j) <;> simp [byteSources, hmb, hs]

private theorem byteSources_spec : ∀ (j : Fin 128) (b : Fin 5),
    byteSources spreadStages (5 * j.val + b.val) = if b.val = 0 then [j.val] else [] := by
  decide +kernel

private theorem spread_bit (a : Nat) (ha : a < 2 ^ 1024) (j k : Nat)
    (hj : j < 128) (hk : k < 40) :
    (Packed.spread a).testBit (40 * j + k) =
      (decide (k < 8) && a.testBit (8 * j + k)) := by
  rw [spread_eq]
  have hd : 40 * j + k = 8 * (5 * j + k / 8) + k % 8 := by omega
  rw [hd, spreadSeq_bit _ flatMasks a ha _ _ (Nat.mod_lt _ (by decide))]
  have hs := byteSources_spec ⟨j, hj⟩ ⟨k / 8, by omega⟩
  rw [hs]
  by_cases h8 : k < 8
  · have hdiv : k / 8 = 0 := by omega
    simp [hdiv, h8, Nat.mod_eq_of_lt h8]
  · have hdiv : k / 8 ≠ 0 := by omega
    simp [hdiv, h8]

/-- The seven shifts and masks dilate all bytes, uniformly in the scalar packet. -/
theorem spread_decode (n a : Nat) (hn : n ≤ 128) (ha : a < 2 ^ (8 * n)) :
    BinaryPacked.decode 40 n (Packed.spread a) = BinaryPacked.decode 8 n a := by
  have ha' : a < 2 ^ 1024 := ha.trans_le
    (Nat.pow_le_pow_right (n := 2) (i := 8 * n) (j := 1024) (by decide) (Nat.mul_le_mul_left 8 hn))
  ext j
  simp only [BinaryPacked.coeff_decode]
  by_cases hj : j < n
  · simp only [ite_eq_left hj]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hk : k < 40
    · have hs := spread_bit a ha' j k (lt_of_lt_of_le hj hn) hk
      rw [Nat.add_comm k (40 * j), hs]
      by_cases h8 : k < 8 <;> simp [hk, h8, Nat.add_comm]
    · have h8 : ¬ k < 8 := by clear ha ha'; omega
      simp [hk, h8]
  · simp only [ite_eq_right hj]
private theorem spread_bound5120 (a : Nat) : Packed.spread a < 2 ^ 5120 := by
  rw [spread_eq]
  change (_ &&& Packed.sm1) < 2 ^ 5120
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel)

private theorem spread_bound (n a : Nat) (hn : n ≤ 128) (ha : a < 2 ^ (8 * n)) :
    Packed.spread a < 2 ^ (40 * n) := by
  have ha' : a < 2 ^ 1024 := ha.trans_le
    (Nat.pow_le_pow_right (n := 2) (i := 8 * n) (j := 1024) (by decide) (Nat.mul_le_mul_left 8 hn))
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_cases hbig : k < 5120
  · have he : k = 40 * (k / 40) + k % 40 := by omega
    have hj : k / 40 < 128 := by omega
    rw [he, spread_bit a ha' _ _ hj (Nat.mod_lt _ (by decide))]
    by_cases hlow : k % 40 < 8
    · have hindex : 8 * n ≤ 8 * (k / 40) + k % 40 := by omega
      have hz := Nat.testBit_lt_two_pow
        (ha.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) hindex))
      simp [hz]
    · simp [hlow]
  · exact Nat.testBit_lt_two_pow ((spread_bound5120 a).trans_le
      (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))

private theorem spread_eval (n a : Nat) (hn : n ≤ 128) (ha : a < 2 ^ (8 * n)) :
    (BinaryPacked.decode 8 n a).eval (2 ^ 40) = Packed.spread a := by
  rw [← spread_decode n a hn ha]
  exact BinaryPacked.eval_decode 40 n _ (spread_bound n a hn ha)

noncomputable def decode (n a : Nat) : Polynomial K :=
  (BinaryPacked.decode 8 n a).map (Nat.castRingHom K)

def ByteBound (n a : Nat) : Prop :=
  a < 2 ^ (8 * n) ∧ ∀ j < n, (a / 2 ^ (8 * j)) % 256 < 128

def mulCheck (p a b q r : Nat) : Bool :=
  QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 40 33 160)
    (Packed.spread a * Packed.spread b +
      108 * (Packed.spread q * Packed.spread p + Packed.spread r))

private theorem byte_mass (n a : Nat) (ha : ByteBound n a) :
    (BinaryPacked.decode 8 n a).eval 1 ≤ n * 127 := by
  exact BinaryPacked.mass_decode 8 n a 127 (fun j hj ↦ Nat.le_pred_of_lt (ha.2 j hj))

theorem mulCheck_sound (p a b q r : Nat)
    (hp : ByteBound 81 p) (ha : ByteBound 80 a) (hb : ByteBound 80 b)
    (hq : ByteBound 80 q) (hr : ByteBound 80 r) (hc : mulCheck p a b q r = true) :
    decode 80 a * decode 80 b = decode 80 q * decode 81 p + decode 80 r := by
  let A := BinaryPacked.decode 8 80 a
  let B := BinaryPacked.decode 8 80 b
  let Q := BinaryPacked.decode 8 80 q
  let R := BinaryPacked.decode 8 80 r
  let F := BinaryPacked.decode 8 81 p
  let S := A * B + Polynomial.C 108 * (Q * F + R)
  have hA : A.natDegree < 80 := BinaryPacked.degree_decode 8 80 a (by decide)
  have hB : B.natDegree < 80 := BinaryPacked.degree_decode 8 80 b (by decide)
  have hQ : Q.natDegree < 80 := BinaryPacked.degree_decode 8 80 q (by decide)
  have hR : R.natDegree < 80 := BinaryPacked.degree_decode 8 80 r (by decide)
  have hF : F.natDegree < 81 := BinaryPacked.degree_decode 8 81 p (by decide)
  have hd : S.natDegree < 160 := by
    have hAB := Polynomial.natDegree_mul_le (p := A) (q := B)
    have hQF := Polynomial.natDegree_mul_le (p := Q) (q := F)
    have hplus := Polynomial.natDegree_add_le (Q * F) R
    have hscale := Polynomial.natDegree_mul_le (p := Polynomial.C 108) (q := Q * F + R)
    have hsum := Polynomial.natDegree_add_le (A * B) (Polynomial.C 108 * (Q * F + R))
    simp only [Polynomial.natDegree_C, Nat.zero_add] at hscale
    change (A * B + Polynomial.C 108 * (Q * F + R)).natDegree < 160
    omega
  have hm : S.eval 1 < 2 ^ 40 := by
    have hma := byte_mass 80 a ha
    have hmb := byte_mass 80 b hb
    have hmq := byte_mass 80 q hq
    have hmr := byte_mass 80 r hr
    have hmf := byte_mass 81 p hp
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul hma hmb)
        (Nat.mul_le_mul_left 108 (Nat.add_le_add (Nat.mul_le_mul hmq hmf) hmr)))
      (by decide +kernel)
  have he : Packed.spread a * Packed.spread b +
      108 * (Packed.spread q * Packed.spread p + Packed.spread r) = S.eval (2 ^ 40) := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      A, B, Q, R, F, spread_eval 80 _ (by decide), spread_eval 81 _ (by decide),
      ha.1, hb.1, hq.1, hr.1, hp.1]
  have hz := BinaryPacked.map_zero_of_check 40 33 160 _ S (by decide) (by decide)
    (by decide +kernel) hd hm he hc
  have h108 : (108 : K) = -1 := by decide +kernel
  simp only [S, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hz
  change decode 80 a * decode 80 b +
    Polynomial.C (108 : K) * (decode 80 q * decode 81 p + decode 80 r) = 0 at hz
  rw [h108, Polynomial.C_neg, Polynomial.C_1, neg_one_mul] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

theorem mulCheck_root_sound (p a b q r : Nat)
    (hp : ByteBound 81 p) (ha : ByteBound 80 a) (hb : ByteBound 80 b)
    (hq : ByteBound 80 q) (hr : ByteBound 80 r) (hc : mulCheck p a b q r = true) :
    AdjoinRoot.mk (decode 81 p) (decode 80 a) *
      AdjoinRoot.mk (decode 81 p) (decode 80 b) =
        AdjoinRoot.mk (decode 81 p) (decode 80 r) := by
  rw [← map_mul, mulCheck_sound p a b q r hp ha hb hq hr hc, map_add, map_mul,
    AdjoinRoot.mk_self, mul_zero, zero_add]
def linearCode (ts : List (Nat × Nat)) : Nat :=
  (ts.map fun t ↦ t.1 * Packed.spread t.2).sum

def linearCheck (ts : List (Nat × Nat)) (r : Nat) : Bool :=
  QcrSeedTraceCert.allZeroLand1 (QcrSeedTraceCert.limbMask 40 33 160)
    (linearCode ts + 108 * Packed.spread r)

private noncomputable def linearNatural (ts : List (Nat × Nat)) : Polynomial Nat :=
  (ts.map fun t ↦ Polynomial.C t.1 * BinaryPacked.decode 8 80 t.2).sum

private theorem linearNatural_degree (ts : List (Nat × Nat)) :
    (linearNatural ts).natDegree ≤ 79 := by
  induction ts with
  | nil => simp [linearNatural]
  | cons t ts ih =>
    have hd := BinaryPacked.degree_decode 8 80 t.2 (by decide)
    have hm := Polynomial.natDegree_mul_le
      (p := Polynomial.C t.1) (q := BinaryPacked.decode 8 80 t.2)
    simp only [Polynomial.natDegree_C, Nat.zero_add] at hm
    have hm' : (Polynomial.C t.1 * BinaryPacked.decode 8 80 t.2).natDegree ≤ 79 :=
      hm.trans (Nat.le_pred_of_lt hd)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hm' ih)

private theorem linearNatural_mass (ts : List (Nat × Nat))
    (ht : ∀ t ∈ ts, t.1 ≤ 127 ∧ ByteBound 80 t.2) :
    (linearNatural ts).eval 1 ≤ ts.length * (127 * (80 * 127)) := by
  induction ts with
  | nil => simp [linearNatural]
  | cons t ts ih =>
    have h := ht t (by simp)
    have hm := Nat.mul_le_mul h.1 (byte_mass 80 t.2 h.2)
    have hi := ih (fun t h ↦ ht t (by simp [h]))
    change (Polynomial.C t.1 * BinaryPacked.decode 8 80 t.2 + linearNatural ts).eval 1 ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, List.length_cons]
    exact (Nat.add_le_add hm hi).trans (by omega)

private theorem linearNatural_eval (ts : List (Nat × Nat))
    (ht : ∀ t ∈ ts, ByteBound 80 t.2) :
    (linearNatural ts).eval (2 ^ 40) = linearCode ts := by
  induction ts with
  | nil => simp [linearNatural, linearCode]
  | cons t ts ih =>
    have h := ht t (by simp)
    change (Polynomial.C t.1 * BinaryPacked.decode 8 80 t.2 + linearNatural ts).eval (2 ^ 40) = _
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      spread_eval 80 t.2 (by decide) h.1, ih (fun t h ↦ ht t (by simp [h]))]
    rfl

private theorem linearNatural_map (ts : List (Nat × Nat)) :
    (linearNatural ts).map (Nat.castRingHom K) =
      (ts.map fun t ↦ Polynomial.C (t.1 : K) * decode 80 t.2).sum := by
  induction ts with
  | nil => simp [linearNatural]
  | cons t ts ih =>
    simp only [linearNatural, List.map_cons, List.sum_cons, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C] at *
    exact congrArg₂ (· + ·) rfl ih

theorem linearCheck_sound (ts : List (Nat × Nat)) (r : Nat)
    (hl : ts.length ≤ 128) (ht : ∀ t ∈ ts, t.1 ≤ 127 ∧ ByteBound 80 t.2)
    (hr : ByteBound 80 r) (hc : linearCheck ts r = true) :
    (ts.map fun t ↦ Polynomial.C (t.1 : K) * decode 80 t.2).sum = decode 80 r := by
  let S := linearNatural ts + Polynomial.C 108 * BinaryPacked.decode 8 80 r
  have hd : S.natDegree < 160 := by
    have hs := linearNatural_degree ts
    have hr := BinaryPacked.degree_decode 8 80 r (by decide)
    have hm := Polynomial.natDegree_mul_le
      (p := Polynomial.C 108) (q := BinaryPacked.decode 8 80 r)
    have ha := Polynomial.natDegree_add_le (linearNatural ts)
      (Polynomial.C 108 * BinaryPacked.decode 8 80 r)
    simp only [Polynomial.natDegree_C, Nat.zero_add] at hm
    change (linearNatural ts + Polynomial.C 108 * BinaryPacked.decode 8 80 r).natDegree < 160
    omega
  have hm : S.eval 1 < 2 ^ 40 := by
    have hs := (linearNatural_mass ts ht).trans (Nat.mul_le_mul_right _ hl)
    have hmass := Nat.add_le_add hs (Nat.mul_le_mul_left 108 (byte_mass 80 r hr))
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact hmass.trans_lt (by decide +kernel)
  have he : linearCode ts + 108 * Packed.spread r = S.eval (2 ^ 40) := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      linearNatural_eval ts (fun t h ↦ (ht t h).2), spread_eval 80 r (by decide) hr.1]
  have hz := BinaryPacked.map_zero_of_check 40 33 160 _ S (by decide) (by decide)
    (by decide +kernel) hd hm he hc
  have h108 : (108 : K) = -1 := by decide +kernel
  simp only [S, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hz
  rw [linearNatural_map] at hz
  change (ts.map fun t ↦ Polynomial.C (t.1 : K) * decode 80 t.2).sum +
    Polynomial.C (108 : K) * decode 80 r = 0 at hz
  rw [h108, Polynomial.C_neg, Polynomial.C_1, neg_one_mul] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)
private theorem sum_range_limb_lt_gen (W N : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < 2 ^ W) :
    ∑ j ∈ Finset.range N, f j * 2 ^ (W * j) < 2 ^ (W * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 := hf N (by omega)
    have hpow : 2 ^ (W * (N + 1)) = 2 ^ W * 2 ^ (W * N) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    have hle : (f N + 1) * 2 ^ (W * N) ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_le_mul_right _ h2
    linarith

private theorem limb_extract_gen (W N : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < 2 ^ W)
    (j : Nat) (hj : j < N) :
    ((∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) / 2 ^ (W * j)) % 2 ^ W = f j := by
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range j, f i * 2 ^ (W * i)) +
      (f j + (∑ i ∈ Finset.range (N - (j + 1)), f (j + 1 + i) * 2 ^ (W * i)) * 2 ^ W) * 2 ^ (W * j) := by
    have h1 : N = j + (N - j) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add]
    have h2 : N - j = 1 + (N - (j + 1)) := by omega
    rw [h2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    have h3 : ∑ x ∈ Finset.range (N - (j + 1)), f (j + (1 + x)) * 2 ^ (W * (j + (1 + x))) =
        (∑ x ∈ Finset.range (N - (j + 1)), f (j + 1 + x) * 2 ^ (W * x)) * 2 ^ W * 2 ^ (W * j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      have he1 : j + (1 + x) = j + 1 + x := by omega
      have he2 : W * (j + 1 + x) = W * x + W + W * j := by ring
      rw [he1, he2, pow_add, pow_add]; ring
    rw [h3]; ring
  have hlo : ∑ i ∈ Finset.range j, f i * 2 ^ (W * i) < 2 ^ (W * j) :=
    sum_range_limb_lt_gen W j f (fun i hi => hf i (by omega))
  rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j hj)]

private theorem coeff_le_mass (p : Polynomial Nat) (j : Nat) : p.coeff j ≤ p.eval 1 := by
  classical
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, one_pow, mul_one]
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (p.coeff i)) hj
  · simp [Polynomial.notMem_support_iff.mp hj]

private theorem numerator_short : ∀ r : Fin 80,
    (QcrSeedTraceKernelData.numerator r).large < 2 ^ (40 * (46 + 1)) := by
  decide +kernel

private theorem limbMask_zero (W U : Nat) : QcrSeedTraceCert.limbMask W U 0 = 0 := by
  change (2 ^ W - 2 ^ U) * ((2 ^ (W * 0) - 1) / (2 ^ W - 1)) = 0
  simp

private theorem limbMask_succ (W U L : Nat) (hW : 1 ≤ W) :
    QcrSeedTraceCert.limbMask W U (L + 1) =
      QcrSeedTraceCert.limbMask W U L + (2 ^ W - 2 ^ U) * 2 ^ (W * L) := by
  unfold QcrSeedTraceCert.limbMask
  change (2 ^ W - 2 ^ U) * ((2 ^ (W * (L + 1)) - 1) / (2 ^ W - 1)) =
    (2 ^ W - 2 ^ U) * ((2 ^ (W * L) - 1) / (2 ^ W - 1)) + (2 ^ W - 2 ^ U) * 2 ^ (W * L)
  rw [← mul_add]
  congr 1
  have h1 : 1 ≤ 2 ^ (W * L) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
  have hpos : 0 < 2 ^ W - 1 := by omega
  have heq : 2 ^ (W * (L + 1)) - 1 = (2 ^ (W * L) - 1) + 2 ^ (W * L) * (2 ^ W - 1) := by
    have hm : 2 ^ (W * (L + 1)) = 2 ^ (W * L) * 2 ^ W := by rw [Nat.mul_add, mul_one, pow_add]
    have hsub : 2 ^ (W * L) * (2 ^ W - 1) = 2 ^ (W * L) * 2 ^ W - 2 ^ (W * L) := by
      rw [Nat.mul_sub, mul_one]
    have hle : 2 ^ (W * L) ≤ 2 ^ (W * L) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [heq, Nat.add_mul_div_right _ _ hpos]

private theorem limbMask_lt (W U L : Nat) (hW : 1 ≤ W) (hU : U ≤ W) :
    QcrSeedTraceCert.limbMask W U L < 2 ^ (W * L) := by
  induction L with
  | zero => simp [limbMask_zero]
  | succ L ih =>
    rw [limbMask_succ W U L hW]
    have hpow : 2 ^ (W * (L + 1)) = 2 ^ W * 2 ^ (W * L) := by
      rw [Nat.mul_add, mul_one, pow_add, mul_comm]
    have h1 : 1 ≤ 2 ^ U := Nat.one_le_pow _ _ (by decide)
    have hle : 2 ^ U ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hU
    have h2 : (2 ^ W - 2 ^ U) * 2 ^ (W * L) + 2 ^ (W * L) ≤ 2 ^ W * 2 ^ (W * L) := by
      have : (2 ^ W - 2 ^ U + 1) * 2 ^ (W * L) ≤ 2 ^ W * 2 ^ (W * L) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    omega

private theorem testBit_add_mul_pow2 {a b k n : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit n = if n < k then a.testBit n else b.testBit (n - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hn : n < k
  · simp only [hn, ↓reduceIte]
    have hk : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ n = a / 2 ^ n + b * 2 ^ (k - n) := by
      rw [hk, show b * (2 ^ n * 2 ^ (k - n)) = b * 2 ^ (k - n) * 2 ^ n by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
    have h2 : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2
    rw [hdiv, hm, show b * (2 * m) = b * m * 2 by ring, Nat.add_mul_mod_self_right]
  · simp only [hn, ↓reduceIte]
    have hn' : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hn', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]

private theorem testBit_pow_sub_pow {W U b : Nat} (hUb : U ≤ b) (hbW : b < W) :
    (2 ^ W - 2 ^ U).testBit b = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have h1 : 2 ^ W = 2 ^ b * 2 ^ (W - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hle : 2 ^ U ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ b := by positivity
  have hsub : 2 ^ W - 2 ^ U = (2 ^ b - 2 ^ U) + (2 ^ (W - b) - 1) * 2 ^ b := by
    have h3 : 1 ≤ 2 ^ (W - b) := Nat.one_le_pow _ _ (by decide)
    have h4 : 2 ^ U ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hUb
    have h5 : (2 ^ (W - b) - 1) * 2 ^ b = 2 ^ (W - b) * 2 ^ b - 2 ^ b := by rw [Nat.sub_mul, one_mul]
    rw [h1, mul_comm (2 ^ b)] at *
    have h6 : 2 ^ b ≤ 2 ^ (W - b) * 2 ^ b := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hsub, Nat.add_mul_div_right _ _ hpos]
  have hlt : 2 ^ b - 2 ^ U < 2 ^ b := by
    have hUpos : 0 < 2 ^ U := by positivity
    omega
  rw [Nat.div_eq_of_lt hlt, zero_add]
  have h2dvd : 2 ∣ 2 ^ (W - b) := dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := h2dvd
  have hmpos : 0 < m := by
    have hWpos : 0 < 2 ^ (W - b) := by positivity
    omega
  rw [hm]; omega

private theorem limbMask_testBit (W U L : Nat) (hW : 1 ≤ W) (hU : U ≤ W)
    {j b : Nat} (hj : j < L) (hUb : U ≤ b) (hbW : b < W) :
    (QcrSeedTraceCert.limbMask W U L).testBit (W * j + b) = true := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [limbMask_succ W U L hW, testBit_add_mul_pow2 (limbMask_lt W U L hW hU)]
    by_cases hjL : j < L
    · have hlt : W * j + b < W * L := by
        have : W * (j + 1) ≤ W * L := Nat.mul_le_mul_left W (by omega)
        linarith
      simp only [hlt, ↓reduceIte]
      exact ih hjL
    · have hjEq : j = L := by omega
      subst hjEq
      have hge : ¬ (W * j + b < W * j) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      exact testBit_pow_sub_pow hUb hbW

private theorem raw_bounds (r : QcrSeedTraceKernelData.Raw) (h : r.valid = true) :
    r.large < 2 ^ (40 * 200) ∧ (rawNatural r).eval 1 ≤ 25400 := by
  simp only [QcrSeedTraceKernelData.Raw.valid, Bool.and_eq_true, Nat.blt_eq] at h
  have hmask := Nat.eq_of_beq_eq_true h.2
  rw [QcrSeedTraceKernelData.validMask_eq] at hmask
  have hlimit : QcrSeedTraceKernelData.validLimit = 2 ^ (40 * 200) :=
    QcrSeedTraceKernelData.validLimit_eq
  refine ⟨hlimit ▸ h.1, ?_⟩
  apply BinaryPacked.mass_decode 40 200 r.large 127
  intro j hj
  set c := (r.large / 2 ^ (40 * j)) % 2 ^ 40
  have hc : c < 2 ^ 40 := Nat.mod_lt _ (by positivity)
  have hu : c < 2 ^ 7 := by
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    by_cases hbw : b < 40
    · have hm := limbMask_testBit 40 7 200 (by decide) (by decide) hj hb hbw
      have hz : (r.large &&& QcrSeedTraceCert.limbMask 40 7 200).testBit (40 * j + b) = false := by
        change (Nat.land r.large (QcrSeedTraceCert.limbMask 40 7 200)).testBit (40 * j + b) = false
        rw [hmask]
        simp
      rw [Nat.testBit_and, hm, Bool.and_true] at hz
      have he : c.testBit b = r.large.testBit (40 * j + b) := by
        simp only [c, Nat.testBit_mod_two_pow, hbw, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, add_comm]
      rw [he, hz]
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

private theorem vectors_valid_at (i : Fin 80) :
    (QcrSeedTraceKernelData.numerator i).valid = true ∧
      (QcrSeedTraceKernelData.traces i).valid = true ∧
      (QcrSeedTraceKernelData.w1 i).valid = true ∧
      (QcrSeedTraceKernelData.w2 i).valid = true ∧
      (QcrSeedTraceKernelData.w3 i).valid = true := by
  have h := QcrSeedTraceKernelData.vectors_valid
  simp only [QcrSeedTraceKernelData.vectorsValid, Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.1.1 i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, and_assoc] using hi

private theorem eval_limb (p : Polynomial Nat) (W L j : Nat)
    (hd : p.natDegree < L) (hm : p.eval 1 < 2 ^ W) (hj : j < L) :
    (p.eval (2 ^ W) / 2 ^ (W * j)) % 2 ^ W = p.coeff j := by
  rw [Polynomial.eval_eq_sum_range' hd]
  simp only [← pow_mul]
  exact limb_extract_gen W L (fun i ↦ p.coeff i)
    (fun i _ ↦ (coeff_le_mass p i).trans_lt hm) j hj

/-- Modular powers stored in reverse lane order for the frozen dot products. -/
def reversePowersCode (c : Fin 48) : Nat :=
  ∑ j ∈ Finset.range 47, (c.val ^ j % 109) * 2 ^ (40 * (46 - j))

private noncomputable def reversePowersPolynomial (c : Fin 48) : Polynomial Nat :=
  ∑ j ∈ Finset.range 47, Polynomial.monomial (46 - j) (c.val ^ j % 109)

private theorem reversePowers_degree (c : Fin 48) :
    (reversePowersPolynomial c).natDegree ≤ 46 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le 46 j)

private theorem reversePowers_mass (c : Fin 48) :
    (reversePowersPolynomial c).eval 1 ≤ 47 * 108 := by
  simp only [reversePowersPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    one_pow, mul_one]
  calc
    _ ≤ ∑ _j ∈ Finset.range 47, 108 :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
    _ = _ := by simp

private theorem reversePowers_eval (c : Fin 48) :
    (reversePowersPolynomial c).eval (2 ^ 40) = reversePowersCode c := by
  simp only [reversePowersPolynomial, reversePowersCode, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, ← pow_mul]

private theorem reversePowers_dot (c : Fin 48) (p : Polynomial Nat) :
    (p * reversePowersPolynomial c).coeff 46 =
      ∑ j ∈ Finset.range 47, p.coeff j * (c.val ^ j % 109) := by
  simp only [reversePowersPolynomial, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 46 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simpa only [Nat.add_sub_of_le hj'] using
    Polynomial.coeff_mul_monomial p (46 - j) j (c.val ^ j % 109)

/-- The coefficient used for the frozen basis combination, read from the actual table. -/
def scalarCoefficient (c : Fin 48) (r : Fin 80) : Nat :=
  (((QcrSeedTraceKernelData.numerator r).large * reversePowersCode c) /
    2 ^ (40 * 46)) % 2 ^ 40 % 109

private theorem scalarCode_binding (z : QcrSeedTraceKernelData.Raw)
    (hz : z.valid = true) (hshort : z.large < 2 ^ (40 * 47)) (c : Fin 48) :
    ((((z.large * reversePowersCode c) / 2 ^ (40 * 46)) % 2 ^ 40 % 109 : Nat) : K) =
      (rawPoly z).eval (c.val : K) := by
  let p := rawNatural z
  have hp := raw_bounds z hz
  have hd : p.natDegree ≤ 46 := BinaryPacked.degree_decode_of_lt 40 200 _ 46
    hshort
  have hprod : (p * reversePowersPolynomial c).natDegree < 93 :=
    lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hd (reversePowers_degree c))) (by decide)
  have hmass : (p * reversePowersPolynomial c).eval 1 < 2 ^ 40 := by
    rw [Polynomial.eval_mul]
    exact (Nat.mul_le_mul hp.2 (reversePowers_mass c)).trans_lt (by decide +kernel)
  have heval : (p * reversePowersPolynomial c).eval (2 ^ 40) =
      z.large * reversePowersCode c := by
    rw [Polynomial.eval_mul, reversePowers_eval]
    exact congrArg (· * reversePowersCode c) (BinaryPacked.eval_decode 40 200 _ hp.1)
  have hex := eval_limb (p * reversePowersPolynomial c) 40 93 46 hprod hmass (by decide)
  rw [heval, reversePowers_dot] at hex
  rw [hex, ZMod.natCast_mod, Nat.cast_sum]
  change (∑ j ∈ Finset.range 47, ((p.coeff j * (c.val ^ j % 109) : Nat) : K)) =
    (p.map (Nat.castRingHom K)).eval (c.val : K)
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
    (Nat.lt_succ_of_le hd))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, Polynomial.coeff_map ]
  rfl

theorem frozen_scalar_binding (c : Fin 48) (r : Fin 80) :
    (scalarCoefficient c r : K) =
      (QcrSeedTraceKernelCert.vector QcrSeedTraceKernelData.numerator r).eval (c.val : K) :=
  scalarCode_binding (QcrSeedTraceKernelData.numerator r)
    (vectors_valid_at r).1 (numerator_short r) c
/-- Exact source syntax, before any scalar specialization. -/
def curveSource (j : Fin 6) : Expr := QcrSeedTraceST.curveExpr j

def jacobianSource (i j : Fin 4) : Expr := jacobianExpr i j

def rhsSource (i : Fin 3) (j : Fin 4) : Expr := rhsExpr i j

def liftSource (b : Fin 2) (i : Fin 6) : Expr := ![lift0Expr i, lift1Expr i] b

theorem curveSource_binding (j : Fin 6) :
    Expr.denote (curveSource j) = QcrSeedTraceST.curveGenerators j :=
  QcrSeedTraceST.curveExpr_eq j

theorem jacobianSource_binding (i j : Fin 4) :
    Expr.denote (jacobianSource i j) = QcrSeedTraceCert28.seedJacobianPolynomialMatrix i j :=
  jacobianExpr_denote i j

theorem rhsSource_binding (i : Fin 3) (j : Fin 4) :
    Expr.denote (rhsSource i j) = QcrSeedTraceTableN.rhsPolynomial i j :=
  rhsExpr_denote i j

theorem liftSource_binding (b : Fin 2) (i : Fin 6) :
    Expr.denote (liftSource b i) = ![hyperplaneLift0 i, hyperplaneLift1 i] b := by
  fin_cases b
  · exact lift0Expr_denote i
  · exact lift1Expr_denote i

/-- Recursive expansion along the first remaining row and ordered column subset. -/
def determinantSource (n : Nat) (M : Fin n → Fin n → Expr) : Expr := detExpr n M

theorem determinantSource_binding (n : Nat) (M : Fin n → Fin n → Expr) :
    Expr.denote (determinantSource n M) =
      (Matrix.of fun i j ↦ Expr.denote (M i j)).det := detExpr_denote n M

def adjugateSource (i j : Fin 4) : Expr := adjugateExpr i j

/-- The deleted row is `j`, the deleted column is `i`, and the sign is `(-1)^(j+i)`. -/
theorem adjugateSource_binding (i j : Fin 4) :
    Expr.denote (adjugateSource i j) =
      QcrSeedTraceCert28.seedJacobianPolynomialMatrix.adjugate i j :=
  adjugateExpr_denote i j

theorem determinantSource_map {R : Type*} [CommRing R] [Algebra K R]
    (f : P →ₐ[K] R) (n : Nat) (M : Fin n → Fin n → Expr) :
    f (Expr.denote (determinantSource n M)) =
      (Matrix.of fun i j ↦ f (Expr.denote (M i j))).det := by
  rw [determinantSource_binding]
  exact AlgHom.map_det f (Matrix.of fun i j : Fin n ↦ Expr.denote (M i j))
/-- Check byte bounds with a single high-bit mask. -/
def byteCheck (n a : Nat) : Bool :=
  decide (a < 2 ^ (8 * n)) && (a &&& QcrSeedTraceCert.limbMask 8 7 n == 0)

theorem byteCheck_sound (n a : Nat) (hc : byteCheck n a = true) : ByteBound n a := by
  simp only [byteCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1, ?_⟩
  have hmask := Nat.eq_of_beq_eq_true hc.2
  intro j hj
  let v := (a / 2 ^ (8 * j)) % 256
  change v < 2 ^ 7
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  by_cases hbw : b < 8
  · have hm := limbMask_testBit 8 7 n (by decide) (by decide) hj hb hbw
    have hz : (a &&& QcrSeedTraceCert.limbMask 8 7 n).testBit (8 * j + b) = false := by
      rw [hmask]
      simp
    rw [Nat.testBit_and, hm, Bool.and_true] at hz
    have he : v.testBit b = a.testBit (8 * j + b) := by
      simp only [v, show 256 = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow, hbw, decide_true, Bool.true_and, Nat.add_comm]
    exact he.trans hz
  · have hv : v < 2 ^ 8 := Nat.mod_lt _ (by decide)
    exact Nat.testBit_lt_two_pow (hv.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

end QcrSeedTraceTableNGmp
