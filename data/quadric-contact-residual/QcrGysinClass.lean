import Proposal.QcrCurveSmoothFiber
import Proposal.QcrSupportDivisor
import Proposal.QcrHypersurfaceResidue
import Proposal.QcrHypersurfaceBridge
import HodgeComputer.Constructions.CechDeRham.ResidueTraceBinding
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Geometry for the supported Pfaffian incidence class

The constructions below use the actual Pfaffian coefficient field and incidence equations.
The three-generator statements are statements about ideals, not assertions of regularity.

The ambient fibre product uses `QcrHypersurfaceBridge.genericX`. The two normalized projective
curve-chart maps glue to the global incidence morphism `iC`. The complement of its
scheme-theoretic image has a finite affine cover and contains the divisor complement.
Consequently every degree-six class supported on this image restricts to zero there.
Closed immersion, transition matrices, and ambient purity still require proofs; the
global fundamental class has not yet been constructed.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrCurveSmooth QcrSupportDivisor
open HodgeComputer.CechDeRham

namespace QcrGysinClass

/-- A vector field taking `t` to one makes every element annihilated by `t`
divisible by all powers of `t`. -/
theorem exists_pow_mul_eq_of_derivation_one
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (t : A) (hδ : δ t = 1)
    (x : A) (hx : t * x = 0) (n : ℕ) : ∃ y : A, t ^ n * y = x := by
  induction n with
  | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have hyzero : t ^ (n + 1) * y = 0 := by
      rw [pow_succ', mul_assoc, hy, hx]
    have hder : t ^ (n + 1) * δ y + ((n + 1 : ℕ) : A) * x = 0 := by
      calc
        _ = δ (t ^ (n + 1) * y) := by
          simp only [δ.leibniz, δ.leibniz_pow, hδ, Nat.add_sub_cancel,
            nsmul_eq_mul, smul_eq_mul, mul_one]
          rw [← hy]
          ring
        _ = 0 := (congrArg δ hyzero).trans (map_zero δ)
    obtain ⟨u, hu⟩ : IsUnit (((n + 1 : ℕ) : A)) := by
      have hc : IsUnit (((n + 1 : ℕ) : K)) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      simpa only [map_natCast] using hc.map (algebraMap K A)
    have heq : (u : A) * x = -(t ^ (n + 1) * δ y) := by
      rw [hu]
      exact eq_neg_of_add_eq_zero_right hder
    refine ⟨-(↑u⁻¹ : A) * δ y, ?_⟩
    calc
      _ = (↑u⁻¹ : A) * (-(t ^ (n + 1) * δ y)) := by ring
      _ = (↑u⁻¹ : A) * ((u : A) * x) := congrArg ((↑u⁻¹ : A) * ·) heq.symm
      _ = x := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- A coordinate with a dual vector field is a non-zero-divisor in a noetherian
algebra over a characteristic-zero field. -/
theorem mul_eq_zero_of_derivation_one
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (δ : Derivation K A A) (t : A) (hδ : δ t = 1)
    (x : A) (hx : t * x = 0) : x = 0 := by
  let μ : Module.End A A := LinearMap.mulLeft A t
  have hpow (n : ℕ) (y : A) : (μ ^ n) y = t ^ n * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change t * (μ ^ n) y = t ^ (n + 1) * y
      rw [ih, pow_succ', mul_assoc]
  obtain ⟨n, hdisj, hn⟩ :=
    ((Module.End.eventually_disjoint_ker_pow_range_pow μ).and
      (Filter.eventually_ge_atTop 1)).exists
  apply Submodule.disjoint_def.mp hdisj x
  · apply LinearMap.mem_ker.mpr
    rw [hpow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    calc
      _ = t ^ m * (t * x) := by rw [pow_succ']; ring
      _ = 0 := by rw [hx, mul_zero]
  · obtain ⟨y, hy⟩ := exists_pow_mul_eq_of_derivation_one δ t hδ x hx n
    exact ⟨y, (hpow n y).trans hy⟩

/-- Dual coordinate vector fields imply permutable regularity in a noetherian
algebra over a characteristic-zero field. -/
theorem isPermRegular_of_dual_derivations
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] {c : ℕ} (t : Fin c → A)
    (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0) : IsPermRegular A t := by
  classical
  intro S i hi x hx
  let I : Ideal A := Ideal.span (t '' (S : Set (Fin c)))
  have hstable (y : A) (hy : y ∈ I) : δ i y ∈ I := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      have hij : i ≠ j := by
        intro hij
        exact hi (hij.symm ▸ hj)
      rw [hδ, ite_eq_right hij]
      exact I.zero_mem
    | zero => simpa only [map_zero] using I.zero_mem
    | add y z _ _ hy hz => simpa only [map_add] using I.add_mem hy hz
    | smul a y hy ih =>
      change δ i (a * y) ∈ I
      rw [(δ i).leibniz]
      exact I.add_mem (I.mul_mem_left a ih) (I.mul_mem_right _ hy)
  let π : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  have hd (y : A) (hy : π y = 0) : π (δ i y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (hstable y (Ideal.Quotient.eq_zero_iff_mem.mp hy))
  let δq : Derivation K (A ⧸ I) (A ⧸ I) :=
    Derivation.liftOfSurjective (f := π) Ideal.Quotient.mk_surjective hd
  have hδq : δq (π (t i)) = 1 := by
    exact (Derivation.liftOfSurjective_apply (f := π) Ideal.Quotient.mk_surjective
      hd (t i)).trans (by simp only [hδ, ite_true, map_one])
  have hxq : π (t i) * π x = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (mul_eq_zero_of_derivation_one δq (π (t i)) hδq (π x) hxq)

/-- On a noetherian characteristic-zero algebra, coordinate differentials extending
to a free basis already imply permutable regularity of the coordinates. -/
theorem isPermRegular_of_differentialBasis
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] {c : ℕ} (t : Fin c → A) {ι : Type*}
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K A (t i)) :
    IsPermRegular A t := by
  classical
  let δ (i : Fin c) : Derivation K A A :=
    (b.coord (Sum.inl i)).compDer (KaehlerDifferential.D K A)
  apply isPermRegular_of_dual_derivations t δ
  intro i j
  change b.repr (KaehlerDifferential.D K A (t j)) (Sum.inl i) =
    if i = j then 1 else 0
  rw [← hb j]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, Sum.inl.injEq, eq_comm]

section ComplementMatrices

open scoped Matrix

/-- An explicit matrix taking `(1, 0, 0)` to a triple of equations. -/
def unitFirstMatrix {A : Type*} [CommRing A] (t : Fin 3 → A) :
    Matrix (Fin 3) (Fin 3) A :=
  !![t 0, 0, 0; t 1, 1, 0; t 2, 0, 1]

theorem unitFirstMatrix_det {A : Type*} [CommRing A] (t : Fin 3 → A) :
    (unitFirstMatrix t).det = t 0 := by
  simp [unitFirstMatrix, Matrix.det_fin_three]

theorem unitFirstMatrix_mulVec {A : Type*} [CommRing A] (t : Fin 3 → A) :
    (unitFirstMatrix t).mulVec ![1, 0, 0] = t := by
  ext i
  fin_cases i <;> simp [unitFirstMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The inverse row normalization when the first equation is a unit. -/
def unitFirstInverse {A : Type*} [CommRing A] (t : Fin 3 → A) (u : Aˣ) :
    Matrix (Fin 3) (Fin 3) A :=
  !![↑u⁻¹, 0, 0; -(t 1) * ↑u⁻¹, 1, 0; -(t 2) * ↑u⁻¹, 0, 1]

theorem unitFirstInverse_det {A : Type*} [CommRing A] (t : Fin 3 → A) (u : Aˣ) :
    (unitFirstInverse t u).det = ↑u⁻¹ := by
  simp [unitFirstInverse, Matrix.det_fin_three]

theorem unitFirstInverse_mulVec {A : Type*} [CommRing A]
    (t : Fin 3 → A) (u : Aˣ) (hu : (u : A) = t 0) :
    (unitFirstInverse t u).mulVec t = ![1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [unitFirstInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hu, mul_assoc]

/-- Transition between triples whose first equations are units, as used on
principal opens in the complement of the curve. -/
def unitFirstTransitionMatrix {A : Type*} [CommRing A]
    (t t' : Fin 3 → A) (u' : Aˣ) : Matrix (Fin 3) (Fin 3) A :=
  unitFirstMatrix t * unitFirstInverse t' u'

theorem unitFirstTransitionMatrix_mulVec {A : Type*} [CommRing A]
    (t t' : Fin 3 → A) (u' : Aˣ) (hu' : (u' : A) = t' 0) :
    (unitFirstTransitionMatrix t t' u').mulVec t' = t := by
  rw [unitFirstTransitionMatrix, ← Matrix.mulVec_mulVec,
    unitFirstInverse_mulVec t' u' hu', unitFirstMatrix_mulVec]

theorem unitFirstTransitionMatrix_det_isUnit {A : Type*} [CommRing A]
    (t t' : Fin 3 → A) (u' : Aˣ) (ht : IsUnit (t 0)) :
    IsUnit (unitFirstTransitionMatrix t t' u').det := by
  rw [unitFirstTransitionMatrix, Matrix.det_mul, unitFirstMatrix_det, unitFirstInverse_det]
  exact ht.mul (u'⁻¹).isUnit

end ComplementMatrices

/-- The spectrum of the Pfaffian coefficient field. -/
abbrev P : Scheme.{0} := Spec (CommRingCat.of PfaffianField)

/-- The structure map induced by the actual generic-to-Pfaffian field embedding. -/
def sP : P ⟶ Spec (CommRingCat.of GenericField) :=
  Spec.map (CommRingCat.ofHom genericToPfaffian)

instance sP_isAffineHom : IsAffineHom sP :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom genericToPfaffian)))

/-- The incidence curve has the required structure map to the coefficient spectrum. -/
abbrev curveToP : genericCurveScheme ⟶ P := genericCurveStructure

theorem curveToP_comp_sP : curveToP ≫ sP = genericCurveToGenericField := rfl

/-- The homogeneous support polynomial is zero on either of the two curve charts. -/
theorem supportDivisorPoly_vanishes_chart (a : Fin 2) :
    chartMap a supportDivisorPoly = 0 := by
  fin_cases a
  · exact supportDivisorPoly_vanishes_chart0
  · exact supportDivisorPoly_vanishes_chart1

/-- The actual generic hypersurface equation vanishes on each curve chart. -/
theorem genericF_vanishes_chart (a : Fin 2) : chartMap a genericF = 0 :=
  curveAffineQuotient_curve a pfaffianGenericF pfaffianGenericF_mem_curveIdeal

/-- Coordinate ring of the affine cone over the generic hypersurface. -/
abbrev HypersurfaceConeRing :=
  MvPolynomial (Fin 6) GenericField ⧸ Ideal.span {genericF}

/-- Quotient map for the actual generic equation. -/
def hypersurfaceConeQuotient :
    MvPolynomial (Fin 6) GenericField →+* HypersurfaceConeRing :=
  Ideal.Quotient.mk _

/-- The affine cone, distinct from the projective fourfold. -/
abbrev hypersurfaceCone : Scheme.{0} := Spec (CommRingCat.of HypersurfaceConeRing)

/-- The normalized curve-chart map factors through the hypersurface equation. -/
def hypersurfaceConeToCurveChart (a : Fin 2) :
    HypersurfaceConeRing →+* curveAffineRing a :=
  Ideal.Quotient.lift _ (chartMap a)
    (show Ideal.span {genericF} ≤ RingHom.ker (chartMap a) from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (genericF_vanishes_chart a)))

@[simp]
theorem hypersurfaceConeToCurveChart_quotient (a : Fin 2)
    (f : MvPolynomial (Fin 6) GenericField) :
    hypersurfaceConeToCurveChart a (hypersurfaceConeQuotient f) = chartMap a f := rfl

/-- The affine-cone morphism determined by the normalized coordinates of a curve chart. -/
def curveChartToHypersurfaceCone (a : Fin 2) : curveAffineScheme a ⟶ hypersurfaceCone :=
  Spec.map (CommRingCat.ofHom (hypersurfaceConeToCurveChart a))

/-- Complement of the support polynomial on the affine hypersurface cone. -/
def coneDivisorComplement : hypersurfaceCone.Opens :=
  PrimeSpectrum.basicOpen (hypersurfaceConeQuotient supportDivisorPoly)

theorem curveChartToHypersurfaceCone_preimage_complement (a : Fin 2) :
    curveChartToHypersurfaceCone a ⁻¹ᵁ coneDivisorComplement = ⊥ := by
  rw [curveChartToHypersurfaceCone, coneDivisorComplement, affineBasicOpen_preimage,
    hypersurfaceConeToCurveChart_quotient, supportDivisorPoly_vanishes_chart,
    PrimeSpectrum.basicOpen_zero]
  rfl

/-- The concrete projective hypersurface supplied by the residue bridge. -/
abbrev X_K : Scheme.{0} := QcrHypersurfaceBridge.genericX

abbrev iX := QcrHypersurfaceBridge.iX

abbrev sX := QcrHypersurfaceBridge.sX

abbrev fourfoldCover : FinAffineCover X_K := QcrHypersurfaceBridge.xCover

theorem hX : Nonempty (FinAffineCover X_K) := QcrHypersurfaceBridge.hX

theorem hP : Nonempty (FinAffineCover P) := ⟨FinAffineCover.ofAffine P⟩

/-- The actual fibre product over the generic coefficient field. -/
abbrev ambientXL : Scheme.{0} := pullback sP sX

abbrev prP : ambientXL ⟶ P := pullback.fst sP sX

abbrev prX : ambientXL ⟶ X_K := pullback.snd sP sX

instance prX_isAffineHom : IsAffineHom prX := by
  refine ⟨fun U hU ↦ ?_⟩
  have h := (KProdData.ofPullback sP sX).rect_affine (isAffineOpen_top P) hU
  change IsAffineOpen ((pullback.fst sP sX) ⁻¹ᵁ ⊤ ⊓ (pullback.snd sP sX) ⁻¹ᵁ U) at h
  simpa only [Scheme.Hom.preimage_top, top_inf_eq] using h

def sAmbientXL : ambientXL ⟶ Spec (CommRingCat.of GenericField) := prP ≫ sP

theorem prX_comp_sX : prX ≫ sX = sAmbientXL := pullback.condition.symm

instance ambientXL_isSeparated : ambientXL.IsSeparated :=
  inferInstanceAs (pullback sP sX).IsSeparated

/-- Canonical Künneth product data for the actual fibre product. -/
def ambientProductData : KProdData sP sX sAmbientXL := KProdData.ofPullback sP sX

/-- A finite affine cover of the actual ambient fibre product. -/
def ambientCover : FinAffineCover ambientXL where
  m := fourfoldCover.m
  open_ a := prX ⁻¹ᵁ fourfoldCover.open_ a
  isAffine a := (fourfoldCover.isAffine a).preimage prX
  covers := prX.iSup_preimage_eq_top fourfoldCover.covers

theorem hAmbient : Nonempty (FinAffineCover ambientXL) := ⟨ambientCover⟩

/-- The complement of the homogeneous support polynomial on the projective subscheme. -/
def U_G : X_K.Opens :=
  iX ⁻¹ᵁ Proj.basicOpen (QcrHypersurfaceResidue.ProjGrad GenericField 5) supportDivisorPoly

theorem U_G_isAffineOpen : IsAffineOpen U_G := by
  obtain ⟨d, hd, hG⟩ := supportDivisorPoly_homogeneous
  exact (Proj.isAffineOpen_basicOpen (QcrHypersurfaceResidue.ProjGrad GenericField 5)
    supportDivisorPoly hG hd).preimage iX

instance U_G_isAffine : IsAffine U_G.toScheme := U_G_isAffineOpen

theorem hUG : Nonempty (FinAffineCover U_G.toScheme) :=
  ⟨FinAffineCover.ofAffine U_G.toScheme⟩

/-- The actual open inverse image of the divisor complement in the product. -/
def ambientDivisorComplement : ambientXL.Opens := prX ⁻¹ᵁ U_G

theorem ambientDivisorComplement_isAffineOpen : IsAffineOpen ambientDivisorComplement :=
  U_G_isAffineOpen.preimage prX

instance ambientDivisorComplement_isAffine : IsAffine ambientDivisorComplement.toScheme :=
  ambientDivisorComplement_isAffineOpen

theorem hAmbientDivisorComplement :
    Nonempty (FinAffineCover ambientDivisorComplement.toScheme) :=
  ⟨FinAffineCover.ofAffine ambientDivisorComplement.toScheme⟩

/-- The remaining three generator indices, in increasing order. -/
def threeEquationIndex (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) : Fin 3 ↪o Fin 6 :=
  ((pivotCurveIndices i j).erase r).orderEmbOfFin (three_equations_card i j hij r hr)

theorem range_threeEquationIndex (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) :
    Set.range (threeEquationIndex i j hij r hr) =
      ((pivotCurveIndices i j).erase r : Set (Fin 6)) :=
  Finset.range_orderEmbOfFin _ _

/-- Ordered triples of equations on the actual generic coefficient-refined cone charts. -/
def refinementEquations (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) :
    Fin 3 → FamilyRefinementCone genericParameters i j r :=
  curveGenerators
      ((familyB genericParameters).map (familyRefinementMap genericParameters i j r))
      (familyRefinementMap genericParameters i j r (familyQ genericParameters)) ∘
    threeEquationIndex i j hij r hr

theorem range_refinementEquations (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) :
    Set.range (refinementEquations i j hij r hr) =
      curveGenerators
          ((familyB genericParameters).map (familyRefinementMap genericParameters i j r))
          (familyRefinementMap genericParameters i j r (familyQ genericParameters)) ''
        ((pivotCurveIndices i j).erase r : Set (Fin 6)) := by
  rw [refinementEquations, Set.range_comp, range_threeEquationIndex]

/-- These three displayed equations generate the actual incidence ideal on each refinement.
This ideal equality does not by itself prove that the triple is a regular sequence. -/
theorem incidenceIdeal_eq_span_refinementEquations (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) :
    Ideal.map (familyRefinementMap genericParameters i j r) genericCurveIdeal =
      Ideal.span (Set.range (refinementEquations i j hij r hr)) := by
  rw [range_refinementEquations]
  exact familyRefinement_three_equations genericParameters i j r hr

theorem projectionForms_map (a : Fin 2) :
    MvPolynomial.map genericToPfaffian (projectionForms (R := GenericField) a) =
      projectionForms (R := PfaffianField) a := by
  fin_cases a <;> simp [projectionForms]

theorem chartMap_projectionForms (a : Fin 2) :
    chartMap a (projectionForms (R := GenericField) a) = 1 :=
  (congrArg (curveAffineQuotient a) (projectionForms_map a)).trans
    (curveAffineQuotient_normalization a)

/-- Homogeneous coordinates on the normalized affine curve chart, as global sections. -/
def curveChartCoordinates (a : Fin 2) :
    MvPolynomial (Fin 6) GenericField →+* Γ(curveAffineScheme a, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).inv.hom.comp (chartMap a)

theorem curveChartCoordinates_normalization (a : Fin 2) :
    curveChartCoordinates a (projectionForms (R := GenericField) a) = 1 :=
  (congrArg (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).inv.hom
    (chartMap_projectionForms a)).trans (map_one _)

theorem curveChartCoordinates_irrelevant (a : Fin 2) :
    Ideal.map (curveChartCoordinates a)
      (HomogeneousIdeal.irrelevant (QcrHypersurfaceResidue.ProjGrad GenericField 5)).toIdeal =
        ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← curveChartCoordinates_normalization a]
  exact Ideal.mem_map_of_mem (curveChartCoordinates a)
    (HomogeneousIdeal.mem_irrelevant_of_mem (QcrHypersurfaceResidue.ProjGrad GenericField 5)
      (by decide : 0 < (1 : ℕ)) (projectionForms_homogeneous a))

abbrev projectiveGrading := QcrHypersurfaceResidue.ProjGrad GenericField 5

abbrev ProjectiveAway (t : GenericSpatialPoly) :=
  HomogeneousLocalization.Away projectiveGrading t

/-- Evaluate homogeneous fractions at coordinates where the denominator has inverse `v`. -/
def homogeneousAwayEval {B : Type} [CommRing B] (f : GenericSpatialPoly →+* B)
    (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1) : ProjectiveAway t →+* B :=
  (Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)).comp
    (algebraMap (ProjectiveAway t) (Localization.Away t))

theorem homogeneousAwayEval_mk {B : Type} [CommRing B] (f : GenericSpatialPoly →+* B)
    (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1) {d : ℕ}
    (ht : t ∈ projectiveGrading d) (n : ℕ) (p : GenericSpatialPoly)
    (hp : p ∈ projectiveGrading (n • d)) :
    homogeneousAwayEval f t v hv (HomogeneousLocalization.Away.mk projectiveGrading ht n p hp) =
      f p * v ^ n :=
  Localization.awayLift_mk f t p v hv n

/-- A common homogeneous rescaling cancels between the numerator and denominator. -/
theorem homogeneousAwayEval_eq_of_rescaling {B : Type} [CommRing B]
    (f g : GenericSpatialPoly →+* B) (t : GenericSpatialPoly)
    (v w : B) (hv : f t * v = 1) (hw : g t * w = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (c : B)
    (hscale : ∀ (n : ℕ) (p : GenericSpatialPoly), p ∈ projectiveGrading n →
      g p = c ^ n * f p) :
    homogeneousAwayEval g t w hw = homogeneousAwayEval f t v hv := by
  have hinv : c ^ d * w = v := by
    apply (isUnit_iff_exists_inv.mpr ⟨v, hv⟩ : IsUnit (f t)).mul_left_cancel
    calc
      f t * (c ^ d * w) = (c ^ d * f t) * w := by ring
      _ = g t * w := by rw [hscale d t ht]
      _ = 1 := hw
      _ = f t * v := hv.symm
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective projectiveGrading ht z
  rw [homogeneousAwayEval_mk, homogeneousAwayEval_mk, hscale _ _ hp]
  calc
    (c ^ (n • d) * f p) * w ^ n = f p * (c ^ d * w) ^ n := by
      simp only [nsmul_eq_mul, Nat.cast_id]
      rw [Nat.mul_comm n d, pow_mul, mul_pow]
      ring
    _ = f p * v ^ n := by rw [hinv]

theorem ringHom_map_inverse {B D : Type} [CommRing B] [CommRing D]
    (q : B →+* D) {a b : B} (h : a * b = 1) : q a * q b = 1 :=
  (map_mul q a b).symm.trans ((congrArg q h).trans (map_one q))

theorem ringHom_product_inverse {B : Type} [CommRing B] (f : GenericSpatialPoly →+* B)
    (t s : GenericSpatialPoly) (v w : B) (hv : f t * v = 1) (hw : f s * w = 1) :
    f (t * s) * (v * w) = 1 := by
  calc
    f (t * s) * (v * w) = (f t * v) * (f s * w) := by rw [map_mul]; ring
    _ = 1 := by rw [hv, hw, one_mul]

/-- Evaluating homogeneous fractions commutes with a homomorphism of target rings. -/
theorem homogeneousAwayEval_comp {B D : Type} [CommRing B] [CommRing D]
    (f : GenericSpatialPoly →+* B) (q : B →+* D) (t : GenericSpatialPoly)
    (v : B) (hv : f t * v = 1) {d : ℕ} (ht : t ∈ projectiveGrading d) :
    q.comp (homogeneousAwayEval f t v hv) =
      homogeneousAwayEval (q.comp f) t (q v) (ringHom_map_inverse q hv) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective projectiveGrading ht z
  change q (homogeneousAwayEval f t v hv
    (HomogeneousLocalization.Away.mk projectiveGrading ht n p hp)) = _
  rw [homogeneousAwayEval_mk, homogeneousAwayEval_mk, map_mul, map_pow]
  rfl

/-- The homogeneous evaluation is unchanged when a second invertible denominator is inserted. -/
theorem homogeneousAwayEval_awayMap {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t s : GenericSpatialPoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d e : ℕ} (ht : t ∈ projectiveGrading d) (hs : s ∈ projectiveGrading e) :
    (homogeneousAwayEval f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)).comp
      (HomogeneousLocalization.awayMap projectiveGrading hs rfl) =
        homogeneousAwayEval f t v hv := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective projectiveGrading ht z
  change homogeneousAwayEval f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)
    (HomogeneousLocalization.awayMap projectiveGrading hs rfl
      (HomogeneousLocalization.Away.mk projectiveGrading ht n p hp)) = _
  rw [HomogeneousLocalization.awayMap_mk, homogeneousAwayEval_mk,
    homogeneousAwayEval_mk, map_mul, map_pow]
  calc
    (f p * f s ^ n) * (v * w) ^ n = (f p * v ^ n) * (f s * w) ^ n := by
      rw [mul_pow, mul_pow]
      ring
    _ = f p * v ^ n := by rw [hw, one_pow, mul_one]

/-- A projective map from an affine scheme with a chosen invertible homogeneous denominator. -/
def normalizedProjectiveMap {B : Type} [CommRing B] (f : GenericSpatialPoly →+* B)
    (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d) :
    Spec (CommRingCat.of B) ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 :=
  Spec.map (CommRingCat.ofHom (homogeneousAwayEval f t v hv)) ≫
    Proj.awayι projectiveGrading t ht hd

theorem normalizedProjectiveMap_comp {B D : Type} [CommRing B] [CommRing D]
    (f : GenericSpatialPoly →+* B) (q : B →+* D) (t : GenericSpatialPoly)
    (v : B) (hv : f t * v = 1) {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom q) ≫ normalizedProjectiveMap f t v hv ht hd =
      normalizedProjectiveMap (q.comp f) t (q v) (ringHom_map_inverse q hv) ht hd := by
  unfold normalizedProjectiveMap
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousAwayEval_comp f q t v hv ht]

theorem normalizedProjectiveMap_change_denominator {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t s : GenericSpatialPoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d e : ℕ} (ht : t ∈ projectiveGrading d) (hs : s ∈ projectiveGrading e)
    (hd : 0 < d) :
    normalizedProjectiveMap f t v hv ht hd =
      normalizedProjectiveMap f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)
        (SetLike.mul_mem_graded ht hs) (Nat.add_pos_left hd e) := by
  unfold normalizedProjectiveMap
  rw [← Proj.SpecMap_awayMap_awayι (𝒜 := projectiveGrading) ht hd hs rfl,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousAwayEval_awayMap f t s v w hv hw ht hs]

theorem normalizedProjectiveMap_eq_of_rescaling {B : Type} [CommRing B]
    (f g : GenericSpatialPoly →+* B) (t : GenericSpatialPoly)
    (v w : B) (hv : f t * v = 1) (hw : g t * w = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d) (c : B)
    (hscale : ∀ (n : ℕ) (p : GenericSpatialPoly), p ∈ projectiveGrading n →
      g p = c ^ n * f p) :
    normalizedProjectiveMap g t w hw ht hd = normalizedProjectiveMap f t v hv ht hd :=
  congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u) ≫ Proj.awayι projectiveGrading t ht hd)
    (homogeneousAwayEval_eq_of_rescaling f g t v w hv hw ht c hscale)

theorem normalizedProjectiveMap_congr {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t s : GenericSpatialPoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (hs : s ∈ projectiveGrading d)
    (hd : 0 < d) (hts : t = s) (hvw : v = w) :
    normalizedProjectiveMap f t v hv ht hd = normalizedProjectiveMap f s w hw hs hd := by
  subst s
  subst w
  rfl

theorem normalizedProjectiveMap_preimage_eq_bot {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t : GenericSpatialPoly) (v : B)
    (hv : f t * v = 1) {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d)
    (G : GenericSpatialPoly) {e : ℕ} (hG : G ∈ projectiveGrading e) (he : 0 < e)
    (hfG : f G = 0) :
    normalizedProjectiveMap f t v hv ht hd ⁻¹ᵁ Proj.basicOpen projectiveGrading G = ⊥ := by
  rw [normalizedProjectiveMap, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen projectiveGrading ht hd hG he, affineBasicOpen_preimage]
  simp only [HomogeneousLocalization.Away.isLocalizationElem, homogeneousAwayEval_mk,
    map_pow, hfG, zero_pow (Nat.ne_of_gt hd), zero_mul, PrimeSpectrum.basicOpen_zero]
  rfl

/-- On a chart normalized by a linear form, homogeneous nonvanishing is ordinary
nonvanishing of the evaluated polynomial. -/
theorem normalizedProjectiveMap_preimage_basicOpen_one {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t : GenericSpatialPoly) (ht : t ∈ projectiveGrading 1)
    (hv : f t * (1 : B) = 1) (G : GenericSpatialPoly)
    {e : ℕ} (hG : G ∈ projectiveGrading e) (he : 0 < e) :
    normalizedProjectiveMap f t 1 hv ht Nat.zero_lt_one ⁻¹ᵁ
      Proj.basicOpen projectiveGrading G = PrimeSpectrum.basicOpen (f G) := by
  rw [normalizedProjectiveMap, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen projectiveGrading ht Nat.zero_lt_one hG he,
    affineBasicOpen_preimage]
  simp only [HomogeneousLocalization.Away.isLocalizationElem, homogeneousAwayEval_mk,
    pow_one, one_pow, mul_one]
  rfl

theorem projectionForms_mem_grading (a : Fin 2) :
    projectionForms (R := GenericField) a ∈ projectiveGrading 1 :=
  projectionForms_homogeneous a

theorem chartMap_inverse_one (a : Fin 2) :
    chartMap a (projectionForms (R := GenericField) a) * (1 : curveAffineRing a) = 1 :=
  (mul_one _).trans (chartMap_projectionForms a)

/-- The projective map given by the actual six normalized coordinates of a curve chart. -/
def curveChartToProjective (a : Fin 2) :
    curveAffineScheme a ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 :=
  normalizedProjectiveMap (chartMap a) (projectionForms (R := GenericField) a) 1
    (chartMap_inverse_one a) (projectionForms_mem_grading a)
    Nat.zero_lt_one

/-- The projective open on which the chosen projection form is nonzero. -/
def projectionOpen (a : Fin 2) :
    (QcrHypersurfaceResidue.ProjSpace GenericField 5).Opens :=
  Proj.basicOpen projectiveGrading (projectionForms (R := GenericField) a)

theorem curveChartToProjective_preimage_projectionOpen (a b : Fin 2) :
    curveChartToProjective a ⁻¹ᵁ projectionOpen b =
      PrimeSpectrum.basicOpen (chartMap a (projectionForms (R := GenericField) b)) :=
  @normalizedProjectiveMap_preimage_basicOpen_one (curveAffineRing a) inferInstance
    (chartMap a) (projectionForms (R := GenericField) a) (projectionForms_mem_grading a)
    (chartMap_inverse_one a) (projectionForms (R := GenericField) b)
    1 (projectionForms_mem_grading b) Nat.zero_lt_one

theorem curveChartCoordinates_support (a : Fin 2) :
    curveChartCoordinates a supportDivisorPoly = 0 :=
  (congrArg (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).inv.hom
    (supportDivisorPoly_vanishes_chart a)).trans (map_zero _)

/-- Both actual projective curve-chart maps avoid the complement of the support divisor. -/
theorem curveChartToProjective_preimage_supportOpen (a : Fin 2) :
    curveChartToProjective a ⁻¹ᵁ QcrHypersurfaceBridge.supportOpen = ⊥ := by
  obtain ⟨d, hd, hG⟩ := supportDivisorPoly_homogeneous
  dsimp only [curveChartToProjective, QcrHypersurfaceBridge.supportOpen,
    QcrHypersurfaceResidue.projOpenH]
  exact @normalizedProjectiveMap_preimage_eq_bot (curveAffineRing a) inferInstance (chartMap a)
    (projectionForms (R := GenericField) a) 1
    (chartMap_inverse_one a) 1 (projectionForms_mem_grading a)
    Nat.zero_lt_one supportDivisorPoly d
    (show supportDivisorPoly ∈ projectiveGrading d from hG) hd
    (supportDivisorPoly_vanishes_chart a)

/-- The support-to-ordinary map vanishes on the divisor complement whenever that open
factors through the given support complement. The inclusion is an explicit hypothesis. -/
theorem supportedClass_restrict_divisorComplement_eq_zero
    (W : ambientXL.Opens) (hW : Nonempty (FinAffineCover W.toScheme))
    (hle : ambientDivisorComplement ≤ W)
    (z : H_dR_support (j := W.ι) (sX := sAmbientXL) rfl hAmbient hW 6) :
    H_dR_pullback (f := ambientDivisorComplement.ι) (sY := sAmbientXL) rfl
      hAmbientDivisorComplement hAmbient 6
      (H_dR_support_to_H_dR rfl hAmbient hW 6 z) = 0 :=
  H_dR_pullback_support_to_H_dR_of_factor rfl rfl
    (g := ambientXL.homOfLE hle) (ambientXL.homOfLE_ι hle)
    hAmbient hW hAmbientDivisorComplement 6 z

theorem normalizedProjectiveMap_comp_one {B D : Type} [CommRing B] [CommRing D]
    (f : GenericSpatialPoly →+* B) (q : B →+* D) (t : GenericSpatialPoly)
    (hf : f t = 1) (hgf : (q.comp f) t = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom q) ≫
        normalizedProjectiveMap f t 1 ((mul_one _).trans hf) ht hd =
      normalizedProjectiveMap (q.comp f) t 1 ((mul_one _).trans hgf) ht hd :=
  (normalizedProjectiveMap_comp f q t 1 ((mul_one _).trans hf) ht hd).trans
    (normalizedProjectiveMap_congr (q.comp f) t t (q 1) 1
      (ringHom_map_inverse q ((mul_one _).trans hf)) ((mul_one _).trans hgf)
      ht ht hd rfl (map_one q))

theorem chartMap_other_projection (a : Fin 2) :
    chartMap a (projectionForms (R := GenericField) (oppositeChart a)) =
      curveAffineOtherCoordinate a :=
  congrArg (curveAffineQuotient a) (projectionForms_map (oppositeChart a))

abbrev overlapCoordinates0 : GenericSpatialPoly →+* curveOverlapRing :=
  overlapLeft.toRingHom.comp (chartMap 0)

abbrev overlapCoordinates1 : GenericSpatialPoly →+* curveOverlapRing :=
  overlapRight.toRingHom.comp (chartMap 1)

def overlapInverse : curveOverlapRing := curveOverlapInverse 0

theorem overlapCoordinates_rescale (n : ℕ) (p : GenericSpatialPoly)
    (hp : p ∈ projectiveGrading n) :
    overlapCoordinates1 p = overlapInverse ^ n * overlapCoordinates0 p := by
  change curveOverlapChartMap 0 (curveAffineQuotient 1 (MvPolynomial.map genericToPfaffian p)) =
    curveOverlapInverse 0 ^ n * curveOverlapPolynomialMap 0 (MvPolynomial.map genericToPfaffian p)
  exact (curveOverlapChartMap_quotient 0 (MvPolynomial.map genericToPfaffian p)).trans
    (curveOverlapScale_homogeneous 0 _ n
      ((show p.IsHomogeneous n from hp).map genericToPfaffian))

theorem overlapCoordinates0_first :
    overlapCoordinates0 (projectionForms (R := GenericField) 0) = 1 :=
  (congrArg overlapLeft (chartMap_projectionForms 0)).trans (map_one overlapLeft)

theorem overlapCoordinates1_second :
    overlapCoordinates1 (projectionForms (R := GenericField) 1) = 1 :=
  (congrArg overlapRight (chartMap_projectionForms 1)).trans (map_one overlapRight)

theorem overlapCoordinates0_other_inverse :
    overlapCoordinates0 (projectionForms (R := GenericField) 1) * overlapInverse = 1 := by
  change overlapLeft (chartMap 0 (projectionForms (R := GenericField) (oppositeChart 0))) *
    overlapInverse = 1
  rw [chartMap_other_projection]
  change curveOverlapLocalizationMap 0 (curveAffineOtherCoordinate 0) * curveOverlapInverse 0 = 1
  exact curveOverlapInverse_mul 0

theorem overlapCoordinates1_other_inverse :
    overlapCoordinates1 (projectionForms (R := GenericField) 0) *
      overlapCoordinates0 (projectionForms (R := GenericField) 1) = 1 := by
  have h := overlapCoordinates_rescale 1 (projectionForms (R := GenericField) 0)
    (projectionForms_mem_grading 0)
  rw [pow_one, overlapCoordinates0_first, mul_one] at h
  rw [h, mul_comm]
  exact overlapCoordinates0_other_inverse

theorem curveChartToProjective_overlap_left :
    curveOverlapInclusion0 ≫ curveChartToProjective 0 =
      normalizedProjectiveMap overlapCoordinates0 (projectionForms (R := GenericField) 0) 1
        ((mul_one _).trans overlapCoordinates0_first) (projectionForms_mem_grading 0)
        Nat.zero_lt_one :=
  (congrArg (fun z : curveOverlapScheme ⟶ curveAffineScheme 0 ↦ z ≫ curveChartToProjective 0)
    spec_overlapLeft.symm).trans
    (@normalizedProjectiveMap_comp_one curveAffineRing0 curveOverlapRing inferInstance inferInstance
      (chartMap 0) overlapLeft.toRingHom (projectionForms (R := GenericField) 0)
      (chartMap_projectionForms 0) overlapCoordinates0_first 1
      (projectionForms_mem_grading 0) Nat.zero_lt_one)

theorem curveChartToProjective_overlap_right :
    curveOverlapInclusion1 ≫ curveChartToProjective 1 =
      normalizedProjectiveMap overlapCoordinates1 (projectionForms (R := GenericField) 1) 1
        ((mul_one _).trans overlapCoordinates1_second) (projectionForms_mem_grading 1)
        Nat.zero_lt_one :=
  (congrArg (fun z : curveOverlapScheme ⟶ curveAffineScheme 1 ↦ z ≫ curveChartToProjective 1)
    spec_overlapRight.symm).trans
    (@normalizedProjectiveMap_comp_one curveAffineRing1 curveOverlapRing inferInstance inferInstance
      (chartMap 1) overlapRight.toRingHom (projectionForms (R := GenericField) 1)
      (chartMap_projectionForms 1) overlapCoordinates1_second 1
      (projectionForms_mem_grading 1) Nat.zero_lt_one)

/-- Homogeneous rescaling gives agreement of the two actual projective chart maps. -/
theorem curveChartToProjective_overlap :
    curveOverlapInclusion0 ≫ curveChartToProjective 0 =
      curveOverlapInclusion1 ≫ curveChartToProjective 1 := by
  let t0 : GenericSpatialPoly := projectionForms (R := GenericField) 0
  let t1 : GenericSpatialPoly := projectionForms (R := GenericField) 1
  let u : curveOverlapRing := overlapInverse
  let a : curveOverlapRing := overlapCoordinates0 t1
  have ht0 : t0 ∈ projectiveGrading 1 := projectionForms_mem_grading 0
  have ht1 : t1 ∈ projectiveGrading 1 := projectionForms_mem_grading 1
  have ht01 : t0 * t1 ∈ projectiveGrading 2 := SetLike.mul_mem_graded ht0 ht1
  have ht10 : t1 * t0 ∈ projectiveGrading 2 := SetLike.mul_mem_graded ht1 ht0
  have hv00 : overlapCoordinates0 t0 * (1 : curveOverlapRing) = 1 :=
    (mul_one _).trans overlapCoordinates0_first
  have hv11 : overlapCoordinates1 t1 * (1 : curveOverlapRing) = 1 :=
    (mul_one _).trans overlapCoordinates1_second
  have hv01 : overlapCoordinates0 t1 * u = 1 := overlapCoordinates0_other_inverse
  have hv10 : overlapCoordinates1 t0 * a = 1 := overlapCoordinates1_other_inverse
  have hv0 : overlapCoordinates0 (t0 * t1) * (1 * u) = 1 :=
    ringHom_product_inverse overlapCoordinates0 t0 t1 1 u hv00 hv01
  have hv1rev : overlapCoordinates1 (t1 * t0) * (1 * a) = 1 :=
    ringHom_product_inverse overlapCoordinates1 t1 t0 1 a hv11 hv10
  have hv1 : overlapCoordinates1 (t0 * t1) * (1 * a) = 1 :=
    (congrArg (fun t ↦ overlapCoordinates1 t * (1 * a)) (mul_comm t0 t1)).trans hv1rev
  refine curveChartToProjective_overlap_left.trans
    (Eq.trans ?_ curveChartToProjective_overlap_right.symm)
  calc
    normalizedProjectiveMap overlapCoordinates0 t0 1 hv00 ht0 Nat.zero_lt_one =
        normalizedProjectiveMap overlapCoordinates0 (t0 * t1) (1 * u) hv0 ht01
          (by decide) :=
      @normalizedProjectiveMap_change_denominator curveOverlapRing inferInstance
        overlapCoordinates0 t0 t1 1 u hv00 hv01 1 1 ht0 ht1 Nat.zero_lt_one
    _ = normalizedProjectiveMap overlapCoordinates1 (t0 * t1) (1 * a) hv1 ht01
        (by decide) :=
      (@normalizedProjectiveMap_eq_of_rescaling curveOverlapRing inferInstance
        overlapCoordinates0 overlapCoordinates1 (t0 * t1) (1 * u) (1 * a) hv0 hv1
        2 ht01 (by decide) u overlapCoordinates_rescale).symm
    _ = normalizedProjectiveMap overlapCoordinates1 (t1 * t0) (1 * a) hv1rev ht10
        (by decide) :=
      @normalizedProjectiveMap_congr curveOverlapRing inferInstance overlapCoordinates1
        (t0 * t1) (t1 * t0) (1 * a) (1 * a) hv1 hv1rev 2 ht01 ht10 (by decide)
        (mul_comm t0 t1) rfl
    _ = normalizedProjectiveMap overlapCoordinates1 t1 1 hv11 ht1 Nat.zero_lt_one :=
      (@normalizedProjectiveMap_change_denominator curveOverlapRing inferInstance
        overlapCoordinates1 t1 t0 1 a hv11 hv10 1 1 ht1 ht0 Nat.zero_lt_one).symm

def curveProjectivePiece (k : WidePushoutShape (Fin 2)) :
    curveGluingDiagram.obj k ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 :=
  match k with
  | none => curveOverlapInclusion0 ≫ curveChartToProjective 0
  | some a => curveChartToProjective a

theorem curveProjectivePiece_compat (a : Fin 2) :
    curveOverlapInclusion a ≫ curveProjectivePiece (some a) = curveProjectivePiece none := by
  fin_cases a
  · rfl
  · exact curveChartToProjective_overlap.symm

def curveProjectiveCocone : Cocone curveGluingDiagram where
  pt := QcrHypersurfaceResidue.ProjSpace GenericField 5
  ι := {
    app := curveProjectivePiece
    naturality := by
      intro a b f
      cases f with
      | id a =>
        change (𝟙 _) ≫ curveProjectivePiece a = curveProjectivePiece a ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init a =>
        change curveOverlapInclusion a ≫ curveProjectivePiece (some a) = curveProjectivePiece none
        exact curveProjectivePiece_compat a }

/-- The global map given by the six homogeneous coordinates of the incidence curve. -/
def genericCurveToProjective :
    genericCurveScheme ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 :=
  colimit.desc curveGluingDiagram curveProjectiveCocone

theorem genericCurveChart_toProjective (a : Fin 2) :
    genericCurveChart a ≫ genericCurveToProjective = curveChartToProjective a :=
  colimit.ι_desc curveProjectiveCocone (some a)

/-- The two projective normalization opens recover exactly the original curve charts. -/
theorem genericCurveToProjective_preimage_projectionOpen (b : Fin 2) :
    genericCurveToProjective ⁻¹ᵁ projectionOpen b = genericCurveOpen b := by
  apply opens_eq_of_cover curveOpenCover
  intro a
  change genericCurveChart a ⁻¹ᵁ (genericCurveToProjective ⁻¹ᵁ projectionOpen b) =
    genericCurveChart a ⁻¹ᵁ genericCurveOpen b
  rw [← Scheme.Hom.comp_preimage, genericCurveChart_toProjective,
    curveChartToProjective_preimage_projectionOpen]
  fin_cases a <;> fin_cases b
  · rw [chartMap_projectionForms, PrimeSpectrum.basicOpen_one]
    exact (Scheme.Hom.preimage_opensRange (genericCurveChart 0)).symm
  · exact (congrArg PrimeSpectrum.basicOpen (chartMap_other_projection 0)).trans
      (curveOverlapInclusion0_range.symm.trans
        (preimage_range_of_isPullback _ _ _ _ genericCurveCharts_isPullback.flip).symm)
  · exact (congrArg PrimeSpectrum.basicOpen (chartMap_other_projection 1)).trans
      (curveOverlapInclusion1_range.symm.trans genericCurveChart_preimage.symm)
  · rw [chartMap_projectionForms, PrimeSpectrum.basicOpen_one]
    exact (Scheme.Hom.preimage_opensRange (genericCurveChart 1)).symm

theorem genericCurveToProjective_preimage_eq_bot
    (U : (QcrHypersurfaceResidue.ProjSpace GenericField 5).Opens)
    (hU : ∀ a : Fin 2, curveChartToProjective a ⁻¹ᵁ U = ⊥) :
    genericCurveToProjective ⁻¹ᵁ U = ⊥ :=
  opens_eq_of_cover curveOpenCover _ _ (fun a ↦
    (Scheme.Hom.comp_preimage (genericCurveChart a) genericCurveToProjective U).symm.trans
      ((congrArg (fun f : curveAffineScheme a ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 ↦
          f ⁻¹ᵁ U) (genericCurveChart_toProjective a)).trans
        ((hU a).trans (Scheme.Hom.preimage_bot (genericCurveChart a)).symm)))

theorem genericCurveToProjective_preimage_supportOpen :
    genericCurveToProjective ⁻¹ᵁ QcrHypersurfaceBridge.supportOpen = ⊥ :=
  genericCurveToProjective_preimage_eq_bot _ curveChartToProjective_preimage_supportOpen

theorem curveChartToProjective_preimage_complementOpen (a : Fin 2) :
    curveChartToProjective a ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen = ⊥ := by
  dsimp only [curveChartToProjective, QcrHypersurfaceBridge.complementOpen,
    QcrHypersurfaceResidue.projOpenH]
  exact @normalizedProjectiveMap_preimage_eq_bot (curveAffineRing a) inferInstance (chartMap a)
    (projectionForms (R := GenericField) a) 1 (chartMap_inverse_one a) 1
    (projectionForms_mem_grading a) Nat.zero_lt_one genericF 6
    (show genericF ∈ projectiveGrading 6 from QcrGriffithsBridge.Euler.genericF_homogeneous)
    (by decide) (genericF_vanishes_chart a)

theorem genericCurveToProjective_preimage_complementOpen :
    genericCurveToProjective ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen = ⊥ :=
  genericCurveToProjective_preimage_eq_bot _ curveChartToProjective_preimage_complementOpen

instance genericCurve_isReduced : AlgebraicGeometry.IsReduced genericCurveScheme :=
  @AlgebraicGeometry.IsReduced.of_openCover genericCurveScheme curveOpenCover
    (fun a ↦ inferInstanceAs (AlgebraicGeometry.IsReduced (curveAffineScheme a)))

theorem genericCurveToProjective_range_subset_closed :
    Set.range genericCurveToProjective ⊆
      (QcrHypersurfaceBridge.hypersurfaceClosed : Set (QcrHypersurfaceResidue.ProjSpace GenericField 5)) := by
  rintro y ⟨x, rfl⟩
  change genericCurveToProjective x ∉ QcrHypersurfaceBridge.complementOpen
  intro hx
  have h : x ∈ genericCurveToProjective ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen := hx
  rw [genericCurveToProjective_preimage_complementOpen] at h
  exact h

theorem genericCurveToProjective_ker_eq :
    genericCurveToProjective.ker = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range genericCurveToProjective)) := by
  have h := Scheme.IdealSheafData.map_vanishingIdeal genericCurveToProjective
    (⊤ : TopologicalSpace.Closeds genericCurveScheme)
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using h

theorem hypersurfaceIdeal_le_curveProjectiveKer :
    QcrHypersurfaceBridge.hypersurfaceIdeal ≤ genericCurveToProjective.ker := by
  rw [genericCurveToProjective_ker_eq]
  exact Scheme.IdealSheafData.vanishingIdeal_antimono
    (TopologicalSpace.Closeds.closure_le.mpr genericCurveToProjective_range_subset_closed)

/-- The global curve map factors through the fixed generic hypersurface scheme. -/
def genericCurveToX : genericCurveScheme ⟶ X_K :=
  genericCurveToProjective.toImage ≫
    Scheme.IdealSheafData.inclusion hypersurfaceIdeal_le_curveProjectiveKer

theorem genericCurveToX_comp_iX : genericCurveToX ≫ iX = genericCurveToProjective :=
  (Category.assoc _ _ _).trans
    ((congrArg (genericCurveToProjective.toImage ≫ ·)
      (Scheme.IdealSheafData.inclusion_subschemeι hypersurfaceIdeal_le_curveProjectiveKer)).trans
      genericCurveToProjective.toImage_imageι)

theorem genericCurveToX_preimage_UG : genericCurveToX ⁻¹ᵁ U_G = ⊥ :=
  (Scheme.Hom.comp_preimage genericCurveToX iX QcrHypersurfaceBridge.supportOpen).symm.trans
    ((congrArg (fun f : genericCurveScheme ⟶ QcrHypersurfaceResidue.ProjSpace GenericField 5 ↦
        f ⁻¹ᵁ QcrHypersurfaceBridge.supportOpen) genericCurveToX_comp_iX).trans
      genericCurveToProjective_preimage_supportOpen)

theorem homogeneousAwayEval_fromZero {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1)
    (c : GenericField) :
    homogeneousAwayEval f t v hv
      (HomogeneousLocalization.fromZeroRingHom projectiveGrading (Submonoid.powers t)
        (QcrHypersurfaceResidue.projZeroEquiv GenericField 5 c)) = f (MvPolynomial.C c) := by
  change Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)
    (Localization.mk (MvPolynomial.C c) 1) = f (MvPolynomial.C c)
  rw [Localization.mk_one_eq_algebraMap]
  exact IsLocalization.Away.lift_eq t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩) _

theorem normalizedProjectiveMap_comp_structure {B : Type} [CommRing B]
    (f : GenericSpatialPoly →+* B) (t : GenericSpatialPoly) (v : B) (hv : f t * v = 1)
    {d : ℕ} (ht : t ∈ projectiveGrading d) (hd : 0 < d) :
    normalizedProjectiveMap f t v hv ht hd ≫
        QcrHypersurfaceResidue.sProjSpace GenericField 5 =
      Spec.map (CommRingCat.ofHom (f.comp MvPolynomial.C)) := by
  unfold normalizedProjectiveMap QcrHypersurfaceResidue.sProjSpace QcrHypersurfaceResidue.sProj
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact homogeneousAwayEval_fromZero f t v hv c

theorem chartMap_comp_C (a : Fin 2) :
    (chartMap a).comp MvPolynomial.C =
      (algebraMap PfaffianField (curveAffineRing a)).comp genericToPfaffian := by
  apply RingHom.ext
  intro c
  change curveAffineQuotient a (MvPolynomial.map genericToPfaffian (MvPolynomial.C c)) = _
  rw [MvPolynomial.map_C]
  exact (curveAffineQuotient a).commutes _

section RelativeCurveCharts

open scoped TensorProduct

/-- Coordinate ring of the projective open normalized by the `a`-th projection form. -/
abbrev projectionChartRing (a : Fin 2) :=
  QcrHypersurfaceResidue.ProjSecAway (QcrHypersurfaceResidue.projZeroEquiv GenericField 5)
    (projectionForms (R := GenericField) a)

/-- Evaluation on the actual curve chart, preserving the generic coefficient field. -/
def projectionChartEval (a : Fin 2) : projectionChartRing a →ₐ[GenericField] curveAffineRing a where
  toRingHom := @homogeneousAwayEval (curveAffineRing a) inferInstance (chartMap a)
    (projectionForms (R := GenericField) a) 1 (chartMap_inverse_one a)
  commutes' c :=
    (@homogeneousAwayEval_fromZero (curveAffineRing a) inferInstance (chartMap a)
      (projectionForms (R := GenericField) a) 1 (chartMap_inverse_one a) c).trans
        (RingHom.congr_fun (chartMap_comp_C a) c)

/-- The ratio `X_j / ℓ_a` on the normalized projective chart. -/
def projectionChartCoordinate (a : Fin 2) (j : Fin 6) : projectionChartRing a :=
  QcrHypersurfaceResidue.ProjSecAway.mk (QcrHypersurfaceResidue.projZeroEquiv GenericField 5)
    (projectionForms_mem_grading a) 1 (MvPolynomial.X j)
    (QcrHypersurfaceResidue.mem_ProjGrad_X GenericField 5 j)

theorem projectionChartEval_coordinate (a : Fin 2) (j : Fin 6) :
    projectionChartEval a (projectionChartCoordinate a j) =
      curveAffineQuotient a (MvPolynomial.X j) := by
  exact (@homogeneousAwayEval_mk (curveAffineRing a) inferInstance (chartMap a)
    (projectionForms (R := GenericField) a) 1 (chartMap_inverse_one a) 1
    (projectionForms_mem_grading a) 1 (MvPolynomial.X j)
    (QcrHypersurfaceResidue.mem_ProjGrad_X GenericField 5 j)).trans (by
      rw [one_pow, mul_one]
      exact congrArg (curveAffineQuotient a) (MvPolynomial.map_X genericToPfaffian j))

/-- Evaluation on the product chart includes all coefficients from the Pfaffian field. -/
def relativeProjectionChartEval (a : Fin 2) :
    PfaffianField ⊗[GenericField] projectionChartRing a →ₐ[GenericField] curveAffineRing a :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom GenericField PfaffianField (curveAffineRing a))
    (projectionChartEval a) (fun x y ↦ @Commute.all (curveAffineRing a) inferInstance
      ((IsScalarTower.toAlgHom GenericField PfaffianField (curveAffineRing a)) x)
      (projectionChartEval a y))

/-- All normalized curve coordinates and all Pfaffian coefficients come from the product chart. -/
theorem relativeProjectionChartEval_surjective (a : Fin 2) :
    Function.Surjective (relativeProjectionChartEval a) := by
  have hX (j : Fin 6) :
      relativeProjectionChartEval a (1 ⊗ₜ[GenericField] projectionChartCoordinate a j) =
        curveAffineQuotient a (MvPolynomial.X j) := by
    rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact projectionChartEval_coordinate a j
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ∃ z, relativeProjectionChartEval a z = curveAffineQuotient a p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c ⊗ₜ[GenericField] (1 : projectionChartRing a), ?_⟩
    rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact ((curveAffineQuotient a).commutes c).symm
  | add p q hp hq =>
    obtain ⟨z, hz⟩ := hp
    obtain ⟨w, hw⟩ := hq
    refine ⟨z + w, ?_⟩
    rw [map_add, hz, hw, map_add]
  | mul_X p j hp =>
    obtain ⟨z, hz⟩ := hp
    refine ⟨z * (1 ⊗ₜ[GenericField] projectionChartCoordinate a j), ?_⟩
    rw [map_mul, hz, hX, map_mul]

/-- The actual normalized curve chart embeds in the corresponding affine product chart. -/
def relativeCurveChart (a : Fin 2) :
    curveAffineScheme a ⟶ pullback (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) :=
  Spec.map (CommRingCat.ofHom (relativeProjectionChartEval a).toRingHom) ≫
    (pullbackSpecIso GenericField PfaffianField (projectionChartRing a)).inv

instance relativeCurveChart_isClosedImmersion (a : Fin 2) :
    IsClosedImmersion (relativeCurveChart a) := by
  have h := @IsClosedImmersion.spec_of_surjective
      (CommRingCat.of (PfaffianField ⊗[GenericField] projectionChartRing a))
      (CommRingCat.of (curveAffineRing a))
      (CommRingCat.ofHom (relativeProjectionChartEval a).toRingHom)
      (relativeProjectionChartEval_surjective a)
  exact @IsClosedImmersion.comp _ _ _ _ _ h inferInstance

theorem relativeCurveChart_comp_fst (a : Fin 2) :
    relativeCurveChart a ≫ pullback.fst (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) =
        affineStructure PfaffianField (curveAffineRing a) := by
  rw [relativeCurveChart, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change relativeProjectionChartEval a (c ⊗ₜ[GenericField] 1) =
    algebraMap PfaffianField (curveAffineRing a) c
  rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem relativeCurveChart_comp_snd (a : Fin 2) :
    relativeCurveChart a ≫ pullback.snd (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) =
        Spec.map (CommRingCat.ofHom (projectionChartEval a).toRingHom) := by
  rw [relativeCurveChart, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change relativeProjectionChartEval a (1 ⊗ₜ[GenericField] y) = projectionChartEval a y
  rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem relativeCurveChart_comp_projective (a : Fin 2) :
    relativeCurveChart a ≫ pullback.snd (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) ≫
        Proj.awayι projectiveGrading (projectionForms (R := GenericField) a)
          (projectionForms_mem_grading a) Nat.zero_lt_one = curveChartToProjective a := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Proj.awayι projectiveGrading (projectionForms (R := GenericField) a)
      (projectionForms_mem_grading a) Nat.zero_lt_one)
        (relativeCurveChart_comp_snd a)).trans rfl)

end RelativeCurveCharts

theorem curveChartToProjective_comp_structure (a : Fin 2) :
    curveChartToProjective a ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 =
      affineStructure PfaffianField (curveAffineRing a) ≫ sP := by
  calc
    curveChartToProjective a ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 =
        Spec.map (CommRingCat.ofHom ((chartMap a).comp MvPolynomial.C)) :=
      @normalizedProjectiveMap_comp_structure (curveAffineRing a) inferInstance (chartMap a)
        (projectionForms (R := GenericField) a) 1 (chartMap_inverse_one a) 1
        (projectionForms_mem_grading a) Nat.zero_lt_one
    _ = Spec.map (CommRingCat.ofHom
        ((algebraMap PfaffianField (curveAffineRing a)).comp genericToPfaffian)) :=
      congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (chartMap_comp_C a)
    _ = affineStructure PfaffianField (curveAffineRing a) ≫ sP := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      rfl

theorem genericCurveToProjective_comp_structure :
    genericCurveToProjective ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 =
      curveToP ≫ sP := by
  refine curveOpenCover.hom_ext _ _ (fun a ↦ ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5)
      (genericCurveChart_toProjective a)).trans
      ((curveChartToProjective_comp_structure a).trans
        ((congrArg (· ≫ sP) (genericCurveChart_structure a).symm).trans
          (Category.assoc _ _ _))))

theorem genericCurveToX_comp_sX : genericCurveToX ≫ sX = curveToP ≫ sP :=
  (Category.assoc genericCurveToX iX (QcrHypersurfaceResidue.sProjSpace GenericField 5)).symm.trans
    ((congrArg (· ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5)
      genericCurveToX_comp_iX).trans genericCurveToProjective_comp_structure)

/-- The global incidence morphism into the actual product over the generic coefficient field. -/
def iC : genericCurveScheme ⟶ ambientXL :=
  pullback.lift curveToP genericCurveToX genericCurveToX_comp_sX.symm

theorem iC_comp_prP : iC ≫ prP = curveToP :=
  pullback.lift_fst curveToP genericCurveToX genericCurveToX_comp_sX.symm

theorem iC_comp_prX : iC ≫ prX = genericCurveToX :=
  pullback.lift_snd curveToP genericCurveToX genericCurveToX_comp_sX.symm

theorem iC_comp_projective : iC ≫ (prX ≫ iX) = genericCurveToProjective :=
  (Category.assoc iC prX iX).symm.trans
    ((congrArg (· ≫ iX) iC_comp_prX).trans genericCurveToX_comp_iX)

/-- The ambient open corresponding to one of the two curve normalization forms. -/
def ambientProjectionOpen (a : Fin 2) : ambientXL.Opens :=
  (prX ≫ iX) ⁻¹ᵁ projectionOpen a

theorem iC_preimage_ambientProjectionOpen (a : Fin 2) :
    iC ⁻¹ᵁ ambientProjectionOpen a = genericCurveOpen a :=
  (Scheme.Hom.comp_preimage iC (prX ≫ iX) (projectionOpen a)).symm.trans
    ((congrArg (fun f ↦ f ⁻¹ᵁ projectionOpen a) iC_comp_projective).trans
      (genericCurveToProjective_preimage_projectionOpen a))

section AmbientCurveCharts

/-- The affine chart of projective space normalized by the projection form. -/
abbrev projectionChartι (a : Fin 2) :=
  Proj.awayι projectiveGrading (projectionForms (R := GenericField) a)
    (projectionForms_mem_grading a) Nat.zero_lt_one

instance projectionChartι_isOpenImmersion (a : Fin 2) :
    IsOpenImmersion (projectionChartι a) := by
  unfold projectionChartι
  infer_instance

theorem projectionChartι_comp_structure (a : Fin 2) :
    projectionChartι a ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 =
      affineStructure GenericField (projectionChartRing a) := by
  unfold projectionChartι QcrHypersurfaceResidue.sProjSpace QcrHypersurfaceResidue.sProj
  simp only [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- The normalized affine projective chart pulled back to the actual ambient product. -/
abbrev ambientProjectionChart (a : Fin 2) : Scheme.{0} :=
  pullback (prX ≫ iX) (projectionChartι a)

instance ambientProjectionChart_isAffine (a : Fin 2) : IsAffine (ambientProjectionChart a) := by
  have : IsAffineHom (prX ≫ iX) := inferInstance
  infer_instance

theorem ambientProjectionOpen_isAffineOpen (a : Fin 2) :
    IsAffineOpen (ambientProjectionOpen a) := by
  exact (Proj.isAffineOpen_basicOpen projectiveGrading (projectionForms (R := GenericField) a)
    (projectionForms_mem_grading a) Nat.zero_lt_one).preimage (prX ≫ iX)

/-- The curve chart over its corresponding ambient chart. -/
def curveIntoAmbientChart (a : Fin 2) : curveAffineScheme a ⟶ ambientProjectionChart a :=
  pullback.lift (genericCurveChart a ≫ iC)
    (Spec.map (CommRingCat.ofHom (projectionChartEval a).toRingHom))
    ((Category.assoc _ _ _).trans
      ((congrArg (genericCurveChart a ≫ ·) iC_comp_projective).trans
        (genericCurveChart_toProjective a)))

theorem curveIntoAmbientChart_comp_fst (a : Fin 2) :
    curveIntoAmbientChart a ≫ pullback.fst (prX ≫ iX) (projectionChartι a) =
      genericCurveChart a ≫ iC :=
  pullback.lift_fst _ _ _

theorem curveIntoAmbientChart_comp_snd (a : Fin 2) :
    curveIntoAmbientChart a ≫ pullback.snd (prX ≫ iX) (projectionChartι a) =
      Spec.map (CommRingCat.ofHom (projectionChartEval a).toRingHom) :=
  pullback.lift_snd _ _ _

/-- Forgetting the hypersurface equation maps an ambient chart to the affine product chart. -/
def ambientChartToRelative (a : Fin 2) : ambientProjectionChart a ⟶
    pullback (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) :=
  pullback.lift (pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prP)
    (pullback.snd (prX ≫ iX) (projectionChartι a)) (by
      have hs : (prX ≫ iX) ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5 =
          prP ≫ sP :=
        (Category.assoc _ _ _).trans prX_comp_sX
      rw [Category.assoc]
      change pullback.fst (prX ≫ iX) (projectionChartι a) ≫ (prP ≫ sP) = _
      rw [← hs, ← Category.assoc, pullback.condition, Category.assoc,
        projectionChartι_comp_structure]
      rfl)

theorem ambientChartToRelative_comp_fst (a : Fin 2) :
    ambientChartToRelative a ≫ pullback.fst (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) =
        pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prP :=
  pullback.lift_fst _ _ _

theorem ambientChartToRelative_comp_snd (a : Fin 2) :
    ambientChartToRelative a ≫ pullback.snd (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)) =
        pullback.snd (prX ≫ iX) (projectionChartι a) :=
  pullback.lift_snd _ _ _

theorem curveIntoAmbientChart_comp_relative (a : Fin 2) :
    curveIntoAmbientChart a ≫ ambientChartToRelative a = relativeCurveChart a := by
  apply pullback.hom_ext
  · rw [Category.assoc, ambientChartToRelative_comp_fst,
      ← Category.assoc, curveIntoAmbientChart_comp_fst, Category.assoc, iC_comp_prP,
      relativeCurveChart_comp_fst]
    exact genericCurveChart_structure a
  · exact (Category.assoc _ _ _).trans
      ((congrArg (curveIntoAmbientChart a ≫ ·) (ambientChartToRelative_comp_snd a)).trans
        ((curveIntoAmbientChart_comp_snd a).trans (relativeCurveChart_comp_snd a).symm))

instance curveIntoAmbientChart_isClosedImmersion (a : Fin 2) :
    IsClosedImmersion (curveIntoAmbientChart a) := by
  have : IsClosedImmersion (curveIntoAmbientChart a ≫ ambientChartToRelative a) := by
    rw [curveIntoAmbientChart_comp_relative]
    infer_instance
  exact IsClosedImmersion.of_comp (curveIntoAmbientChart a) (ambientChartToRelative a)

/-- These are the actual pullback charts of the global incidence morphism. -/
theorem curveIntoAmbientChart_isPullback (a : Fin 2) :
    IsPullback (curveIntoAmbientChart a) (genericCurveChart a)
      (pullback.fst (prX ≫ iX) (projectionChartι a)) iC := by
  apply IsOpenImmersion.isPullback
  · exact (curveIntoAmbientChart_comp_fst a).symm
  · rw [Scheme.Hom.opensRange_pullbackFst, Proj.opensRange_awayι]
    exact iC_preimage_ambientProjectionOpen a

/-- Base change of the global incidence map to either normalization chart is closed. -/
instance iC_projectionChart_isClosedImmersion (a : Fin 2) :
    IsClosedImmersion (pullback.snd iC
      (pullback.fst (prX ≫ iX) (projectionChartι a))) := by
  let h := (curveIntoAmbientChart_isPullback a).flip
  have hc : IsClosedImmersion (h.isoPullback.hom ≫ pullback.snd iC
      (pullback.fst (prX ≫ iX) (projectionChartι a))) := by
    rw [h.isoPullback_hom_snd]
    infer_instance
  have hcomp : IsClosedImmersion (h.isoPullback.inv ≫ (h.isoPullback.hom ≫
      pullback.snd iC (pullback.fst (prX ≫ iX) (projectionChartι a)))) := inferInstance
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hcomp

end AmbientCurveCharts

theorem iC_preimage_ambientDivisorComplement : iC ⁻¹ᵁ ambientDivisorComplement = ⊥ :=
  (Scheme.Hom.comp_preimage iC prX U_G).symm.trans
    ((congrArg (fun f : genericCurveScheme ⟶ X_K ↦ f ⁻¹ᵁ U_G) iC_comp_prX).trans
      genericCurveToX_preimage_UG)

/-- The complement of the scheme-theoretic image, defined by basic opens of its actual
affine ideal sheaves. Identifying this image with the curve requires closed immersion. -/
def U_C : ambientXL.Opens :=
  ⨆ a : Fin ambientCover.m,
    ⨆ f : iC.ker.ideal ⟨ambientCover.open_ a, ambientCover.isAffine a⟩,
      ambientXL.basicOpen (f : Γ(ambientXL, ambientCover.open_ a))

theorem mem_U_C_iff (x : ambientXL) : x ∈ U_C ↔ x ∉ iC.ker.support := by
  classical
  constructor
  · intro hx hs
    simp only [U_C, Opens.mem_iSup] at hx
    obtain ⟨a, f, hxf⟩ := hx
    have hz := (Scheme.IdealSheafData.mem_support_iff.mp hs)
      ⟨ambientCover.open_ a, ambientCover.isAffine a⟩
    simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe] at hz
    exact hz f.1 f.2 hxf
  · intro hx
    have hcover : x ∈ ⨆ a : Fin ambientCover.m, ambientCover.open_ a := by
      rw [ambientCover.covers]
      trivial
    obtain ⟨a, hxa⟩ := Opens.mem_iSup.mp hcover
    by_contra hnot
    apply hx
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := iC.ker) (U := ⟨ambientCover.open_ a, ambientCover.isAffine a⟩) hxa).mpr
    rw [Scheme.mem_zeroLocus_iff]
    intro f hf hxf
    apply hnot
    simp only [U_C, Opens.mem_iSup]
    exact ⟨a, ⟨f, hf⟩, hxf⟩

theorem iC_ker_eq :
    iC.ker = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range iC)) := by
  have h := Scheme.IdealSheafData.map_vanishingIdeal iC
    (⊤ : TopologicalSpace.Closeds genericCurveScheme)
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using h

theorem iC_support_eq_closure_range :
    (iC.ker.support : Set ambientXL) = closure (Set.range iC) :=
  (congrArg (fun I : ambientXL.IdealSheafData ↦ (I.support : Set ambientXL)) iC_ker_eq).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range iC)))

theorem iC_preimage_U_C : iC ⁻¹ᵁ U_C = ⊥ := by
  apply le_antisymm _ bot_le
  intro c hc
  have hs : iC c ∈ (iC.ker.support : Set ambientXL) := by
    rw [iC_support_eq_closure_range]
    exact subset_closure ⟨c, rfl⟩
  exact (mem_U_C_iff (iC c)).mp hc hs

theorem ambientDivisorComplement_le_UC : ambientDivisorComplement ≤ U_C := by
  have hRange : Set.range iC ⊆ (ambientDivisorComplement : Set ambientXL)ᶜ := by
    rintro x ⟨c, rfl⟩ hc
    have h : c ∈ iC ⁻¹ᵁ ambientDivisorComplement := hc
    rw [iC_preimage_ambientDivisorComplement] at h
    exact h
  have hClosure : closure (Set.range iC) ⊆ (ambientDivisorComplement : Set ambientXL)ᶜ :=
    closure_minimal hRange ambientDivisorComplement.isOpen.isClosed_compl
  intro x hx
  apply (mem_U_C_iff x).mpr
  change x ∉ (iC.ker.support : Set ambientXL)
  rw [iC_support_eq_closure_range]
  exact fun hy ↦ hClosure hy hx

theorem prX_preimage_UG_le_UC : prX ⁻¹ᵁ U_G ≤ U_C := ambientDivisorComplement_le_UC

theorem supportedClass_restrict_UG_eq_zero
    (hUC : Nonempty (FinAffineCover U_C.toScheme))
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) :
    H_dR_pullback (f := ambientDivisorComplement.ι) (sY := sAmbientXL) rfl
      hAmbientDivisorComplement hAmbient 6
      (H_dR_support_to_H_dR rfl hAmbient hUC 6 z) = 0 :=
  supportedClass_restrict_divisorComplement_eq_zero U_C hUC ambientDivisorComplement_le_UC z

instance projectivePolynomial_finiteType :
    Algebra.FiniteType (projectiveGrading 0)
      (MvPolynomial (Fin (5 + 1)) GenericField) := by
  classical
  refine ⟨⟨Finset.univ.image (MvPolynomial.X : Fin 6 → GenericSpatialPoly), ?_⟩⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply top_unique
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    change algebraMap (projectiveGrading 0) GenericSpatialPoly
      (QcrHypersurfaceResidue.projZeroEquiv GenericField 5 c) ∈ _
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p a hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨a, rfl⟩)

instance projectiveStructure_locallyOfFiniteType :
    LocallyOfFiniteType (QcrHypersurfaceResidue.sProjSpace GenericField 5) := by
  let e := (QcrHypersurfaceResidue.projZeroEquiv GenericField 5).toCommRingCatIso
  change LocallyOfFiniteType (Proj.toSpecZero projectiveGrading ≫ Spec.map e.hom)
  have : LocallyOfFiniteType (Proj.toSpecZero projectiveGrading) := by
    infer_instance
  have : IsIso (Spec.map e.hom) :=
    ⟨⟨Spec.map e.inv,
      by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]⟩⟩
  exact locallyOfFiniteType_comp _ _

instance sX_locallyOfFiniteType : LocallyOfFiniteType sX := by
  change LocallyOfFiniteType (iX ≫ QcrHypersurfaceResidue.sProjSpace GenericField 5)
  infer_instance

instance ambientXL_isLocallyNoetherian : IsLocallyNoetherian ambientXL :=
  inferInstanceAs (IsLocallyNoetherian (pullback sP sX))

instance ambientXL_isNoetherian : AlgebraicGeometry.IsNoetherian ambientXL where
  toIsLocallyNoetherian := ambientXL_isLocallyNoetherian
  toCompactSpace := ambientCover.compactSpace

instance U_C_compactSpace : CompactSpace U_C.toScheme := by
  have : NoetherianSpace ambientXL := AlgebraicGeometry.IsNoetherian.noetherianSpace
  change CompactSpace (U_C : Set ambientXL)
  infer_instance

/-- A finite affine cover obtained by compactness from the canonical affine cover. -/
def finiteAffineCoverOfCompact (Y : Scheme.{0}) [CompactSpace Y] : FinAffineCover Y := by
  classical
  let V := Y.affineCover.finiteSubcover
  let e := (Fintype.equivFin V.I₀).symm
  have hAffine (j : V.I₀) : IsAffine (V.X j) := by
    apply Scheme.isAffine_affineCover
  exact {
    m := Fintype.card V.I₀
    open_ := fun i ↦ (V.f (e i)).opensRange
    isAffine := fun i ↦ by
      have : IsAffine (V.X (e i)) := hAffine (e i)
      exact isAffineOpen_opensRange (V.f (e i))
    covers := (Equiv.iSup_comp (g := fun j ↦ (V.f j).opensRange) e).trans V.iSup_opensRange
  }

/-- A concrete finite affine cover of the curve-image complement. -/
def CW : FinAffineCover U_C.toScheme := finiteAffineCoverOfCompact U_C.toScheme

theorem hUC : Nonempty (FinAffineCover U_C.toScheme) := ⟨CW⟩

/-- Empty support satisfies open-subpair purity in every degree. -/
theorem regularImmersionOpenPurity_top {K : Type} [CommRing K] {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (CommRingCat.of K)) (n : ℤ) :
    RegularImmersionOpenPurity sY ⊤ n := by
  intro T Z _ _ sT sZ j _ hj f _ _ hW hT hZ
  have hjtop : j.opensRange = ⊤ := hW.trans (Scheme.Hom.preimage_top f)
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j hjtop
  exact H_dR_support_vanish_of_isIso hj hT hZ (n - 1)

/-- Open-subpair purity on any ambient open contained in the curve-image complement. -/
theorem curveComplement_openPurity (O : ambientXL.Opens) (hO : O ≤ U_C) (n : ℤ) :
    RegularImmersionOpenPurity (O.ι ≫ sAmbientXL) (O.ι ⁻¹ᵁ U_C) n := by
  have htop : O.ι ⁻¹ᵁ U_C = ⊤ := by
    apply top_unique
    intro x _
    exact hO x.property
  rw [htop]
  exact regularImmersionOpenPurity_top _ n

/-- Any part of the affine restriction system lying in the complement has
zero supported cohomology, without a regular-sequence hypothesis. -/
theorem finiteAffineSupport_vanish_on_complement (V : FinAffineCover ambientXL)
    (U : LowerSet (AffineIntersectionIndex.{0} V.m))
    (hle : (affineIntersectionCoverSystem V).open_ U ≤ U_C) (n : ℤ) :
    Subsingleton ((finiteAffineSupportInclusion V U_C CW).Support sAmbientXL U n) :=
  (finiteAffineSupportInclusion V U_C CW).support_subsingleton_of_open_eq sAmbientXL U
    (inf_eq_right.mpr hle) n

/-- The transition-data purity field on an overlap is automatic if either chart
is contained in the curve-image complement. -/
theorem overlap_purity_on_complement (V : FinAffineCover ambientXL) (i k : Fin V.m)
    (hcomp : V.open_ i ≤ U_C ∨ V.open_ k ≤ U_C) :
    RegularImmersionOpenPurity
      (((affineIntersectionCoverSystem V).open_
        (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sAmbientXL)
      (ambientXL.homOfLE ((finiteAffineSupportInclusion V U_C CW).open_le
        (affineChartLabel V i ⊓ affineChartLabel V k))).opensRange 6 := by
  let O := (affineIntersectionCoverSystem V).open_
    (affineChartLabel V i ⊓ affineChartLabel V k)
  have hle : O ≤ U_C := by
    change (affineIntersectionCoverSystem V).open_
      (affineChartLabel V i ⊓ affineChartLabel V k) ≤ U_C
    rw [map_inf]
    change finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i) ⊓
      finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V k) ≤ U_C
    rw [affineIntersection_open_chart, affineIntersection_open_chart]
    exact hcomp.elim (fun h ↦ inf_le_left.trans h) (fun h ↦ inf_le_right.trans h)
  have hrange : (ambientXL.homOfLE ((finiteAffineSupportInclusion V U_C CW).open_le
      (affineChartLabel V i ⊓ affineChartLabel V k))).opensRange = ⊤ := by
    rw [Scheme.opensRange_homOfLE]
    apply Opens.ext
    ext x
    change x.val ∈ U_C ∧ x.val ∈ O ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hle x.property, x.property⟩⟩
  rw [hrange]
  exact regularImmersionOpenPurity_top _ 6

/-- The exact affine-intersection vanishing required by Gysin gluing follows from
differential-coordinate charts, allowing separate charts contained in the complement. -/
theorem affineIntersection_purity_of_differentialCharts (V : FinAffineCover ambientXL)
    (hchart : ∀ i : Fin V.m, V.open_ i ≤ U_C ∨
      ∃ t : Fin 3 → Sec sAmbientXL (V.open_ i),
        (U_C ⊓ V.open_ i = ⨆ j : Fin 3,
          ambientXL.basicOpen (secToΓ sAmbientXL (V.open_ i) (t j))) ∧
        ∃ (r : ℕ) (b : Module.Basis (Fin 3 ⊕ Fin r) (Sec sAmbientXL (V.open_ i))
          (KaehlerDifferential GenericField (Sec sAmbientXL (V.open_ i)))),
          ∀ j : Fin 3, b (Sum.inl j) =
            KaehlerDifferential.D GenericField (Sec sAmbientXL (V.open_ i)) (t j))
    (a : AffineIntersectionIndex.{0} V.m) (n : ℤ) (hn : n < 6) :
    Subsingleton ((finiteAffineSupportInclusion V U_C CW).Support sAmbientXL
      (LowerSet.Iic a) n) := by
  obtain ⟨i, hi⟩ := a.down.property
  have hO : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) =
      affineIntersectionHom V a := finiteBasisOpen_principal _ _
  have hOaff : IsAffineOpen ((affineIntersectionCoverSystem V).open_ (LowerSet.Iic a)) := by
    rw [hO]
    exact affineIntersectionHom_isAffine V a
  have hOV : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) ≤ V.open_ i := by
    rw [hO]
    exact Finset.inf_le hi
  rcases hchart i with hle | ⟨t, hWV, r, b, hb⟩
  · exact finiteAffineSupport_vanish_on_complement V (LowerSet.Iic a) (hOV.trans hle) n
  · have : IsNoetherianRing (Sec sAmbientXL (V.open_ i)) :=
      IsLocallyNoetherian.component_noetherian
        (⟨V.open_ i, V.isAffine i⟩ : ambientXL.affineOpens)
    let : LinearOrder (Fin 3 ⊕ Fin r) :=
      LinearOrder.lift' (finSumFinEquiv (m := 3) (n := r)) finSumFinEquiv.injective
    exact H_dR_support_vanish_of_permRegular_open sAmbientXL (V.isAffine i) t
      (isPermRegular_of_differentialBasis t b hb) b hb hWV hOaff hOV
      ⟨(affineIntersectionCoverSystem V).cover (LowerSet.Iic a)⟩
      ⟨((affineIntersectionCoverSystem V).complementSystem U_C CW).cover (LowerSet.Iic a)⟩ n hn

/-- Every degree-six class supported on the curve image vanishes off the support divisor. -/
theorem curveSupportedClass_restrict_UG_eq_zero
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6) :
    H_dR_pullback (f := ambientDivisorComplement.ι) (sY := sAmbientXL) rfl
      hAmbientDivisorComplement hAmbient 6
      (H_dR_support_to_H_dR rfl hAmbient hUC 6 z) = 0 :=
  supportedClass_restrict_UG_eq_zero hUC z

section GeneralTransitionDeterminants

open scoped Matrix

/-- A matrix fixing differential coordinates is the identity modulo their ideal. -/
theorem matrix_map_eq_one_of_fixed_generators
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0)
    (P : Matrix (Fin c) (Fin c) A) (hP : P.mulVec t = t) :
    P.map (Ideal.Quotient.mk (Ideal.span (Set.range t))) = 1 := by
  classical
  let I := Ideal.span (Set.range t)
  let π := Ideal.Quotient.mk I
  have ht (k : Fin c) : π (t k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self)
  ext i j
  have h := congrArg (fun x ↦ π (δ j x)) (congrFun hP i)
  change π (δ j (∑ k, P i k * t k)) = π (δ j (t i)) at h
  simpa [map_sum, Derivation.leibniz, hδ, ht, apply_ite, Matrix.map_apply,
    Matrix.one_apply, eq_comm] using h

/-- Two inverse generator changes have determinant invertible along the closed locus.
The determinant need not be a unit on the entire ambient affine scheme. -/
theorem transitionDeterminant_span_eq_top
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t u : Fin c → A) (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0)
    (M N : Matrix (Fin c) (Fin c) A)
    (hM : M.mulVec u = t) (hN : N.mulVec t = u) :
    Ideal.span (Set.range t ∪ {M.det}) = ⊤ := by
  classical
  let I := Ideal.span (Set.range t)
  let π := Ideal.Quotient.mk I
  have hP : (M * N).mulVec t = t := by
    rw [← Matrix.mulVec_mulVec, hN, hM]
  have hmap := matrix_map_eq_one_of_fixed_generators t δ hδ (M * N) hP
  have hdet : π M.det * π N.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, RingHom.map_det]
    exact (congrArg Matrix.det hmap).trans Matrix.det_one
  have hsub : 1 - M.det * N.det ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (1 - M.det * N.det) = 0
    rw [map_sub, map_one, map_mul, hdet, sub_self]
  let J := Ideal.span (Set.range t ∪ {M.det})
  have hIJ : I ≤ J := Ideal.span_mono Set.subset_union_left
  have hmul : M.det * N.det ∈ J :=
    J.mul_mem_right _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))
  apply (Ideal.eq_top_iff_one _).mpr
  exact sub_add_cancel 1 (M.det * N.det) ▸ J.add_mem (hIJ hsub) hmul

/-- Equality of finitely generated ideals supplies a matrix relating the generators. -/
theorem exists_transitionMatrix_of_span_eq
    {A : Type*} [CommRing A] {c : ℕ} (t u : Fin c → A)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    ∃ M : Matrix (Fin c) (Fin c) A, M.mulVec u = t := by
  classical
  have hrow (i : Fin c) : ∃ v : Fin c → A, ∑ k, v k * u k = t i := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [← hspan]
    exact Ideal.mem_span_range_self
  choose M hM using hrow
  exact ⟨M, funext hM⟩

/-- For differential coordinates, equality of ideals supplies the precise determinant
condition needed for comparison after excision along its nonvanishing locus. -/
theorem exists_transitionMatrix_of_differentialBasis
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t u : Fin c → A)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) {ι : Type*}
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K A (t i)) :
    ∃ M : Matrix (Fin c) (Fin c) A,
      M.mulVec u = t ∧ Ideal.span (Set.range u ∪ {M.det}) = ⊤ := by
  classical
  obtain ⟨M, hM⟩ := exists_transitionMatrix_of_span_eq t u hspan
  obtain ⟨N, hN⟩ := exists_transitionMatrix_of_span_eq u t hspan.symm
  let δ (i : Fin c) : Derivation K A A :=
    (b.coord (Sum.inl i)).compDer (KaehlerDifferential.D K A)
  have hδ (i j : Fin c) : δ i (t j) = if i = j then 1 else 0 := by
    change b.repr (KaehlerDifferential.D K A (t j)) (Sum.inl i) = _
    rw [← hb j]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Sum.inl.injEq, eq_comm]
  refine ⟨M, hM, ?_⟩
  simpa only [Ideal.span_union, hspan] using
    transitionDeterminant_span_eq_top t u δ hδ M N hM hN

/-- A matrix invertible along the closed support preserves the normalized local class.
The principal cover consists of its determinant locus and the generator loci. -/
theorem localRegularImmersionClass_eq_of_matrix_mod_generators
    {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sX ⊤))
    (hM : Ideal.span (Set.range t ∪ {M.det}) = ⊤)
    (ht' : basicOpenSup sX (M.mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (M.mulVec t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let W := j.opensRange
  let CW := regularImmersionPairCover (j := W.ι) hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm)
  let b : Fin (q + 3) → Sec sX ⊤ := Fin.cons M.det t
  have hb : Ideal.span (Set.range b) = ⊤ := by
    have hrange : Set.range b = Set.range t ∪ {M.det} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, b]
      constructor
      · rintro ⟨l, rfl⟩
        refine Fin.cases ?_ (fun k ↦ ?_) l
        · exact Or.inr rfl
        · exact Or.inl ⟨k, rfl⟩
      · rintro (⟨k, rfl⟩ | rfl)
        · exact ⟨k.succ, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hrange]; exact hM
  let V := regularImmersionPrincipalCover sX hTop b hb
  apply localRegularImmersionClassOn_eq_of_canonical_eq hj hTop t _ ht ht' hX hY ⟨CW⟩
  apply localRegularImmersionClass_eq_of_finite_restrict_eq sX V W CW hTop t _ ht ht'
    hX ⟨CW⟩ (hp.finiteAffine V CW)
  intro l
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let J := finiteAffineSupportInclusion V W CW
  let O := D.open_ (affineChartLabel V l)
  let ρ := secPullback (f := O.ι) (sY := sX) rfl (le_preimage_top O.ι ⊤)
  have hO : O = V.open_ l := affineIntersection_open_chart V l
  have hTopO : IsAffineOpen (⊤ : O.toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hO.symm ▸ V.isAffine l)
  have htO := ambientRegularImmersionGenerators_model_complement sX J t W ht
    (affineChartLabel V l) rfl
  have htO' := ambientRegularImmersionGenerators_model_complement sX J
    (M.mulVec t) W ht' (affineChartLabel V l) rfl
  by_cases hl : l.1 = 0
  · have hbl : b l = M.det := by
      rcases l with ⟨val, hval⟩
      simp only at hl
      subst hl
      rfl
    have hu : IsUnit (ρ.toRingHom M.det) := by
      rw [← hbl]
      exact isUnit_secPullback_of_range_le_basicOpen (f := O.ι) rfl (b l) (by
        rw [Scheme.Opens.opensRange_ι, hO]; exact le_rfl)
    have hMdet : IsUnit (M.map ρ.toRingHom).det := by
      change IsUnit (ρ.toRingHom.mapMatrix M).det
      rw [← RingHom.map_det]; exact hu
    have hgen : ambientRegularImmersionGenerators sX (M.mulVec t) O =
        (M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O) := by
      funext i
      change ρ.toRingHom (M.mulVec t i) = _
      rw [ρ.toRingHom.map_mulVec]
      rfl
    have htR : basicOpenSup (O.ι ≫ sX)
        ((M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O)) =
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange := by
      rw [← hgen]; exact htO'
    have hW : (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange = O.ι ⁻¹ᵁ W := by
      rw [Scheme.opensRange_homOfLE]
      apply TopologicalSpace.Opens.ext
      ext x
      change x.val ∈ W ∧ x.val ∈ O ↔ x.val ∈ W
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
    have hpO : RegularImmersionOpenPurity (O.ι ≫ sX)
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange (2 * (q + 2 : ℤ)) := by
      rw [hW]; exact hp.restrict O.ι rfl
    let Q := E.open_ (affineChartLabel V l)
    have hc := localRegularImmersionClass_eq_of_matrix
      (sX := O.ι ≫ sX) (sY := Q.ι ≫ sX)
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO
      (ambientRegularImmersionGenerators sX t O) htO (M.map ρ.toRingHom) hMdet htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hpO
    have h1 := localRegularImmersionClassOn_congr
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO _ _ htO' htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hgen
    exact h1.trans hc
  · have hbl : ∃ k : Fin (q + 2), b l = t k := by
      rcases l with ⟨_ | m, hm⟩
      · exact absurd rfl hl
      · change m + 1 < q + 3 at hm
        exact ⟨⟨m, by omega⟩, rfl⟩
    rcases hbl with ⟨k, hk⟩
    have hO_le_W : O ≤ W := by
      rw [hO]
      change X.basicOpen (secToΓ sX ⊤ (b l)) ≤ j.opensRange
      rw [hk, ← ht]
      exact le_iSup (fun r ↦ X.basicOpen (secToΓ sX ⊤ (t r))) k
    have hQO : E.open_ (affineChartLabel V l) = O := inf_eq_right.mpr hO_le_W
    exact (J.support_subsingleton_of_open_eq sX (affineChartLabel V l) hQO _).elim _ _

/-- Local fundamental classes are independent of differential-coordinate generators
of the same ideal. The matrix is inverted only near the closed support. -/
theorem localRegularImmersionClass_eq_of_sameIdeal
    {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t u : Fin (q + 2) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange) (hu : basicOpenSup sX u = j.opensRange)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) {ι : Type*}
    (b : Module.Basis (Fin (q + 2) ⊕ ι) (Sec sX ⊤)
      (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop t ht hX hY =
      localRegularImmersionClassOn hj hTop u hu hX hY := by
  obtain ⟨M, hM, hdet⟩ := exists_transitionMatrix_of_differentialBasis t u hspan b hb
  have ht' : basicOpenSup sX (M.mulVec u) = j.opensRange := hM.symm ▸ ht
  simpa only [hM] using localRegularImmersionClass_eq_of_matrix_mod_generators
    hj hTop u hu M hdet ht' hX hY hp

/-- Equality of the restricted ideals and differential coordinates imply compatibility
in the supported restriction system used by `gluedFundamentalClass`. -/
theorem generatorClass_compat_of_sameIdeal
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    {q : ℕ} (tU : Fin (q + 2) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin (q + 2) → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU =
      (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV =
      (X.homOfLE (j.open_le V)).opensRange)
    (hspan : Ideal.span (Set.range (D.generatorsRestrict sX hUV_L tU)) =
      Ideal.span (Set.range (D.generatorsRestrict sX hUV_R tV))) {ι : Type}
    (b : Module.Basis (Fin (q + 2) ⊕ ι) (Sec ((D.open_ UV).ι ≫ sX) ⊤)
      (KaehlerDifferential K (Sec ((D.open_ UV).ι ≫ sX) ⊤)))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K
      (Sec ((D.open_ UV).ι ≫ sX) ⊤) (D.generatorsRestrict sX hUV_L tU i))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange (2 * (q + 2 : ℤ))) :
    j.supportRestrict sX hUV_L (2 * ((q + 1 : ℕ) + 1 : ℤ))
        (j.generatorClass sX U hU tU htU) =
      j.supportRestrict sX hUV_R (2 * ((q + 1 : ℕ) + 1 : ℤ))
        (j.generatorClass sX V hV tV htV) := by
  have htU' := j.generatorsRestrict_complement sX hUV_L hcartU tU htU
  have htV' := j.generatorsRestrict_complement sX hUV_R hcartV tV htV
  have hresU := j.generatorClass_restrict sX hUV_L hU hUV tU htU htU'
  have hresV := j.generatorClass_restrict sX hUV_R hV hUV tV htV htV'
  have hc := localRegularImmersionClass_eq_of_sameIdeal
    (sX := (D.open_ UV).ι ≫ sX) (sY := (E.open_ UV).ι ≫ sX)
    (j := X.homOfLE (j.open_le UV))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUV
    (D.generatorsRestrict sX hUV_L tU) (D.generatorsRestrict sX hUV_R tV)
    htU' htV' hspan b hb ⟨D.cover UV⟩ ⟨E.cover UV⟩ hp
  exact hresU.trans (hc.trans hresV.symm)

end GeneralTransitionDeterminants

end QcrGysinClass
