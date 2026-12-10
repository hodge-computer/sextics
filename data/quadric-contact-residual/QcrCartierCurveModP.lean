import Proposal.QcrCartierNonexact
import Proposal.QcrCartierMatrix
import Proposal.QcrCurveSmooth
import Proposal.QcrCurveSmoothFiber
import Proposal.QcrSeedBindingConcrete
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Integral and positive-characteristic curve charts for Cartier trace

The normalized incidence charts and reciprocal overlap are constructed over
an arbitrary coefficient ring. Projection finiteness follows from the existing
integral projection certificate. The trace discriminant gives finite étaleness
of the reduced projection fiber outside a single finite set of characteristics.
Its differential trace is the unweighted sum over its residue fields.

The ambient matrix input is unconditional. Identifying the ordinary and twisted
Čech residues with the concrete spread forms is still required to construct
`CartierReduction`; this module does not yet provide that comparison.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierCurveModP

open QcrCartierNonexact QcrTraceFormInstance QcrTraceForm QcrPfaffianFamily
open QcrCurveIncidence QcrPfaffianSeed QcrSymbols MvPolynomial
open HodgeComputer.CechDeRham
open scoped BigOperators

/-- The frozen ambient calculation supplies the matrix input at every allowed prime. -/
theorem genericInvertibleCartierMatrix : GenericInvertibleCartierMatrix := by
  intro p q _ hq
  exact QcrCartierMatrix.exists_invertible_cartierMatrix_localizedF hq

namespace Family

variable {R : Type} [CommRing R] (t : Fin 42 → R)

/-- Normalize one of the two prescribed projection forms. -/
def affineIdeal (i : Fin 2) : Ideal (MvPolynomial (Fin 6) R) :=
  incidenceIdeal t ⊔ Ideal.span {projectionForms i - 1}

abbrev AffineRing (i : Fin 2) := MvPolynomial (Fin 6) R ⧸ affineIdeal t i

def quotient (i : Fin 2) : MvPolynomial (Fin 6) R →ₐ[R] AffineRing t i :=
  Ideal.Quotient.mkₐ R (affineIdeal t i)

theorem quotient_curve (i : Fin 2) (P : MvPolynomial (Fin 6) R)
    (hP : P ∈ incidenceIdeal t) : quotient t i P = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hP)

theorem quotient_normalization (i : Fin 2) : quotient t i (projectionForms i) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (quotient t i), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))

/-- The affine coordinate of the map to the projective line. -/
def coordinate (i : Fin 2) : AffineRing t i :=
  quotient t i (projectionForms (oppositeChart i))

def projection (i : Fin 2) : Polynomial R →ₐ[R] AffineRing t i :=
  Polynomial.aeval (coordinate t i)

instance projectionAlgebra (i : Fin 2) : Algebra (Polynomial R) (AffineRing t i) :=
  (projection t i).toAlgebra

instance projectionTower (i : Fin 2) : IsScalarTower R (Polynomial R) (AffineRing t i) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((projection t i).commutes r).symm

/-- The integral projection certificate makes each normalized chart finite. -/
theorem finite_of_relations (i : Fin 2)
    (hbase : ∀ d : Fin 6 →₀ ℕ, d.degree = ProjectionDegree →
      monomial d 1 ∈ projectionBaseIdeal t) :
    Module.Finite (Polynomial R) (AffineRing t i) := by
  apply finite_of_projection_relations t (quotient t i) Ideal.Quotient.mk_surjective
    (fun P hP ↦ quotient_curve t i P hP) (fun j ↦ if j = i then 1 else Polynomial.X)
  · intro j
    by_cases hji : j = i
    · subst j
      simp only [ite_true, map_one, quotient_normalization]
    · have hj : j = oppositeChart i := by fin_cases i <;> fin_cases j <;> simp_all
      rw [ite_eq_right hji, hj]
      exact (Polynomial.aeval_X (coordinate t i)).symm
  · exact hbase

abbrev OverlapRing (i : Fin 2) := Localization.Away (coordinate t i)

def localize (i : Fin 2) : AffineRing t i →+* OverlapRing t i := algebraMap _ _

def overlapPolynomial (i : Fin 2) : MvPolynomial (Fin 6) R →ₐ[R] OverlapRing t i :=
  (IsScalarTower.toAlgHom R (AffineRing t i) (OverlapRing t i)).comp (quotient t i)

def inverse (i : Fin 2) : OverlapRing t i := IsLocalization.Away.invSelf (coordinate t i)

def scale (i : Fin 2) : MvPolynomial (Fin 6) R →ₐ[R] OverlapRing t i :=
  aeval (fun j ↦ inverse t i * overlapPolynomial t i (X j))

theorem overlapPolynomial_curve (i : Fin 2) (P : MvPolynomial (Fin 6) R)
    (hP : P ∈ incidenceIdeal t) : overlapPolynomial t i P = 0 := by
  change localize t i (quotient t i P) = 0
  rw [quotient_curve t i P hP, map_zero]

theorem overlapPolynomial_normalization (i : Fin 2) :
    overlapPolynomial t i (projectionForms i) = 1 := by
  change localize t i (quotient t i (projectionForms i)) = 1
  rw [quotient_normalization, map_one]

theorem scale_homogeneous (i : Fin 2) (P : MvPolynomial (Fin 6) R)
    (n : ℕ) (hP : P.IsHomogeneous n) :
    scale t i P = inverse t i ^ n * overlapPolynomial t i P := by
  have he : aeval (fun j ↦ overlapPolynomial t i (X j)) = overlapPolynomial t i := by
    ext j
    exact aeval_X _ j
  calc
    _ = eval (inverse t i • (fun j ↦ overlapPolynomial t i (X j)))
        (MvPolynomial.map (algebraMap R (OverlapRing t i)) P) := by
      rw [eval_map]
      rfl
    _ = inverse t i ^ n * eval (fun j ↦ overlapPolynomial t i (X j))
        (MvPolynomial.map (algebraMap R (OverlapRing t i)) P) :=
      (hP.map (algebraMap R (OverlapRing t i))).eval_smul _ _
    _ = _ := by
      rw [eval_map]
      exact congrArg (fun z ↦ inverse t i ^ n * z) (AlgHom.congr_fun he P)

theorem scale_curve (i : Fin 2) (P : MvPolynomial (Fin 6) R)
    (hP : P ∈ incidenceIdeal t) : scale t i P = 0 := by
  have hk : incidenceIdeal t ≤ RingHom.ker (scale t i).toRingHom := by
    change curveIdeal (familyB t) (familyQ t) ≤ _
    rw [curveIdeal_eq_span_generators, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change scale t i (familyQ t) = 0
      rw [scale_homogeneous t i _ 2 (familyQ_homogeneous t),
        overlapPolynomial_curve, mul_zero]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    · change scale t i (curveGenerators (familyB t) (familyQ t) k.castSucc) = 0
      simp only [curveGenerators, Fin.snoc_castSucc]
      change scale t i (familyPf t k) = 0
      rw [scale_homogeneous t i _ 4 (familyPf_homogeneous t k),
        overlapPolynomial_curve, mul_zero]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
  exact hk hP

theorem scale_normalization (i : Fin 2) :
    scale t i (projectionForms (oppositeChart i)) = 1 := by
  rw [scale_homogeneous t i _ 1 (projectionForms_homogeneous _), pow_one]
  change inverse t i * localize t i (coordinate t i) = 1
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (coordinate t i)

def changeChart (i : Fin 2) : AffineRing t (oppositeChart i) →ₐ[R] OverlapRing t i :=
  Ideal.Quotient.liftₐ (affineIdeal t (oppositeChart i)) (scale t i) (by
    intro P hP
    have hk : affineIdeal t (oppositeChart i) ≤ RingHom.ker (scale t i).toRingHom := by
      rw [affineIdeal, sup_le_iff]
      refine ⟨fun P hP ↦ scale_curve t i P hP, ?_⟩
      rw [Ideal.span_le]
      rintro P rfl
      change scale t i (projectionForms (oppositeChart i) - 1) = 0
      rw [map_sub, scale_normalization, map_one, sub_self]
    exact hk hP)

theorem changeChart_quotient (i : Fin 2) (P : MvPolynomial (Fin 6) R) :
    changeChart t i (quotient t (oppositeChart i) P) = scale t i P :=
  Ideal.Quotient.lift_mk _ _ _

theorem changeChart_coordinate (i : Fin 2) :
    changeChart t i (coordinate t (oppositeChart i)) = inverse t i := by
  change changeChart t i (quotient t (oppositeChart i)
    (projectionForms (oppositeChart (oppositeChart i)))) = _
  rw [oppositeChart_oppositeChart, changeChart_quotient,
    scale_homogeneous t i _ 1 (projectionForms_homogeneous _), pow_one,
    overlapPolynomial_normalization, mul_one]

theorem changeChart_coordinate_isUnit (i : Fin 2) :
    IsUnit (changeChart t i (coordinate t (oppositeChart i))) := by
  rw [changeChart_coordinate]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨localize t i (coordinate t i), ?_⟩
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf (coordinate t i)

def transition (i : Fin 2) : OverlapRing t (oppositeChart i) →ₐ[R] OverlapRing t i :=
  IsLocalization.Away.liftAlgHom (coordinate t (oppositeChart i))
    (changeChart_coordinate_isUnit t i)

theorem transition_base (i : Fin 2) (x : AffineRing t (oppositeChart i)) :
    transition t i (localize t (oppositeChart i) x) = changeChart t i x :=
  IsLocalization.Away.lift_eq _ (changeChart_coordinate_isUnit t i) x

theorem transition_X (i : Fin 2) (j : Fin 6) :
    transition t i (overlapPolynomial t (oppositeChart i) (X j)) =
      inverse t i * overlapPolynomial t i (X j) := by
  change transition t i (localize t (oppositeChart i)
    (quotient t (oppositeChart i) (X j))) = _
  rw [transition_base, changeChart_quotient]
  exact aeval_X _ j

theorem coordinate_mul_inverse (i : Fin 2) :
    localize t i (coordinate t i) * inverse t i = 1 :=
  IsLocalization.Away.mul_invSelf (coordinate t i)

theorem transition_inverse (i : Fin 2) :
    transition t i (inverse t (oppositeChart i)) = localize t i (coordinate t i) := by
  have hm := congrArg (transition t i) (coordinate_mul_inverse t (oppositeChart i))
  rw [map_mul, map_one, transition_base, changeChart_coordinate] at hm
  calc
    _ = 1 * transition t i (inverse t (oppositeChart i)) := (one_mul _).symm
    _ = (localize t i (coordinate t i) * inverse t i) *
        transition t i (inverse t (oppositeChart i)) := by rw [coordinate_mul_inverse]
    _ = _ := by rw [mul_assoc, hm, mul_one]

def change0 : OverlapRing t 1 →ₐ[R] OverlapRing t 0 := transition t 0

def change1 : OverlapRing t 0 →ₐ[R] OverlapRing t 1 := transition t 1

theorem change0_X (j : Fin 6) : change0 t (overlapPolynomial t 1 (X j)) =
    inverse t 0 * overlapPolynomial t 0 (X j) := transition_X t 0 j

theorem change1_X (j : Fin 6) : change1 t (overlapPolynomial t 0 (X j)) =
    inverse t 1 * overlapPolynomial t 1 (X j) := transition_X t 1 j

theorem change0_inverse : change0 t (inverse t 1) = localize t 0 (coordinate t 0) :=
  transition_inverse t 0

theorem change1_inverse : change1 t (inverse t 0) = localize t 1 (coordinate t 1) :=
  transition_inverse t 1

theorem transition_cycle0 : (change0 t).comp (change1 t) =
    AlgHom.id R (OverlapRing t 0) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (coordinate t 0))
  apply Ideal.Quotient.algHom_ext
  ext j
  change change0 t (change1 t (overlapPolynomial t 0 (X j))) = _
  rw [change1_X, map_mul, change0_inverse, change0_X,
    ← mul_assoc, coordinate_mul_inverse, one_mul]
  rfl

theorem transition_cycle1 : (change1 t).comp (change0 t) =
    AlgHom.id R (OverlapRing t 1) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (coordinate t 1))
  apply Ideal.Quotient.algHom_ext
  ext j
  change change1 t (change0 t (overlapPolynomial t 1 (X j))) = _
  rw [change0_X, map_mul, change1_inverse, change1_X,
    ← mul_assoc, coordinate_mul_inverse, one_mul]
  rfl

def overlapEquiv : OverlapRing t 0 ≃ₐ[R] OverlapRing t 1 :=
  AlgEquiv.ofAlgHom (change1 t) (change0 t)
    (transition_cycle1 t) (transition_cycle0 t)

section Scheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QcrCurveSmooth
open scoped TensorProduct

abbrev affineScheme (i : Fin 2) : Scheme := Spec (CommRingCat.of (AffineRing t i))

instance (i : Fin 2) : IsAffine (affineScheme t i) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (AffineRing t i))))

abbrev overlapScheme : Scheme := Spec (CommRingCat.of (OverlapRing t 0))

def overlapSchemeEquiv : overlapScheme t ≅ Spec (CommRingCat.of (OverlapRing t 1)) :=
  Scheme.Spec.mapIso ((overlapEquiv t).symm.toRingEquiv.toCommRingCatIso.op)

def inclusion0 : overlapScheme t ⟶ affineScheme t 0 :=
  Spec.map (CommRingCat.ofHom (localize t 0))

def inclusion1 : overlapScheme t ⟶ affineScheme t 1 :=
  (overlapSchemeEquiv t).hom ≫ Spec.map (CommRingCat.ofHom (localize t 1))

instance : IsOpenImmersion (inclusion0 t) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (AffineRing t 0)) (coordinate t 0)

instance : IsOpenImmersion (inclusion1 t) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (localize t 1))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (AffineRing t 1)) (coordinate t 1)
  unfold inclusion1
  infer_instance

def inclusion (i : Fin 2) : overlapScheme t ⟶ affineScheme t i := by
  refine Fin.cases (inclusion0 t) ?_ i
  intro j
  refine Fin.cases (inclusion1 t) ?_ j
  intro k
  exact Fin.elim0 k

instance (i : Fin 2) : IsOpenImmersion (inclusion t i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion (inclusion0 t))
  · exact inferInstanceAs (IsOpenImmersion (inclusion1 t))

def gluingDiagram : WidePushoutShape (Fin 2) ⥤ Scheme :=
  WidePushoutShape.wideSpan (overlapScheme t) (affineScheme t) (inclusion t)

instance {i j : WidePushoutShape (Fin 2)} (f : i ⟶ j) :
    IsOpenImmersion ((gluingDiagram t).map f) := by
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 ((gluingDiagram t).obj i))
    infer_instance
  | init i => exact inferInstanceAs (IsOpenImmersion (inclusion t i))

instance (i : Fin 2) : Mono (((gluingDiagram t) ⋙ Scheme.forget).map (.init i)) := by
  apply (CategoryTheory.mono_iff_injective _).mpr
  exact (inclusion t i).isOpenEmbedding.injective

/-- The two-chart incidence curve, over any specialization of its parameters. -/
abbrev curveScheme : Scheme := colimit (gluingDiagram t)

def chart (i : Fin 2) : affineScheme t i ⟶ curveScheme t :=
  colimit.ι (gluingDiagram t) (some i)

instance (i : Fin 2) : IsOpenImmersion (chart t i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (gluingDiagram t) (some i)))

def chartOpen (i : Fin 2) : (curveScheme t).Opens := (chart t i).opensRange

theorem chartOpen_isAffine (i : Fin 2) : IsAffineOpen (chartOpen t i) :=
  isAffineOpen_opensRange (chart t i)

theorem chartOpen_cover : ⨆ i : Fin 2, chartOpen t i = ⊤ := by
  have hall := (Scheme.IsLocallyDirected.openCover (gluingDiagram t)).iSup_opensRange
  change (⨆ k : WidePushoutShape (Fin 2), (colimit.ι (gluingDiagram t) k).opensRange) = ⊤ at hall
  apply top_unique
  rw [← hall]
  apply iSup_le
  intro k
  cases k with
  | none =>
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨0, inclusion t 0 y, ?_⟩
    exact congrArg (fun f : overlapScheme t ⟶ curveScheme t ↦ f y)
      (colimit.w (gluingDiagram t) (.init 0))
  | some i => exact le_iSup (fun j ↦ chartOpen t j) i

def affineCover : FinAffineCover (curveScheme t) where
  m := 2
  open_ := chartOpen t
  isAffine := chartOpen_isAffine t
  covers := chartOpen_cover t

def pieceStructure (k : WidePushoutShape (Fin 2)) :
    (gluingDiagram t).obj k ⟶ Spec (CommRingCat.of R) :=
  match k with
  | none => affineStructure R (OverlapRing t 0)
  | some i => affineStructure R (AffineRing t i)

theorem pieceStructure_compat (i : Fin 2) :
    inclusion t i ≫ pieceStructure t (some i) = pieceStructure t none := by
  fin_cases i
  · change affineStructure (AffineRing t 0) (OverlapRing t 0) ≫
      affineStructure R (AffineRing t 0) = affineStructure R (OverlapRing t 0)
    exact affineStructure_tower
  · change ((overlapSchemeEquiv t).hom ≫ affineStructure (AffineRing t 1) (OverlapRing t 1)) ≫
      affineStructure R (AffineRing t 1) = affineStructure R (OverlapRing t 0)
    rw [Category.assoc, affineStructure_tower]
    exact affineStructure_naturality (overlapEquiv t).symm.toAlgHom

def structureCocone : Cocone (gluingDiagram t) where
  pt := Spec (CommRingCat.of R)
  ι := {
    app := pieceStructure t
    naturality := by
      intro i j f
      cases f with
      | id i =>
        change (𝟙 _) ≫ pieceStructure t i = pieceStructure t i ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init i =>
        change inclusion t i ≫ pieceStructure t (some i) = pieceStructure t none
        exact pieceStructure_compat t i }

/-- Structure morphism obtained by gluing the coefficient maps of the charts. -/
def structureMap : curveScheme t ⟶ Spec (CommRingCat.of R) :=
  colimit.desc (gluingDiagram t) (structureCocone t)

theorem chart_structureMap (i : Fin 2) :
    chart t i ≫ structureMap t = affineStructure R (AffineRing t i) :=
  colimit.ι_desc (structureCocone t) (some i)

def overlapLeft : AffineRing t 0 →ₐ[R] OverlapRing t 0 := Algebra.algHom _ _ _

def overlapRight : AffineRing t 1 →ₐ[R] OverlapRing t 0 := changeChart t 0

theorem overlapRight_eq : overlapRight t =
    (overlapEquiv t).symm.toAlgHom.comp (Algebra.algHom R (AffineRing t 1) (OverlapRing t 1)) := by
  apply AlgHom.ext
  intro x
  exact (transition_base t 0 x).symm

theorem spec_overlapRight : Spec.map (CommRingCat.ofHom (overlapRight t).toRingHom) =
    inclusion1 t := by
  rw [overlapRight_eq, specMap_comp_algHom, specMap_canonicalAlgHom]
  rfl

theorem overlapDiagonal_surjective : Function.Surjective
    (Algebra.TensorProduct.lift (overlapLeft t) (overlapRight t) (fun _ _ ↦ Commute.all _ _)) := by
  intro z
  let s := IsLocalization.Away.sec (coordinate t 0) z
  refine ⟨s.1 ⊗ₜ[R] (coordinate t 1 ^ s.2), ?_⟩
  change overlapLeft t s.1 * overlapRight t (coordinate t 1 ^ s.2) = z
  have hc : overlapRight t (coordinate t 1) = inverse t 0 := changeChart_coordinate t 0
  rw [map_pow, hc]
  change algebraMap (AffineRing t 0) (OverlapRing t 0) s.1 *
    inverse t 0 ^ s.2 = z
  rw [← IsLocalization.Away.sec_spec (coordinate t 0) z, map_pow, mul_assoc, ← mul_pow]
  change z * (localize t 0 (coordinate t 0) * inverse t 0) ^ s.2 = z
  rw [coordinate_mul_inverse, one_pow, mul_one]

abbrev openCover : (curveScheme t).OpenCover where
  I₀ := Fin 2
  X := affineScheme t
  f := chart t
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    have hx : x ∈ ⨆ i : Fin 2, chartOpen t i := by rw [chartOpen_cover]; trivial
    obtain ⟨i, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, y, hy⟩

theorem mixedIntersection_closed : IsClosedImmersion
    (pullback.mapDesc (chart t 0) (chart t 1) (structureMap t)) := by
  apply affineIntersectionMap_isClosedImmersion (R := R)
    (A := AffineRing t 0) (B := AffineRing t 1) (C := OverlapRing t 0)
    (structureMap t) (chart t 0) (chart t 1)
    (chart_structureMap t 0) (chart_structureMap t 1) (overlapLeft t) (overlapRight t)
  · rw [spec_overlapRight]
    exact binaryGluing_isPullback (gluingDiagram t)
  · exact overlapDiagonal_surjective t

instance structureMap_isSeparated : IsSeparated (structureMap t) := by
  apply separated_of_chart_intersections (structureMap t) (openCover t)
  intro i j
  fin_cases i <;> fin_cases j
  · exact selfIntersectionMap_isClosedImmersion (chart t 0) (structureMap t)
  · exact mixedIntersection_closed t
  · exact intersectionMap_isClosedImmersion_swap (chart t 0) (chart t 1)
      (structureMap t) (mixedIntersection_closed t)
  · exact selfIntersectionMap_isClosedImmersion (chart t 1) (structureMap t)

instance curveScheme_isSeparated : (curveScheme t).IsSeparated := by
  constructor
  rw [← terminal.comp_from (structureMap t)]
  infer_instance

end Scheme

section BaseChange

variable {S : Type} [CommRing S] (f : R →+* S)

theorem map_projectionForms (i : Fin 2) :
    MvPolynomial.map f (projectionForms i) = projectionForms i := by
  fin_cases i <;> simp [projectionForms]

theorem map_incidenceIdeal : Ideal.map (MvPolynomial.map f) (incidenceIdeal t) =
    incidenceIdeal (fun i ↦ f (t i)) := by
  rw [incidenceIdeal, map_curveIdeal, map_familyB, map_familyQ]
  rfl

theorem map_affineIdeal (i : Fin 2) : Ideal.map (MvPolynomial.map f) (affineIdeal t i) =
    affineIdeal (fun i ↦ f (t i)) i := by
  rw [affineIdeal, Ideal.map_sup, map_incidenceIdeal, Ideal.map_span, Set.image_singleton,
    map_sub, map_one, map_projectionForms]
  rfl

/-- The chart map induced by specialization of coefficients. -/
def affineMap (i : Fin 2) : AffineRing t i →+* AffineRing (fun j ↦ f (t j)) i :=
  Ideal.quotientMap _ (MvPolynomial.map f)
    (Ideal.map_le_iff_le_comap.mp (le_of_eq (map_affineIdeal t f i)))

@[simp]
theorem affineMap_quotient (i : Fin 2) (P : MvPolynomial (Fin 6) R) :
    affineMap t f i (quotient t i P) =
      quotient (fun j ↦ f (t j)) i (MvPolynomial.map f P) := rfl

theorem affineMap_coordinate (i : Fin 2) : affineMap t f i (coordinate t i) =
    coordinate (fun j ↦ f (t j)) i := by
  rw [coordinate, affineMap_quotient, map_projectionForms]
  rfl

/-- Specialization to a named parameter tuple, with its coefficient equality explicit. -/
def affineMapTo (s : Fin 42 → S) (hs : ∀ j, f (t j) = s j) (i : Fin 2) :
    AffineRing t i →+* AffineRing s i :=
  Ideal.quotientMap _ (MvPolynomial.map f) (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [map_affineIdeal, funext hs])

@[simp]
theorem affineMapTo_quotient (s : Fin 42 → S) (hs : ∀ j, f (t j) = s j)
    (i : Fin 2) (P : MvPolynomial (Fin 6) R) :
    affineMapTo t f s hs i (quotient t i P) = quotient s i (MvPolynomial.map f P) := rfl

open scoped TensorProduct

/-- Scalar extension of the normalized incidence chart is exactly the chart
defined by the specialized equations. -/
def affineBaseChangeEquiv [Algebra R S] (i : Fin 2) :
    S ⊗[R] AffineRing t i ≃ₐ[S]
      AffineRing (fun j ↦ algebraMap R S (t j)) i := by
  let e : S ⊗[R] MvPolynomial (Fin 6) R ≃ₐ[S] MvPolynomial (Fin 6) S :=
    MvPolynomial.algebraTensorAlgEquiv R S
  have he : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 6) R →ₐ[R]
        S ⊗[R] MvPolynomial (Fin 6) R).toRingHom =
      MvPolynomial.map (algebraMap R S) := by
    apply RingHom.ext
    intro P
    change e ((1 : S) ⊗ₜ[R] P) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  refine (Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial (Fin 6) R) S
    (affineIdeal t i)).trans (Ideal.quotientEquivAlg _ _ e ?_)
  change _ = Ideal.map e.toRingHom (Ideal.map
    (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 6) R →ₐ[R]
      S ⊗[R] MvPolynomial (Fin 6) R).toRingHom (affineIdeal t i))
  rw [Ideal.map_map, he, map_affineIdeal]

theorem affineBaseChangeEquiv_tmul_quotient [Algebra R S] (i : Fin 2)
    (s : S) (P : MvPolynomial (Fin 6) R) :
    affineBaseChangeEquiv t i (s ⊗ₜ[R] quotient t i P) =
      s • quotient (fun j ↦ algebraMap R S (t j)) i
        (MvPolynomial.map (algebraMap R S) P) := by
  change quotient (fun j ↦ algebraMap R S (t j)) i
    (MvPolynomial.algebraTensorAlgEquiv R S (s ⊗ₜ[R] P)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul]

end BaseChange

end Family

section GoodProjection

/-- The same 42 parameters in the positive-characteristic function field. -/
def parametersModP (p : ℕ) [Fact p.Prime] : Fin 42 → PfaffianFieldModP p :=
  fun j ↦ algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p) (X j)

def integerParametersModP (p : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin 42) ℤ →+* PfaffianFieldModP p :=
  (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)).comp
    (MvPolynomial.map (Int.castRingHom (ZMod p)))

@[simp]
theorem integerParametersModP_X (p : ℕ) [Fact p.Prime] (j : Fin 42) :
    integerParametersModP p (X j) = parametersModP p j := by
  simp [integerParametersModP, parametersModP]

/-- A single nonzero integer protects the actual projection determinant. -/
theorem exists_projection_good_integer : ∃ N : ℤ, N ≠ 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      IsUnit (projectionMacaulayMatrix (projectionPowerCombination (parametersModP p))).det := by
  obtain ⟨N, hN, hgood⟩ := exists_avoidance_int projectionDiscriminantZ
    projectionDiscriminantZ_ne_zero
  refine ⟨N, hN, fun p _ hp ↦ ?_⟩
  have hdet := projectionDiscriminant_naturality (integerParametersModP p)
  simp only [integerParametersModP_X] at hdet
  rw [hdet]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  exact hgood p hp (IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p))
    (PfaffianFieldModP p) (hz.trans (map_zero _).symm))

/-- The two affine chart rings of the reduced curve are finite over the projection line. -/
theorem finite_chart_modP (p : ℕ) [Fact p.Prime]
    (hdet : IsUnit (projectionMacaulayMatrix
      (projectionPowerCombination (parametersModP p))).det) (i : Fin 2) :
    Module.Finite (Polynomial (PfaffianFieldModP p)) (Family.AffineRing (parametersModP p) i) := by
  apply Family.finite_of_relations
  intro d hd
  apply homogeneous_mem_projectionBaseIdeal (parametersModP p) _ _
    (isHomogeneous_monomial 1 hd)
  intro e
  exact projection_monomial_mem_of_isUnit _ (reducedFamilyIdeal_homogeneous _)
    (projectionPowerCombination (parametersModP p)) (projectionPowerCombination_mem _) hdet e

/-- The actual reduced two-chart incidence scheme. -/
abbrev curveSchemeModP (p : ℕ) [Fact p.Prime] := Family.curveScheme (parametersModP p)

def curveAffineCoverModP (p : ℕ) [Fact p.Prime] : FinAffineCover (curveSchemeModP p) :=
  Family.affineCover (parametersModP p)

end GoodProjection

section SmoothnessDescent

open QcrCurveSmooth
open scoped TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Polynomial ideal membership descends along an extension of coefficient fields. -/
theorem polynomial_mem_descends {k L : Type} [Field k] [Field L] [Algebra k L]
    (I : Ideal (MvPolynomial (Fin 6) k)) (P : MvPolynomial (Fin 6) k)
    (hP : MvPolynomial.map (algebraMap k L) P ∈
      Ideal.map (MvPolynomial.map (algebraMap k L)) I) : P ∈ I := by
  let e : MvPolynomial (Fin 6) L ≃ₐ[MvPolynomial (Fin 6) k]
      MvPolynomial (Fin 6) k ⊗[k] L :=
    { __ := ((MvPolynomial.algebraTensorAlgEquiv k L).symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm k L (MvPolynomial (Fin 6) k)).toRingEquiv)
      commutes' P := by
        change Algebra.TensorProduct.comm k L (MvPolynomial (Fin 6) k)
          ((MvPolynomial.algebraTensorAlgEquiv k L).symm
            (MvPolynomial.map (algebraMap k L) P)) = _
        rw [MvPolynomial.algebraTensorAlgEquiv_symm_map,
          Algebra.TensorProduct.comm_tmul]
        rfl }
  have : Module.FaithfullyFlat (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) L) :=
    Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv
  rw [← I.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin 6) L)]
  exact hP

/-- The curve equations together with the six certified Jacobian minors. -/
def smoothIdeal {R : Type} [CommRing R] (t : Fin 42 → R) : Ideal (MvPolynomial (Fin 6) R) :=
  incidenceIdeal t ⊔ Ideal.span (Set.range (familyJ4Even t))

theorem map_smoothIdeal {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : Fin 42 → R) :
    Ideal.map (MvPolynomial.map f) (smoothIdeal t) = smoothIdeal (fun i ↦ f (t i)) := by
  rw [smoothIdeal, Ideal.map_sup, Family.map_incidenceIdeal,
    Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, map_familyJ4Even]
  rfl

/-- The public characteristic-zero smoothness certificate has rational coefficients. -/
theorem rational_smooth_projection_mem (i : Fin 2) :
    (projectionForms i : MvPolynomial (Fin 6) RationalPfaffianField) ^ 77 ∈
      smoothIdeal (fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (X j)) := by
  let : Algebra RationalPfaffianField PfaffianField := rationalToPfaffianField.toAlgebra
  apply polynomial_mem_descends (L := PfaffianField)
  change MvPolynomial.map rationalToPfaffianField (projectionForms i ^ 77) ∈
    Ideal.map (MvPolynomial.map rationalToPfaffianField) _
  rw [map_pow, Family.map_projectionForms, map_smoothIdeal]
  have he : (fun j ↦ rationalToPfaffianField
      (algebraMap (MvPolynomial (Fin 42) ℤ) RationalPfaffianField (X j))) = genericParameters := by
    funext j
    rw [rationalToPfaffianField_algebraMap, MvPolynomial.map_X]
    rfl
  rw [he]
  exact genericCurve_smooth_deg77_mem _
    (by simpa only [one_mul] using (projectionForms_homogeneous (R := PfaffianField) i).pow 77)

/-- Clear the rational smoothness certificate by one nonzero integral parameter polynomial. -/
theorem exists_integral_smooth_projection (i : Fin 2) :
    ∃ D : MvPolynomial (Fin 42) ℤ, D ≠ 0 ∧
      C D * (projectionForms i : MvPolynomial (Fin 6) (MvPolynomial (Fin 42) ℤ)) ^ 77 ∈
        smoothIdeal (X : Fin 42 → MvPolynomial (Fin 42) ℤ) := by
  let A := MvPolynomial (Fin 42) ℤ
  have hm := rational_smooth_projection_mem i
  have he := map_smoothIdeal (algebraMap A RationalPfaffianField) (X : Fin 42 → A)
  rw [← he] at hm
  have hp : algebraMap (MvPolynomial (Fin 6) A) (MvPolynomial (Fin 6) RationalPfaffianField)
      (projectionForms i ^ 77) = projectionForms i ^ 77 := by
    change MvPolynomial.map (algebraMap A RationalPfaffianField) _ = _
    rw [map_pow, Family.map_projectionForms]
  rw [← hp] at hm
  obtain ⟨s, hs, hsm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin 6)))
    (MvPolynomial (Fin 6) RationalPfaffianField) _ _).mp hm
  obtain ⟨D, hD, rfl⟩ := hs
  exact ⟨D, nonZeroDivisors.ne_zero hD, hsm⟩

/-- The integral smoothness identity remains a unit-ideal certificate after
any coefficient specialization which makes its clearing factor invertible. -/
theorem normalized_jacobian_span_eq_top {R : Type} [CommRing R]
    (f : MvPolynomial (Fin 42) ℤ →+* R) (i : Fin 2)
    (D : MvPolynomial (Fin 42) ℤ) (hD : IsUnit (f D))
    (hmem : C D * (projectionForms i : MvPolynomial (Fin 6)
      (MvPolynomial (Fin 42) ℤ)) ^ 77 ∈ smoothIdeal (X : Fin 42 → _)) :
    Ideal.span (Set.range fun j : Fin 6 ↦
      Family.quotient (fun k ↦ f (X k)) i (familyJ4Even (fun k ↦ f (X k)) j)) = ⊤ := by
  have hm := Ideal.mem_map_of_mem (MvPolynomial.map f) hmem
  rw [map_smoothIdeal] at hm
  simp only [map_mul, map_C, map_pow, Family.map_projectionForms] at hm
  let t : Fin 42 → R := fun k ↦ f (X k)
  let q := Family.quotient t i
  have hq : Ideal.map q.toRingHom (incidenceIdeal t) = ⊥ := by
    apply (Ideal.map_eq_bot_iff_le_ker q.toRingHom).mpr
    exact fun P hP ↦ Family.quotient_curve t i P hP
  have hqm := Ideal.mem_map_of_mem q.toRingHom hm
  rw [smoothIdeal, Ideal.map_sup, hq, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at hqm
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Function.comp_def,
    map_mul, map_pow, q, Family.quotient_normalization, one_pow, mul_one] at hqm
  exact Ideal.eq_top_of_isUnit_mem _ hqm (hD.map (q.toRingHom.comp C))

/-- A single integral localization supports the finite projection and both
Jacobian unit-ideal certificates before any characteristic is chosen. -/
theorem exists_integral_curve_spread :
    ∃ Δ : MvPolynomial (Fin 42) ℤ, Δ ≠ 0 ∧
      let t : Fin 42 → SpreadTraceRing Δ :=
        fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ) (X j)
      ∀ i : Fin 2,
        Module.Finite (Polynomial (SpreadTraceRing Δ)) (Family.AffineRing t i) ∧
        Ideal.span (Set.range fun j : Fin 6 ↦ Family.quotient t i (familyJ4Even t j)) = ⊤ := by
  choose D hD hmem using exists_integral_smooth_projection
  let Δ := projectionDiscriminantZ * (D 0 * D 1)
  have hΔ : Δ ≠ 0 := mul_ne_zero projectionDiscriminantZ_ne_zero
    (mul_ne_zero (hD 0) (hD 1))
  refine ⟨Δ, hΔ, ?_⟩
  dsimp only
  let f := algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ)
  let t : Fin 42 → SpreadTraceRing Δ := fun j ↦ f (X j)
  have hp : IsUnit (f projectionDiscriminantZ) := by
    apply IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ)
    exact ⟨jacDet40 ℤ * (D 0 * D 1), by dsimp [Δ]; ring⟩
  have hproj : IsUnit (projectionMacaulayMatrix (projectionPowerCombination t)).det := by
    rw [show t = (fun j ↦ f (X j)) from rfl, projectionDiscriminant_naturality]
    exact hp
  intro i
  refine ⟨?_, ?_⟩
  · apply Family.finite_of_relations
    intro d hd
    apply homogeneous_mem_projectionBaseIdeal t _ _ (isHomogeneous_monomial 1 hd)
    intro e
    exact projection_monomial_mem_of_isUnit _ (reducedFamilyIdeal_homogeneous _)
      (projectionPowerCombination t) (projectionPowerCombination_mem _) hproj e
  · apply normalized_jacobian_span_eq_top f i (D i) _ (hmem i)
    apply IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ)
    fin_cases i
    · exact ⟨jacDet40 ℤ * projectionDiscriminantZ * D 1, by dsimp [Δ]; ring⟩
    · exact ⟨jacDet40 ℤ * projectionDiscriminantZ * D 0, by dsimp [Δ]; ring⟩

/-- The Jacobian minors generate the unit ideal on each reduced affine curve chart. -/
theorem exists_smooth_good_integer : ∃ N : ℤ, N ≠ 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N → ∀ i : Fin 2,
      Ideal.span (Set.range fun j : Fin 6 ↦
        Family.quotient (parametersModP p) i (familyJ4Even (parametersModP p) j)) = ⊤ := by
  choose D hD hmem using exists_integral_smooth_projection
  obtain ⟨N, hN, hgood⟩ := exists_avoidance_int (D 0 * D 1) (mul_ne_zero (hD 0) (hD 1))
  refine ⟨N, hN, fun p _ hp i ↦ ?_⟩
  have hDi : MvPolynomial.map (Int.castRingHom (ZMod p)) (D i) ≠ 0 := by
    have hmul := hgood p hp
    rw [map_mul, mul_ne_zero_iff] at hmul
    fin_cases i
    · exact hmul.1
    · exact hmul.2
  have hval : integerParametersModP p (D i) ≠ 0 := fun hz ↦ hDi
    (IsFractionRing.injective (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      (hz.trans (map_zero _).symm))
  have hm := Ideal.mem_map_of_mem (MvPolynomial.map (integerParametersModP p)) (hmem i)
  rw [map_smoothIdeal] at hm
  simp only [integerParametersModP_X, map_mul, map_C, map_pow,
    Family.map_projectionForms] at hm
  let q := Family.quotient (parametersModP p) i
  have hq : Ideal.map q.toRingHom (incidenceIdeal (parametersModP p)) = ⊥ := by
    apply (Ideal.map_eq_bot_iff_le_ker q.toRingHom).mpr
    exact fun P hP ↦ Family.quotient_curve (parametersModP p) i P hP
  have hqm := Ideal.mem_map_of_mem q.toRingHom hm
  rw [smoothIdeal, Ideal.map_sup, hq, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at hqm
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Function.comp_def,
    map_mul, map_pow, q, Family.quotient_normalization, one_pow, mul_one] at hqm
  apply Ideal.eq_top_of_isUnit_mem _ hqm
  exact (isUnit_iff_ne_zero.mpr hval).map
    ((Family.quotient (parametersModP p) i).toRingHom.comp C)

/-- One integer protects both finite projection and the actual Jacobian cover. -/
theorem exists_curve_good_integer : ∃ N : ℤ, N ≠ 0 ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      (∀ i : Fin 2, Module.Finite (Polynomial (PfaffianFieldModP p))
        (Family.AffineRing (parametersModP p) i)) ∧
      ∀ i : Fin 2, Ideal.span (Set.range fun j : Fin 6 ↦
        Family.quotient (parametersModP p) i (familyJ4Even (parametersModP p) j)) = ⊤ := by
  obtain ⟨Np, hNp, hp⟩ := exists_projection_good_integer
  obtain ⟨Ns, hNs, hs⟩ := exists_smooth_good_integer
  refine ⟨Np * Ns, mul_ne_zero hNp hNs, fun p _ hgood ↦ ?_⟩
  exact ⟨finite_chart_modP p (hp p (fun h ↦ hgood (dvd_mul_of_dvd_left h Ns))),
    hs p (fun h ↦ hgood (dvd_mul_of_dvd_right h Np))⟩

end SmoothnessDescent

section GenericFiber

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

def curveToLModP (p : ℕ) [Fact p.Prime] :
    curveSchemeModP p ⟶ Spec (CommRingCat.of (PfaffianFieldModP p)) :=
  Family.structureMap (parametersModP p)

def curveToKModP (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)] :
    curveSchemeModP p ⟶ Spec (CommRingCat.of (GenericFieldModP p)) :=
  curveToLModP p ≫ Spec.map
    (CommRingCat.ofHom (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)))

/-- Generic fiber of the actual first affine projection chart. -/
abbrev CurveFiberModP (p : ℕ) [Fact p.Prime] :=
  RatFunc (PfaffianFieldModP p) ⊗[Polynomial (PfaffianFieldModP p)]
    Family.AffineRing (parametersModP p) 0

instance curveFiberModP_commRing (p : ℕ) [Fact p.Prime] : CommRing (CurveFiberModP p) :=
  inferInstanceAs (CommRing (RatFunc (PfaffianFieldModP p) ⊗[Polynomial (PfaffianFieldModP p)]
    Family.AffineRing (parametersModP p) 0))

instance curveFiberModP_algebra (p : ℕ) [Fact p.Prime] :
    Algebra (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  Algebra.TensorProduct.leftAlgebra

theorem curveFiberModP_finite (p : ℕ) [Fact p.Prime]
    [Module.Finite (Polynomial (PfaffianFieldModP p))
      (Family.AffineRing (parametersModP p) 0)] :
    Module.Finite (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) := inferInstance

def curveAffineToFiberModP (p : ℕ) [Fact p.Prime] :
    Family.AffineRing (parametersModP p) 0 →ₐ[Polynomial (PfaffianFieldModP p)]
      CurveFiberModP p := Algebra.TensorProduct.includeRight

theorem curveAffineToFiberModP_coordinate (p : ℕ) [Fact p.Prime] :
    curveAffineToFiberModP p (Family.coordinate (parametersModP p) 0) =
      algebraMap (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)
        (algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))
          (Polynomial.X : Polynomial (PfaffianFieldModP p))) := by
  have hx : Family.coordinate (parametersModP p) 0 =
      algebraMap (Polynomial (PfaffianFieldModP p))
        (Family.AffineRing (parametersModP p) 0) Polynomial.X :=
    (Polynomial.aeval_X _).symm
  rw [hx, AlgHom.commutes]
  exact IsScalarTower.algebraMap_apply (Polynomial (PfaffianFieldModP p))
    (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) Polynomial.X

end GenericFiber

section IntegralCurve

/-- A single integral base on which the prescribed projection is finite. -/
abbrev CurveSpreadRing := SpreadTraceRing projectionDiscriminantZ

def curveSpreadParameters : Fin 42 → CurveSpreadRing :=
  fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) CurveSpreadRing (X j)

theorem curveSpreadProjection_isUnit :
    IsUnit (projectionMacaulayMatrix (projectionPowerCombination curveSpreadParameters)).det := by
  rw [show curveSpreadParameters =
    (fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) CurveSpreadRing (X j)) from rfl,
    projectionDiscriminant_naturality]
  exact IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * projectionDiscriminantZ)
    (dvd_mul_left _ _)

instance curveSpreadChart_finite (i : Fin 2) :
    Module.Finite (Polynomial CurveSpreadRing) (Family.AffineRing curveSpreadParameters i) := by
  apply Family.finite_of_relations
  intro d hd
  apply homogeneous_mem_projectionBaseIdeal curveSpreadParameters _ _
    (isHomogeneous_monomial 1 hd)
  intro e
  exact projection_monomial_mem_of_isUnit _ (reducedFamilyIdeal_homogeneous _)
    (projectionPowerCombination curveSpreadParameters) (projectionPowerCombination_mem _)
    curveSpreadProjection_isUnit e

abbrev curveSpreadScheme := Family.curveScheme curveSpreadParameters

def curveSpreadToComplex : CurveSpreadRing →+* PfaffianField :=
  spreadTraceToField projectionDiscriminantZ projectionDiscriminantZ_ne_zero

instance curveSpreadRing_isDomain : IsDomain CurveSpreadRing :=
  IsLocalization.isDomain_of_le_nonZeroDivisors CurveSpreadRing
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero jacDet40_int_ne_zero projectionDiscriminantZ_ne_zero)))

theorem curveSpreadToComplex_parameter (j : Fin 42) :
    curveSpreadToComplex (curveSpreadParameters j) = genericParameters j := by
  rw [curveSpreadToComplex, curveSpreadParameters, spreadTraceToField,
    IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, MvPolynomial.map_X]
  rfl

/-- The complex chart obtained from the new family is the frozen concrete chart. -/
def complexAffineEquiv (i : Fin 2) :
    Family.AffineRing genericParameters i ≃ₐ[PfaffianField] curveAffineRing i :=
  AlgEquiv.refl

def curveSpreadChartToComplex (i : Fin 2) :
    Family.AffineRing curveSpreadParameters i →+* curveAffineRing i :=
  (complexAffineEquiv i).toRingHom.comp
    (Family.affineMapTo curveSpreadParameters curveSpreadToComplex genericParameters
      curveSpreadToComplex_parameter i)

theorem curveSpreadChartToComplex_quotient (i : Fin 2)
    (P : MvPolynomial (Fin 6) CurveSpreadRing) :
    curveSpreadChartToComplex i (Family.quotient curveSpreadParameters i P) =
      curveAffineQuotient i (MvPolynomial.map curveSpreadToComplex P) := rfl

def curveSpreadToModP (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0) :
    CurveSpreadRing →+* PfaffianFieldModP p :=
  spreadTraceToModP projectionDiscriminantZ p Fact.out hP

theorem curveSpreadToModP_parameter (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (j : Fin 42) : curveSpreadToModP p hP (curveSpreadParameters j) = parametersModP p j := by
  rw [curveSpreadToModP, curveSpreadParameters, spreadTraceToModP, IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, MvPolynomial.map_X]
  rfl

def curveSpreadChartToModP (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (i : Fin 2) : Family.AffineRing curveSpreadParameters i →+*
      Family.AffineRing (parametersModP p) i :=
  Family.affineMapTo curveSpreadParameters (curveSpreadToModP p hP) (parametersModP p)
    (curveSpreadToModP_parameter p hP) i

theorem curveSpreadChartToModP_quotient (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (i : Fin 2) (P : MvPolynomial (Fin 6) CurveSpreadRing) :
    curveSpreadChartToModP p hP i (Family.quotient curveSpreadParameters i P) =
      Family.quotient (parametersModP p) i (MvPolynomial.map (curveSpreadToModP p hP) P) := rfl

open scoped TensorProduct

/-- The actual integral chart becomes a finite free algebra after inverting
one nonzero polynomial in the projection coordinate. -/
theorem exists_free_curve_projection_spread (i : Fin 2) :
    ∃ f : Polynomial CurveSpreadRing, f ≠ 0 ∧
      Module.Free (Localization.Away f)
        ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) ∧
      Module.Finite (Localization.Away f)
        ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters i) := by
  let R := Polynomial CurveSpreadRing
  let A := Family.AffineRing curveSpreadParameters i
  let K := FractionRing R
  have : Module.FinitePresentation R A := Module.finitePresentation_of_finite R A
  let : Module.Free K (K ⊗[R] A) := Module.Free.of_divisionRing K (K ⊗[R] A)
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors R) (TensorProduct.mk R K A 1) K
  let := hfree
  refine ⟨f, nonZeroDivisors.ne_zero hf, ?_, inferInstance⟩
  exact Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers f) A)

/-- The polynomial inverted in a finite free presentation remains nonzero in
the reduced rational function field outside a fixed finite set of primes. -/
theorem spreadPolynomial_nonvanishing_mod_p (Δ : MvPolynomial (Fin 42) ℤ)
    (hΔ : Δ ≠ 0) (f : Polynomial (SpreadTraceRing Δ)) (hf : f ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
        (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) Δ ≠ 0),
        Polynomial.map (spreadTraceToModP Δ p hp hΔp) f ≠ 0 := by
  obtain ⟨N, hN, hgood⟩ := spread_nonvanishing_mod_p Δ hΔ f.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hf)
  refine ⟨N, hN, fun p _ hp ↦ ?_⟩
  obtain ⟨hdet, hΔp, hc⟩ := hgood p hp
  refine ⟨hdet, hΔp, fun hz ↦ hc ?_⟩
  have he := congrArg (fun P : Polynomial (PfaffianFieldModP p) ↦ P.coeff f.natDegree) hz
  simpa only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] using he

end IntegralCurve

section MultiplicationTrace

open scoped TensorProduct

/-- Multiplication trace commutes with scalar extension of a finite free algebra,
including extension from an integral spread ring to positive characteristic. -/
theorem multiplicationTrace_baseChange {R A S : Type*}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [Module.Free R A] [Module.Finite R A] (x : A) :
    Algebra.trace S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] x) =
      algebraMap R S (Algebra.trace R A x) := by
  have hm : Algebra.lmul S (S ⊗[R] A) ((1 : S) ⊗ₜ[R] x) =
      (Algebra.lmul R A x).baseChange S := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change ((1 : S) ⊗ₜ[R] x) * (a ⊗ₜ[R] b) = a ⊗ₜ[R] (x * b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [Algebra.trace_apply, hm, LinearMap.trace_baseChange]
  rfl

/-- A finite free integral trace model with the correct complex coefficient has
the prescribed concrete coefficient after reduction modulo every good prime. -/
theorem multiplicationTraceModP_eq_of_complex_comparison (M : ConcreteSpreadModel)
    (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
    (A : Type) [CommRing A] [Algebra (SpreadTraceRing (M.Δ * D)) A]
    [Module.Free (SpreadTraceRing (M.Δ * D)) A]
    [Module.Finite (SpreadTraceRing (M.Δ * D)) A] (x : Fin 33 → A)
    (hc : ∀ a, spreadTraceToField (M.Δ * D) (mul_ne_zero M.Δ_ne_zero hD)
      (Algebra.trace (SpreadTraceRing (M.Δ * D)) A (x a)) = concreteTraceCoeff a)
    (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (hΔDp : MvPolynomial.map (Int.castRingHom (ZMod p)) (M.Δ * D) ≠ 0) :
    let _ : Algebra (SpreadTraceRing (M.Δ * D)) (PfaffianFieldModP p) :=
      (spreadTraceToModP (M.Δ * D) p Fact.out hΔDp).toAlgebra
    ∀ a, Algebra.trace (PfaffianFieldModP p)
      ((PfaffianFieldModP p) ⊗[SpreadTraceRing (M.Δ * D)] A)
      ((1 : PfaffianFieldModP p) ⊗ₜ[SpreadTraceRing (M.Δ * D)] x a) =
        M.traceCoeffModP p Fact.out hΔp a := by
  let : Algebra (SpreadTraceRing (M.Δ * D)) (PfaffianFieldModP p) :=
    (spreadTraceToModP (M.Δ * D) p Fact.out hΔDp).toAlgebra
  dsimp only
  intro a
  rw [multiplicationTrace_baseChange]
  exact traceCoeffModP_eq_of_integral_comparison M D hD
    (fun a ↦ Algebra.trace (SpreadTraceRing (M.Δ * D)) A (x a)) hc p hΔp hΔDp a

end MultiplicationTrace

section DifferentialTrace

open scoped TensorProduct

variable (K F A : Type) [CommRing K] [CommRing F] [CommRing A]
variable [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
variable [Algebra.FormallyEtale F A]

/-- Differential trace on a finite étale algebra, expressed using its scalar
trace and the canonical étale base-change isomorphism on forms. -/
def finiteAlgebraDiffTrace (r : ℕ) : deRhamModule K A r →ₗ[F] deRhamModule K F r :=
  (TensorProduct.lid F (deRhamModule K F r)).toLinearMap.comp
    ((TensorProduct.map (Algebra.trace F A) LinearMap.id).comp
      ((deRhamModuleBaseChange K F A r).restrictScalars F).symm.toLinearMap)

theorem finiteAlgebraDiffTrace_smul_map (r : ℕ) (a : A) (ω : deRhamModule K F r) :
    finiteAlgebraDiffTrace K F A r
      (a • deRhamMap (IsScalarTower.toAlgHom K F A) r ω) =
        Algebra.trace F A a • ω := by
  rw [← deRhamModuleBaseChange_tmul]
  simp only [finiteAlgebraDiffTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

end DifferentialTrace

theorem finiteAlgebraDiffTrace_eq_finiteDiffTrace (K F E : Type)
    [CommRing K] [Field F] [Field E] [Algebra K F] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] [Algebra.IsSeparable F E] (r : ℕ) :
    let _ := Algebra.FormallyEtale.of_isSeparable F E
    finiteAlgebraDiffTrace K F E r = finiteDiffTrace K F E r := rfl

/-- Pulling a base-changed form to a component only changes its scalar
coefficient. This is the comparison needed before applying component traces. -/
theorem deRhamMap_smul_base (K F A B : Type)
    [CommRing K] [CommRing F] [CommRing A] [CommRing B]
    [Algebra K F] [Algebra K A] [Algebra K B] [Algebra F A] [Algebra F B]
    [IsScalarTower K F A] [IsScalarTower K F B]
    (f : A →ₐ[F] B) (r : ℕ) (a : A) (ω : deRhamModule K F r) :
    deRhamMap (f.restrictScalars K) r
      (a • deRhamMap (IsScalarTower.toAlgHom K F A) r ω) =
        f a • deRhamMap (IsScalarTower.toAlgHom K F B) r ω := by
  rw [deRhamMap_smul]
  congr 1
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  congr 1
  apply congrArg (fun g : F →ₐ[K] B ↦ deRhamMap g r)
  apply AlgHom.ext
  intro x
  exact f.commutes x

/-- On a product of separable fields, differential trace is the unweighted
sum of the field differential traces on every form. -/
theorem finiteAlgebraDiffTrace_eq_sum_of_equiv_pi (K F A : Type)
    [CommRing K] [Field F] [CommRing A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    [Algebra.FormallyEtale F A]
    {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra K (E i)] [∀ i, Algebra F (E i)]
    [∀ i, IsScalarTower K F (E i)] [∀ i, Module.Finite F (E i)]
    [∀ i, Algebra.IsSeparable F (E i)]
    (e : A ≃ₐ[F] ∀ i, E i) (r : ℕ) (ω : deRhamModule K A r) :
    finiteAlgebraDiffTrace K F A r ω =
      ∑ i, finiteDiffTrace K F (E i) r
        (deRhamMap (((Pi.evalAlgHom F E i).comp e.toAlgHom).restrictScalars K) r ω) := by
  classical
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F A r).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    rw [deRhamModuleBaseChange_tmul, finiteAlgebraDiffTrace_smul_map]
    simp_rw [deRhamMap_smul_base, finiteDiffTrace_smul_map]
    rw [← Finset.sum_smul,
      QcrSeedBindingConcrete.algebra_trace_eq_sum_of_equiv_pi E e a]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

/-- The differential trace on a finite étale algebra commutes with the
exterior derivative in every characteristic. -/
theorem finiteAlgebraDiffTrace_diff (K F A : Type)
    [CommRing K] [Field F] [CommRing A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    [Algebra.Etale F A] (r : ℕ) (ω : deRhamModule K A r) :
    deRhamDiff K F r (finiteAlgebraDiffTrace K F A r ω) =
      finiteAlgebraDiffTrace K F A (r + 1) (deRhamDiff K A r ω) := by
  classical
  obtain ⟨ι, hι, E, hfield, halg, e, hE⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := A)).mp inferInstance
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Algebra K (E i) := ((algebraMap F (E i)).comp (algebraMap K F)).toAlgebra
  have (i : ι) : IsScalarTower K F (E i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have (i : ι) : Module.Finite F (E i) := (hE i).1
  have (i : ι) : Algebra.IsSeparable F (E i) := (hE i).2
  rw [finiteAlgebraDiffTrace_eq_sum_of_equiv_pi K F A E e r, map_sum,
    finiteAlgebraDiffTrace_eq_sum_of_equiv_pi K F A E e (r + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteDiffTrace_diff, ← deRhamMap_diff]

theorem finiteAlgebraDiffTrace_closed (K F A : Type)
    [CommRing K] [Field F] [CommRing A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    [Algebra.Etale F A] (r : ℕ) (ω : deRhamModule K A r)
    (hω : deRhamDiff K A r ω = 0) :
    deRhamDiff K F r (finiteAlgebraDiffTrace K F A r ω) = 0 := by
  rw [finiteAlgebraDiffTrace_diff, hω, map_zero]

/-- Frobenius base change commutes with multiplication trace for finite free
algebras, including the whole generic fiber rather than just one field factor. -/
theorem frobenius_multiplicationTrace_includeLeft (R F A : Type)
    [CommRing R] [CommRing F] [CommRing A] (p : ℕ) [CharP R p] [Fact p.Prime]
    [Algebra R F] [Algebra R A] [Algebra F A] [IsScalarTower R F A]
    [Module.Free F A] [Module.Finite F A] (a : A) :
    Algebra.trace (FrobTwist R p F) (FrobTwist R p A) (FrobTwist.includeLeft R p A a) =
      FrobTwist.includeLeft R p F (Algebra.trace F A a) := by
  let := FrobTwist.leftAlgebra R p F
  let e := FrobTwist.extensionBaseChangeEquiv R p F A
  have he : e ((1 : FrobTwist R p F) ⊗ₜ[F] a) = FrobTwist.includeLeft R p A a := by
    change TensorProduct.tmul R ((1 : F) • a) (1 : FrobScalar R p) = _
    rw [one_smul]
    rfl
  rw [← he, Algebra.trace_eq_of_algEquiv]
  exact multiplicationTrace_baseChange a

/-- Equality of an ordinary trace coefficient with a reduced concrete
coefficient gives exactly the coefficient used in its Frobenius-twisted form. -/
theorem twistedTraceFormModP_eq_multiplicationTrace
    (M : ConcreteSpreadModel) (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p)) M.Δ ≠ 0)
    (A : Type) [CommRing A] [Algebra (GenericFieldModP p) A]
    [Algebra (PfaffianFieldModP p) A]
    [IsScalarTower (GenericFieldModP p) (PfaffianFieldModP p) A]
    [Module.Free (PfaffianFieldModP p) A] [Module.Finite (PfaffianFieldModP p) A]
    (a : Fin 33) (x : A)
    (hx : Algebra.trace (PfaffianFieldModP p) A x = M.traceCoeffModP p Fact.out hΔp a) :
    twistedTraceFormModP M p hΔp a =
      Algebra.trace (FrobTwist (GenericFieldModP p) p (PfaffianFieldModP p))
        (FrobTwist (GenericFieldModP p) p A)
        (FrobTwist.includeLeft (GenericFieldModP p) p A x) •
          pfaffianTwistedDeRhamBasisModP p pfaffianTopIdx := by
  rw [frobenius_multiplicationTrace_includeLeft, hx]
  rfl

section FrobeniusGeometry

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (A : Type) [CommRing A] [Algebra R A]

/-- Relative Frobenius induces a homeomorphism on affine spectra over an
arbitrary base of characteristic `p`, with no perfectness assumption. -/
theorem relativeFrobeniusSpec_isHomeomorph :
    IsHomeomorph (PrimeSpectrum.comap (FrobTwist.relFrob R p A).toRingHom) := by
  apply PrimeSpectrum.isHomeomorph_comap
  · intro a
    refine ⟨p, (Fact.out : p.Prime).pos, FrobTwist.includeLeft R p A a, ?_⟩
    change FrobTwist.relFrob R p A (FrobTwist.tmul R p A a 1) = a ^ p
    rw [FrobTwist.relFrob_tmul, one_smul]
  · intro x hx
    change IsNilpotent x
    refine ⟨p, ?_⟩
    rw [← FrobTwist.includeLeft_relFrob, show FrobTwist.relFrob R p A x = 0 from hx,
      map_zero]

/-- The open correspondence for the affine Frobenius twist is induced by
relative Frobenius, rather than by an inverse to coefficient Frobenius. -/
def relativeFrobeniusSpecHomeomorph :
    PrimeSpectrum A ≃ₜ PrimeSpectrum (FrobTwist R p A) :=
  (relativeFrobeniusSpec_isHomeomorph R p A).homeomorph

def relativeFrobeniusOpens : TopologicalSpace.Opens (PrimeSpectrum A) ≃o
    TopologicalSpace.Opens (PrimeSpectrum (FrobTwist R p A)) :=
  (relativeFrobeniusSpecHomeomorph R p A).opensCongr

theorem relativeFrobeniusOpens_basicOpen (a : A) :
    relativeFrobeniusOpens R p A (PrimeSpectrum.basicOpen a) =
      PrimeSpectrum.basicOpen (FrobTwist.includeLeft R p A a) := by
  apply (relativeFrobeniusOpens R p A).symm.injective
  rw [OrderIso.symm_apply_apply]
  apply TopologicalSpace.Opens.ext
  ext x
  change (a ∉ x.asIdeal) ↔ FrobTwist.relFrob R p A (FrobTwist.includeLeft R p A a) ∉ x.asIdeal
  rw [FrobTwist.includeLeft_apply, FrobTwist.relFrob_tmul, one_smul,
    x.isPrime.pow_mem_iff_mem p (Fact.out : p.Prime).pos]

/-- Frobenius base change commutes with the rings of basic affine opens.
These are the local section isomorphisms for a Frobenius section model. -/
def frobeniusLocalizationEquiv (a : A) :
    letI := FrobTwist.leftAlgebra R p A
    FrobTwist R p (Localization.Away a) ≃ₐ[FrobTwist R p A]
      Localization.Away (algebraMap A (FrobTwist R p A) a) := by
  letI := FrobTwist.leftAlgebra R p A
  exact (FrobTwist.extensionBaseChangeEquiv R p A (Localization.Away a)).symm.trans
    (IsLocalization.Away.tensorEquiv (A := Localization.Away a)
      (r := a) (FrobTwist R p A))

end FrobeniusGeometry

section TwistedCurveCharts

open scoped TensorProduct

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable (L : Type) [CommRing L] [Algebra R L] (t : Fin 42 → L) (i : Fin 2)

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Frobenius base change of the actual incidence chart is the incidence
chart with coefficients in the tensor twist of the parameter field. -/
def curveAffineFrobeniusEquiv :
    letI := FrobTwist.leftAlgebra R p L
    FrobTwist R p (Family.AffineRing t i) ≃ₐ[FrobTwist R p L]
      Family.AffineRing (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i := by
  letI := FrobTwist.leftAlgebra R p L
  exact (FrobTwist.extensionBaseChangeEquiv R p L (Family.AffineRing t i)).symm.trans
    (Family.affineBaseChangeEquiv t i)

theorem curveAffineFrobeniusEquiv_includeLeft (P : MvPolynomial (Fin 6) L) :
    letI := FrobTwist.leftAlgebra R p L
    curveAffineFrobeniusEquiv R p L t i
      (FrobTwist.includeLeft R p (Family.AffineRing t i) (Family.quotient t i P)) =
      Family.quotient (fun j ↦ algebraMap L (FrobTwist R p L) (t j)) i
        (MvPolynomial.map (algebraMap L (FrobTwist R p L)) P) := by
  let := FrobTwist.leftAlgebra R p L
  have he : FrobTwist.extensionBaseChangeEquiv R p L (Family.AffineRing t i)
      ((1 : FrobTwist R p L) ⊗ₜ[L] Family.quotient t i P) =
      FrobTwist.includeLeft R p (Family.AffineRing t i) (Family.quotient t i P) := by
    change TensorProduct.tmul R ((1 : L) • Family.quotient t i P)
      (1 : FrobScalar R p) = _
    rw [one_smul]
    rfl
  rw [← he]
  simp only [curveAffineFrobeniusEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, Family.affineBaseChangeEquiv_tmul_quotient, one_smul]

end TwistedCurveCharts

section TraceDiscriminant

open LinearMap
open scoped TensorProduct

/-- A nondegenerate multiplication-trace pairing detects every nilpotent. -/
theorem isReduced_of_traceForm_nondegenerate (F A : Type)
    [Field F] [CommRing A] [Algebra F A]
    (h : (Algebra.traceForm F A).Nondegenerate) : IsReduced A := by
  refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_⟩
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

/-- Nondegeneracy of the trace pairing implies separability of every field
factor, so it gives finite étaleness even over a nonperfect field. -/
theorem etale_of_traceForm_nondegenerate (F A : Type)
    [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]
    (h : (Algebra.traceForm F A).Nondegenerate) : Algebra.Etale F A := by
  classical
  have : IsReduced A := isReduced_of_traceForm_nondegenerate F A h
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let I := MaximalSpectrum A
  let : Fintype I := Fintype.ofFinite I
  let E : I → Type := fun i ↦ A ⧸ i.asIdeal
  let (i : I) : Field (E i) := Ideal.Quotient.field i.asIdeal
  let e : A ≃ₐ[F] ∀ i, E i := (IsArtinianRing.equivPi A).restrictScalars F
  have hsep (i : I) : Algebra.IsSeparable F (E i) := by
    apply ((traceForm_nondegenerate_tfae F (E i)).out 2 1).mp
    intro ht
    let x : A := e.symm (Pi.single i 1)
    have hx : x = 0 := h.1 x fun y ↦ by
      rw [Algebra.traceForm_apply,
        QcrSeedBindingConcrete.algebra_trace_eq_sum_of_equiv_pi E e]
      simp only [map_mul, x, AlgEquiv.apply_symm_apply, Pi.mul_apply]
      rw [Finset.sum_eq_single i]
      · rw [ht]
        rfl
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, zero_mul, map_zero]
      · simp
    have hz := congrArg (fun z ↦ e z i) hx
    simp [x] at hz
  exact (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := A)).mpr
    ⟨I, inferInstance, E, inferInstance, inferInstance, e,
      fun i ↦ ⟨inferInstance, hsep i⟩⟩

/-- A nonzero determinant of a trace matrix is a finite-étaleness certificate. -/
theorem etale_of_traceMatrix_det_ne_zero (F A : Type)
    [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F A)
    (h : (Algebra.traceMatrix F b).det ≠ 0) : Algebra.Etale F A := by
  apply etale_of_traceForm_nondegenerate F A
  apply BilinForm.nondegenerate_of_det_ne_zero (Algebra.traceForm F A) b
  simpa only [Algebra.traceMatrix_of_basis] using h

/-- The trace discriminant of a finite free algebra specializes by applying
the coefficient map, using the transported basis. -/
theorem traceMatrix_baseChange {R A S : Type}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [Module.Free R A] [Module.Finite R A]
    {ι : Type} (b : Module.Basis ι R A) :
    Algebra.traceMatrix S (b.baseChange S) =
      (Algebra.traceMatrix R b).map (algebraMap R S) := by
  ext i j
  change Algebra.trace S (S ⊗[R] A)
      ((b.baseChange S i) * (b.baseChange S j)) =
    algebraMap R S (Algebra.trace R A (b i * b j))
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, multiplicationTrace_baseChange]

theorem traceMatrix_baseChange_det {R A S : Type}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [Module.Free R A] [Module.Finite R A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) :
    (Algebra.traceMatrix S (b.baseChange S)).det =
      algebraMap R S (Algebra.traceMatrix R b).det := by
  rw [traceMatrix_baseChange]
  exact (RingHom.map_det (algebraMap R S) (Algebra.traceMatrix R b)).symm

/-- The multiplication-trace pairing of a finite étale algebra is nondegenerate. -/
theorem traceForm_nondegenerate_of_etale (F A : Type)
    [Field F] [CommRing A] [Algebra F A] [Algebra.Etale F A] :
    (Algebra.traceForm F A).Nondegenerate := by
  classical
  obtain ⟨I, hI, E, hfield, halg, e, hE⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := A)).mp inferInstance
  let : Fintype I := Fintype.ofFinite I
  have (i : I) : Module.Finite F (E i) := (hE i).1
  have (i : I) : Algebra.IsSeparable F (E i) := (hE i).2
  have hleft : (Algebra.traceForm F A).SeparatingLeft := by
    intro x hx
    apply e.injective
    ext i
    simp only [map_zero, Pi.zero_apply]
    apply (traceForm_nondegenerate F (E i)).1
    intro z
    have hz := hx (e.symm (Pi.single i z))
    rw [Algebra.traceForm_apply,
      QcrSeedBindingConcrete.algebra_trace_eq_sum_of_equiv_pi E e] at hz
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply] at hz
    rw [Finset.sum_eq_single i] at hz
    · simpa only [Pi.single_eq_same, Algebra.traceForm_apply] using hz
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, mul_zero, map_zero]
    · simp
  exact ⟨hleft, fun x hx ↦ hleft x fun y ↦ by
    simpa only [Algebra.traceForm_apply, mul_comm] using hx y⟩

theorem traceMatrix_det_ne_zero_of_etale (F A : Type)
    [Field F] [CommRing A] [Algebra F A] [Algebra.Etale F A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F A) :
    (Algebra.traceMatrix F b).det ≠ 0 := by
  rw [Algebra.traceMatrix_of_basis]
  exact (BilinForm.nondegenerate_iff_det_ne_zero b).mp
    (traceForm_nondegenerate_of_etale F A)

end TraceDiscriminant

section PolynomialBaseChange

open scoped TensorProduct AlgebraMonoidAlgebra

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem polynomial_algebraMap_apply (P : Polynomial R) :
    algebraMap (Polynomial R) (Polynomial S) P = Polynomial.map (algebraMap R S) P := by
  ext n
  simp [AddMonoidAlgebra.algebraMap_def, Polynomial.coeff_map]

/-- Coefficient base change of the projection line, as an algebra equivalence. -/
def polynomialTensorEquiv : S ⊗[R] Polynomial R ≃ₐ[S] Polynomial S :=
  Algebra.IsPushout.equiv R S (Polynomial R) (Polynomial S)

theorem polynomialTensorEquiv_one_tmul (P : Polynomial R) :
    polynomialTensorEquiv R S ((1 : S) ⊗ₜ[R] P) =
      Polynomial.map (algebraMap R S) P := by
  rw [polynomialTensorEquiv, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  ext n
  simp [AddMonoidAlgebra.algebraMap_def, Polynomial.coeff_map]

end PolynomialBaseChange

namespace Family

section ProjectionBaseChange

open scoped TensorProduct AlgebraMonoidAlgebra

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable (t : Fin 42 → R) (i : Fin 2)

local instance (priority := low) affineCoefficientAlgebra :
    Algebra (AffineRing t i) (AffineRing (fun j ↦ algebraMap R S (t j)) i) :=
  (affineMap t (algebraMap R S) i).toAlgebra

local instance affineCoefficientTower : IsScalarTower R (AffineRing t i)
    (AffineRing (fun j ↦ algebraMap R S (t j)) i) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := AffineRing t i)
    (A := AffineRing (fun j ↦ algebraMap R S (t j)) i) fun r ↦ by
    change quotient _ i (C (algebraMap R S r)) = affineMap t (algebraMap R S) i (quotient t i (C r))
    rw [affineMap_quotient, MvPolynomial.map_C]

local instance affineCoefficientPushout : Algebra.IsPushout R S (AffineRing t i)
    (AffineRing (fun j ↦ algebraMap R S (t j)) i) := by
  constructor
  apply IsBaseChange.of_equiv (affineBaseChangeEquiv (S := S) t i).toLinearEquiv
  intro a
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  change affineBaseChangeEquiv t i ((1 : S) ⊗ₜ[R] quotient t i P) = _
  rw [affineBaseChangeEquiv_tmul_quotient, one_smul]
  rfl

local instance (priority := low) affineProjectionCoefficientAlgebra :
    Algebra (Polynomial R) (AffineRing (fun j ↦ algebraMap R S (t j)) i) :=
  ((projection (fun j ↦ algebraMap R S (t j)) i).toRingHom.comp
    (algebraMap (Polynomial R) (Polynomial S))).toAlgebra

local instance affineProjectionCoefficientTower :
    IsScalarTower (Polynomial R) (Polynomial S)
      (AffineRing (fun j ↦ algebraMap R S (t j)) i) :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial R) (S := Polynomial S)
    (A := AffineRing (fun j ↦ algebraMap R S (t j)) i) fun _ ↦ rfl

local instance affineProjectionSourceTower :
    IsScalarTower (Polynomial R) (AffineRing t i)
      (AffineRing (fun j ↦ algebraMap R S (t j)) i) := by
  apply IsScalarTower.of_algebraMap_eq
  intro P
  change projection _ i (algebraMap (Polynomial R) (Polynomial S) P) =
    affineMap t (algebraMap R S) i (projection t i P)
  have hmap : algebraMap (Polynomial R) (Polynomial S) P =
      Polynomial.map (algebraMap R S) P := by
    ext n
    simp [AddMonoidAlgebra.algebraMap_def, Polynomial.coeff_map]
  rw [hmap]
  unfold projection
  have hc : (algebraMap S (AffineRing (fun j ↦ algebraMap R S (t j)) i)).comp
      (algebraMap R S) = (affineMap t (algebraMap R S) i).comp
        (algebraMap R (AffineRing t i)) := by
    ext r
    change quotient _ i (C (algebraMap R S r)) =
      affineMap t (algebraMap R S) i (quotient t i (C r))
    rw [affineMap_quotient, MvPolynomial.map_C]
  rw [Polynomial.map_aeval_eq_aeval_map hc, affineMap_coordinate]

local instance affineProjectionScalarTower : IsScalarTower R (Polynomial S)
    (AffineRing (fun j ↦ algebraMap R S (t j)) i) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change quotient _ i (C (algebraMap R S r)) =
    projection _ i (Polynomial.C (algebraMap R S r))
  rw [projection, Polynomial.aeval_C]
  rfl

local instance affineProjectionPushout : Algebra.IsPushout (Polynomial R) (Polynomial S)
    (AffineRing t i) (AffineRing (fun j ↦ algebraMap R S (t j)) i) := by
  have : Algebra.IsPushout R (AffineRing t i) S
      (AffineRing (fun j ↦ algebraMap R S (t j)) i) :=
    Algebra.IsPushout.symm (affineCoefficientPushout t i)
  exact Algebra.IsPushout.symm
    ((Algebra.IsPushout.comp_iff R (Polynomial R) S (Polynomial S)).mp inferInstance)

/-- The integral projection fiber specializes to the actual coefficient
specialization of the incidence equations. -/
def projectionBaseChangeEquiv (T : Type) [CommRing T]
    [Algebra (Polynomial R) T] [Algebra (Polynomial S) T]
    [IsScalarTower (Polynomial R) (Polynomial S) T] :
    T ⊗[Polynomial R] AffineRing t i ≃ₐ[T]
      T ⊗[Polynomial S] AffineRing (fun j ↦ algebraMap R S (t j)) i :=
  (Algebra.TensorProduct.cancelBaseChange (Polynomial R) (Polynomial S) T T
    (AffineRing t i)).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T)
        (Algebra.IsPushout.equiv (Polynomial R) (Polynomial S) (AffineRing t i)
          (AffineRing (fun j ↦ algebraMap R S (t j)) i)))

def projectionBaseChangeEquivTo (s : Fin 42 → S)
    (hs : ∀ j, algebraMap R S (t j) = s j)
    (T : Type) [CommRing T] [Algebra (Polynomial R) T] [Algebra (Polynomial S) T]
    [IsScalarTower (Polynomial R) (Polynomial S) T] :
    T ⊗[Polynomial R] AffineRing t i ≃ₐ[T] T ⊗[Polynomial S] AffineRing s i := by
  have h : (fun j ↦ algebraMap R S (t j)) = s := funext hs
  subst s
  exact projectionBaseChangeEquiv t i T

end ProjectionBaseChange

end Family

section ComplexProjectionFiber

open scoped TensorProduct

/-- In characteristic zero a reduced finite algebra is a product of finite
separable field extensions. -/
theorem etale_of_finite_reduced_charZero (F A : Type)
    [Field F] [CharZero F] [CommRing A] [Algebra F A]
    [Module.Finite F A] [IsReduced A] : Algebra.Etale F A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let I := MaximalSpectrum A
  let E : I → Type := fun i ↦ A ⧸ i.asIdeal
  let (i : I) : Field (E i) := Ideal.Quotient.field i.asIdeal
  exact (Algebra.Etale.iff_exists_algEquiv_prod (K := F) (A := A)).mpr
    ⟨I, inferInstance, E, inferInstance, inferInstance,
      (IsArtinianRing.equivPi A).restrictScalars F, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- The actual complex specialization of the projection fiber is finite étale. -/
theorem complexProjectionFiber_etale :
    Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Polynomial PfaffianField]
        Family.AffineRing genericParameters 0) := by
  let A := Family.AffineRing genericParameters 0
  let B := (RatFunc PfaffianField) ⊗[Polynomial PfaffianField] A
  have : Module.Finite (Polynomial PfaffianField) A := curveAffineRing0_finite
  have : IsReduced A := QcrCurveSmooth.curveAffineRing_isReduced 0
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization ((nonZeroDivisors (Polynomial PfaffianField)).map
      (algebraMap (Polynomial PfaffianField) A)) B :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors (Polynomial PfaffianField))
      (RatFunc PfaffianField)).mpr inferInstance
  have : IsReduced B := isReduced_localizationPreserves
    ((nonZeroDivisors (Polynomial PfaffianField)).map
      (algebraMap (Polynomial PfaffianField) A)) B inferInstance
  exact etale_of_finite_reduced_charZero (RatFunc PfaffianField) B

end ComplexProjectionFiber

open scoped TensorProduct in
local instance curveFreeFiberCommRing (f : Polynomial CurveSpreadRing)
    (T : Type) [CommRing T] [Algebra (Localization.Away f) T] :
    CommRing (T ⊗[Localization.Away f] ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0)) :=
  Algebra.TensorProduct.instCommRing (R := Localization.Away f) (A := T)
    (B := (Localization.Away f) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0)

open scoped TensorProduct in
local instance curveFreeFiberAlgebra (f : Polynomial CurveSpreadRing)
    (T : Type) [CommRing T] [Algebra (Localization.Away f) T] :
    Algebra T (T ⊗[Localization.Away f] ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0)) :=
  Algebra.TensorProduct.leftAlgebra (R := Localization.Away f) (S := T) (A := T)
    (B := (Localization.Away f) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0)

section IntegralProjectionDiscriminant

open scoped TensorProduct AlgebraMonoidAlgebra

local instance curveSpreadComplexAlgebra : Algebra CurveSpreadRing PfaffianField :=
  curveSpreadToComplex.toAlgebra

def curveProjectionToComplex : Polynomial CurveSpreadRing →+* RatFunc PfaffianField :=
  (algebraMap (Polynomial PfaffianField) (RatFunc PfaffianField)).comp
    (Polynomial.mapRingHom curveSpreadToComplex)

theorem curveProjectionToComplex_injective : Function.Injective curveProjectionToComplex :=
  (IsFractionRing.injective (Polynomial PfaffianField) (RatFunc PfaffianField)).comp
    (Polynomial.map_injective _ (spreadTraceToField_injective projectionDiscriminantZ
      projectionDiscriminantZ_ne_zero))

local instance curveProjectionComplexTower : IsScalarTower (Polynomial CurveSpreadRing)
    (Polynomial PfaffianField) (RatFunc PfaffianField) :=
  IsScalarTower.of_algebraMap_eq (R := Polynomial CurveSpreadRing)
    (S := Polynomial PfaffianField) (A := RatFunc PfaffianField) fun _ ↦ rfl

theorem curveProjectionToComplex_eq_algebraMap (P : Polynomial CurveSpreadRing) :
    curveProjectionToComplex P =
      algebraMap (Polynomial CurveSpreadRing) (RatFunc PfaffianField) P := by
  rw [IsScalarTower.algebraMap_apply (Polynomial CurveSpreadRing)
    (Polynomial PfaffianField) (RatFunc PfaffianField), polynomial_algebraMap_apply]
  rfl

theorem integralProjectionComplex_etale :
    Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0) := by
  have := complexProjectionFiber_etale
  exact Algebra.Etale.of_equiv
    (A := (RatFunc PfaffianField) ⊗[Polynomial PfaffianField]
      Family.AffineRing genericParameters 0)
    (Family.projectionBaseChangeEquivTo curveSpreadParameters 0 genericParameters
      curveSpreadToComplex_parameter (RatFunc PfaffianField)).symm

def curveFreeToComplex (f : Polynomial CurveSpreadRing) (hf : f ≠ 0) :
    Localization.Away f →+* RatFunc PfaffianField :=
  IsLocalization.Away.lift f (g := curveProjectionToComplex) (isUnit_iff_ne_zero.mpr
    (fun hz ↦ hf (curveProjectionToComplex_injective (hz.trans (map_zero _).symm))))

theorem curveFreeToComplex_algebraMap (f : Polynomial CurveSpreadRing) (hf : f ≠ 0)
    (P : Polynomial CurveSpreadRing) :
    curveFreeToComplex f hf (algebraMap (Polynomial CurveSpreadRing) (Localization.Away f) P) =
      curveProjectionToComplex P := IsLocalization.Away.lift_eq f _ P

theorem curveFreeComplex_etale (f : Polynomial CurveSpreadRing) (hf : f ≠ 0) :
    letI := (curveFreeToComplex f hf).toAlgebra
    Algebra.Etale (RatFunc PfaffianField)
      ((RatFunc PfaffianField) ⊗[Localization.Away f]
        ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
          Family.AffineRing curveSpreadParameters 0)) := by
  let := (curveFreeToComplex f hf).toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) (Localization.Away f)
      (RatFunc PfaffianField) := IsScalarTower.of_algebraMap_eq
    (R := Polynomial CurveSpreadRing) (S := Localization.Away f)
    (A := RatFunc PfaffianField) fun P ↦
    (curveProjectionToComplex_eq_algebraMap P).symm.trans
      (curveFreeToComplex_algebraMap f hf P).symm
  have := integralProjectionComplex_etale
  exact Algebra.Etale.of_equiv
    (Algebra.TensorProduct.cancelBaseChange (Polynomial CurveSpreadRing)
      (Localization.Away f) (RatFunc PfaffianField) (RatFunc PfaffianField)
      (Family.AffineRing curveSpreadParameters 0)).symm

/-- The integral trace discriminant is nonzero, because its complex generic
fiber is the verified finite étale projection fiber. -/
theorem curveFreeTraceMatrix_det_ne_zero (f : Polynomial CurveSpreadRing) (hf : f ≠ 0)
    [Module.Free (Localization.Away f)
      ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0)]
    [Module.Finite (Localization.Away f)
      ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (Localization.Away f)
      ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0)) :
    (Algebra.traceMatrix (Localization.Away f) b).det ≠ 0 := by
  let := (curveFreeToComplex f hf).toAlgebra
  have := curveFreeComplex_etale f hf
  have h := traceMatrix_det_ne_zero_of_etale (RatFunc PfaffianField)
    ((RatFunc PfaffianField) ⊗[Localization.Away f]
      ((Localization.Away f) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0))
    (b.baseChange (RatFunc PfaffianField))
  rw [traceMatrix_baseChange_det (R := Localization.Away f)
    (A := (Localization.Away f) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0) (S := RatFunc PfaffianField) b] at h
  exact fun hz ↦ h (by rw [hz, map_zero])

end IntegralProjectionDiscriminant

section ReducedProjectionDiscriminant

open scoped AlgebraMonoidAlgebra

def curveProjectionToModP (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0) :
    Polynomial CurveSpreadRing →+* RatFunc (PfaffianFieldModP p) :=
  (algebraMap (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))).comp
    (Polynomial.mapRingHom (curveSpreadToModP p hP))

theorem curveProjectionToModP_eq_algebraMap (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (P : Polynomial CurveSpreadRing) :
    letI := (curveSpreadToModP p hP).toAlgebra
    curveProjectionToModP p hP P =
      algebraMap (Polynomial CurveSpreadRing) (RatFunc (PfaffianFieldModP p)) P := by
  let := (curveSpreadToModP p hP).toAlgebra
  rw [IsScalarTower.algebraMap_apply (Polynomial CurveSpreadRing)
    (Polynomial (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p)),
    polynomial_algebraMap_apply]
  rfl

def curveFreeToModP (f : Polynomial CurveSpreadRing) (p : ℕ) [Fact p.Prime]
    [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (hf : Polynomial.map (curveSpreadToModP p hP) f ≠ 0) :
    Localization.Away f →+* RatFunc (PfaffianFieldModP p) :=
  IsLocalization.Away.lift f (g := curveProjectionToModP p hP)
    (isUnit_iff_ne_zero.mpr fun hz ↦ hf
      (IsFractionRing.injective (Polynomial (PfaffianFieldModP p))
        (RatFunc (PfaffianFieldModP p)) (hz.trans (map_zero _).symm)))

theorem curveFreeToModP_algebraMap (f : Polynomial CurveSpreadRing) (p : ℕ)
    [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
    (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0)
    (hf : Polynomial.map (curveSpreadToModP p hP) f ≠ 0) (g : Polynomial CurveSpreadRing) :
    curveFreeToModP f p hP hf (algebraMap (Polynomial CurveSpreadRing) (Localization.Away f) g) =
      curveProjectionToModP p hP g := IsLocalization.Away.lift_eq f _ g

/-- A nonzero element of the localized projection ring remains nonzero
outside one finite set of characteristics, together with its denominator. -/
theorem curveFree_nonvanishing_mod_p (f : Polynomial CurveSpreadRing) (hf : f ≠ 0)
    (d : Localization.Away f) (hd : d ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      ∃ (hp : ¬ (p : ℤ) ∣ dPhi_sub_Z.det)
        (hP : MvPolynomial.map (Int.castRingHom (ZMod p)) projectionDiscriminantZ ≠ 0),
        letI : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hp⟩
        ∃ hf' : Polynomial.map (curveSpreadToModP p hP) f ≠ 0,
          curveFreeToModP f p hP hf' d ≠ 0 := by
  let num := (IsLocalization.Away.sec f d).1
  have hnum : num ≠ 0 := by
    intro hz
    have hs := IsLocalization.Away.sec_spec f d
    change d * algebraMap (Polynomial CurveSpreadRing) (Localization.Away f)
      (f ^ (IsLocalization.Away.sec f d).2) =
        algebraMap (Polynomial CurveSpreadRing) (Localization.Away f) num at hs
    rw [hz, map_zero, map_pow] at hs
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow
      (IsLocalization.Away.sec f d).2
    exact hd (hu.mul_left_eq_zero.mp hs)
  obtain ⟨N, hN, hgood⟩ := spreadPolynomial_nonvanishing_mod_p projectionDiscriminantZ
    projectionDiscriminantZ_ne_zero (f * num) (mul_ne_zero hf hnum)
  refine ⟨N, hN, fun p _ hp ↦ ?_⟩
  obtain ⟨hdet, hP, hprod⟩ := hgood p hp
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  change Polynomial.map (curveSpreadToModP p hP) (f * num) ≠ 0 at hprod
  have hf' : Polynomial.map (curveSpreadToModP p hP) f ≠ 0 := by
    intro hz
    exact hprod (by rw [Polynomial.map_mul, hz, zero_mul])
  have hn' : Polynomial.map (curveSpreadToModP p hP) num ≠ 0 := by
    intro hz
    exact hprod (by rw [Polynomial.map_mul, hz, mul_zero])
  refine ⟨hdet, hP, hf', fun hz ↦ ?_⟩
  have hs := congrArg (curveFreeToModP f p hP hf') (IsLocalization.Away.sec_spec f d)
  rw [map_mul, hz, zero_mul, curveFreeToModP_algebraMap] at hs
  exact hn' (IsFractionRing.injective (Polynomial (PfaffianFieldModP p))
    (RatFunc (PfaffianFieldModP p)) (hs.symm.trans (map_zero _).symm))

end ReducedProjectionDiscriminant

open scoped TensorProduct AlgebraMonoidAlgebra

/-- The actual projection fiber is finite étale in every characteristic
outside one finite set of primes. -/
theorem exists_curve_etale_good_integer :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ N →
      Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) := by
  classical
  obtain ⟨f, hf, hfree, hfinite⟩ := exists_free_curve_projection_spread 0
  let A := (Localization.Away f) ⊗[Polynomial CurveSpreadRing]
    Family.AffineRing curveSpreadParameters 0
  let b := Module.Free.chooseBasis (Localization.Away f) A
  let d := (Algebra.traceMatrix (Localization.Away f) b).det
  have hd : d ≠ 0 := curveFreeTraceMatrix_det_ne_zero f hf b
  obtain ⟨N, hN, hgood⟩ := curveFree_nonvanishing_mod_p f hf d hd
  refine ⟨N, hN, fun p _ hp ↦ ?_⟩
  obtain ⟨hdet, hP, hf', hd'⟩ := hgood p hp
  have : Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det) := ⟨hdet⟩
  let : Algebra CurveSpreadRing (PfaffianFieldModP p) := (curveSpreadToModP p hP).toAlgebra
  let : Algebra (Localization.Away f) (RatFunc (PfaffianFieldModP p)) :=
    (curveFreeToModP f p hP hf').toAlgebra
  have : IsScalarTower (Polynomial CurveSpreadRing) (Localization.Away f)
      (RatFunc (PfaffianFieldModP p)) := IsScalarTower.of_algebraMap_eq
    (R := Polynomial CurveSpreadRing) (S := Localization.Away f)
    (A := RatFunc (PfaffianFieldModP p)) fun P ↦
      (curveProjectionToModP_eq_algebraMap p hP P).symm.trans
        (curveFreeToModP_algebraMap f p hP hf' P).symm
  have : IsScalarTower (Polynomial CurveSpreadRing) (Polynomial (PfaffianFieldModP p))
      (RatFunc (PfaffianFieldModP p)) :=
    IsScalarTower.of_algebraMap_eq (R := Polynomial CurveSpreadRing)
      (S := Polynomial (PfaffianFieldModP p)) (A := RatFunc (PfaffianFieldModP p)) fun _ ↦ rfl
  have : Algebra.Etale (RatFunc (PfaffianFieldModP p))
      ((RatFunc (PfaffianFieldModP p)) ⊗[Localization.Away f] A) := by
    apply etale_of_traceMatrix_det_ne_zero (RatFunc (PfaffianFieldModP p))
      ((RatFunc (PfaffianFieldModP p)) ⊗[Localization.Away f] A)
      (b.baseChange (RatFunc (PfaffianFieldModP p)))
    rw [traceMatrix_baseChange_det (R := Localization.Away f) (A := A)
      (S := RatFunc (PfaffianFieldModP p)) b]
    exact hd'
  have : Algebra.Etale (RatFunc (PfaffianFieldModP p))
      ((RatFunc (PfaffianFieldModP p)) ⊗[Polynomial CurveSpreadRing]
        Family.AffineRing curveSpreadParameters 0) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.cancelBaseChange
      (Polynomial CurveSpreadRing) (Localization.Away f)
      (RatFunc (PfaffianFieldModP p)) (RatFunc (PfaffianFieldModP p))
      (Family.AffineRing curveSpreadParameters 0))
  exact Algebra.Etale.of_equiv
    (A := (RatFunc (PfaffianFieldModP p)) ⊗[Polynomial CurveSpreadRing]
      Family.AffineRing curveSpreadParameters 0)
    (Family.projectionBaseChangeEquivTo curveSpreadParameters 0 (parametersModP p)
      (curveSpreadToModP_parameter p hP) (RatFunc (PfaffianFieldModP p)))

section CurveFiberResidues

variable (p : ℕ) [Fact p.Prime]
variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

local instance curveFiberFree : Module.Free (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  Module.Free.of_divisionRing _ _

local instance curveFiberFinite :
    Module.Finite (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p) :=
  Algebra.FormallyUnramified.finite_of_free _ _

local instance curveFiberReduced : IsReduced (CurveFiberModP p) :=
  Algebra.FormallyUnramified.isReduced_of_field (RatFunc (PfaffianFieldModP p)) _

local instance curveFiberArtinian : IsArtinianRing (CurveFiberModP p) :=
  IsArtinianRing.of_finite (RatFunc (PfaffianFieldModP p)) _

local instance curveFiberMaxFintype : Fintype (MaximalSpectrum (CurveFiberModP p)) :=
  Fintype.ofFinite _

local instance curveFiberResidueField (P : MaximalSpectrum (CurveFiberModP p)) :
    Field (CurveFiberModP p ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal

/-- At a good prime the actual projection fiber is the product of its
residue fields, with no multiplicities from nilpotents. -/
def curveFiberResidueEquiv : CurveFiberModP p ≃ₐ[RatFunc (PfaffianFieldModP p)]
    ∀ P : MaximalSpectrum (CurveFiberModP p), CurveFiberModP p ⧸ P.asIdeal :=
  (IsArtinianRing.equivPi (CurveFiberModP p)).restrictScalars _

variable [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]

/-- Differential trace on the reduced projection fiber is exactly the
unweighted sum of the differential traces of its residue fields. -/
theorem curveFiberDiffTrace_eq_residue_sum (r : ℕ)
    (ω : deRhamModule (GenericFieldModP p) (CurveFiberModP p) r) :
    finiteAlgebraDiffTrace (GenericFieldModP p) (RatFunc (PfaffianFieldModP p))
      (CurveFiberModP p) r ω =
      ∑ P : MaximalSpectrum (CurveFiberModP p), finiteDiffTrace (GenericFieldModP p)
        (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p ⧸ P.asIdeal) r
        (deRhamMap (Ideal.Quotient.mkₐ (GenericFieldModP p) P.asIdeal) r ω) := by
  classical
  exact finiteAlgebraDiffTrace_eq_sum_of_equiv_pi (GenericFieldModP p)
    (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)
    (fun P : MaximalSpectrum (CurveFiberModP p) ↦ CurveFiberModP p ⧸ P.asIdeal)
    (curveFiberResidueEquiv p) r ω

end CurveFiberResidues

end QcrCartierCurveModP
