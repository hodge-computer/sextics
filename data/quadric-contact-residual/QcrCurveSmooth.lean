import Proposal.QcrCurveIncidence
import Proposal.QcrPfaffianFamily
import Proposal.QcrPfaffianSeed
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousField

/-!
# Geometry of the two-chart Pfaffian incidence curve

This module extends the frozen incidence and parameter-family modules. The overlap
maps below are the actual homogeneous rescaling maps on the two affine quotients.

The proof proceeds from separatedness and the generic projection through sparse
Macaulay lifting, exact seed certificates, and the smooth affine charts. Fixed-width
natural-number blocks store the certificate tables; their checks use kernel reduction.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCurveSmooth

open QcrCurveIncidence QcrPfaffianFamily MvPolynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

section OverlapDiagonal

/-- Restriction from the first actual affine chart to the overlap. -/
def overlapLeft : curveAffineRing0 →ₐ[PfaffianField] curveOverlapRing :=
  Algebra.algHom PfaffianField curveAffineRing0 curveOverlapRing

/-- Restriction from the second chart, expressed in the first chart's normalization. -/
def overlapRight : curveAffineRing1 →ₐ[PfaffianField] curveOverlapRing :=
  curveOverlapChartMap 0

theorem overlapRight_coordinate : overlapRight curveAffineCoordinate1 =
    IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 :=
  curveOverlapChartMap_coordinate 0

/-- The affine ring map of the mixed-chart diagonal over L. -/
def overlapDiagonal : curveAffineRing0 ⊗[PfaffianField] curveAffineRing1 →ₐ[PfaffianField]
    curveOverlapRing :=
  Algebra.TensorProduct.lift overlapLeft overlapRight (fun _ _ ↦ Commute.all _ _)

private theorem away_sec_reconstruction {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (x : A) [IsLocalization.Away x S] (z : S) :
    algebraMap A S (IsLocalization.Away.sec x z).1 *
      IsLocalization.Away.invSelf x ^ (IsLocalization.Away.sec x z).2 = z := by
  rw [← IsLocalization.Away.sec_spec x z, map_pow, mul_assoc, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- The inverse projection coordinate from chart one generates the localization of chart zero. -/
theorem overlapDiagonal_surjective : Function.Surjective overlapDiagonal := by
  intro z
  let s := IsLocalization.Away.sec curveAffineCoordinate0 z
  refine ⟨s.1 ⊗ₜ[PfaffianField] (curveAffineCoordinate1 ^ s.2), ?_⟩
  change overlapLeft s.1 * overlapRight (curveAffineCoordinate1 ^ s.2) = z
  rw [map_pow, overlapRight_coordinate]
  exact away_sec_reconstruction curveAffineCoordinate0 z

end OverlapDiagonal

section StructureMorphism

universe u

/-- The affine structure morphism of an R-algebra. -/
abbrev affineStructure (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

theorem affineStructure_naturality {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineStructure R A = affineStructure R B := by
  rw [affineStructure, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

theorem specMap_comp_algHom {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem specMap_canonicalAlgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    Spec.map (CommRingCat.ofHom (Algebra.algHom R A B).toRingHom) = affineStructure A B := rfl

theorem affineStructure_tower {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    affineStructure A B ≫ affineStructure R A = affineStructure R B :=
  affineStructure_naturality (Algebra.algHom R A B)

/-- The coefficient structure on each object of the actual affine gluing diagram. -/
def curvePieceStructure (k : WidePushoutShape (Fin 2)) :
    curveGluingDiagram.obj k ⟶ Spec (CommRingCat.of PfaffianField) :=
  match k with
  | none => affineStructure PfaffianField curveOverlapRing
  | some i => affineStructure PfaffianField (curveAffineRing i)

theorem curvePieceStructure_compat (i : Fin 2) :
    curveOverlapInclusion i ≫ curvePieceStructure (some i) = curvePieceStructure none := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · change affineStructure curveAffineRing0 curveOverlapRing ≫
      affineStructure PfaffianField curveAffineRing0 = affineStructure PfaffianField curveOverlapRing
    exact affineStructure_tower (R := PfaffianField) (A := curveAffineRing0) (B := curveOverlapRing)
  · change (curveOverlapSchemeEquiv.hom ≫ affineStructure curveAffineRing1 curveOverlapRing1) ≫
      affineStructure PfaffianField curveAffineRing1 =
        affineStructure PfaffianField curveOverlapRing
    rw [Category.assoc, affineStructure_tower]
    exact affineStructure_naturality (R := PfaffianField) (A := curveOverlapRing1)
      (B := curveOverlapRing) curveOverlapEquiv.symm.toAlgHom

/-- The coefficient morphisms form a cocone because homogeneous rescaling is L-linear. -/
def curveStructureCocone : Cocone curveGluingDiagram where
  pt := Spec (CommRingCat.of PfaffianField)
  ι := {
    app := curvePieceStructure
    naturality := by
      intro i j f
      cases f with
      | id i =>
        change (𝟙 _) ≫ curvePieceStructure i = curvePieceStructure i ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init i =>
        change curveOverlapInclusion i ≫ curvePieceStructure (some i) = curvePieceStructure none
        exact curvePieceStructure_compat i }

/-- The actual glued incidence curve as an L-scheme. -/
def genericCurveStructure : genericCurveScheme ⟶ Spec (CommRingCat.of PfaffianField) :=
  colimit.desc curveGluingDiagram curveStructureCocone

theorem genericCurveChart_structure (i : Fin 2) :
    genericCurveChart i ≫ genericCurveStructure = affineStructure PfaffianField (curveAffineRing i) :=
  colimit.ι_desc curveStructureCocone (some i)

end StructureMorphism

section ChartIntersections

/-- A point common to the two affine charts comes from the prescribed reciprocal overlap. -/
theorem genericCurveChart_preimage :
    genericCurveChart 1 ⁻¹ᵁ genericCurveOpen 0 = curveOverlapInclusion1.opensRange := by
  apply TopologicalSpace.Opens.ext
  ext x
  change (∃ y, genericCurveChart 0 y = genericCurveChart 1 x) ↔
    ∃ z, curveOverlapInclusion1 z = x
  constructor
  · rintro ⟨y, hy⟩
    change colimit.ι curveGluingDiagram (some 0) y =
      colimit.ι curveGluingDiagram (some 1) x at hy
    obtain ⟨k, f0, f1, z, _, hz⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff curveGluingDiagram).mp hy
    cases f0 with
    | id k => cases f1
    | init i =>
      cases f1 with
      | init j => exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    refine ⟨curveOverlapInclusion0 z, ?_⟩
    have h0 := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z)
      (colimit.w curveGluingDiagram (.init 0))
    have h1 := congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z)
      (colimit.w curveGluingDiagram (.init 1))
    exact h0.trans h1.symm

/-- The actual overlap scheme is the scheme-theoretic intersection of the two affine charts. -/
theorem genericCurveCharts_isPullback : IsPullback curveOverlapInclusion0 curveOverlapInclusion1
    (genericCurveChart 0) (genericCurveChart 1) := by
  apply IsOpenImmersion.isPullback
  · exact (colimit.w curveGluingDiagram (.init 1)).trans
      (colimit.w curveGluingDiagram (.init 0)).symm
  · exact genericCurveChart_preimage

end ChartIntersections

section AffineProducts

universe u
variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]

/-- The affine product map determined by two R-algebra homomorphisms. -/
def affineProductMap (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    Spec (CommRingCat.of C) ⟶ pullback (affineStructure R A) (affineStructure R B) :=
  pullback.lift (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Spec.map (CommRingCat.ofHom g.toRingHom))
    ((affineStructure_naturality f).trans (affineStructure_naturality g).symm)

theorem affineProductMap_eq (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    affineProductMap f g =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).toRingHom) ≫
          (pullbackSpecIso R A B).inv := by
  apply pullback.hom_ext
  · simp only [affineProductMap, affineStructure, pullback.lift_fst, Category.assoc,
      pullbackSpecIso_inv_fst, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    change f x = (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)) (x ⊗ₜ[R] (1 : B))
    simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · simp only [affineProductMap, affineStructure, pullback.lift_snd, Category.assoc,
      pullbackSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    change g x = (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)) ((1 : A) ⊗ₜ[R] x)
    simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem affineProductMap_isClosedImmersion (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (h : Function.Surjective (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _))) :
    IsClosedImmersion (affineProductMap f g) := by
  rw [affineProductMap_eq]
  exact @IsClosedImmersion.comp _ _ _ _ _
    (IsClosedImmersion.spec_of_surjective _ h) inferInstance

/-- Tensor surjectivity proves that a chart intersection maps as a closed subscheme
of the relative affine product. -/
theorem affineIntersectionMap_isClosedImmersion {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of R)) (a : Spec (CommRingCat.of A) ⟶ X)
    (b : Spec (CommRingCat.of B) ⟶ X)
    (ha : a ≫ s = affineStructure R A) (hb : b ≫ s = affineStructure R B)
    (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (hpb : IsPullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) a b)
    (h : Function.Surjective (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _))) :
    IsClosedImmersion (pullback.mapDesc a b s) := by
  let e := pullback.congrHom ha hb
  have he : hpb.isoPullback.hom ≫ pullback.mapDesc a b s =
      affineProductMap f g ≫ e.inv := by
    apply pullback.hom_ext <;> simp [e, affineProductMap, pullback.congrHom_inv]
  have hc : IsClosedImmersion (hpb.isoPullback.hom ≫ pullback.mapDesc a b s) := by
    rw [he]
    exact @IsClosedImmersion.comp _ _ _ _ _
      (affineProductMap_isClosedImmersion f g h) inferInstance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    hpb.isoPullback.hom _).mp hc

/-- Swapping the tensor factors preserves the surjectivity of the multiplication map. -/
theorem tensor_lift_swap_surjective (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (h : Function.Surjective (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift g f (fun _ _ ↦ Commute.all _ _)) := by
  have he (w : A ⊗[R] B) :
      Algebra.TensorProduct.lift g f (fun _ _ ↦ Commute.all _ _)
        (Algebra.TensorProduct.comm R A B w) =
      Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) w := by
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.lift_tmul, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro z
  obtain ⟨w, hw⟩ := h z
  exact ⟨Algebra.TensorProduct.comm R A B w, (he w).trans hw⟩

end AffineProducts

section SchemeDiagonalCriteria

universe u
variable {X Y S : Scheme.{u}}

/-- A self-intersection of an affine chart has a closed relative diagonal. -/
theorem selfIntersectionMap_isClosedImmersion (a : Y ⟶ X) [Mono a] [Y.IsSeparated]
    (s : X ⟶ S) : IsClosedImmersion (pullback.mapDesc a a s) := by
  have he : pullback.diagonal a ≫ pullback.mapDesc a a s = pullback.diagonal (a ≫ s) := by
    apply pullback.hom_ext <;> simp
  have hc : IsClosedImmersion (pullback.diagonal a ≫ pullback.mapDesc a a s) := by
    rw [he]
    infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (pullback.diagonal a) _).mp hc

/-- Interchanging the two charts preserves the closed-immersion condition. -/
theorem intersectionMap_isClosedImmersion_swap {Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ X)
    (s : X ⟶ S) (h : IsClosedImmersion (pullback.mapDesc a b s)) :
    IsClosedImmersion (pullback.mapDesc b a s) := by
  have he : (pullbackSymmetry b a).hom ≫ pullback.mapDesc a b s ≫
      (pullbackSymmetry (a ≫ s) (b ≫ s)).hom = pullback.mapDesc b a s := by
    apply pullback.hom_ext <;> simp
  rw [← he]
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance
    (@IsClosedImmersion.comp _ _ _ _ _ h inferInstance)

/-- Separatedness can be checked on the chart-pair cover of the relative product. -/
theorem separated_of_chart_intersections (s : X ⟶ S) (U : X.OpenCover)
    (h : ∀ i j, IsClosedImmersion (pullback.mapDesc (U.f i) (U.f j) s)) : IsSeparated s := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight U U s s) ?_⟩
  intro ⟨i, j⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal s)
    (pullback.map (U.f i ≫ s) (U.f j ≫ s) s s (U.f i) (U.f j) (𝟙 _) (Category.comp_id _) (Category.comp_id _)))
  let e := pullbackDiagonalMapIdIso (U.f i) (U.f j) s
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.inv _).mp ?_
  have he : e.inv ≫ pullback.snd (pullback.diagonal s)
      (pullback.map (U.f i ≫ s) (U.f j ≫ s) s s (U.f i) (U.f j) (𝟙 _) (Category.comp_id _) (Category.comp_id _)) =
        pullback.mapDesc (U.f i) (U.f j) s := by
    apply pullback.hom_ext <;> simp [e]
  rw [he]
  exact h i j

end SchemeDiagonalCriteria

section AffineDiagonalGeometry

/-- The canonical tensor ring structure, with both actual quotient rings fixed explicitly. -/
instance overlapTensorCommRing :
    CommRing (curveAffineRing0 ⊗[PfaffianField] curveAffineRing1) :=
  Algebra.TensorProduct.instCommRing (R := PfaffianField)
    (A := curveAffineRing0) (B := curveAffineRing1)

/-- The mixed-chart diagonal is a concrete closed immersion of affine schemes. -/
def overlapDiagonalScheme : curveOverlapScheme ⟶
    Spec (CommRingCat.of (curveAffineRing0 ⊗[PfaffianField] curveAffineRing1)) :=
  Spec.map (CommRingCat.ofHom overlapDiagonal.toRingHom)

instance : IsClosedImmersion overlapDiagonalScheme :=
  IsClosedImmersion.spec_of_surjective _ overlapDiagonal_surjective

theorem spec_overlapLeft : Spec.map (CommRingCat.ofHom overlapLeft.toRingHom) =
    curveOverlapInclusion0 := rfl

theorem overlapRight_eq_change : overlapRight =
    curveOverlapEquiv.symm.toAlgHom.comp
      (Algebra.algHom PfaffianField curveAffineRing1 curveOverlapRing1) := by
  apply AlgHom.ext
  intro b
  exact (curveOverlapTransition_base 0 b).symm

theorem spec_overlapEquiv :
    Spec.map (CommRingCat.ofHom curveOverlapEquiv.symm.toAlgHom.toRingHom) =
      curveOverlapSchemeEquiv.hom := rfl

theorem spec_overlapRight : Spec.map (CommRingCat.ofHom overlapRight.toRingHom) =
    curveOverlapInclusion1 := by
  change Spec.map (CommRingCat.ofHom overlapRight.toRingHom) =
    curveOverlapSchemeEquiv.hom ≫ affineStructure curveAffineRing1 curveOverlapRing1
  rw [overlapRight_eq_change]
  rw [specMap_comp_algHom, spec_overlapEquiv, specMap_canonicalAlgHom (R := PfaffianField)]

/-- The actual two-chart open cover, in the scheme open-cover API. -/
abbrev curveOpenCover : genericCurveScheme.OpenCover where
  I₀ := Fin 2
  X := curveAffineScheme
  f := genericCurveChart
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    have hx : x ∈ ⨆ i : Fin 2, genericCurveOpen i := by rw [genericCurveOpen_cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩

end AffineDiagonalGeometry

section GenericSeparatedness

theorem genericCurve_mixedIntersection_closed : IsClosedImmersion
    (pullback.mapDesc (genericCurveChart 0) (genericCurveChart 1) genericCurveStructure) := by
  apply affineIntersectionMap_isClosedImmersion (R := PfaffianField)
    (A := curveAffineRing0) (B := curveAffineRing1) (C := curveOverlapRing)
    genericCurveStructure (genericCurveChart 0) (genericCurveChart 1)
    (genericCurveChart_structure 0) (genericCurveChart_structure 1) overlapLeft overlapRight
  · rw [spec_overlapLeft, spec_overlapRight]
    exact genericCurveCharts_isPullback
  · exact overlapDiagonal_surjective

theorem genericCurve_mixedIntersection_closed_swap : IsClosedImmersion
    (pullback.mapDesc (genericCurveChart 1) (genericCurveChart 0) genericCurveStructure) :=
  intersectionMap_isClosedImmersion_swap (genericCurveChart 0) (genericCurveChart 1)
    genericCurveStructure genericCurve_mixedIntersection_closed

/-- The actual two-chart incidence curve is separated over its coefficient field. -/
instance genericCurveStructure_isSeparated : IsSeparated genericCurveStructure := by
  apply separated_of_chart_intersections genericCurveStructure curveOpenCover
  intro i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact selfIntersectionMap_isClosedImmersion (genericCurveChart 0) genericCurveStructure
  · exact genericCurve_mixedIntersection_closed
  · exact genericCurve_mixedIntersection_closed_swap
  · exact selfIntersectionMap_isClosedImmersion (genericCurveChart 1) genericCurveStructure

/-- Absolute separatedness of the concrete glued incidence scheme. -/
instance genericCurveScheme_isSeparated : genericCurveScheme.IsSeparated := by
  constructor
  rw [← terminal.comp_from genericCurveStructure]
  infer_instance

end GenericSeparatedness

section ProjectiveLineAlgebra

universe u
variable (R : Type u) [CommRing R]

/-- The standard Laurent overlap of the two affine lines in the projective line. -/
abbrev projLineOverlapRing := Localization.Away (Polynomial.X : Polynomial R)

def projLineOverlapMap : Polynomial R →ₐ[R] projLineOverlapRing R :=
  Algebra.algHom R (Polynomial R) (projLineOverlapRing R)

def projLineParameter : projLineOverlapRing R := projLineOverlapMap R Polynomial.X

def projLineInverse : projLineOverlapRing R :=
  IsLocalization.Away.invSelf (Polynomial.X : Polynomial R)

theorem projLine_mul_inverse : projLineParameter R * projLineInverse R = 1 :=
  IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial R)

def projLineInverseMap : Polynomial R →ₐ[R] projLineOverlapRing R :=
  Polynomial.aeval (projLineInverse R)

theorem projLineInverseMap_isUnit : IsUnit (projLineInverseMap R Polynomial.X) := by
  rw [projLineInverseMap, Polynomial.aeval_X]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨projLineParameter R, ?_⟩
  rw [mul_comm]
  exact projLine_mul_inverse R

/-- The reciprocal automorphism t ↦ t⁻¹ of the standard overlap. -/
def projLineReverse : projLineOverlapRing R →ₐ[R] projLineOverlapRing R :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial R) (projLineInverseMap_isUnit R)

theorem projLineReverse_base (p : Polynomial R) :
    projLineReverse R (projLineOverlapMap R p) = projLineInverseMap R p :=
  IsLocalization.Away.lift_eq (Polynomial.X : Polynomial R) (projLineInverseMap_isUnit R) p

theorem projLineReverse_parameter : projLineReverse R (projLineParameter R) = projLineInverse R := by
  rw [projLineParameter, projLineReverse_base, projLineInverseMap, Polynomial.aeval_X]

theorem projLineReverse_inverse : projLineReverse R (projLineInverse R) = projLineParameter R := by
  have h := congrArg (projLineReverse R) (projLine_mul_inverse R)
  rw [map_mul, map_one, projLineReverse_parameter] at h
  calc
    _ = (projLineParameter R * projLineInverse R) * projLineReverse R (projLineInverse R) := by
      rw [projLine_mul_inverse, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

theorem projLineReverse_cycle : (projLineReverse R).comp (projLineReverse R) =
    AlgHom.id R (projLineOverlapRing R) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.algHom_ext
  change projLineReverse R (projLineReverse R (projLineParameter R)) = projLineParameter R
  rw [projLineReverse_parameter, projLineReverse_inverse]

def projLineOverlapEquiv : projLineOverlapRing R ≃ₐ[R] projLineOverlapRing R :=
  AlgEquiv.ofAlgHom (projLineReverse R) (projLineReverse R)
    (projLineReverse_cycle R) (projLineReverse_cycle R)

end ProjectiveLineAlgebra

section BinaryGluing

universe u
variable (F : WidePushoutShape (Fin 2) ⥤ Scheme.{u})
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]

/-- A binary affine gluing is covered by its two principal pieces. -/
theorem binaryGluing_covers :
    (⨆ i : Fin 2, (colimit.ι F (some i)).opensRange) = ⊤ := by
  have hall := (Scheme.IsLocallyDirected.openCover F).iSup_opensRange
  change (⨆ k : WidePushoutShape (Fin 2), (colimit.ι F k).opensRange) = ⊤ at hall
  apply top_unique
  calc
    ⊤ = ⨆ k : WidePushoutShape (Fin 2), (colimit.ι F k).opensRange := hall.symm
    _ ≤ _ := by
      apply iSup_le
      intro k
      cases k with
      | none =>
        intro x hx
        obtain ⟨y, rfl⟩ := hx
        apply TopologicalSpace.Opens.mem_iSup.mpr
        refine ⟨0, ?_⟩
        change ∃ z, colimit.ι F (some 0) z = colimit.ι F none y
        refine ⟨F.map (.init 0) y, ?_⟩
        exact congrArg (fun f : F.obj none ⟶ colimit F ↦ f y) (colimit.w F (.init 0))
      | some i => exact le_iSup (fun j : Fin 2 ↦ (colimit.ι F (some j)).opensRange) i

/-- The common object in a binary open gluing is the actual intersection of its pieces. -/
theorem binaryGluing_isPullback : IsPullback (F.map (.init 0)) (F.map (.init 1))
    (colimit.ι F (some 0)) (colimit.ι F (some 1)) := by
  apply IsOpenImmersion.isPullback
  · exact (colimit.w F (.init 1)).trans (colimit.w F (.init 0)).symm
  · apply TopologicalSpace.Opens.ext
    ext x
    change (∃ y, colimit.ι F (some 0) y = colimit.ι F (some 1) x) ↔
      ∃ z, F.map (.init 1) z = x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, f0, f1, z, _, hz⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hy
      cases f0 with
      | id k => cases f1
      | init i =>
        cases f1 with
        | init j => exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      refine ⟨F.map (.init 0) z, ?_⟩
      have h0 := congrArg (fun f : F.obj none ⟶ colimit F ↦ f z) (colimit.w F (.init 0))
      have h1 := congrArg (fun f : F.obj none ⟶ colimit F ↦ f z) (colimit.w F (.init 1))
      exact h0.trans h1.symm

end BinaryGluing

section ProjectiveLineScheme

universe u
variable (R : Type u) [CommRing R]

abbrev projLineAffineScheme : Scheme := Spec (CommRingCat.of (Polynomial R))
abbrev projLineOverlapScheme : Scheme := Spec (CommRingCat.of (projLineOverlapRing R))

def projLineOverlapSchemeEquiv : projLineOverlapScheme R ≅ projLineOverlapScheme R :=
  Scheme.Spec.mapIso ((projLineOverlapEquiv R).symm.toRingEquiv.toCommRingCatIso.op)

def projLineInclusion0 : projLineOverlapScheme R ⟶ projLineAffineScheme R :=
  affineStructure (Polynomial R) (projLineOverlapRing R)

def projLineInclusion1 : projLineOverlapScheme R ⟶ projLineAffineScheme R :=
  (projLineOverlapSchemeEquiv R).hom ≫ projLineInclusion0 R

instance : IsOpenImmersion (projLineInclusion0 R) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (Polynomial R)) Polynomial.X

instance : IsOpenImmersion (projLineInclusion1 R) := by
  unfold projLineInclusion1
  infer_instance

def projLineInclusion (i : Fin 2) : projLineOverlapScheme R ⟶ projLineAffineScheme R :=
  ![projLineInclusion0 R, projLineInclusion1 R] i

instance (i : Fin 2) : IsOpenImmersion (projLineInclusion R i) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · exact inferInstanceAs (IsOpenImmersion (projLineInclusion0 R))
  · exact inferInstanceAs (IsOpenImmersion (projLineInclusion1 R))

def projLineGluingDiagram : WidePushoutShape (Fin 2) ⥤ Scheme :=
  WidePushoutShape.wideSpan (projLineOverlapScheme R) (fun _ ↦ projLineAffineScheme R)
    (projLineInclusion R)

instance {i j : WidePushoutShape (Fin 2)} (f : i ⟶ j) :
    IsOpenImmersion ((projLineGluingDiagram R).map f) := by
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 ((projLineGluingDiagram R).obj i))
    infer_instance
  | init i => exact inferInstanceAs (IsOpenImmersion (projLineInclusion R i))

/-- The projective line, obtained by the standard gluing t ↔ t⁻¹ of two affine lines. -/
abbrev projLineScheme : Scheme := colimit (projLineGluingDiagram R)

def projLineChart (i : Fin 2) : projLineAffineScheme R ⟶ projLineScheme R :=
  colimit.ι (projLineGluingDiagram R) (some i)

def projLineOverlapChart : projLineOverlapScheme R ⟶ projLineScheme R :=
  colimit.ι (projLineGluingDiagram R) none

instance (i : Fin 2) : IsOpenImmersion (projLineChart R i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (projLineGluingDiagram R) (some i)))

def projLineOpen (i : Fin 2) : (projLineScheme R).Opens := (projLineChart R i).opensRange

theorem projLineOpen_cover : ⨆ i : Fin 2, projLineOpen R i = ⊤ :=
  binaryGluing_covers (projLineGluingDiagram R)

def projLineAffineCover : HodgeComputer.CechDeRham.FinAffineCover (projLineScheme R) where
  m := 2
  open_ := projLineOpen R
  isAffine i := isAffineOpen_opensRange (projLineChart R i)
  covers := projLineOpen_cover R

abbrev projLineOpenCover : (projLineScheme R).OpenCover where
  I₀ := Fin 2
  X _ := projLineAffineScheme R
  f := projLineChart R
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    have hx : x ∈ ⨆ i : Fin 2, projLineOpen R i := by rw [projLineOpen_cover]; trivial
    obtain ⟨i, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, y, hy⟩

theorem projLineCharts_isPullback : IsPullback (projLineInclusion0 R) (projLineInclusion1 R)
    (projLineChart R 0) (projLineChart R 1) :=
  binaryGluing_isPullback (projLineGluingDiagram R)

end ProjectiveLineScheme

section ProjectionOverlapAlgebra

/-- The first affine projection restricted to the actual curve overlap. -/
def curveProjectionOverlapBase : Polynomial PfaffianField →ₐ[PfaffianField] curveOverlapRing :=
  overlapLeft.comp curveProjectionAlgebra0

theorem curveProjectionOverlapBase_X : curveProjectionOverlapBase Polynomial.X =
    overlapLeft curveAffineCoordinate0 := by
  rw [curveProjectionOverlapBase, AlgHom.comp_apply, curveProjectionAlgebra0, Polynomial.aeval_X]

theorem curveProjectionOverlapBase_isUnit : IsUnit (curveProjectionOverlapBase Polynomial.X) := by
  rw [curveProjectionOverlapBase_X]
  exact curveOverlap_coordinate0_isUnit

/-- The actual curve overlap maps to the standard Laurent overlap of the projective line. -/
def curveProjectionOverlap : projLineOverlapRing PfaffianField →ₐ[PfaffianField] curveOverlapRing :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial PfaffianField)
    curveProjectionOverlapBase_isUnit

theorem curveProjectionOverlap_base (p : Polynomial PfaffianField) :
    curveProjectionOverlap (projLineOverlapMap PfaffianField p) = curveProjectionOverlapBase p :=
  IsLocalization.Away.lift_eq (Polynomial.X : Polynomial PfaffianField)
    curveProjectionOverlapBase_isUnit p

theorem curveProjectionOverlap_parameter :
    curveProjectionOverlap (projLineParameter PfaffianField) = overlapLeft curveAffineCoordinate0 := by
  rw [projLineParameter, curveProjectionOverlap_base, curveProjectionOverlapBase_X]

theorem curveProjectionOverlap_inverse : curveProjectionOverlap (projLineInverse PfaffianField) =
    IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 := by
  have h := congrArg curveProjectionOverlap (projLine_mul_inverse PfaffianField)
  rw [map_mul, map_one, curveProjectionOverlap_parameter] at h
  have h0 : overlapLeft curveAffineCoordinate0 *
      IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 = 1 :=
    IsLocalization.Away.mul_invSelf curveAffineCoordinate0
  calc
    _ = (IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0 *
        overlapLeft curveAffineCoordinate0) * curveProjectionOverlap (projLineInverse PfaffianField) := by
      rw [mul_comm (IsLocalization.Away.invSelf (S := curveOverlapRing) curveAffineCoordinate0),
        h0, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

theorem curveProjectionOverlap_comp_base :
    curveProjectionOverlap.comp (projLineOverlapMap PfaffianField) = curveProjectionOverlapBase := by
  apply AlgHom.ext
  intro p
  exact curveProjectionOverlap_base p

/-- On the second normalized chart, the projection coordinate is the reciprocal of the first. -/
theorem curveProjectionOverlap_reverse :
    (curveProjectionOverlap.comp (projLineReverse PfaffianField)).comp
      (projLineOverlapMap PfaffianField) = overlapRight.comp curveProjectionAlgebra1 := by
  apply Polynomial.algHom_ext
  change curveProjectionOverlap (projLineReverse PfaffianField (projLineParameter PfaffianField)) =
    overlapRight (curveProjectionAlgebra1 Polynomial.X)
  rw [projLineReverse_parameter, curveProjectionAlgebra1, Polynomial.aeval_X,
    overlapRight_coordinate, curveProjectionOverlap_inverse]

end ProjectionOverlapAlgebra

section GlobalProjection

universe u

theorem spec_projLineOverlapMap (R : Type u) [CommRing R] :
    Spec.map (CommRingCat.ofHom (projLineOverlapMap R).toRingHom) = projLineInclusion0 R := rfl

theorem spec_projLineReverse (R : Type u) [CommRing R] :
    Spec.map (CommRingCat.ofHom (projLineReverse R).toRingHom) =
      (projLineOverlapSchemeEquiv R).hom := rfl

theorem projLineInclusion0_chart (R : Type u) [CommRing R] :
    projLineInclusion0 R ≫ projLineChart R 0 = projLineOverlapChart R :=
  colimit.w (projLineGluingDiagram R) (.init 0)

theorem projLineInclusion1_chart (R : Type u) [CommRing R] :
    projLineInclusion1 R ≫ projLineChart R 1 = projLineOverlapChart R :=
  colimit.w (projLineGluingDiagram R) (.init 1)

/-- The actual map of the curve overlap to the Laurent overlap of the projective line. -/
def curveProjectionOverlapScheme : curveOverlapScheme ⟶ projLineOverlapScheme PfaffianField :=
  Spec.map (CommRingCat.ofHom curveProjectionOverlap.toRingHom)

theorem curveProjectionOverlap_compat0 : curveOverlapInclusion0 ≫ curveAffineProjection0 =
    curveProjectionOverlapScheme ≫ projLineInclusion0 PfaffianField := by
  rw [← spec_overlapLeft, ← spec_projLineOverlapMap PfaffianField]
  unfold curveAffineProjection0 curveProjectionOverlapScheme
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (congrArg AlgHom.toRingHom curveProjectionOverlap_comp_base).symm

theorem curveProjectionOverlap_compat1 : curveOverlapInclusion1 ≫ curveAffineProjection1 =
    curveProjectionOverlapScheme ≫ projLineInclusion1 PfaffianField := by
  rw [← spec_overlapRight]
  unfold curveAffineProjection1 curveProjectionOverlapScheme projLineInclusion1
  rw [← spec_projLineReverse PfaffianField, ← spec_projLineOverlapMap PfaffianField]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (congrArg AlgHom.toRingHom curveProjectionOverlap_reverse).symm

/-- The finite affine projection on either normalized curve chart. -/
def curveProjectionAffine (i : Fin 2) : curveAffineScheme i ⟶ projLineAffineScheme PfaffianField := by
  refine Fin.cases curveAffineProjection0 ?_ i
  intro j
  refine Fin.cases curveAffineProjection1 ?_ j
  intro k
  exact Fin.elim0 k

instance (i : Fin 2) : IsFinite (curveProjectionAffine i) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · exact inferInstanceAs (IsFinite curveAffineProjection0)
  · exact inferInstanceAs (IsFinite curveAffineProjection1)

def curveProjectionPiece (k : WidePushoutShape (Fin 2)) :
    curveGluingDiagram.obj k ⟶ projLineScheme PfaffianField :=
  match k with
  | none => curveProjectionOverlapScheme ≫ projLineOverlapChart PfaffianField
  | some i => curveProjectionAffine i ≫ projLineChart PfaffianField i

theorem curveProjectionPiece_compat (i : Fin 2) :
    curveOverlapInclusion i ≫ curveProjectionPiece (some i) = curveProjectionPiece none := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · change curveOverlapInclusion0 ≫ (curveAffineProjection0 ≫ projLineChart PfaffianField 0) =
      curveProjectionOverlapScheme ≫ projLineOverlapChart PfaffianField
    rw [← Category.assoc, curveProjectionOverlap_compat0, Category.assoc, projLineInclusion0_chart]
  · change curveOverlapInclusion1 ≫ (curveAffineProjection1 ≫ projLineChart PfaffianField 1) =
      curveProjectionOverlapScheme ≫ projLineOverlapChart PfaffianField
    rw [← Category.assoc, curveProjectionOverlap_compat1, Category.assoc, projLineInclusion1_chart]

/-- The two finite affine projections satisfy the gluing condition on the actual curve overlap. -/
def curveProjectionCocone : Cocone curveGluingDiagram where
  pt := projLineScheme PfaffianField
  ι := {
    app := curveProjectionPiece
    naturality := by
      intro i j f
      cases f with
      | id i =>
        change (𝟙 _) ≫ curveProjectionPiece i = curveProjectionPiece i ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init i =>
        change curveOverlapInclusion i ≫ curveProjectionPiece (some i) = curveProjectionPiece none
        exact curveProjectionPiece_compat i }

/-- The global projection [ℓ₀ : ℓ₁] of the actual glued Pfaffian curve. -/
def genericCurveProjection : genericCurveScheme ⟶ projLineScheme PfaffianField :=
  colimit.desc curveGluingDiagram curveProjectionCocone

theorem genericCurveProjection_chart (i : Fin 2) : genericCurveChart i ≫ genericCurveProjection =
    curveProjectionAffine i ≫ projLineChart PfaffianField i :=
  colimit.ι_desc curveProjectionCocone (some i)

end GlobalProjection

section ProjectionPullbackCriteria

universe u

/-- The range of the canonical principal-open affine immersion. -/
theorem affineAway_range (A : Type u) [CommRing A] (a : A) :
    (affineStructure A (Localization.Away a)).opensRange = PrimeSpectrum.basicOpen a :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) a

theorem iso_comp_affineAway_range (A : Type u) [CommRing A] (a : A) {X : Scheme.{u}}
    (e : X ≅ Spec (CommRingCat.of (Localization.Away a))) :
    (e.hom ≫ affineStructure A (Localization.Away a)).opensRange = PrimeSpectrum.basicOpen a := by
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact affineAway_range A a

theorem affineBasicOpen_preimage {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen (f a) :=
  PrimeSpectrum.comap_basicOpen f a

/-- A cartesian square with open vertical maps identifies the inverse image of their ranges. -/
theorem preimage_range_of_isPullback {U V X Y : Scheme.{u}} (g : U ⟶ V) (iU : U ⟶ X)
    (iV : V ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion iU] [IsOpenImmersion iV]
    (h : IsPullback g iU iV f) : f ⁻¹ᵁ iV.opensRange = iU.opensRange := by
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h ⊤).symm

/-- Equality of opens can be checked on any actual scheme open cover. -/
theorem opens_eq_of_cover {X : Scheme.{u}} (U : X.OpenCover) (V W : X.Opens)
    (h : ∀ i, U.f i ⁻¹ᵁ V = U.f i ⁻¹ᵁ W) : V = W := by
  apply TopologicalSpace.Opens.ext
  ext x
  obtain ⟨i, y, rfl⟩ := U.exists_eq x
  change (y ∈ U.f i ⁻¹ᵁ V) ↔ (y ∈ U.f i ⁻¹ᵁ W)
  rw [h i]

end ProjectionPullbackCriteria

section LocalProjectionPullbacks

universe u

theorem curveOverlapInclusion0_range : curveOverlapInclusion0.opensRange =
    PrimeSpectrum.basicOpen curveAffineCoordinate0 :=
  affineAway_range curveAffineRing0 curveAffineCoordinate0

theorem curveOverlapInclusion1_range : curveOverlapInclusion1.opensRange =
    PrimeSpectrum.basicOpen curveAffineCoordinate1 :=
  iso_comp_affineAway_range curveAffineRing1 curveAffineCoordinate1 curveOverlapSchemeEquiv

theorem projLineInclusion0_range (R : Type u) [CommRing R] :
    (projLineInclusion0 R).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) :=
  affineAway_range (Polynomial R) Polynomial.X

theorem projLineInclusion1_range (R : Type u) [CommRing R] :
    (projLineInclusion1 R).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) :=
  iso_comp_affineAway_range (Polynomial R) Polynomial.X (projLineOverlapSchemeEquiv R)

/-- The first affine projection pulls the Laurent open back to the actual curve overlap. -/
theorem curveProjectionOverlap_isPullback0 : IsPullback curveProjectionOverlapScheme
    curveOverlapInclusion0 (projLineInclusion0 PfaffianField) curveAffineProjection0 := by
  apply IsOpenImmersion.isPullback
  · exact curveProjectionOverlap_compat0
  · rw [projLineInclusion0_range, curveOverlapInclusion0_range]
    unfold curveAffineProjection0
    rw [affineBasicOpen_preimage]
    congr 1
    exact Polynomial.aeval_X curveAffineCoordinate0

/-- The reciprocal affine projection has the same cartesian overlap square. -/
theorem curveProjectionOverlap_isPullback1 : IsPullback curveProjectionOverlapScheme
    curveOverlapInclusion1 (projLineInclusion1 PfaffianField) curveAffineProjection1 := by
  apply IsOpenImmersion.isPullback
  · exact curveProjectionOverlap_compat1
  · rw [projLineInclusion1_range, curveOverlapInclusion1_range]
    unfold curveAffineProjection1
    rw [affineBasicOpen_preimage]
    congr 1
    exact Polynomial.aeval_X curveAffineCoordinate1

end LocalProjectionPullbacks

section GlobalFiniteProjection

theorem genericCurveProjection_preimage0 :
    genericCurveProjection ⁻¹ᵁ projLineOpen PfaffianField 0 = genericCurveOpen 0 := by
  apply opens_eq_of_cover curveOpenCover
  intro i
  change genericCurveChart i ⁻¹ᵁ (genericCurveProjection ⁻¹ᵁ projLineOpen PfaffianField 0) =
    genericCurveChart i ⁻¹ᵁ genericCurveOpen 0
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [← Scheme.Hom.comp_preimage, genericCurveProjection_chart, Scheme.Hom.comp_preimage]
    change curveAffineProjection0 ⁻¹ᵁ
      (projLineChart PfaffianField 0 ⁻¹ᵁ (projLineChart PfaffianField 0).opensRange) =
        genericCurveChart 0 ⁻¹ᵁ (genericCurveChart 0).opensRange
    simp only [Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
  · rw [← Scheme.Hom.comp_preimage, genericCurveProjection_chart, Scheme.Hom.comp_preimage]
    change curveAffineProjection1 ⁻¹ᵁ
      (projLineChart PfaffianField 1 ⁻¹ᵁ (projLineChart PfaffianField 0).opensRange) =
        genericCurveChart 1 ⁻¹ᵁ (genericCurveChart 0).opensRange
    rw [preimage_range_of_isPullback _ _ _ _ (projLineCharts_isPullback PfaffianField),
      preimage_range_of_isPullback _ _ _ _ curveProjectionOverlap_isPullback1]
    exact genericCurveChart_preimage.symm

theorem genericCurveProjection_preimage1 :
    genericCurveProjection ⁻¹ᵁ projLineOpen PfaffianField 1 = genericCurveOpen 1 := by
  apply opens_eq_of_cover curveOpenCover
  intro i
  change genericCurveChart i ⁻¹ᵁ (genericCurveProjection ⁻¹ᵁ projLineOpen PfaffianField 1) =
    genericCurveChart i ⁻¹ᵁ genericCurveOpen 1
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [← Scheme.Hom.comp_preimage, genericCurveProjection_chart, Scheme.Hom.comp_preimage]
    change curveAffineProjection0 ⁻¹ᵁ
      (projLineChart PfaffianField 0 ⁻¹ᵁ (projLineChart PfaffianField 1).opensRange) =
        genericCurveChart 0 ⁻¹ᵁ (genericCurveChart 1).opensRange
    rw [preimage_range_of_isPullback _ _ _ _ (projLineCharts_isPullback PfaffianField).flip,
      preimage_range_of_isPullback _ _ _ _ curveProjectionOverlap_isPullback0,
      preimage_range_of_isPullback _ _ _ _ genericCurveCharts_isPullback.flip]
  · rw [← Scheme.Hom.comp_preimage, genericCurveProjection_chart, Scheme.Hom.comp_preimage]
    change curveAffineProjection1 ⁻¹ᵁ
      (projLineChart PfaffianField 1 ⁻¹ᵁ (projLineChart PfaffianField 1).opensRange) =
        genericCurveChart 1 ⁻¹ᵁ (genericCurveChart 1).opensRange
    simp only [Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]

/-- The prescribed two standard opens pull back to precisely the actual two affine curve charts. -/
theorem genericCurveProjection_preimage (i : Fin 2) :
    genericCurveProjection ⁻¹ᵁ projLineOpen PfaffianField i = genericCurveOpen i := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · exact genericCurveProjection_preimage0
  · exact genericCurveProjection_preimage1

/-- The cartesian chart compatibility for the global projection. -/
theorem genericCurveProjection_chart_isPullback (i : Fin 2) :
    IsPullback (curveProjectionAffine i) (genericCurveChart i)
      (projLineChart PfaffianField i) genericCurveProjection := by
  apply IsOpenImmersion.isPullback
  · exact genericCurveProjection_chart i
  · exact genericCurveProjection_preimage i

/-- The actual global projection [ℓ₀ : ℓ₁] is finite. -/
instance genericCurveProjection_isFinite : IsFinite genericCurveProjection := by
  have hloc : ∀ i : Fin 2,
      IsFinite (pullback.snd genericCurveProjection (projLineChart PfaffianField i)) := by
    intro i
    let h := (genericCurveProjection_chart_isPullback i).flip
    have hc : IsFinite (h.isoPullback.hom ≫
        pullback.snd genericCurveProjection (projLineChart PfaffianField i)) := by
      rw [h.isoPullback_hom_snd]
      infer_instance
    have hcomp : IsFinite (h.isoPullback.inv ≫ (h.isoPullback.hom ≫
        pullback.snd genericCurveProjection (projLineChart PfaffianField i))) := inferInstance
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hcomp
  let P : MorphismProperty Scheme.{0} := fun {X Y} f ↦ IsFinite f
  have hP : HasAffineProperty P (affineAnd RingHom.Finite) := by
    rw [HasAffineProperty.affineAnd_iff P RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
    intro X Y f
    exact isFinite_iff f
  refine @HasAffineProperty.of_openCover _ _ hP _ _ genericCurveProjection
    (projLineOpenCover PfaffianField) (fun _ ↦ inferInstance) (fun i ↦ ?_)
  have hi := hloc i
  exact ⟨@isAffine_of_isAffineHom _ _ _ hi.toIsAffineHom inferInstance,
    hi.finite_app ⊤ (isAffineOpen_top _)⟩

end GlobalFiniteProjection

section GenericFieldStructure

open QcrSymbols HodgeComputer.CechDeRham

/-- Sections of an open `U = g.opensRange` covered by an affine open immersion `g : Spec A ⟶ X`
identify canonically with `A` as `K`-algebras. -/
def secEquivOfAffineChart {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion g]
    (hg : g ≫ sX = affineStructure K A) (U : X.Opens) (hU : g.opensRange = U) :
    Sec sX U ≃ₐ[K] A := by
  subst hU
  have hpre : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ g ⁻¹ᵁ g.opensRange :=
    fun x _ ↦ ⟨x, rfl⟩
  have hiso : IsIso (g.appLE g.opensRange ⊤ hpre) := by
    have himg : g ''ᵁ ⊤ = g.opensRange := Scheme.Hom.image_top_eq_opensRange g
    have hcongr := Scheme.Hom.appLE_congr g hpre himg.symm rfl (fun f ↦ IsIso f)
    rw [hcongr]
    have hhom : g.appLE (g ''ᵁ ⊤) ⊤ (by rw [himg]; exact hpre) = (g.appIso ⊤).hom :=
      (Scheme.Hom.appIso_hom' g ⊤).symm
    rw [hhom]
    infer_instance
  let eTop : Sec sX g.opensRange ≃ₐ[K] Sec (affineStructure K A) ⊤ :=
    AlgEquiv.ofBijective (secPullback hg hpre)
      ((ConcreteCategory.isIso_iff_bijective _).mp hiso)
  let eSpec : Sec (affineStructure K A) ⊤ ≃ₐ[K] A :=
    AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv)
      (by
        intro r
        have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K A))
        have hcomp := congrArg (fun f ↦ (f ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom r) hnat
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
        have happ : (affineStructure K A).appLE ⊤ ⊤ (le_preimage_top (affineStructure K A) ⊤) =
            (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop := by
          rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
          have heq : (affineStructure K A) ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
          change (affineStructure K A).app ⊤ ≫ (Spec (CommRingCat.of A)).presheaf.map
              (homOfLE (le_preimage_top (affineStructure K A) ⊤)).op = (affineStructure K A).app ⊤
          have hid : (Spec (CommRingCat.of A)).presheaf.map
              (homOfLE (le_preimage_top (affineStructure K A) ⊤)).op =
              eqToHom (congrArg (fun V ↦ Γ(Spec (CommRingCat.of A), V)) heq) := by
            cases heq
            exact (Spec (CommRingCat.of A)).presheaf.map_id _
          rw [hid]
          cases heq
          exact Category.comp_id _
        change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            (affineStructure K A).appLE ⊤ ⊤ (le_preimage_top (affineStructure K A) ⊤) ≫
            (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom r = algebraMap K A r
        rw [happ]
        exact hcomp.symm)
  exact eTop.trans eSpec

/-- Restricting the base along `Spec L ⟶ Spec K` identifies `Sec (sX ≫ Spec(K → L)) U`
with `Sec sX U` as `K`-algebras (both are `Γ(X, U)`). -/
def secEquivBaseChange {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of L)) (U : X.Opens)
    {A : Type} [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    (e : Sec sX U ≃ₐ[L] A) :
    Sec (sX ≫ affineStructure K L) U ≃ₐ[K] A where
  toRingEquiv := e.toRingEquiv
  commutes' r := by
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K L))
    have hcomp : (sX ≫ affineStructure K L).appLE ⊤ U (le_preimage_top _ U) =
        (affineStructure K L).appLE ⊤ ⊤ (le_preimage_top _ ⊤) ≫
          sX.appLE ⊤ U (le_preimage_top sX U) := by
      have h := Scheme.Hom.appLE_comp_appLE sX (affineStructure K L) ⊤ ⊤ U
        (le_preimage_top _ ⊤) (le_preimage_top sX U)
      exact h.symm
    have happ : (affineStructure K L).appLE ⊤ ⊤ (le_preimage_top _ ⊤) =
        (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
      have heq : affineStructure K L ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
      have hid : (Spec (CommRingCat.of L)).presheaf.map
          (homOfLE (le_preimage_top (affineStructure K L) ⊤)).op =
          eqToHom (congrArg (fun V ↦ Γ(Spec (CommRingCat.of L), V)) heq) := by
        cases heq
        exact (Spec (CommRingCat.of L)).presheaf.map_id _
      change (affineStructure K L).app ⊤ ≫ _ = (affineStructure K L).app ⊤
      rw [hid]
      cases heq
      exact Category.comp_id _
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (sX ≫ affineStructure K L).appLE ⊤ U (le_preimage_top _ U) =
        CommRingCat.ofHom (algebraMap K L) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          sX.appLE ⊤ U (le_preimage_top sX U) := by
      rw [hcomp, happ, ← Category.assoc, ← hnat, Category.assoc]
    have hr := congrArg (fun f ↦ e (f.hom r)) h1
    change e (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (sX ≫ affineStructure K L).appLE ⊤ U (le_preimage_top _ U)).hom r) =
      algebraMap K A r
    rw [hr]
    change e (algebraMap L (Sec sX U) (algebraMap K L r)) = algebraMap K A r
    rw [e.commutes, ← IsScalarTower.algebraMap_apply K L A r]

/-- The actual incidence curve viewed as a scheme over the generic coefficient field `K`. -/
def genericCurveToGenericField : genericCurveScheme ⟶ Spec (CommRingCat.of GenericField) :=
  genericCurveStructure ≫ affineStructure GenericField PfaffianField

def projLineStructurePiece (k : WidePushoutShape (Fin 2)) :
    (projLineGluingDiagram PfaffianField).obj k ⟶ Spec (CommRingCat.of PfaffianField) :=
  match k with
  | none => affineStructure PfaffianField (projLineOverlapRing PfaffianField)
  | some _ => affineStructure PfaffianField (Polynomial PfaffianField)

def projLineStructureCocone : Cocone (projLineGluingDiagram PfaffianField) where
  pt := Spec (CommRingCat.of PfaffianField)
  ι := {
    app := projLineStructurePiece
    naturality := by
      intro i j f
      cases f with
      | id i =>
        change (𝟙 _) ≫ projLineStructurePiece i = projLineStructurePiece i ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
        rcases hi with rfl | rfl
        · change affineStructure (Polynomial PfaffianField) (projLineOverlapRing PfaffianField) ≫
            affineStructure PfaffianField (Polynomial PfaffianField) =
            affineStructure PfaffianField (projLineOverlapRing PfaffianField)
          exact affineStructure_tower (R := PfaffianField)
        · change ((projLineOverlapSchemeEquiv PfaffianField).hom ≫
            affineStructure (Polynomial PfaffianField) (projLineOverlapRing PfaffianField)) ≫
            affineStructure PfaffianField (Polynomial PfaffianField) =
            affineStructure PfaffianField (projLineOverlapRing PfaffianField)
          rw [Category.assoc, affineStructure_tower (R := PfaffianField)]
          exact affineStructure_naturality (R := PfaffianField) (projLineReverse PfaffianField) }

/-- The projective line over `PfaffianField` as an `L`-scheme. -/
def projLineStructure : projLineScheme PfaffianField ⟶ Spec (CommRingCat.of PfaffianField) :=
  colimit.desc (projLineGluingDiagram PfaffianField) projLineStructureCocone

theorem projLineChart_structure (i : Fin 2) :
    projLineChart PfaffianField i ≫ projLineStructure =
      affineStructure PfaffianField (Polynomial PfaffianField) :=
  colimit.ι_desc projLineStructureCocone (some i)

theorem curveAffineProjection0_structure :
    curveAffineProjection0 ≫ affineStructure PfaffianField (Polynomial PfaffianField) =
      affineStructure PfaffianField curveAffineRing0 := by
  unfold curveAffineProjection0 affineStructure
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext curveProjectionAlgebra0.commutes)

theorem curveAffineProjection1_structure :
    curveAffineProjection1 ≫ affineStructure PfaffianField (Polynomial PfaffianField) =
      affineStructure PfaffianField curveAffineRing1 := by
  unfold curveAffineProjection1 affineStructure
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext curveProjectionAlgebra1.commutes)

theorem curveProjectionAffine_comp_structure (i : Fin 2) :
    curveProjectionAffine i ≫ affineStructure PfaffianField (Polynomial PfaffianField) =
      affineStructure PfaffianField (curveAffineRing i) := by
  unfold curveProjectionAffine
  refine Fin.cases ?_ ?_ i
  · exact curveAffineProjection0_structure
  · intro j
    refine Fin.cases ?_ (fun k ↦ Fin.elim0 k) j
    exact curveAffineProjection1_structure

theorem genericCurveProjection_comp_structure :
    genericCurveProjection ≫ projLineStructure = genericCurveStructure := by
  have hsome : ∀ i : Fin 2,
      genericCurveChart i ≫ genericCurveProjection ≫ projLineStructure =
        genericCurveChart i ≫ genericCurveStructure := by
    intro i
    rw [← Category.assoc, genericCurveProjection_chart, Category.assoc,
      projLineChart_structure, genericCurveChart_structure]
    exact curveProjectionAffine_comp_structure i
  apply (colimit.isColimit curveGluingDiagram).hom_ext
  intro k
  cases k with
  | some i => exact hsome i
  | none =>
    have hw : curveGluingDiagram.map (.init 0) ≫ colimit.ι curveGluingDiagram (some 0) =
        colimit.ι curveGluingDiagram none :=
      colimit.w curveGluingDiagram (.init 0)
    change colimit.ι curveGluingDiagram none ≫ genericCurveProjection ≫ projLineStructure =
      colimit.ι curveGluingDiagram none ≫ genericCurveStructure
    rw [← hw, Category.assoc, Category.assoc]
    exact congrArg (curveGluingDiagram.map (.init 0) ≫ ·) (hsome 0)

/-- The projective line over `L`, viewed over `K`. -/
def projLineToGenericField : projLineScheme PfaffianField ⟶ Spec (CommRingCat.of GenericField) :=
  projLineStructure ≫ affineStructure GenericField PfaffianField

theorem genericCurveProjection_comp_toGenericField :
    genericCurveProjection ≫ projLineToGenericField = genericCurveToGenericField := by
  rw [projLineToGenericField, genericCurveToGenericField, ← Category.assoc,
    genericCurveProjection_comp_structure]

/-- The canonical `L`-algebra equivalence between sections on `U_i` and `curveAffineRing i`. -/
def genericCurveOpenSecEquivL (i : Fin 2) :
    Sec genericCurveStructure (genericCurveOpen i) ≃ₐ[PfaffianField] curveAffineRing i :=
  secEquivOfAffineChart genericCurveStructure (genericCurveChart i)
    (genericCurveChart_structure i) (genericCurveOpen i) rfl

/-- The canonical `K`-algebra equivalence between sections on `U_i` and `curveAffineRing i`. -/
def genericCurveOpenSecEquiv (i : Fin 2) :
    Sec genericCurveToGenericField (genericCurveOpen i) ≃ₐ[GenericField] curveAffineRing i :=
  secEquivBaseChange (K := GenericField) (L := PfaffianField) (A := curveAffineRing i)
    genericCurveStructure (genericCurveOpen i) (genericCurveOpenSecEquivL i)

theorem curveOverlapChart_opensRange :
    (colimit.ι curveGluingDiagram none).opensRange = genericCurveOpen 0 ⊓ genericCurveOpen 1 := by
  apply TopologicalSpace.Opens.ext
  ext x
  change (∃ z, colimit.ι curveGluingDiagram none z = x) ↔
    (∃ y0, genericCurveChart 0 y0 = x) ∧ (∃ y1, genericCurveChart 1 y1 = x)
  constructor
  · rintro ⟨z, rfl⟩
    constructor
    · refine ⟨curveOverlapInclusion 0 z, ?_⟩
      exact congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z)
        (colimit.w curveGluingDiagram (.init 0))
    · refine ⟨curveOverlapInclusion 1 z, ?_⟩
      exact congrArg (fun f : curveOverlapScheme ⟶ genericCurveScheme ↦ f z)
        (colimit.w curveGluingDiagram (.init 1))
  · rintro ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩
    have hy1_mem : y1 ∈ genericCurveChart 1 ⁻¹ᵁ genericCurveOpen 0 := by
      change genericCurveChart 1 y1 ∈ genericCurveOpen 0
      rw [hy1]
      exact ⟨y0, hy0⟩
    rw [genericCurveChart_preimage] at hy1_mem
    obtain ⟨z, hz⟩ := hy1_mem
    refine ⟨z, ?_⟩
    have h1 : (curveGluingDiagram.map (.init 1) ≫ colimit.ι curveGluingDiagram (some 1)) z =
        (colimit.ι curveGluingDiagram none) z :=
      congrArg (fun f : curveGluingDiagram.obj none ⟶ genericCurveScheme ↦ f z)
        (colimit.w curveGluingDiagram (.init 1))
    rw [← h1]
    change genericCurveChart 1 (curveOverlapInclusion1 z) = x
    rw [hz, hy1]

theorem curveOverlapChart_structure :
    colimit.ι curveGluingDiagram none ≫ genericCurveStructure =
      affineStructure PfaffianField curveOverlapRing :=
  colimit.ι_desc curveStructureCocone none

/-- The overlap chart inclusion `Spec curveOverlapRing ⟶ genericCurveScheme`. -/
def genericCurveOverlapChart : curveOverlapScheme ⟶ genericCurveScheme :=
  colimit.ι curveGluingDiagram none

instance genericCurveOverlapChart_isOpenImmersion :
    IsOpenImmersion genericCurveOverlapChart := by
  have hw : curveOverlapInclusion 0 ≫ genericCurveChart 0 = genericCurveOverlapChart :=
    colimit.w curveGluingDiagram (.init 0)
  rw [← hw]
  exact @IsOpenImmersion.comp _ _ _ _ _ (inferInstanceAs (IsOpenImmersion (curveOverlapInclusion 0)))
    (inferInstanceAs (IsOpenImmersion (genericCurveChart 0)))

theorem genericCurveOverlapChart_opensRange :
    genericCurveOverlapChart.opensRange = genericCurveOpen 0 ⊓ genericCurveOpen 1 :=
  curveOverlapChart_opensRange

theorem genericCurveOverlapChart_structure :
    genericCurveOverlapChart ≫ genericCurveStructure =
      affineStructure PfaffianField curveOverlapRing :=
  curveOverlapChart_structure

/-- Sections of `genericCurveScheme` on `U₀ ⊓ U₁` identify canonically with `curveOverlapRing`
as `L`-algebras. -/
def genericCurveOverlapSecEquivL :
    Sec genericCurveStructure (genericCurveOpen 0 ⊓ genericCurveOpen 1) ≃ₐ[PfaffianField]
      curveOverlapRing :=
  secEquivOfAffineChart genericCurveStructure genericCurveOverlapChart
    genericCurveOverlapChart_structure (genericCurveOpen 0 ⊓ genericCurveOpen 1)
    genericCurveOverlapChart_opensRange

/-- Sections of `genericCurveScheme` on `U₀ ⊓ U₁` identify canonically with `curveOverlapRing`
as `K`-algebras. -/
def genericCurveOverlapSecEquiv :
    Sec genericCurveToGenericField (genericCurveOpen 0 ⊓ genericCurveOpen 1) ≃ₐ[GenericField]
      curveOverlapRing :=
  secEquivBaseChange (K := GenericField) (L := PfaffianField) (A := curveOverlapRing)
    genericCurveStructure (genericCurveOpen 0 ⊓ genericCurveOpen 1)
    genericCurveOverlapSecEquivL

end GenericFieldStructure

section GenericFiberSeparable

open QcrSymbols HodgeComputer.CechDeRham

/-- The rational function field `L(t)` of the projective line over `PfaffianField`. -/
def CurveBaseField : Type := FractionRing (Polynomial PfaffianField)

instance : Field CurveBaseField :=
  inferInstanceAs (Field (FractionRing (Polynomial PfaffianField)))

instance : Algebra (Polynomial PfaffianField) CurveBaseField :=
  inferInstanceAs (Algebra (Polynomial PfaffianField) (FractionRing (Polynomial PfaffianField)))

instance : IsFractionRing (Polynomial PfaffianField) CurveBaseField :=
  inferInstanceAs (IsFractionRing (Polynomial PfaffianField) (FractionRing (Polynomial PfaffianField)))

instance : Algebra PfaffianField CurveBaseField :=
  ((algebraMap (Polynomial PfaffianField) CurveBaseField).comp
    (algebraMap PfaffianField (Polynomial PfaffianField))).toAlgebra

instance : Algebra GenericField CurveBaseField :=
  ((algebraMap PfaffianField CurveBaseField).comp
    (algebraMap GenericField PfaffianField)).toAlgebra

instance : IsScalarTower GenericField PfaffianField CurveBaseField :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : CharZero CurveBaseField :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (Polynomial PfaffianField) CurveBaseField)

/-- Private opaque wrapper around `curveAffineRing0` carrying a single canonical `CommRing`
instance, avoiding the `Ideal.Quotient.semiring` vs `CommRing.toCommSemiring` diamond when
forming `Localization`. -/
def CurveAffine0Base : Type := curveAffineRing0

instance : CommRing CurveAffine0Base :=
  inferInstanceAs (CommRing curveAffineRing0)

def curveAffine0ToBase : curveAffineRing0 ≃+* CurveAffine0Base :=
  RingEquiv.refl _

/-- Image of the non-zero-divisors of a base ring as a submonoid of an algebra. -/
def baseNzdSubmonoid {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    Submonoid B where
  carrier := {x | ∃ p : A, p ∈ nonZeroDivisors A ∧ f p = x}
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, Submonoid.mul_mem _ hp hq, map_mul f p q⟩
  one_mem' := ⟨1, Submonoid.one_mem _, map_one f⟩

/-- The multiplicative submonoid of nonzero `L[t]`-polynomials inside `CurveAffine0Base`. -/
def curveFiberSubmonoid : Submonoid CurveAffine0Base :=
  baseNzdSubmonoid
    (curveAffine0ToBase.toRingHom.comp (algebraMap (Polynomial PfaffianField) curveAffineRing0))

/-- The generic fiber algebra of `π : C_L → ℙ¹_L`, realized as the localization of
`curveAffineRing0` at all nonzero polynomials in `L[t]`. Defined as a `def` (not `abbrev`)
to prevent `Algebra`/`IsScalarTower` typeclass search diamonds with `Localization`. -/
def CurveGenericFiberRing : Type :=
  Localization curveFiberSubmonoid

instance : CommRing CurveGenericFiberRing :=
  inferInstanceAs (CommRing (Localization curveFiberSubmonoid))

/-- Canonical ring map `curveAffineRing0 →+* CurveGenericFiberRing`. -/
def curveAffine0ToFiberRingHom : curveAffineRing0 →+* CurveGenericFiberRing :=
  (algebraMap CurveAffine0Base (Localization curveFiberSubmonoid)).comp
    curveAffine0ToBase.toRingHom

theorem curveFiber_map_nzd_isUnit (p : nonZeroDivisors (Polynomial PfaffianField)) :
    IsUnit ((curveAffine0ToFiberRingHom.comp
      (algebraMap (Polynomial PfaffianField) curveAffineRing0)) p.1) :=
  IsLocalization.map_units (Localization curveFiberSubmonoid)
    (⟨curveAffine0ToBase (algebraMap (Polynomial PfaffianField) curveAffineRing0 p.1),
      ⟨p.1, p.2, rfl⟩⟩ : curveFiberSubmonoid)

/-- Canonical structure map `L(t) →+* CurveGenericFiberRing` making the generic fiber an
`L(t)`-algebra. -/
def curveBaseToGenericFiber : CurveBaseField →+* CurveGenericFiberRing :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial PfaffianField))
    (g := curveAffine0ToFiberRingHom.comp
      (algebraMap (Polynomial PfaffianField) curveAffineRing0))
    curveFiber_map_nzd_isUnit

instance curveGenericFiberBaseAlgebra : Algebra CurveBaseField CurveGenericFiberRing :=
  curveBaseToGenericFiber.toAlgebra

instance curveGenericFiberGenericAlgebra : Algebra GenericField CurveGenericFiberRing :=
  ((algebraMap CurveBaseField CurveGenericFiberRing).comp
    (algebraMap GenericField CurveBaseField)).toAlgebra

instance : IsScalarTower GenericField CurveBaseField CurveGenericFiberRing :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem curveBaseToGenericFiber_poly (p : Polynomial PfaffianField) :
    algebraMap CurveBaseField CurveGenericFiberRing
      (algebraMap (Polynomial PfaffianField) CurveBaseField p) =
      curveAffine0ToFiberRingHom (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial PfaffianField))
    curveFiber_map_nzd_isUnit p

/-- The generic fiber is finite-dimensional over `L(t)` from finiteness of `curveAffineRing0`. -/
instance curveGenericFiber_finiteDimensional :
    FiniteDimensional CurveBaseField CurveGenericFiberRing := by
  classical
  obtain ⟨s, hs⟩ := curveAffineRing0_finite.fg_top
  refine Module.Finite.of_fg_top ⟨s.image curveAffine0ToFiberRingHom, ?_⟩
  rw [eq_top_iff]
  intro z _
  change z ∈ Submodule.span CurveBaseField
    ((s.image curveAffine0ToFiberRingHom : Finset CurveGenericFiberRing) :
      Set CurveGenericFiberRing)
  let z' : Localization curveFiberSubmonoid := z
  change z' ∈ _
  induction z' using Localization.induction_on with
  | H data =>
    rcases data with ⟨b, ⟨_, ⟨p, hp, rfl⟩⟩⟩
    obtain ⟨b0, rfl⟩ := curveAffine0ToBase.surjective b
    have hb : b0 ∈ Submodule.span (Polynomial PfaffianField) (s : Set curveAffineRing0) := by
      rw [hs]; trivial
    have hbase : curveAffine0ToFiberRingHom b0 ∈
        Submodule.span CurveBaseField
          ((s.image curveAffine0ToFiberRingHom : Finset CurveGenericFiberRing) :
            Set CurveGenericFiberRing) := by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, ← curveBaseToGenericFiber_poly a, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    have hpne : algebraMap (Polynomial PfaffianField) CurveBaseField p ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hp
        (IsFractionRing.injective (Polynomial PfaffianField) CurveBaseField
          (h.trans (map_zero _).symm))
    have hp_mem : curveAffine0ToBase (algebraMap (Polynomial PfaffianField) curveAffineRing0 p) ∈
        curveFiberSubmonoid := ⟨p, hp, rfl⟩
    have hmk : (Localization.mk (curveAffine0ToBase b0) ⟨_, hp_mem⟩ : CurveGenericFiberRing) =
        (algebraMap (Polynomial PfaffianField) CurveBaseField p)⁻¹ •
          curveAffine0ToFiberRingHom b0 := by
      rw [Algebra.smul_def, Localization.mk_eq_mk']
      apply (IsLocalization.mk'_eq_iff_eq_mul
        (S := Localization curveFiberSubmonoid) (M := curveFiberSubmonoid)).mpr
      change curveAffine0ToFiberRingHom b0 =
        algebraMap CurveBaseField CurveGenericFiberRing
          (algebraMap (Polynomial PfaffianField) CurveBaseField p)⁻¹ *
          curveAffine0ToFiberRingHom b0 *
          curveAffine0ToFiberRingHom (algebraMap (Polynomial PfaffianField) curveAffineRing0 p)
      rw [← curveBaseToGenericFiber_poly p, mul_right_comm, ← map_mul,
        inv_mul_cancel₀ hpne, map_one, one_mul]
    have hmem : (Localization.mk (curveAffine0ToBase b0) ⟨_, hp_mem⟩ : CurveGenericFiberRing) ∈
        Submodule.span CurveBaseField
          ((s.image curveAffine0ToFiberRingHom : Finset CurveGenericFiberRing) :
            Set CurveGenericFiberRing) := by
      rw [hmk]
      exact Submodule.smul_mem _ _ hbase
    exact hmem

/-- Being finite-dimensional over a field, the generic fiber is Artinian. -/
instance curveGenericFiber_artinian : IsArtinianRing CurveGenericFiberRing :=
  IsArtinianRing.of_finite CurveBaseField CurveGenericFiberRing

/-- There are only finitely many maximal ideals (components) in the generic fiber. -/
instance curveGenericFiber_maximalSpectrum_finite :
    Finite (MaximalSpectrum CurveGenericFiberRing) :=
  inferInstance

/-- Each component of the generic fiber is a finite separable field extension of `L(t)`. -/
def CurveFiberComponent (m : MaximalSpectrum CurveGenericFiberRing) : Type :=
  CurveGenericFiberRing ⧸ m.asIdeal

instance curveFiberComponentField (m : MaximalSpectrum CurveGenericFiberRing) :
    Field (CurveFiberComponent m) :=
  Ideal.Quotient.field m.asIdeal

/-- Canonical quotient ring map from the generic fiber to its `m`-th field component. -/
def curveFiberComponentQuotHom (m : MaximalSpectrum CurveGenericFiberRing) :
    CurveGenericFiberRing →+* CurveFiberComponent m where
  toFun := Ideal.Quotient.mk m.asIdeal
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

instance curveFiberComponentBaseAlgebra (m : MaximalSpectrum CurveGenericFiberRing) :
    Algebra CurveBaseField (CurveFiberComponent m) :=
  ((curveFiberComponentQuotHom m).comp
    (algebraMap CurveBaseField CurveGenericFiberRing)).toAlgebra

instance curveFiberComponentGenericAlgebra (m : MaximalSpectrum CurveGenericFiberRing) :
    Algebra GenericField (CurveFiberComponent m) :=
  ((algebraMap CurveBaseField (CurveFiberComponent m)).comp
    (algebraMap GenericField CurveBaseField)).toAlgebra

instance curveFiberComponentScalarTower (m : MaximalSpectrum CurveGenericFiberRing) :
    IsScalarTower GenericField CurveBaseField (CurveFiberComponent m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance curveFiberComponentFiniteDimensional (m : MaximalSpectrum CurveGenericFiberRing) :
    Module.Finite CurveBaseField (CurveFiberComponent m) := by
  let φ : CurveGenericFiberRing →ₗ[CurveBaseField] CurveFiberComponent m :=
    { toFun := curveFiberComponentQuotHom m
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        change curveFiberComponentQuotHom m
            (algebraMap CurveBaseField CurveGenericFiberRing c * x) =
          curveFiberComponentQuotHom m (algebraMap CurveBaseField CurveGenericFiberRing c) *
            curveFiberComponentQuotHom m x
        exact map_mul _ _ _ }
  exact Module.Finite.of_surjective φ Ideal.Quotient.mk_surjective

/-- Automatic separability in characteristic zero for every generic fiber field component. -/
instance (m : MaximalSpectrum CurveGenericFiberRing) :
    Algebra.IsSeparable CurveBaseField (CurveFiberComponent m) :=
  haveI : Algebra.IsIntegral CurveBaseField (CurveFiberComponent m) :=
    Algebra.IsIntegral.of_finite CurveBaseField (CurveFiberComponent m)
  ⟨fun x ↦ (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩

/-- Canonical `K`-algebra hom from `curveAffineRing0` into the generic fiber. -/
def curveAffine0ToGenericFiber : curveAffineRing0 →ₐ[GenericField] CurveGenericFiberRing where
  toRingHom := curveAffine0ToFiberRingHom
  commutes' r := by
    change curveAffine0ToFiberRingHom (algebraMap GenericField curveAffineRing0 r) =
      algebraMap CurveBaseField CurveGenericFiberRing (algebraMap GenericField CurveBaseField r)
    have hr1 : algebraMap GenericField curveAffineRing0 r =
        algebraMap PfaffianField curveAffineRing0 (algebraMap GenericField PfaffianField r) :=
      IsScalarTower.algebraMap_apply GenericField PfaffianField curveAffineRing0 r
    have hr2 : algebraMap PfaffianField curveAffineRing0 (algebraMap GenericField PfaffianField r) =
        algebraMap (Polynomial PfaffianField) curveAffineRing0
          (algebraMap PfaffianField (Polynomial PfaffianField)
            (algebraMap GenericField PfaffianField r)) :=
      IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) curveAffineRing0 _
    rw [hr1, hr2, ← curveBaseToGenericFiber_poly]
    rfl

theorem curveAffine0ToGenericFiber_coordinate0_isUnit :
    IsUnit (curveAffine0ToGenericFiber curveAffineCoordinate0) := by
  have hx : curveAffineCoordinate0 =
      algebraMap (Polynomial PfaffianField) curveAffineRing0 Polynomial.X :=
    (Polynomial.aeval_X curveAffineCoordinate0).symm
  change IsUnit (curveAffine0ToFiberRingHom curveAffineCoordinate0)
  rw [hx]
  exact curveFiber_map_nzd_isUnit ⟨Polynomial.X, mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero⟩

/-- Canonical `K`-algebra hom from the overlap ring `curveOverlapRing` into the generic fiber. -/
def curveOverlapToGenericFiber : curveOverlapRing →ₐ[GenericField] CurveGenericFiberRing where
  toRingHom := IsLocalization.Away.lift (S := curveOverlapRing) curveAffineCoordinate0
    curveAffine0ToGenericFiber_coordinate0_isUnit
  commutes' r := by
    have h1 : algebraMap GenericField curveOverlapRing r =
        algebraMap curveAffineRing0 curveOverlapRing (algebraMap GenericField curveAffineRing0 r) :=
      IsScalarTower.algebraMap_apply GenericField curveAffineRing0 curveOverlapRing r
    rw [h1]
    exact (IsLocalization.Away.lift_eq (S := curveOverlapRing) curveAffineCoordinate0
      curveAffine0ToGenericFiber_coordinate0_isUnit _).trans
      (curveAffine0ToGenericFiber.commutes r)

/-- Canonical `K`-algebra hom from sections on `U₀ ⊓ U₁` into the generic fiber. -/
def curveOverlapSecToGenericFiber :
    Sec genericCurveToGenericField (genericCurveOpen 0 ⊓ genericCurveOpen 1) →ₐ[GenericField]
      CurveGenericFiberRing :=
  curveOverlapToGenericFiber.comp genericCurveOverlapSecEquiv.toAlgHom

/-- Canonical `K`-algebra hom from the generic fiber to its `m`-th field component. -/
def curveGenericFiberToComponent (m : MaximalSpectrum CurveGenericFiberRing) :
    CurveGenericFiberRing →ₐ[GenericField] CurveFiberComponent m where
  toRingHom := curveFiberComponentQuotHom m
  commutes' _ := rfl

/-- Canonical `K`-algebra hom from sections on `U₀ ⊓ U₁` into the `m`-th separable field component,
ready for `CurveTrace.TwoOpenResidue.ofFiniteDiffTrace`. -/
def curveOverlapSecToFiberComponent (m : MaximalSpectrum CurveGenericFiberRing) :
    Sec genericCurveToGenericField (genericCurveOpen 0 ⊓ genericCurveOpen 1) →ₐ[GenericField]
      CurveFiberComponent m :=
  (curveGenericFiberToComponent m).comp curveOverlapSecToGenericFiber

end GenericFiberSeparable

/-! ## Step 2: Six-Variable Sparse Macaulay Lifting, Generic Smoothness of `X_L`, and B7 Cover -/

section SparseMacaulay6

open Module QcrPfaffianSeed

/-- Six-variable monomials of a fixed total degree `D`. -/
abbrev Monomial6 (D : ℕ) := {d : Fin 6 →₀ ℕ // d.degree = D}

instance (D : ℕ) : Finite (Monomial6 D) := (Finsupp.finite_of_degree_eq D).to_subtype

noncomputable instance (D : ℕ) : Fintype (Monomial6 D) := Fintype.ofFinite _

theorem monomial6_large (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) :
    ∃ i : Fin 6, m ≤ d.1 i := by
  by_contra h
  push Not at h
  have hs : ∑ i : Fin 6, d.1 i ≤ ∑ _ : Fin 6, (m - 1) :=
    Finset.sum_le_sum fun i _ ↦ by have hi := h i; omega
  have hd : ∑ i : Fin 6, d.1 i = 6 * (m - 1) + 1 := by
    simpa only [Finsupp.degree_eq_sum] using d.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

/-- Pick one variable whose exponent is at least `m`. -/
def macaulay6Pivot (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) : Fin 6 :=
  (monomial6_large m hm d).choose

theorem macaulay6Pivot_le (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) :
    m ≤ d.1 (macaulay6Pivot m hm d) :=
  (monomial6_large m hm d).choose_spec

def macaulay6Remainder (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) : Fin 6 →₀ ℕ :=
  d.1 - Finsupp.single (macaulay6Pivot m hm d) m

theorem macaulay6Remainder_add (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) :
    macaulay6Remainder m hm d + Finsupp.single (macaulay6Pivot m hm d) m = d.1 :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (macaulay6Pivot_le m hm d))

variable {R S : Type*} [CommRing R] [CommRing S]

theorem prod_univ_X_pow_eq_monomial (d : Fin 6 →₀ ℕ) :
    (∏ i : Fin 6, (X i : MvPolynomial (Fin 6) R) ^ d i) = monomial d 1 := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm

theorem map_homogeneousComponent6 (f : R →+* S) (n : ℕ) (p : MvPolynomial (Fin 6) R) :
    MvPolynomial.map f (homogeneousComponent n p) =
      homogeneousComponent n (MvPolynomial.map f p) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

def macaulay6Column (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R)
    (d : Monomial6 (6 * (m - 1) + 1)) : MvPolynomial (Fin 6) R :=
  homogeneousComponent (6 * (m - 1) + 1)
    (monomial (macaulay6Remainder m hm d) 1 * H (macaulay6Pivot m hm d))

def macaulay6Matrix (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R) :
    Matrix (Monomial6 (6 * (m - 1) + 1)) (Monomial6 (6 * (m - 1) + 1)) R :=
  fun e d ↦ (macaulay6Column m hm H d).coeff e.1

theorem map_macaulay6Column (m : ℕ) (hm : 0 < m) (f : R →+* S)
    (H : Fin 6 → MvPolynomial (Fin 6) R) (d : Monomial6 (6 * (m - 1) + 1)) :
    MvPolynomial.map f (macaulay6Column m hm H d) =
      macaulay6Column m hm (fun i ↦ MvPolynomial.map f (H i)) d := by
  simp only [macaulay6Column, map_homogeneousComponent6, map_mul, map_monomial, map_one]

theorem map_macaulay6Matrix (m : ℕ) (hm : 0 < m) (f : R →+* S)
    (H : Fin 6 → MvPolynomial (Fin 6) R) :
    (macaulay6Matrix m hm H).map f =
      macaulay6Matrix m hm (fun i ↦ MvPolynomial.map f (H i)) := by
  apply Matrix.ext
  intro e d
  change f ((macaulay6Column m hm H d).coeff e.1) = _
  rw [← coeff_map, map_macaulay6Column]
  rfl

theorem macaulay6Column_powers (m : ℕ) (hm : 0 < m) (d : Monomial6 (6 * (m - 1) + 1)) :
    macaulay6Column m hm (fun i ↦ (X i : MvPolynomial (Fin 6) R) ^ m) d =
      monomial d.1 1 := by
  simp only [macaulay6Column]
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, macaulay6Remainder_add]
  exact homogeneousComponent_eq_self (isHomogeneous_monomial 1 d.2)

theorem macaulay6Matrix_seed (m : ℕ) (hm : 0 < m) (f : R →+* S)
    (H : Fin 6 → MvPolynomial (Fin 6) R)
    (hH : ∀ i, MvPolynomial.map f (H i) = (X i) ^ m) :
    (macaulay6Matrix m hm H).map f = 1 := by
  rw [map_macaulay6Matrix]
  apply Matrix.ext
  intro e d
  simp only [macaulay6Matrix, hH, macaulay6Column_powers, coeff_monomial, Matrix.one_apply]
  simp only [Subtype.ext_iff] at *
  split_ifs <;> simp_all [eq_comm]

theorem macaulay6Matrix_det_ne_zero [Nontrivial S] (m : ℕ) (hm : 0 < m) (f : R →+* S)
    (H : Fin 6 → MvPolynomial (Fin 6) R)
    (hH : ∀ i, MvPolynomial.map f (H i) = (X i) ^ m) :
    (macaulay6Matrix m hm H).det ≠ 0 := by
  have hm' := congrArg Matrix.det (macaulay6Matrix_seed m hm f H hH)
  change ((f.mapMatrix (macaulay6Matrix m hm H)).det) = _ at hm'
  rw [← RingHom.map_det, Matrix.det_one] at hm'
  intro hz
  rw [hz, map_zero] at hm'
  exact zero_ne_one hm'

abbrev Degree6Space (R : Type*) [CommRing R] (D : ℕ) :=
  MvPolynomial.restrictSupport R {d : Fin 6 →₀ ℕ | d.degree = D}

def degree6Basis (R : Type*) [CommRing R] (D : ℕ) :
    Basis (Monomial6 D) R (Degree6Space R D) :=
  MvPolynomial.basisRestrictSupport R {d : Fin 6 →₀ ℕ | d.degree = D}

@[simp] theorem degree6Basis_repr (D : ℕ) (p : Degree6Space R D) (d : Monomial6 D) :
    (degree6Basis R D).repr p d = p.1.coeff d.1 := rfl

@[simp] theorem degree6Basis_apply (D : ℕ) (d : Monomial6 D) :
    (degree6Basis R D d).1 = monomial d.1 1 := by
  have hm : monomial d.1 (1 : R) ∈ Degree6Space R D :=
    (MvPolynomial.monomial_mem_restrictSupport R).mpr (Or.inl d.2)
  have he : degree6Basis R D d = ⟨monomial d.1 1, hm⟩ := by
    apply (degree6Basis R D).repr.injective
    ext e
    simp [degree6Basis_repr, coeff_monomial, Finsupp.single_apply, Subtype.ext_iff]
  exact congrArg Subtype.val he

def macaulay6Vector (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R)
    (d : Monomial6 (6 * (m - 1) + 1)) : Degree6Space R (6 * (m - 1) + 1) :=
  ⟨macaulay6Column m hm H d, by
    change macaulay6Column m hm H d ∈ AddMonoidAlgebra.supported R R
      {e : Fin 6 →₀ ℕ | e.degree = 6 * (m - 1) + 1}
    rw [← homogeneousSubmodule_eq_finsupp_supported]
    exact homogeneousComponent_mem _ _⟩

def macaulay6Map (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R) :
    Degree6Space R (6 * (m - 1) + 1) →ₗ[R] Degree6Space R (6 * (m - 1) + 1) :=
  (degree6Basis R (6 * (m - 1) + 1)).constr R (macaulay6Vector m hm H)

theorem macaulay6Map_matrix (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R) :
    LinearMap.toMatrix (degree6Basis R (6 * (m - 1) + 1)) (degree6Basis R (6 * (m - 1) + 1))
      (macaulay6Map m hm H) = macaulay6Matrix m hm H := by
  apply Matrix.ext
  intro e d
  simp only [LinearMap.toMatrix_apply, macaulay6Map, Basis.constr_basis, degree6Basis_repr]
  rfl

theorem macaulay6Map_surjective (m : ℕ) (hm : 0 < m) (H : Fin 6 → MvPolynomial (Fin 6) R)
    (hu : IsUnit (macaulay6Matrix m hm H).det) :
    Function.Surjective (macaulay6Map m hm H) := by
  let b := degree6Basis R (6 * (m - 1) + 1)
  let M := macaulay6Matrix m hm H
  let e : Degree6Space R (6 * (m - 1) + 1) ≃ₗ[R] Degree6Space R (6 * (m - 1) + 1) :=
    Matrix.toLinOfInv b b (Matrix.mul_nonsing_inv M hu) (Matrix.nonsing_inv_mul M hu)
  have he : e.toLinearMap = macaulay6Map m hm H := by
    change Matrix.toLin (degree6Basis R (6 * (m - 1) + 1)) (degree6Basis R (6 * (m - 1) + 1))
      (macaulay6Matrix m hm H) = _
    rw [← macaulay6Map_matrix, Matrix.toLin_toMatrix]
  rw [← he]
  exact e.surjective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Six-variable sparse Macaulay lifting: inverting the symbolic determinant forces every
monomial of degree `6(m-1)+1` into any homogeneous ideal containing `H 0 .. H 5`. -/
theorem macaulay6_monomial_mem_of_isUnit (m : ℕ) (hm : 0 < m)
    (I : Ideal (MvPolynomial (Fin 6) R))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 6) R))
    (H : Fin 6 → MvPolynomial (Fin 6) R) (hH : ∀ i, H i ∈ I)
    (hu : IsUnit (macaulay6Matrix m hm H).det) (d : Monomial6 (6 * (m - 1) + 1)) :
    monomial d.1 1 ∈ I := by
  obtain ⟨v, hv⟩ := macaulay6Map_surjective m hm H hu (degree6Basis R _ d)
  have hmem : (macaulay6Map m hm H v).1 ∈ I := by
    rw [← (degree6Basis R _).sum_repr v, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
    change (∑ e : Monomial6 (6 * (m - 1) + 1),
      (degree6Basis R _).repr v e • (macaulay6Map m hm H (degree6Basis R _ e)).1) ∈ I
    apply Submodule.sum_mem
    intro e _
    apply (I.restrictScalars R).smul_mem
    change (macaulay6Map m hm H (degree6Basis R _ e)).1 ∈ I
    rw [macaulay6Map, Basis.constr_basis]
    apply homogeneousComponent_mem_of_mem hI
    exact I.mul_mem_left _ (hH _)
  rw [hv, degree6Basis_apply] at hmem
  exact hmem

/-! ### Mod-`Q` Sparse Macaulay Lifting (only 5 pure powers needed!) -/

/-- Six-variable monomials of degree `D` reduced modulo `X 0 ^ 2` (`d 0 ≤ 1`). -/
abbrev MonomialModQ (D : ℕ) := {d : Fin 6 →₀ ℕ // d.degree = D ∧ d 0 ≤ 1}

instance (D : ℕ) : Finite (MonomialModQ D) :=
  ((Finsupp.finite_of_degree_eq D).subset
    (show {d : Fin 6 →₀ ℕ | d.degree = D ∧ d 0 ≤ 1} ⊆ {d : Fin 6 →₀ ℕ | d.degree = D} from
      fun _ h ↦ h.1)).to_subtype

noncomputable instance (D : ℕ) : Fintype (MonomialModQ D) := Fintype.ofFinite _

theorem monomialModQ_large (m : ℕ) (hm : 0 < m) (d : MonomialModQ (5 * (m - 1) + 2)) :
    ∃ i : Fin 5, m ≤ d.1 i.succ := by
  by_contra h
  push Not at h
  have hs : ∑ i : Fin 5, d.1 i.succ ≤ ∑ _ : Fin 5, (m - 1) :=
    Finset.sum_le_sum fun i _ ↦ by have hi := h i; omega
  have hd : d.1 0 + ∑ i : Fin 5, d.1 i.succ = 5 * (m - 1) + 2 := by
    have h1 : ∑ i : Fin 6, d.1 i = 5 * (m - 1) + 2 := by
      simpa only [Finsupp.degree_eq_sum] using d.2.1
    rw [Fin.sum_univ_succ] at h1
    exact h1
  have h0 : d.1 0 ≤ 1 := d.2.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

def macaulayModQPivot (m : ℕ) (hm : 0 < m) (d : MonomialModQ (5 * (m - 1) + 2)) : Fin 5 :=
  (monomialModQ_large m hm d).choose

theorem macaulayModQPivot_le (m : ℕ) (hm : 0 < m) (d : MonomialModQ (5 * (m - 1) + 2)) :
    m ≤ d.1 (macaulayModQPivot m hm d).succ :=
  (monomialModQ_large m hm d).choose_spec

def macaulayModQRemainder (m : ℕ) (hm : 0 < m) (d : MonomialModQ (5 * (m - 1) + 2)) :
    Fin 6 →₀ ℕ :=
  d.1 - Finsupp.single (macaulayModQPivot m hm d).succ m

theorem macaulayModQRemainder_add (m : ℕ) (hm : 0 < m) (d : MonomialModQ (5 * (m - 1) + 2)) :
    macaulayModQRemainder m hm d + Finsupp.single (macaulayModQPivot m hm d).succ m = d.1 :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (macaulayModQPivot_le m hm d))

/-- The quadratic replacement for `X 0 ^ 2` modulo `qMap s = X 0 ^ 2 - X 3 ^ 2 + s (X 1 ^ 2 - X 4 ^ 2)`. -/
def quadRepQ (s : R) : MvPolynomial (Fin 6) R :=
  X 3 ^ 2 - C s * (X 1 ^ 2 - X 4 ^ 2)

theorem X0_sq_sub_quadRepQ (s : R) :
    (X 0 : MvPolynomial (Fin 6) R) ^ 2 - quadRepQ s = qMap s := by
  unfold quadRepQ qMap d0 d1
  ring

/-- Non-recursive exact reduction of a monomial modulo `qMap s`, replacing `X 0 ^ 2` by
`quadRepQ s`. -/
def reduceMonQ (s : R) (d : Fin 6 →₀ ℕ) : MvPolynomial (Fin 6) R :=
  X 0 ^ (d 0 % 2) * quadRepQ s ^ (d 0 / 2) * ∏ i : Fin 5, X i.succ ^ (d i.succ)

theorem map_quadRepQ (f : R →+* S) (s : R) :
    MvPolynomial.map f (quadRepQ s) = quadRepQ (f s) := by
  simp [quadRepQ]

theorem map_reduceMonQ (f : R →+* S) (s : R) (d : Fin 6 →₀ ℕ) :
    MvPolynomial.map f (reduceMonQ s d) = reduceMonQ (f s) d := by
  simp [reduceMonQ, map_quadRepQ]

theorem reduceMonQ_of_le_one (s : R) (d : Fin 6 →₀ ℕ) (hd : d 0 ≤ 1) :
    reduceMonQ s d = monomial d 1 := by
  have hmod : d 0 % 2 = d 0 := Nat.mod_eq_of_lt (by omega)
  have hdiv : d 0 / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [reduceMonQ, hmod, hdiv, pow_zero, mul_one]
  rw [← Fin.prod_univ_succ (f := fun i : Fin 6 ↦ (X i : MvPolynomial (Fin 6) R) ^ d i)]
  exact prod_univ_X_pow_eq_monomial d

theorem monomial_sub_reduceMonQ_mem (s : R) (d : Fin 6 →₀ ℕ) :
    monomial d 1 - reduceMonQ s d ∈ Ideal.span {qMap s} := by
  have hmon : monomial d (1 : R) =
      X 0 ^ (d 0 % 2) * (X 0 ^ 2) ^ (d 0 / 2) * ∏ i : Fin 5, X i.succ ^ (d i.succ) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div,
      ← Fin.prod_univ_succ (f := fun i : Fin 6 ↦ (X i : MvPolynomial (Fin 6) R) ^ d i)]
    exact (prod_univ_X_pow_eq_monomial d).symm
  rw [hmon, reduceMonQ]
  have hfact : X 0 ^ (d 0 % 2) * (X 0 ^ 2) ^ (d 0 / 2) * ∏ i : Fin 5, X i.succ ^ (d i.succ) -
      X 0 ^ (d 0 % 2) * quadRepQ s ^ (d 0 / 2) * ∏ i : Fin 5, X i.succ ^ (d i.succ) =
      (X 0 ^ (d 0 % 2) * ∏ i : Fin 5, X i.succ ^ (d i.succ)) *
        ((X 0 ^ 2) ^ (d 0 / 2) - quadRepQ s ^ (d 0 / 2)) := by ring
  rw [hfact]
  apply Ideal.mul_mem_left
  have hsub : (X 0 : MvPolynomial (Fin 6) R) ^ 2 - quadRepQ s ∈ Ideal.span {qMap s} := by
    rw [X0_sq_sub_quadRepQ]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpow : ∀ n : ℕ, ((X 0 : MvPolynomial (Fin 6) R) ^ 2) ^ n - quadRepQ s ^ n ∈
      Ideal.span {qMap s} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hid : ((X 0 : MvPolynomial (Fin 6) R) ^ 2) ^ (n + 1) - quadRepQ s ^ (n + 1) =
          (X 0 ^ 2 - quadRepQ s) * ((X 0 ^ 2) ^ n) +
            quadRepQ s * (((X 0 ^ 2) ^ n) - quadRepQ s ^ n) := by ring
      rw [hid]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hsub) (Ideal.mul_mem_left _ _ ih)
  exact hpow (d 0 / 2)

theorem quadRepQ_isHomogeneous (s : R) : (quadRepQ s).IsHomogeneous 2 := by
  unfold quadRepQ
  have h3 : ((X 3 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R (3 : Fin 6)).pow 2
  have h1 : ((X 1 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R (1 : Fin 6)).pow 2
  have h4 : ((X 4 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R (4 : Fin 6)).pow 2
  have hc : (C s : MvPolynomial (Fin 6) R).IsHomogeneous 0 := isHomogeneous_C _ _
  have hm : (C s * ((X 1 : MvPolynomial (Fin 6) R) ^ 2 - X 4 ^ 2)).IsHomogeneous 2 := by
    simpa only [zero_add] using hc.mul (h1.sub h4)
  exact h3.sub hm

theorem reduceMonQ_isHomogeneous (s : R) (d : Fin 6 →₀ ℕ) :
    (reduceMonQ s d).IsHomogeneous d.degree := by
  unfold reduceMonQ
  have h0 : ((X 0 : MvPolynomial (Fin 6) R) ^ (d 0 % 2)).IsHomogeneous (d 0 % 2) := by
    simpa only [one_mul] using (isHomogeneous_X R (0 : Fin 6)).pow (d 0 % 2)
  have hq : (quadRepQ s ^ (d 0 / 2)).IsHomogeneous (2 * (d 0 / 2)) :=
    (quadRepQ_isHomogeneous s).pow (d 0 / 2)
  have hp : (∏ i : Fin 5, (X i.succ : MvPolynomial (Fin 6) R) ^ d i.succ).IsHomogeneous
      (∑ i : Fin 5, d i.succ) := by
    refine IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
    simpa only [one_mul] using (isHomogeneous_X R i.succ).pow (d i.succ)
  have hdeg : d 0 % 2 + 2 * (d 0 / 2) + ∑ i : Fin 5, d i.succ = d.degree := by
    rw [Finsupp.degree_eq_sum]
    have hsum : ∑ i : Fin 6, d i = d 0 + ∑ i : Fin 5, d i.succ := Fin.sum_univ_succ d
    have hdiv := Nat.mod_add_div (d 0) 2
    omega
  rw [← hdeg]
  exact (h0.mul hq).mul hp

theorem quadRepQ_deg0_eq_zero (s : R) (e : Fin 6 →₀ ℕ) (he : (quadRepQ s).coeff e ≠ 0) :
    e 0 = 0 := by
  have h1 : (quadRepQ s).coeff e =
      (if Finsupp.single (3 : Fin 6) 2 = e then (1 : R) else 0) -
        s * ((if Finsupp.single (1 : Fin 6) 2 = e then (1 : R) else 0) -
          (if Finsupp.single (4 : Fin 6) 2 = e then (1 : R) else 0)) := by
    simp [quadRepQ, X_pow_eq_monomial, coeff_monomial]
  rw [h1] at he
  by_cases h3 : Finsupp.single (3 : Fin 6) 2 = e
  · subst h3; simp
  · by_cases h1' : Finsupp.single (1 : Fin 6) 2 = e
    · subst h1'; simp
    · by_cases h4 : Finsupp.single (4 : Fin 6) 2 = e
      · subst h4; simp
      · simp [h3, h1', h4] at he

theorem support_deg0_mul {p q : MvPolynomial (Fin 6) R} {a b : ℕ}
    (hp : ∀ e ∈ p.support, e 0 ≤ a) (hq : ∀ e ∈ q.support, e 0 ≤ b) :
    ∀ e ∈ (p * q).support, e 0 ≤ a + b := by
  intro e he
  obtain ⟨e1, he1, e2, he2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  exact Nat.add_le_add (hp e1 he1) (hq e2 he2)

theorem reduceMonQ_deg0_le_one (s : R) (d : Fin 6 →₀ ℕ) (e : Fin 6 →₀ ℕ)
    (he : e ∈ (reduceMonQ s d).support) : e 0 ≤ 1 := by
  unfold reduceMonQ at he
  have h0 : ∀ u ∈ ((X 0 : MvPolynomial (Fin 6) R) ^ (d 0 % 2)).support, u 0 ≤ 1 := by
    intro u hu
    rw [X_pow_eq_monomial] at hu
    have := MvPolynomial.support_monomial_subset hu
    simp only [Finset.mem_singleton] at this
    subst this
    simp only [Finsupp.single_eq_same]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hone : ∀ u ∈ (1 : MvPolynomial (Fin 6) R).support, u 0 ≤ 0 := by
    intro u hu
    have h1 : (1 : MvPolynomial (Fin 6) R) = monomial 0 1 := rfl
    rw [h1] at hu
    have := MvPolynomial.support_monomial_subset hu
    simp only [Finset.mem_singleton] at this
    subst this; simp
  have hq : ∀ n : ℕ, ∀ u ∈ (quadRepQ s ^ n).support, u 0 ≤ 0 := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using hone
    | succ n ih =>
      rw [pow_succ]
      exact support_deg0_mul ih fun u hu ↦
        Nat.le_of_eq (quadRepQ_deg0_eq_zero s u (Finsupp.mem_support_iff.mp hu))
  have hp : ∀ t : Finset (Fin 5),
      ∀ u ∈ (∏ i ∈ t, (X i.succ : MvPolynomial (Fin 6) R) ^ d i.succ).support, u 0 ≤ 0 := by
    intro t
    classical
    induction t using Finset.induction with
    | empty => simpa only [Finset.prod_empty] using hone
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      refine support_deg0_mul ?_ ih
      intro u hu
      rw [X_pow_eq_monomial] at hu
      have := MvPolynomial.support_monomial_subset hu
      simp only [Finset.mem_singleton] at this
      subst this
      simp [Fin.succ_ne_zero]
  have h01 := support_deg0_mul h0 (hq (d 0 / 2))
  simpa only [add_zero] using support_deg0_mul h01 (hp Finset.univ) e he

theorem weight_one_eq_degree (d : Fin 6 →₀ ℕ) :
    Finsupp.weight (1 : Fin 6 → ℕ) d = d.degree := by
  change Finsupp.weight (fun _ : Fin 6 ↦ (1 : ℕ)) d = d.degree
  exact DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin 6)).symm d

/-- Exact linear reduction of a polynomial modulo `qMap s`. -/
def reducePolyQ (s : R) (p : MvPolynomial (Fin 6) R) : MvPolynomial (Fin 6) R :=
  ∑ d ∈ p.support, C (p.coeff d) * reduceMonQ s d

theorem reducePolyQ_eq_sum_of_subset (s : R) (p : MvPolynomial (Fin 6) R)
    (t : Finset (Fin 6 →₀ ℕ)) (ht : p.support ⊆ t) :
    reducePolyQ s p = ∑ d ∈ t, C (p.coeff d) * reduceMonQ s d := by
  unfold reducePolyQ
  exact Finset.sum_subset ht fun d _ hd ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]

theorem map_reducePolyQ (f : R →+* S) (s : R) (p : MvPolynomial (Fin 6) R) :
    MvPolynomial.map f (reducePolyQ s p) = reducePolyQ (f s) (MvPolynomial.map f p) := by
  have hsub : (MvPolynomial.map f p).support ⊆ p.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_map] at hd
    rw [MvPolynomial.mem_support_iff]
    intro h0; exact hd (by rw [h0, map_zero])
  rw [reducePolyQ_eq_sum_of_subset (f s) (MvPolynomial.map f p) p.support hsub, reducePolyQ,
    map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul, map_C, coeff_map, map_reduceMonQ]

theorem reducePolyQ_add (s : R) (p q : MvPolynomial (Fin 6) R) :
    reducePolyQ s (p + q) = reducePolyQ s p + reducePolyQ s q := by
  classical
  let t := p.support ∪ q.support
  rw [reducePolyQ_eq_sum_of_subset s (p + q) t
      (Finsupp.support_add.trans (Finset.Subset.refl t)),
    reducePolyQ_eq_sum_of_subset s p t Finset.subset_union_left,
    reducePolyQ_eq_sum_of_subset s q t Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change C (p.coeff d + q.coeff d) * reduceMonQ s d = _
  rw [map_add, add_mul]

theorem reducePolyQ_sub (s : R) (p q : MvPolynomial (Fin 6) R) :
    reducePolyQ s (p - q) = reducePolyQ s p - reducePolyQ s q := by
  have h : reducePolyQ s (p - q) + reducePolyQ s q = reducePolyQ s p := by
    rw [← reducePolyQ_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

theorem reducePolyQ_monomial (s : R) (d : Fin 6 →₀ ℕ) (c : R) :
    reducePolyQ s (monomial d c) = C c * reduceMonQ s d := by
  rw [reducePolyQ_eq_sum_of_subset s (monomial d c) {d} MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem reducePolyQ_C_mul (s : R) (c : R) (p : MvPolynomial (Fin 6) R) :
    reducePolyQ s (C c * p) = C c * reducePolyQ s p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [C_mul_monomial, reducePolyQ_monomial, reducePolyQ_monomial, map_mul, mul_assoc]
  | add p q hp hq =>
    rw [mul_add, reducePolyQ_add, reducePolyQ_add, mul_add, hp, hq]

theorem reducePolyQ_of_deg0_le_one (s : R) (p : MvPolynomial (Fin 6) R)
    (hp : ∀ d ∈ p.support, d 0 ≤ 1) : reducePolyQ s p = p := by
  conv_rhs => rw [p.as_sum]
  unfold reducePolyQ
  apply Finset.sum_congr rfl
  intro d hd
  rw [reduceMonQ_of_le_one s d (hp d hd), C_mul_monomial, mul_one]

theorem reducePolyQ_deg0_le_one (s : R) (p : MvPolynomial (Fin 6) R) (e : Fin 6 →₀ ℕ)
    (he : e ∈ (reducePolyQ s p).support) : e 0 ≤ 1 := by
  unfold reducePolyQ at he
  obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  rw [MvPolynomial.mem_support_iff, coeff_C_mul] at hd
  exact reduceMonQ_deg0_le_one s d e
    (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by rw [h0, mul_zero]))

theorem reducePolyQ_sub_mem (s : R) (p : MvPolynomial (Fin 6) R) :
    p - reducePolyQ s p ∈ Ideal.span {qMap s} := by
  have h1 : p - reducePolyQ s p =
      ∑ d ∈ p.support, C (p.coeff d) * (monomial d 1 - reduceMonQ s d) := by
    unfold reducePolyQ
    conv_lhs => arg 1; rw [p.as_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_sub, C_mul_monomial, mul_one]
  rw [h1]
  exact Ideal.sum_mem _ fun d _ ↦ Ideal.mul_mem_left _ _ (monomial_sub_reduceMonQ_mem s d)

theorem reducePolyQ_mul_eq (s : R) (p q : MvPolynomial (Fin 6) R) :
    reducePolyQ s (p * q) = reducePolyQ s (p * reducePolyQ s q) := by
  have hmem : p * q - p * reducePolyQ s q ∈ Ideal.span {qMap s} := by
    rw [← mul_sub]
    exact Ideal.mul_mem_left _ _ (reducePolyQ_sub_mem s q)
  have hzero : ∀ r ∈ Ideal.span {qMap s}, reducePolyQ s r = 0 := by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨u, rfl⟩ := hr
    rw [mul_comm]
    induction u using MvPolynomial.induction_on' with
    | monomial d a =>
      have h1 : monomial d a * qMap s = C a * (monomial d 1 * (X 0 ^ 2 - quadRepQ s)) := by
        rw [X0_sq_sub_quadRepQ, ← mul_assoc, C_mul_monomial, mul_one]
      rw [h1, reducePolyQ_C_mul]
      have h2 : reducePolyQ s (monomial d 1 * (X 0 ^ 2 - quadRepQ s)) = 0 := by
        rw [mul_sub, reducePolyQ_sub]
        have hx0 : monomial d (1 : R) * X 0 ^ 2 = monomial (d + Finsupp.single 0 2) 1 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        rw [hx0, reducePolyQ_monomial, map_one, one_mul]
        have hstep : reduceMonQ s (d + Finsupp.single (0 : Fin 6) 2) =
            reduceMonQ s d * quadRepQ s := by
          unfold reduceMonQ
          have h0 : (d + Finsupp.single (0 : Fin 6) 2 : Fin 6 →₀ ℕ) 0 = d 0 + 2 := by simp
          have hp : ∏ i : Fin 5, (X i.succ : MvPolynomial (Fin 6) R) ^
              (d + Finsupp.single (0 : Fin 6) 2 : Fin 6 →₀ ℕ) i.succ =
              ∏ i : Fin 5, X i.succ ^ d i.succ := by
            apply Finset.prod_congr rfl
            intro i _
            simp [Fin.succ_ne_zero]
          rw [h0, hp, Nat.add_mod_right, Nat.add_div_right _ (by decide), pow_succ]
          ring
        rw [hstep]
        have hquad : reducePolyQ s (monomial d 1 * quadRepQ s) = reduceMonQ s d * quadRepQ s := by
          unfold quadRepQ
          have hq3 : monomial d (1 : R) * (X 3 ^ 2 - C s * (X 1 ^ 2 - X 4 ^ 2)) =
              monomial (d + Finsupp.single 3 2) 1 -
                C s * monomial (d + Finsupp.single 1 2) 1 +
                C s * monomial (d + Finsupp.single 4 2) 1 := by
            calc monomial d (1 : R) * (X 3 ^ 2 - C s * (X 1 ^ 2 - X 4 ^ 2))
                = monomial d 1 * X 3 ^ 2 - C s * (monomial d 1 * X 1 ^ 2) +
                    C s * (monomial d 1 * X 4 ^ 2) := by ring
              _ = _ := by simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
          rw [hq3, reducePolyQ_add, reducePolyQ_sub, reducePolyQ_C_mul, reducePolyQ_C_mul,
            reducePolyQ_monomial, reducePolyQ_monomial, reducePolyQ_monomial,
            map_one, one_mul, one_mul, one_mul]
          have hsh : ∀ k : Fin 5,
              reduceMonQ s (d + Finsupp.single k.succ 2) = reduceMonQ s d * X k.succ ^ 2 := by
            intro k
            unfold reduceMonQ
            have hk0 : (d + Finsupp.single k.succ 2 : Fin 6 →₀ ℕ) 0 = d 0 := by
              simp [Fin.succ_ne_zero]
            have hkp : ∏ i : Fin 5, (X i.succ : MvPolynomial (Fin 6) R) ^
                (d + Finsupp.single k.succ 2 : Fin 6 →₀ ℕ) i.succ =
                (∏ i : Fin 5, X i.succ ^ d i.succ) * X k.succ ^ 2 := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
              have heq : ∏ i ∈ Finset.univ.erase k,
                  (X i.succ : MvPolynomial (Fin 6) R) ^
                    (d + Finsupp.single k.succ 2 : Fin 6 →₀ ℕ) i.succ =
                  ∏ i ∈ Finset.univ.erase k, X i.succ ^ d i.succ := by
                apply Finset.prod_congr rfl
                intro i hi
                have hne : k.succ ≠ i.succ :=
                  (Fin.succ_injective _).ne (Finset.ne_of_mem_erase hi).symm
                rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, add_zero]
              rw [heq]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same, pow_add]
              ring
            rw [hk0, hkp]
            ring
          have h1' := hsh 0
          have h3' := hsh 2
          have h4' := hsh 3
          change reduceMonQ s (d + Finsupp.single 1 2) = reduceMonQ s d * X 1 ^ 2 at h1'
          change reduceMonQ s (d + Finsupp.single 3 2) = reduceMonQ s d * X 3 ^ 2 at h3'
          change reduceMonQ s (d + Finsupp.single 4 2) = reduceMonQ s d * X 4 ^ 2 at h4'
          rw [h1', h3', h4']
          ring
        rw [hquad, sub_self]
      rw [h2, mul_zero]
    | add u v hu hv =>
      rw [add_mul, reducePolyQ_add, hu, hv, add_zero]
  have hsub := hzero _ hmem
  rw [reducePolyQ_sub] at hsub
  exact sub_eq_zero.mp hsub

theorem reducePolyQ_isHomogeneous (s : R) (D : ℕ) (p : MvPolynomial (Fin 6) R)
    (hp : p.IsHomogeneous D) : (reducePolyQ s p).IsHomogeneous D := by
  unfold reducePolyQ
  apply IsHomogeneous.sum
  intro d hd
  have hdeg : d.degree = D :=
    (weight_one_eq_degree d).symm.trans (hp (MvPolynomial.mem_support_iff.mp hd))
  rw [← hdeg]
  simpa only [zero_add] using (isHomogeneous_C (Fin 6) (p.coeff d)).mul (reduceMonQ_isHomogeneous s d)

/-- The mod-`Q` sparse Macaulay column for `H : Fin 5 → MvPolynomial (Fin 6) R`. -/
def macaulayModQColumn (m : ℕ) (hm : 0 < m) (s : R) (H : Fin 5 → MvPolynomial (Fin 6) R)
    (d : MonomialModQ (5 * (m - 1) + 2)) : MvPolynomial (Fin 6) R :=
  reducePolyQ s (homogeneousComponent (5 * (m - 1) + 2)
    (monomial (macaulayModQRemainder m hm d) 1 * H (macaulayModQPivot m hm d)))

def macaulayModQMatrix (m : ℕ) (hm : 0 < m) (s : R) (H : Fin 5 → MvPolynomial (Fin 6) R) :
    Matrix (MonomialModQ (5 * (m - 1) + 2)) (MonomialModQ (5 * (m - 1) + 2)) R :=
  fun e d ↦ (macaulayModQColumn m hm s H d).coeff e.1

theorem map_macaulayModQColumn (m : ℕ) (hm : 0 < m) (f : R →+* S) (s : R)
    (H : Fin 5 → MvPolynomial (Fin 6) R) (d : MonomialModQ (5 * (m - 1) + 2)) :
    MvPolynomial.map f (macaulayModQColumn m hm s H d) =
      macaulayModQColumn m hm (f s) (fun i ↦ MvPolynomial.map f (H i)) d := by
  simp only [macaulayModQColumn, map_reducePolyQ, map_homogeneousComponent6,
    map_mul, map_monomial, map_one]

theorem map_macaulayModQMatrix (m : ℕ) (hm : 0 < m) (f : R →+* S) (s : R)
    (H : Fin 5 → MvPolynomial (Fin 6) R) :
    (macaulayModQMatrix m hm s H).map f =
      macaulayModQMatrix m hm (f s) (fun i ↦ MvPolynomial.map f (H i)) := by
  apply Matrix.ext
  intro e d
  change f ((macaulayModQColumn m hm s H d).coeff e.1) = _
  rw [← coeff_map, map_macaulayModQColumn]
  rfl

theorem macaulayModQMatrix_seed (m : ℕ) (hm : 0 < m) (f : R →+* S) (s : R)
    (H : Fin 5 → MvPolynomial (Fin 6) R)
    (hH_hom : ∀ i, (MvPolynomial.map f (H i)).IsHomogeneous m)
    (hH : ∀ i, reducePolyQ (f s) (MvPolynomial.map f (H i)) = (X i.succ) ^ m) :
    (macaulayModQMatrix m hm s H).map f = 1 := by
  rw [map_macaulayModQMatrix]
  apply Matrix.ext
  intro e d
  simp only [macaulayModQMatrix, macaulayModQColumn, Matrix.one_apply]
  have hhom : (monomial (macaulayModQRemainder m hm d) (1 : S) *
      MvPolynomial.map f (H (macaulayModQPivot m hm d))).IsHomogeneous (5 * (m - 1) + 2) := by
    have hrem : (macaulayModQRemainder m hm d).degree + m = 5 * (m - 1) + 2 := by
      have h := congrArg Finsupp.degree (macaulayModQRemainder_add m hm d)
      rw [map_add, Finsupp.degree_single] at h
      exact h.trans d.2.1
    rw [← hrem]
    exact (isHomogeneous_monomial 1 rfl).mul (hH_hom _)
  rw [homogeneousComponent_eq_self hhom, reducePolyQ_mul_eq, hH, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, macaulayModQRemainder_add, reducePolyQ_monomial,
    map_one, one_mul, reduceMonQ_of_le_one _ _ d.2.2, coeff_monomial]
  simp only [Subtype.ext_iff] at *
  split_ifs <;> simp_all [eq_comm]

theorem macaulayModQMatrix_det_ne_zero [Nontrivial S] (m : ℕ) (hm : 0 < m) (f : R →+* S) (s : R)
    (H : Fin 5 → MvPolynomial (Fin 6) R)
    (hH_hom : ∀ i, (MvPolynomial.map f (H i)).IsHomogeneous m)
    (hH : ∀ i, reducePolyQ (f s) (MvPolynomial.map f (H i)) = (X i.succ) ^ m) :
    (macaulayModQMatrix m hm s H).det ≠ 0 := by
  have hm' := congrArg Matrix.det (macaulayModQMatrix_seed m hm f s H hH_hom hH)
  change ((f.mapMatrix (macaulayModQMatrix m hm s H)).det) = _ at hm'
  rw [← RingHom.map_det, Matrix.det_one] at hm'
  intro hz
  rw [hz, map_zero] at hm'
  exact zero_ne_one hm'

abbrev DegreeModQSpace (R : Type*) [CommRing R] (D : ℕ) :=
  MvPolynomial.restrictSupport R {d : Fin 6 →₀ ℕ | d.degree = D ∧ d 0 ≤ 1}

def degreeModQBasis (R : Type*) [CommRing R] (D : ℕ) :
    Basis (MonomialModQ D) R (DegreeModQSpace R D) :=
  MvPolynomial.basisRestrictSupport R {d : Fin 6 →₀ ℕ | d.degree = D ∧ d 0 ≤ 1}

@[simp] theorem degreeModQBasis_repr (D : ℕ) (p : DegreeModQSpace R D) (d : MonomialModQ D) :
    (degreeModQBasis R D).repr p d = p.1.coeff d.1 := rfl

@[simp] theorem degreeModQBasis_apply (D : ℕ) (d : MonomialModQ D) :
    (degreeModQBasis R D d).1 = monomial d.1 1 := by
  have hm : monomial d.1 (1 : R) ∈ DegreeModQSpace R D :=
    (MvPolynomial.monomial_mem_restrictSupport R).mpr (Or.inl d.2)
  have he : degreeModQBasis R D d = ⟨monomial d.1 1, hm⟩ := by
    apply (degreeModQBasis R D).repr.injective
    ext e
    simp [degreeModQBasis_repr, coeff_monomial, Finsupp.single_apply, Subtype.ext_iff]
  exact congrArg Subtype.val he

def macaulayModQVector (m : ℕ) (hm : 0 < m) (s : R) (H : Fin 5 → MvPolynomial (Fin 6) R)
    (d : MonomialModQ (5 * (m - 1) + 2)) : DegreeModQSpace R (5 * (m - 1) + 2) :=
  ⟨macaulayModQColumn m hm s H d, by
    change macaulayModQColumn m hm s H d ∈ AddMonoidAlgebra.supported R R
      {e : Fin 6 →₀ ℕ | e.degree = 5 * (m - 1) + 2 ∧ e 0 ≤ 1}
    rw [AddMonoidAlgebra.mem_supported]
    intro e he
    refine ⟨?_, reducePolyQ_deg0_le_one s _ e he⟩
    have hhom := reducePolyQ_isHomogeneous s (5 * (m - 1) + 2)
      (homogeneousComponent (5 * (m - 1) + 2)
        (monomial (macaulayModQRemainder m hm d) 1 * H (macaulayModQPivot m hm d)))
      (homogeneousComponent_isHomogeneous (5 * (m - 1) + 2) _)
    exact (weight_one_eq_degree e).symm.trans (hhom (MvPolynomial.mem_support_iff.mp he))⟩

def macaulayModQMap (m : ℕ) (hm : 0 < m) (s : R) (H : Fin 5 → MvPolynomial (Fin 6) R) :
    DegreeModQSpace R (5 * (m - 1) + 2) →ₗ[R] DegreeModQSpace R (5 * (m - 1) + 2) :=
  (degreeModQBasis R (5 * (m - 1) + 2)).constr R (macaulayModQVector m hm s H)

theorem macaulayModQMap_matrix (m : ℕ) (hm : 0 < m) (s : R) (H : Fin 5 → MvPolynomial (Fin 6) R) :
    LinearMap.toMatrix (degreeModQBasis R (5 * (m - 1) + 2))
      (degreeModQBasis R (5 * (m - 1) + 2)) (macaulayModQMap m hm s H) =
      macaulayModQMatrix m hm s H := by
  apply Matrix.ext
  intro e d
  simp only [LinearMap.toMatrix_apply, macaulayModQMap, Basis.constr_basis, degreeModQBasis_repr]
  rfl

theorem macaulayModQMap_surjective (m : ℕ) (hm : 0 < m) (s : R)
    (H : Fin 5 → MvPolynomial (Fin 6) R)
    (hu : IsUnit (macaulayModQMatrix m hm s H).det) :
    Function.Surjective (macaulayModQMap m hm s H) := by
  let b := degreeModQBasis R (5 * (m - 1) + 2)
  let M := macaulayModQMatrix m hm s H
  let e : DegreeModQSpace R (5 * (m - 1) + 2) ≃ₗ[R] DegreeModQSpace R (5 * (m - 1) + 2) :=
    Matrix.toLinOfInv b b (Matrix.mul_nonsing_inv M hu) (Matrix.nonsing_inv_mul M hu)
  have he : e.toLinearMap = macaulayModQMap m hm s H := by
    change Matrix.toLin (degreeModQBasis R (5 * (m - 1) + 2))
      (degreeModQBasis R (5 * (m - 1) + 2)) (macaulayModQMatrix m hm s H) = _
    rw [← macaulayModQMap_matrix, Matrix.toLin_toMatrix]
  rw [← he]
  exact e.surjective

/-- Mod-`Q` sparse Macaulay lifting: if `I` is a homogeneous ideal containing `qMap s` and
`H 0 .. H 4`, and the mod-`Q` Macaulay determinant is a unit, then EVERY homogeneous polynomial
of degree `5(m-1)+2` belongs to `I`! -/
theorem macaulayModQ_hom_mem_of_isUnit (m : ℕ) (hm : 0 < m) (s : R)
    (I : Ideal (MvPolynomial (Fin 6) R))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 6) R))
    (hq : qMap s ∈ I)
    (H : Fin 5 → MvPolynomial (Fin 6) R) (hH : ∀ i, H i ∈ I)
    (hu : IsUnit (macaulayModQMatrix m hm s H).det)
    (p : MvPolynomial (Fin 6) R) (hp : p.IsHomogeneous (5 * (m - 1) + 2)) :
    p ∈ I := by
  have hmon : ∀ d : MonomialModQ (5 * (m - 1) + 2), monomial d.1 1 ∈ I := by
    intro d
    obtain ⟨v, hv⟩ := macaulayModQMap_surjective m hm s H hu (degreeModQBasis R _ d)
    have hmem : (macaulayModQMap m hm s H v).1 ∈ I := by
      rw [← (degreeModQBasis R _).sum_repr v, map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
      change (∑ e : MonomialModQ (5 * (m - 1) + 2),
        (degreeModQBasis R _).repr v e • (macaulayModQMap m hm s H (degreeModQBasis R _ e)).1) ∈ I
      apply Submodule.sum_mem
      intro e _
      apply (I.restrictScalars R).smul_mem
      change (macaulayModQMap m hm s H (degreeModQBasis R _ e)).1 ∈ I
      rw [macaulayModQMap, Basis.constr_basis]
      change macaulayModQColumn m hm s H e ∈ I
      have hcol_mem : homogeneousComponent (5 * (m - 1) + 2)
          (monomial (macaulayModQRemainder m hm e) 1 * H (macaulayModQPivot m hm e)) ∈ I :=
        homogeneousComponent_mem_of_mem hI (I.mul_mem_left _ (hH _)) (5 * (m - 1) + 2)
      have hdiff : homogeneousComponent (5 * (m - 1) + 2)
            (monomial (macaulayModQRemainder m hm e) 1 * H (macaulayModQPivot m hm e)) -
          macaulayModQColumn m hm s H e ∈ I :=
        Ideal.span_singleton_le_iff_mem I |>.mpr hq <| reducePolyQ_sub_mem s _
      simpa only [sub_sub_cancel] using I.sub_mem hcol_mem hdiff
    rw [hv, degreeModQBasis_apply] at hmem
    exact hmem
  have hsub : p - reducePolyQ s p ∈ I :=
    Ideal.span_singleton_le_iff_mem I |>.mpr hq <| reducePolyQ_sub_mem s p
  have hred : reducePolyQ s p ∈ I := by
    rw [(reducePolyQ s p).as_sum]
    apply Ideal.sum_mem
    intro d hd
    have hdeg : d.degree = 5 * (m - 1) + 2 :=
      (weight_one_eq_degree d).symm.trans
        ((reducePolyQ_isHomogeneous s _ p hp) (MvPolynomial.mem_support_iff.mp hd))
    have h0 : d 0 ≤ 1 := reducePolyQ_deg0_le_one s p d hd
    have h1 : monomial d ((reducePolyQ s p).coeff d) =
        C ((reducePolyQ s p).coeff d) * monomial d 1 := by
      rw [C_mul_monomial, mul_one]
    rw [h1]
    exact I.mul_mem_left _ (hmon ⟨d, hdeg, h0⟩)
  simpa only [sub_add_cancel] using I.add_mem hsub hred

end SparseMacaulay6

section GenericHypersurfaceSmoothness

open QcrMonomials QcrSymbols QcrPfaffianFamily

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Partial derivative commutes with coefficient ring maps. -/
theorem map_pderiv6 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 6)
    (p : MvPolynomial (Fin 6) R) :
    MvPolynomial.map f (pderiv i p) = pderiv i (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, map_X, Derivation.leibniz, map_add, smul_eq_mul, pderiv_X, hp]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

/-- Scaled partial derivatives of the universal symmetric sextic `universalF ℂ`,
specializing at the Fermat point to pure fifth powers `X i ^ 5`. -/
def universalFJacobianScaled : Fin 6 → MvPolynomial (Fin 6) ParamPoly :=
  fun i ↦ C (C (6 : ℂ)⁻¹) * pderiv i (universalF ℂ)

theorem universalFJacobianScaled_fermat (i : Fin 6) :
    MvPolynomial.map (eval (fermatPoint ℂ)) (universalFJacobianScaled i) = X i ^ 5 := by
  rw [universalFJacobianScaled, map_mul, map_C, eval_C, map_pderiv6, map_universalF_fermat ℂ,
    fermatF, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X, Pi.single_eq_same, mul_one]
    simp only [Nat.reduceSub, ← map_natCast C 6, ← mul_assoc, ← map_mul]
    have h1 : (6 : ℂ)⁻¹ * (6 : ℕ) = 1 := by norm_num
    rw [h1, map_one, one_mul]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne hji, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem universalFJacobian_macaulay_det_ne_zero :
    (macaulay6Matrix 5 (by decide) universalFJacobianScaled).det ≠ 0 :=
  macaulay6Matrix_det_ne_zero 5 (by decide) (eval (fermatPoint ℂ)) universalFJacobianScaled
    universalFJacobianScaled_fermat

/-- The Jacobian ideal of the generic Pfaffian sextic `pfaffianGenericF` over `PfaffianField`. -/
def pfaffianGenericFJacobianIdeal : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
  Ideal.span (Set.range fun i : Fin 6 ↦ pderiv i pfaffianGenericF)

theorem pfaffianGenericF_isHomogeneous : pfaffianGenericF.IsHomogeneous 6 := by
  have hE : ∀ k : Fin 40, (∑ i : Fin 6, E40 k i) = 6 := by decide +kernel
  have hsw0 : ∀ x : Tuple, (∑ i : Fin 6, sw0 x i) = ∑ i : Fin 6, x i := fun x ↦ by
    simp [sw0, Fin.sum_univ_six]; omega
  have hsw1 : ∀ x : Tuple, (∑ i : Fin 6, sw1 x i) = ∑ i : Fin 6, x i := fun x ↦ by
    simp [sw1, Fin.sum_univ_six]; omega
  unfold pfaffianGenericF QcrSymbols.genericF
  rw [MvPolynomial.map_map]
  unfold universalF
  rw [map_sum]
  apply IsHomogeneous.sum
  intro e _
  rw [map_mul, map_C, orbitPoly_map]
  have horb : (orbitPoly PfaffianField (E40 e)).IsHomogeneous 6 := by
    unfold orbitPoly
    apply IsHomogeneous.sum
    intro a ha
    have hdeg : (toExp a).degree = 6 := by
      rw [Finsupp.degree_eq_sum]
      simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hE e
      · exact (hsw0 _).trans (hE e)
      · exact (hsw1 _).trans (hE e)
      · exact (hsw0 _).trans ((hsw1 _).trans (hE e))
    exact isHomogeneous_monomial 1 hdeg
  simpa only [zero_add] using (isHomogeneous_C (Fin 6) _).mul horb

namespace HomogeneousDegreeCompat

private theorem pderiv_isHomogeneous {R : Type*} [CommRing R] {n : ℕ} (i : Fin 6)
    {p : MvPolynomial (Fin 6) R} (hp : p.IsHomogeneous (n + 1)) :
    (pderiv i p).IsHomogeneous n := by
  intro e he
  rw [coeff_pderiv] at he
  have hne : p.coeff (e + Finsupp.single i 1) ≠ 0 := fun h ↦ he (by rw [h, zero_mul])
  have hdeg : (e + Finsupp.single i 1).degree = n + 1 :=
    (weight_one_eq_degree _).symm.trans (hp hne)
  rw [map_add, Finsupp.degree_single] at hdeg
  rw [weight_one_eq_degree]
  omega

end HomogeneousDegreeCompat

/-- Homogeneity of a partial derivative. The template preserves the original binder names. -/
theorem pderiv_isHomogeneous : type_of% @HomogeneousDegreeCompat.pderiv_isHomogeneous := by
  intro R inst n i p hp
  exact ResidueCalculus.pderiv_isHomogeneous hp i

set_option linter.auxLemma false in
/-- Preserve the original exported arithmetic auxiliary with its exact elaborated type. -/
theorem pderiv_isHomogeneous._proof_1_1 :
    type_of% @HomogeneousDegreeCompat.pderiv_isHomogeneous._proof_1_1 :=
  @HomogeneousDegreeCompat.pderiv_isHomogeneous._proof_1_1

theorem pfaffianGenericFJacobianIdeal_isHomogeneous :
    pfaffianGenericFJacobianIdeal.IsHomogeneous (homogeneousSubmodule (Fin 6) PfaffianField) := by
  unfold pfaffianGenericFJacobianIdeal
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨5, pderiv_isHomogeneous i pfaffianGenericF_isHomogeneous⟩

/-- Every monomial of degree 25 lies in the Jacobian ideal of `pfaffianGenericF` over
`PfaffianField` (proving smoothness of the generic Pfaffian sextic 4-fold `X_L` with zero
certificates). -/
theorem pfaffianGenericF_jacobian_covers (d : Fin 6 →₀ ℕ) (hd : d.degree = 25) :
    monomial d 1 ∈ pfaffianGenericFJacobianIdeal := by
  let φ : ParamPoly →+* PfaffianField :=
    genericToPfaffian.comp (algebraMap ParamPoly GenericField)
  have hφ_inj : Function.Injective φ :=
    genericToPfaffian_injective.comp (IsFractionRing.injective ParamPoly GenericField)
  let H : Fin 6 → MvPolynomial (Fin 6) PfaffianField :=
    fun i ↦ MvPolynomial.map φ (universalFJacobianScaled i)
  have hdet : (macaulay6Matrix 5 (by decide) H).det ≠ 0 := by
    have hm : (macaulay6Matrix 5 (by decide) universalFJacobianScaled).map φ =
        macaulay6Matrix 5 (by decide) H :=
      map_macaulay6Matrix 5 (by decide) φ universalFJacobianScaled
    rw [← hm]
    change (φ.mapMatrix (macaulay6Matrix 5 (by decide) universalFJacobianScaled)).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using hφ_inj.ne universalFJacobian_macaulay_det_ne_zero
  have hH_mem : ∀ i : Fin 6, H i ∈ pfaffianGenericFJacobianIdeal := by
    intro i
    have hHi : H i = C (φ (C (6 : ℂ)⁻¹)) * pderiv i pfaffianGenericF := by
      unfold H universalFJacobianScaled pfaffianGenericF QcrSymbols.genericF
      rw [map_mul, map_C, map_pderiv6, MvPolynomial.map_map]
    rw [hHi]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  exact macaulay6_monomial_mem_of_isUnit 5 (by decide) pfaffianGenericFJacobianIdeal
    pfaffianGenericFJacobianIdeal_isHomogeneous H hH_mem (isUnit_iff_ne_zero.mpr hdet) ⟨d, hd⟩

theorem pfaffianGenericF_jacobian_hom_mem (p : MvPolynomial (Fin 6) PfaffianField)
    (hp : p.IsHomogeneous 25) : p ∈ pfaffianGenericFJacobianIdeal := by
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have h1 : monomial d (p.coeff d) = C (p.coeff d) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h1]
  have hdeg : d.degree = 25 :=
    (weight_one_eq_degree d).symm.trans (hp (MvPolynomial.mem_support_iff.mp hd))
  exact Ideal.mul_mem_left _ _ (pfaffianGenericF_jacobian_covers d hdeg)

end GenericHypersurfaceSmoothness

section GenericB7IdealCover

open QcrPfaffianSeed QcrPfaffianFamily HodgeComputer.CechDeRham

/-- The seven basic symmetric quadrics spanning the entries of `familyB`. -/
def basicQuadrics (R : Type*) [CommRing R] : Fin 7 → MvPolynomial (Fin 6) R :=
  ![z0, z1, z2, z3, p0, p1, p2]

private theorem calM_sum_mul {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (c : S) (N : ι → Matrix (Fin 3) (Fin 3) S) (p : ι → Fin 3 → S) (v : ι → S)
    (i j : Fin 6) :
    ∑ k ∈ s, calM c (N k) (p k) i j * v k =
      calM c (fun a b ↦ ∑ k ∈ s, N k a b * v k) (fun a ↦ ∑ k ∈ s, p k a * v k) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [calM, Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]
private theorem skewBlock_sum_mul {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 6) (Fin 6) S) (r : Fin 5 → S) (v : ι → S) (i j : Fin 5) :
    ∑ k ∈ s, skewBlock (M k) r i j * v k =
      skewBlock (fun a b ↦ ∑ k ∈ s, M k a b * v k) r i j := by
  simp only [skewBlock, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
private theorem skewBlock_calM_linear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 42 → R) (zv : Fin 4 → S) (pv : Fin 3 → S) (e : Fin 7) :
    ((familyB7 t).map f).mulVec ![zv 0, zv 1, zv 2, zv 3, pv 0, pv 1, pv 2] e =
      skewBlock (calM (f (t 0)) (fun i j ↦ ∑ k : Fin 4, f (paramN t k i j) * zv k) pv)
        (fun i ↦ f (seedC_row i : R)) (B7Pairs e).1 (B7Pairs e).2  := by
  rw [QcrCurveIncidence.map_familyB7]
  simp only [map_intCast]
  unfold familyB7 Matrix.mulVec dotProduct
  rw [skewBlock_sum_mul]
  have hM : (fun a b ↦ ∑ k : Fin 7,
      calM (f (t 0))
        (fun i j ↦ if hk : k.val < 4 then paramN (fun k ↦ f (t k)) ⟨k.val, hk⟩ i j else 0)
        (fun i ↦ if k.val = 4 + i.val then 1 else 0) a b *
          ![zv 0, zv 1, zv 2, zv 3, pv 0, pv 1, pv 2] k) =
      calM (f (t 0)) (fun i j ↦ ∑ k : Fin 4, f (paramN t k i j) * zv k) pv := by
    funext a b
    erw [calM_sum_mul]
    congr 2
    · funext i j
      simp [Fin.sum_univ_succ, paramN]
    · funext i
      fin_cases i <;> simp [Fin.sum_univ_succ]
  exact congrArg (fun M ↦ skewBlock M (fun i ↦ (seedC_row i : S))
    (B7Pairs e).1 (B7Pairs e).2) hM

theorem familyB7_mulVec_basicQuadrics {R : Type*} [CommRing R] (t : Fin 42 → R) (e : Fin 7) :
    ((familyB7 t).map C).mulVec (basicQuadrics R) e =
      familyB t (B7Pairs e).1 (B7Pairs e).2 := by
  exact skewBlock_calM_linear (C : R →+* MvPolynomial (Fin 6) R) t z p e

/-- The ideal generated by the seven selected Pfaffian pivot quadrics `B_{e.1, e.2}` over `L`. -/
def genericB7Ideal : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
  Ideal.span (Set.range fun e : Fin 7 ↦
    familyB genericParameters (B7Pairs e).1 (B7Pairs e).2)

theorem basicQuadric_mem_genericB7Ideal (k : Fin 7) :
    basicQuadrics PfaffianField k ∈ genericB7Ideal := by
  have hgen : ∀ (M : Matrix (Fin 7) (Fin 7) PfaffianField)
      (hM : IsUnit M.det) (v : Fin 7 → MvPolynomial (Fin 6) PfaffianField)
      (I : Ideal (MvPolynomial (Fin 6) PfaffianField))
      (hmem : ∀ e : Fin 7, (M.map C).mulVec v e ∈ I),
      v k ∈ I := by
    intro M hM v I hmem
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
    have hvec : (M⁻¹.map C).mulVec ((M.map C).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv,
        Matrix.map_one C (map_zero C) (map_one C), Matrix.one_mulVec]
    rw [← congrFun hvec k]
    show (∑ e : Fin 7, C (M⁻¹ k e) * (M.map C).mulVec v e) ∈ I
    exact Ideal.sum_mem I fun e _ ↦ Ideal.mul_mem_left I (C (M⁻¹ k e)) (hmem e)
  refine hgen (familyB7 genericParameters) (isUnit_iff_ne_zero.mpr genericB7_det_ne_zero)
    (basicQuadrics PfaffianField) genericB7Ideal fun e ↦ ?_
  rw [familyB7_mulVec_basicQuadrics]
  exact Ideal.subset_span ⟨e, rfl⟩

theorem X_pow_four_mem_genericB7Ideal (i : Fin 6) :
    (X i : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal := by
  have hz0 : (z0 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 0
  have hz1 : (z1 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 1
  have hz2 : (z2 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 2
  have hz3 : (z3 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 3
  have hp0 : (p0 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 4
  have hp1 : (p1 : MvPolynomial (Fin 6) PfaffianField) ∈ genericB7Ideal :=
    basicQuadric_mem_genericB7Ideal 5
  fin_cases i
  · change (X 0 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 0 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 0 ^ 2 * z0 - p0 * p0 := by
      unfold z0 p0; ring
    rw [h]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz0) (Ideal.mul_mem_left _ _ hp0)
  · change (X 1 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 1 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 1 ^ 2 * z1 - p1 * p1 := by
      unfold z1 p1; ring
    rw [h]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz1) (Ideal.mul_mem_left _ _ hp1)
  · change (X 2 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 2 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 2 ^ 2 * z2 := by
      unfold z2; ring
    rw [h]; exact Ideal.mul_mem_left _ _ hz2
  · change (X 3 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 3 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 3 ^ 2 * z0 - p0 * p0 := by
      unfold z0 p0; ring
    rw [h]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz0) (Ideal.mul_mem_left _ _ hp0)
  · change (X 4 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 4 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 4 ^ 2 * z1 - p1 * p1 := by
      unfold z1 p1; ring
    rw [h]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz1) (Ideal.mul_mem_left _ _ hp1)
  · change (X 5 : MvPolynomial (Fin 6) PfaffianField) ^ 4 ∈ genericB7Ideal
    have h : (X 5 : MvPolynomial (Fin 6) PfaffianField) ^ 4 = X 5 ^ 2 * z3 := by
      unfold z3; ring
    rw [h]; exact Ideal.mul_mem_left _ _ hz3

theorem monomial_deg19_mem_genericB7Ideal (d : Fin 6 →₀ ℕ) (hd : d.degree = 19) :
    monomial d 1 ∈ genericB7Ideal := by
  obtain ⟨i, hi⟩ := monomial6_large 4 (by decide) ⟨d, hd⟩
  have hsplit : monomial d (1 : PfaffianField) =
      monomial (d - Finsupp.single i 4) 1 * X i ^ 4 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
  rw [hsplit]
  exact Ideal.mul_mem_left _ _ (X_pow_four_mem_genericB7Ideal i)

theorem hom_deg19_mem_genericB7Ideal (p : MvPolynomial (Fin 6) PfaffianField)
    (hp : p.IsHomogeneous 19) : p ∈ genericB7Ideal := by
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have h1 : monomial d (p.coeff d) = C (p.coeff d) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h1]
  have hdeg : d.degree = 19 :=
    (weight_one_eq_degree d).symm.trans (hp (MvPolynomial.mem_support_iff.mp hd))
  exact Ideal.mul_mem_left _ _ (monomial_deg19_mem_genericB7Ideal d hdeg)

private theorem ideal_span_map_eq_top {A B ι : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : ι → A) (p : A) (hp : p ∈ Ideal.span (Set.range g)) (hf : f p = 1) :
    Ideal.span (Set.range fun i ↦ f (g i)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hf]
  have hmap := Ideal.mem_map_of_mem f hp
  rw [Ideal.map_span, ← Set.range_comp] at hmap
  exact hmap

/-- Under any ring homomorphism sending `projectionForms a` to `1`, the seven pivot quadrics
`B_{e.1, e.2}` generate the unit ideal. -/
theorem genericB7_span_eq_top_of_map_eq_one {S : Type*} [CommRing S]
    (f : MvPolynomial (Fin 6) PfaffianField →+* S) (a : Fin 2)
    (hf : f (projectionForms a) = 1) :
    Ideal.span (Set.range fun e : Fin 7 ↦
      f (familyB genericParameters (B7Pairs e).1 (B7Pairs e).2)) = ⊤ := by
  have hlin : (projectionForms a : MvPolynomial (Fin 6) PfaffianField).IsHomogeneous 1 := by
    fin_cases a
    · exact ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 2)).add (isHomogeneous_X _ 4)
    · exact ((isHomogeneous_X _ 1).add (isHomogeneous_X _ 3)).add (isHomogeneous_X _ 5)
  have h19 : (projectionForms a ^ 19) ∈ genericB7Ideal :=
    hom_deg19_mem_genericB7Ideal _ (by simpa only [one_mul, mul_one] using hlin.pow 19)
  exact ideal_span_map_eq_top f
    (fun e : Fin 7 ↦ familyB genericParameters (B7Pairs e).1 (B7Pairs e).2)
    (projectionForms a ^ 19) h19 (by rw [map_pow, hf, one_pow])

/-- Explicit partition of unity for the seven pivot quadrics on `Sec` of each chart of `C_L`. -/
theorem genericB7_span_eq_top_on_sec (a : Fin 2) :
    Ideal.span (Set.range fun e : Fin 7 ↦
      (genericCurveOpenSecEquivL a).symm
        (curveAffineQuotient a (familyB genericParameters (B7Pairs e).1 (B7Pairs e).2))) = ⊤ := by
  let f : MvPolynomial (Fin 6) PfaffianField →+*
      Sec genericCurveStructure (genericCurveOpen a) :=
    ((genericCurveOpenSecEquivL a).symm.toAlgHom.comp (curveAffineQuotient a)).toRingHom
  have hf : f (projectionForms a) = 1 := by
    change (genericCurveOpenSecEquivL a).symm (curveAffineQuotient a (projectionForms a)) = 1
    rw [curveAffineQuotient_normalization a, map_one]
  exact genericB7_span_eq_top_of_map_eq_one f a hf

end GenericB7IdealCover

/-! ## Step 3: Generic Smoothness of `C_L` and `Ω⁴_{C_L/K} = 0` on Smooth Charts -/

section SeedPolynomialArithmetic

open QcrPfaffianSeed QcrPfaffianFamily

/-- The finite prime field `𝔽₁₀₉` used to certify smoothness of `C_L` at `tinySeedZ`. -/
abbrev k109 := ZMod 109

/-- Base-32 packed 6-variable sparse polynomials over `ℕ` (coefficients reduced mod 109). -/
abbrev SparseP := List (ℕ × ℕ)

/-- Base-32 place values for the six homogeneous coordinates `X 0 .. X 5`. -/
def packedX : Fin 6 → ℕ := ![1, 32, 1024, 32768, 1048576, 33554432]

/-- Extract the `i`-th base-32 digit (exponent of `X i`) of a packed monomial `m`. -/
def getDigit (m : ℕ) : Fin 6 → ℕ
  | ⟨0, _⟩ => m % 32
  | ⟨1, _⟩ => (m / 32) % 32
  | ⟨2, _⟩ => (m / 1024) % 32
  | ⟨3, _⟩ => (m / 32768) % 32
  | ⟨4, _⟩ => (m / 1048576) % 32
  | ⟨5, _⟩ => (m / 33554432) % 32

/-- Check that `m < 32^6` and every base-32 digit is at most `bound`. -/
def packedLe (m bound : ℕ) : Bool :=
  decide (m < 1073741824) &&
  decide (m % 32 ≤ bound) &&
  decide ((m / 32) % 32 ≤ bound) &&
  decide ((m / 1024) % 32 ≤ bound) &&
  decide ((m / 32768) % 32 ≤ bound) &&
  decide ((m / 1048576) % 32 ≤ bound) &&
  decide ((m / 33554432) % 32 ≤ bound)

/-- The exponent vector decoded from a base-32 packed monomial. -/
def expPacked (m : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (getDigit m)

theorem expPacked_apply (m : ℕ) (i : Fin 6) : expPacked m i = getDigit m i := rfl

private theorem step32 {x y : ℕ} (hx : x < 32) :
    (x + 32 * y) % 32 = x ∧ (x + 32 * y) / 32 = y := by omega

private theorem digit_base32 {a0 a1 a2 a3 a4 a5 : ℕ}
    (h0 : a0 < 32) (h1 : a1 < 32) (h2 : a2 < 32) (h3 : a3 < 32) (h4 : a4 < 32) (h5 : a5 < 32) :
    let m := a0 + 32 * (a1 + 32 * (a2 + 32 * (a3 + 32 * (a4 + 32 * a5))))
    m < 1073741824 ∧
    getDigit m 0 = a0 ∧ getDigit m 1 = a1 ∧ getDigit m 2 = a2 ∧
    getDigit m 3 = a3 ∧ getDigit m 4 = a4 ∧ getDigit m 5 = a5 := by
  intro m
  have s0 := step32 (y := a1 + 32 * (a2 + 32 * (a3 + 32 * (a4 + 32 * a5)))) h0
  have s1 := step32 (y := a2 + 32 * (a3 + 32 * (a4 + 32 * a5))) h1
  have s2 := step32 (y := a3 + 32 * (a4 + 32 * a5)) h2
  have s3 := step32 (y := a4 + 32 * a5) h3
  have s4 := step32 (y := a5) h4
  have d1 : m / 32 = a1 + 32 * (a2 + 32 * (a3 + 32 * (a4 + 32 * a5))) := s0.2
  have d2 : m / 1024 = a2 + 32 * (a3 + 32 * (a4 + 32 * a5)) := by
    rw [show (1024 : ℕ) = 32 * 32 by rfl, ← Nat.div_div_eq_div_mul, d1, s1.2]
  have d3 : m / 32768 = a3 + 32 * (a4 + 32 * a5) := by
    rw [show (32768 : ℕ) = 1024 * 32 by rfl, ← Nat.div_div_eq_div_mul, d2, s2.2]
  have d4 : m / 1048576 = a4 + 32 * a5 := by
    rw [show (1048576 : ℕ) = 32768 * 32 by rfl, ← Nat.div_div_eq_div_mul, d3, s3.2]
  have d5 : m / 33554432 = a5 := by
    rw [show (33554432 : ℕ) = 1048576 * 32 by rfl, ← Nat.div_div_eq_div_mul, d4, s4.2]
  refine ⟨?_, s0.1, ?_, ?_, ?_, ?_, ?_⟩
  · have : a5 ≤ 31 := by omega
    have : a4 ≤ 31 := by omega
    have : a3 ≤ 31 := by omega
    have : a2 ≤ 31 := by omega
    have : a1 ≤ 31 := by omega
    have : a0 ≤ 31 := by omega
    dsimp only [m]
    omega
  · simp only [getDigit, d1, s1.1]
  · simp only [getDigit, d2, s2.1]
  · simp only [getDigit, d3, s3.1]
  · simp only [getDigit, d4, s4.1]
  · simp only [getDigit, d5, Nat.mod_eq_of_lt h5]

private theorem packed_decompose {m : ℕ} (hm : m < 1073741824) :
    m = getDigit m 0 + 32 * (getDigit m 1 + 32 * (getDigit m 2 +
      32 * (getDigit m 3 + 32 * (getDigit m 4 + 32 * getDigit m 5)))) := by
  have e0 : m = m % 32 + 32 * (m / 32) := (Nat.mod_add_div m 32).symm
  have e1 : m / 32 = (m / 32) % 32 + 32 * (m / 1024) := by
    rw [show (1024 : ℕ) = 32 * 32 by rfl, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div (m / 32) 32).symm
  have e2 : m / 1024 = (m / 1024) % 32 + 32 * (m / 32768) := by
    rw [show (32768 : ℕ) = 1024 * 32 by rfl, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div (m / 1024) 32).symm
  have e3 : m / 32768 = (m / 32768) % 32 + 32 * (m / 1048576) := by
    rw [show (1048576 : ℕ) = 32768 * 32 by rfl, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div (m / 32768) 32).symm
  have e4 : m / 1048576 = (m / 1048576) % 32 + 32 * (m / 33554432) := by
    rw [show (33554432 : ℕ) = 1048576 * 32 by rfl, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div (m / 1048576) 32).symm
  have e5 : m / 33554432 < 32 := by omega
  have e5' : (m / 33554432) % 32 = m / 33554432 := Nat.mod_eq_of_lt e5
  simp only [getDigit, e5']
  linarith

private theorem getDigit_of_packedLe {m bound : ℕ} (h : packedLe m bound = true) :
    m < 1073741824 ∧ ∀ i : Fin 6, getDigit m i ≤ bound := by
  simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1, fun i ↦ ?_⟩
  fin_cases i
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem getDigit_add {a b ba bb : ℕ} (hsum : ba + bb < 32)
    (ha : packedLe a ba = true) (hb : packedLe b bb = true) :
    a + b < 1073741824 ∧ ∀ i : Fin 6, getDigit (a + b) i = getDigit a i + getDigit b i := by
  obtain ⟨ha_lt, ha_d⟩ := getDigit_of_packedLe ha
  obtain ⟨hb_lt, hb_d⟩ := getDigit_of_packedLe hb
  have hab : a + b = (getDigit a 0 + getDigit b 0) +
      32 * ((getDigit a 1 + getDigit b 1) +
      32 * ((getDigit a 2 + getDigit b 2) +
      32 * ((getDigit a 3 + getDigit b 3) +
      32 * ((getDigit a 4 + getDigit b 4) +
      32 * (getDigit a 5 + getDigit b 5))))) := by
    have hae := packed_decompose ha_lt
    have hbe := packed_decompose hb_lt
    linarith
  have hd := digit_base32
    (a0 := getDigit a 0 + getDigit b 0) (a1 := getDigit a 1 + getDigit b 1)
    (a2 := getDigit a 2 + getDigit b 2) (a3 := getDigit a 3 + getDigit b 3)
    (a4 := getDigit a 4 + getDigit b 4) (a5 := getDigit a 5 + getDigit b 5)
    (by have := ha_d 0; have := hb_d 0; omega)
    (by have := ha_d 1; have := hb_d 1; omega)
    (by have := ha_d 2; have := hb_d 2; omega)
    (by have := ha_d 3; have := hb_d 3; omega)
    (by have := ha_d 4; have := hb_d 4; omega)
    (by have := ha_d 5; have := hb_d 5; omega)
  rw [← hab] at hd
  refine ⟨hd.1, fun i ↦ ?_⟩
  fin_cases i
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2.1
  · exact hd.2.2.2.2.1
  · exact hd.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2

theorem packedLe_add {a b ba bb : ℕ} (hsum : ba + bb < 32)
    (ha : packedLe a ba = true) (hb : packedLe b bb = true) :
    packedLe (a + b) (ba + bb) = true := by
  obtain ⟨_, ha_d⟩ := getDigit_of_packedLe ha
  obtain ⟨_, hb_d⟩ := getDigit_of_packedLe hb
  obtain ⟨hlt, hd⟩ := getDigit_add hsum ha hb
  have hle : ∀ i : Fin 6, getDigit (a + b) i ≤ ba + bb := fun i ↦ by
    rw [hd i]; exact Nat.add_le_add (ha_d i) (hb_d i)
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  simp only [getDigit] at h0 h1 h2 h3 h4 h5
  simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hlt, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

theorem expPacked_add {a b ba bb : ℕ} (hsum : ba + bb < 32)
    (ha : packedLe a ba = true) (hb : packedLe b bb = true) :
    expPacked (a + b) = expPacked a + expPacked b := by
  obtain ⟨_, hd⟩ := getDigit_add hsum ha hb
  ext i
  simp only [Finsupp.add_apply, expPacked_apply]
  exact hd i

theorem expPacked_sub_X {m : ℕ} (hm : m < 1073741824) (v : Fin 6) (hv : 0 < getDigit m v) :
    expPacked (m - packedX v) + Finsupp.single v 1 = expPacked m := by
  have he := packed_decompose hm
  have hlt : ∀ i : Fin 6, getDigit m i < 32 := fun i ↦ by
    fin_cases i <;> simp only [getDigit] <;> exact Nat.mod_lt _ (by decide)
  have hsub : ∀ d0 d1 d2 d3 d4 d5 : ℕ,
      d0 < 32 → d1 < 32 → d2 < 32 → d3 < 32 → d4 < 32 → d5 < 32 →
      m - packedX v = d0 + 32 * (d1 + 32 * (d2 + 32 * (d3 + 32 * (d4 + 32 * d5)))) →
      (∀ i : Fin 6, ![d0, d1, d2, d3, d4, d5] i + (Finsupp.single v 1) i = getDigit m i) →
      expPacked (m - packedX v) + Finsupp.single v 1 = expPacked m := by
    intro d0 d1 d2 d3 d4 d5 h0 h1 h2 h3 h4 h5 hmeq hvec
    have hd := digit_base32 h0 h1 h2 h3 h4 h5
    rw [← hmeq] at hd
    ext i
    simp only [Finsupp.add_apply, expPacked_apply]
    fin_cases i
    · change getDigit (m - packedX v) 0 + (Finsupp.single v 1) 0 = getDigit m 0
      rw [hd.2.1]; exact hvec 0
    · change getDigit (m - packedX v) 1 + (Finsupp.single v 1) 1 = getDigit m 1
      rw [hd.2.2.1]; exact hvec 1
    · change getDigit (m - packedX v) 2 + (Finsupp.single v 1) 2 = getDigit m 2
      rw [hd.2.2.2.1]; exact hvec 2
    · change getDigit (m - packedX v) 3 + (Finsupp.single v 1) 3 = getDigit m 3
      rw [hd.2.2.2.2.1]; exact hvec 3
    · change getDigit (m - packedX v) 4 + (Finsupp.single v 1) 4 = getDigit m 4
      rw [hd.2.2.2.2.2.1]; exact hvec 4
    · change getDigit (m - packedX v) 5 + (Finsupp.single v 1) 5 = getDigit m 5
      rw [hd.2.2.2.2.2.2]; exact hvec 5
  fin_cases v
  · change 0 < getDigit m 0 at hv
    apply hsub (getDigit m 0 - 1) (getDigit m 1) (getDigit m 2) (getDigit m 3) (getDigit m 4) (getDigit m 5)
      (by have := hlt 0; omega) (hlt 1) (hlt 2) (hlt 3) (hlt 4) (hlt 5)
    · change m - 1 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · change 0 < getDigit m 1 at hv
    apply hsub (getDigit m 0) (getDigit m 1 - 1) (getDigit m 2) (getDigit m 3) (getDigit m 4) (getDigit m 5)
      (hlt 0) (by have := hlt 1; omega) (hlt 2) (hlt 3) (hlt 4) (hlt 5)
    · change m - 32 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · change 0 < getDigit m 2 at hv
    apply hsub (getDigit m 0) (getDigit m 1) (getDigit m 2 - 1) (getDigit m 3) (getDigit m 4) (getDigit m 5)
      (hlt 0) (hlt 1) (by have := hlt 2; omega) (hlt 3) (hlt 4) (hlt 5)
    · change m - 1024 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · change 0 < getDigit m 3 at hv
    apply hsub (getDigit m 0) (getDigit m 1) (getDigit m 2) (getDigit m 3 - 1) (getDigit m 4) (getDigit m 5)
      (hlt 0) (hlt 1) (hlt 2) (by have := hlt 3; omega) (hlt 4) (hlt 5)
    · change m - 32768 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · change 0 < getDigit m 4 at hv
    apply hsub (getDigit m 0) (getDigit m 1) (getDigit m 2) (getDigit m 3) (getDigit m 4 - 1) (getDigit m 5)
      (hlt 0) (hlt 1) (hlt 2) (hlt 3) (by have := hlt 4; omega) (hlt 5)
    · change m - 1048576 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]
  · change 0 < getDigit m 5 at hv
    apply hsub (getDigit m 0) (getDigit m 1) (getDigit m 2) (getDigit m 3) (getDigit m 4) (getDigit m 5 - 1)
      (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4) (by have := hlt 5; omega)
    · change m - 33554432 = _; omega
    · intro i; fin_cases i <;> simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hv)]

theorem packedEval_single_X (v : Fin 6) : expPacked (packedX v) = Finsupp.single v 1 := by
  ext i
  simp only [expPacked_apply]
  fin_cases v <;> fin_cases i <;> simp [packedX, getDigit]

/-- Evaluate a base-32 packed sparse polynomial into `MvPolynomial (Fin 6) (ZMod 109)`. -/
noncomputable def packedEval (p : SparseP) : MvPolynomial (Fin 6) k109 :=
  (p.map fun t ↦ monomial (expPacked t.1) (t.2 : k109)).sum

theorem packedEval_nil : packedEval [] = 0 := rfl

theorem packedEval_cons (m c : ℕ) (p : SparseP) :
    packedEval ((m, c) :: p) = monomial (expPacked m) (c : k109) + packedEval p := rfl

theorem packedEval_append (p q : SparseP) :
    packedEval (p ++ q) = packedEval p + packedEval q := by
  simp [packedEval]

def allPackedLe (p : SparseP) (bound : ℕ) : Bool :=
  p.all fun t ↦ packedLe t.1 bound

theorem packedLe_of_allPackedLe {p : SparseP} {bound : ℕ} (h : allPackedLe p bound = true)
    {t : ℕ × ℕ} (ht : t ∈ p) : packedLe t.1 bound = true :=
  List.all_eq_true.mp h t ht

/-- Purely structural helper for sorted-list merge with mod-109 combining and zero-dropping. -/
def mergeAddGo (a c : ℕ) (p : SparseP) (f : SparseP → SparseP) : SparseP → SparseP
  | [] => (a, c) :: p
  | (b, d) :: q =>
    if a == b then
      let s := (c + d) % 109
      if s == 0 then f q else (a, s) :: f q
    else if Nat.ble a b then (a, c) :: f ((b, d) :: q)
    else (b, d) :: mergeAddGo a c p f q

/-- Purely structural sorted-list merge (zero `Nat` fuel, zero `WellFounded.fix`) for
maximal speed in `decide +kernel`. -/
def mergeAddP : SparseP → SparseP → SparseP
  | [], q => q
  | (a, c) :: p, q => mergeAddGo a c p (mergeAddP p) q

theorem packedEval_mergeAddGo (a c : ℕ) (p : SparseP) (f : SparseP → SparseP)
    (hf : ∀ q, packedEval (f q) = packedEval p + packedEval q) (q : SparseP) :
    packedEval (mergeAddGo a c p f q) = packedEval ((a, c) :: p) + packedEval q := by
  induction q with
  | nil => simp [mergeAddGo, packedEval]
  | cons y q ihq =>
    rcases y with ⟨b, d⟩
    simp only [mergeAddGo]
    by_cases hab : (a == b) = true
    · have heq : a = b := beq_iff_eq.mp hab
      subst heq
      simp only [hab, ↓reduceIte]
      by_cases hs : (((c + d) % 109) == 0) = true
      · have h0 : ((c + d : ℕ) : k109) = 0 := by
          rw [← ZMod.natCast_mod, beq_iff_eq.mp hs, Nat.cast_zero]
        simp only [hs, ↓reduceIte, hf, packedEval_cons]
        have hadd : monomial (expPacked a) (c : k109) + monomial (expPacked a) (d : k109) = 0 := by
          rw [← map_add, ← Nat.cast_add, h0, map_zero]
        linear_combination -hadd
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, packedEval_cons, hf, ZMod.natCast_mod,
          Nat.cast_add, map_add]
        ring
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [packedEval_cons, hf]; ring
      · simp only [packedEval_cons, ihq]; ring

theorem packedEval_mergeAddP (p q : SparseP) :
    packedEval (mergeAddP p q) = packedEval p + packedEval q := by
  induction p generalizing q with
  | nil => simp [mergeAddP, packedEval]
  | cons x p ihp =>
    rcases x with ⟨a, c⟩
    exact packedEval_mergeAddGo a c p (mergeAddP p) ihp q

def compressAuxP (a c : ℕ) : SparseP → SparseP
  | [] => let r := c % 109; if r == 0 then [] else [(a, r)]
  | (b, d) :: p =>
    if a == b then compressAuxP a (c + d) p
    else
      let r := c % 109
      if r == 0 then compressAuxP b d p else (a, r) :: compressAuxP b d p

def compressP : SparseP → SparseP
  | [] => []
  | (a, c) :: p => compressAuxP a c p

def mergeSortP : ℕ → SparseP → SparseP → SparseP
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, a :: p, b :: q =>
    if a.1 ≤ b.1 then a :: mergeSortP n p (b :: q)
    else b :: mergeSortP n (a :: p) q

def sortP : ℕ → SparseP → SparseP
  | 0, p => p
  | n + 1, p =>
    if p.length ≤ 1 then p else
      mergeSortP p.length (sortP n (p.take (p.length / 2)))
        (sortP n (p.drop (p.length / 2)))

def normP (p : SparseP) : SparseP := compressP (sortP 20 p)

theorem packedEval_compressAuxP (a c : ℕ) (p : SparseP) :
    packedEval (compressAuxP a c p) = monomial (expPacked a) (c : k109) + packedEval p := by
  induction p generalizing a c with
  | nil =>
    simp only [compressAuxP]
    by_cases h0 : (c % 109 == 0) = true
    · have hc : (c : k109) = 0 := by rw [← ZMod.natCast_mod, beq_iff_eq.mp h0, Nat.cast_zero]
      simp [h0, hc, packedEval]
    · simp [h0, packedEval, ZMod.natCast_mod]
  | cons t p ih =>
    rcases t with ⟨b, d⟩
    simp only [compressAuxP]
    by_cases hab : (a == b) = true
    · have heq : a = b := beq_iff_eq.mp hab
      subst heq
      simp only [hab, ↓reduceIte, ih, packedEval_cons, Nat.cast_add, map_add]
      ring
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (c % 109 == 0) = true
      · have hc : (c : k109) = 0 := by rw [← ZMod.natCast_mod, beq_iff_eq.mp h0, Nat.cast_zero]
        simp [h0, hc, ih, packedEval_cons]
      · simp [h0, ih, packedEval_cons, ZMod.natCast_mod]

theorem packedEval_compressP (p : SparseP) : packedEval (compressP p) = packedEval p := by
  cases p with
  | nil => rfl
  | cons t p => exact packedEval_compressAuxP t.1 t.2 p

theorem packedEval_mergeSortP (n : ℕ) (p q : SparseP) :
    packedEval (mergeSortP n p q) = packedEval p + packedEval q := by
  induction n generalizing p q with
  | zero => exact packedEval_append p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeSortP, packedEval]
    | cons a p =>
      cases q with
      | nil => simp [mergeSortP, packedEval]
      | cons b q =>
        rcases a with ⟨a1, a2⟩
        rcases b with ⟨b1, b2⟩
        simp only [mergeSortP]
        split_ifs <;> simp [packedEval_cons, ih, add_assoc, add_left_comm]

theorem packedEval_sortP (n : ℕ) (p : SparseP) : packedEval (sortP n p) = packedEval p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [sortP]
    split_ifs
    · rfl
    · rw [packedEval_mergeSortP, ih, ih, ← packedEval_append, List.take_append_drop]

theorem packedEval_normP (p : SparseP) : packedEval (normP p) = packedEval p := by
  rw [normP, packedEval_compressP, packedEval_sortP]

theorem allPackedLe_mergeAddGo (a c : ℕ) (p : SparseP) (f : SparseP → SparseP) (bound : ℕ)
    (ha : packedLe a bound = true) (hp : allPackedLe p bound = true)
    (hf : ∀ q, allPackedLe q bound = true → allPackedLe (f q) bound = true)
    (q : SparseP) (hq : allPackedLe q bound = true) :
    allPackedLe (mergeAddGo a c p f q) bound = true := by
  induction q with
  | nil =>
    simp only [mergeAddGo, allPackedLe, List.all_cons, Bool.and_eq_true]
    exact ⟨ha, hp⟩
  | cons y q ihq =>
    rcases y with ⟨b, d⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hq
    simp only [mergeAddGo]
    split_ifs
    · exact hf q hq.2
    · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
      exact ⟨ha, hf q hq.2⟩
    · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
      exact ⟨ha, hf ((b, d) :: q) (by simp [allPackedLe, hq.1, hq.2])⟩
    · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
      exact ⟨hq.1, ihq hq.2⟩

theorem allPackedLe_mergeAddP (p q : SparseP) (bound : ℕ)
    (hp : allPackedLe p bound = true) (hq : allPackedLe q bound = true) :
    allPackedLe (mergeAddP p q) bound = true := by
  induction p generalizing q with
  | nil => simpa only [mergeAddP] using hq
  | cons x p ihp =>
    rcases x with ⟨a, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    exact allPackedLe_mergeAddGo a c p (mergeAddP p) bound hp.1 hp.2 (fun r hr ↦ ihp r hp.2 hr) q hq

def packedScale (s : ℕ) (p : SparseP) : SparseP :=
  let s' := s % 109
  if s' == 0 then [] else p.map fun t ↦ (t.1, (s' * t.2) % 109)

def packedNeg (p : SparseP) : SparseP :=
  p.map fun t ↦ (t.1, (109 - t.2 % 109) % 109)

def packedAdd (p q : SparseP) : SparseP :=
  mergeAddP p q

def packedSub (p q : SparseP) : SparseP :=
  packedAdd p (packedNeg q)

def packedMulRaw (p q : SparseP) : SparseP :=
  p.flatMap fun a ↦ q.map fun b ↦ (a.1 + b.1, (a.2 * b.2) % 109)

/-- Divide-and-conquer sorted multiplication with zero sorting overhead. -/
def fastMulAuxP : ℕ → SparseP → SparseP → SparseP
  | 0, p, q => normP (packedMulRaw p q)
  | _ + 1, [], _ => []
  | _ + 1, [(a, c)], q =>
    let c' := c % 109
    if c' == 0 then [] else q.map fun b ↦ (a + b.1, (c' * b.2) % 109)
  | n + 1, p, q =>
    let half := p.length / 2
    mergeAddP (fastMulAuxP n (p.take half) q) (fastMulAuxP n (p.drop half) q)

def packedMul (p q : SparseP) : SparseP :=
  fastMulAuxP 12 p q

private theorem nat_neg_cast109 (n : ℕ) : (((109 - n % 109) % 109 : ℕ) : k109) = -(n : k109) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt n (by decide))), ZMod.natCast_mod]
  have hz : ((109 : ℕ) : k109) = 0 := ZMod.natCast_self 109
  rw [hz, zero_sub]

theorem packedEval_scale (s : ℕ) (p : SparseP) :
    packedEval (packedScale s p) = C (s : k109) * packedEval p := by
  unfold packedScale
  dsimp only
  by_cases h0 : (s % 109 == 0) = true
  · have hs : (s : k109) = 0 := by rw [← ZMod.natCast_mod, beq_iff_eq.mp h0, Nat.cast_zero]
    simp [h0, hs, packedEval]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [packedEval]
    | cons t p ih =>
      rcases t with ⟨m, c⟩
      simp only [List.map_cons, packedEval_cons, ih, mul_add, ZMod.natCast_mod, Nat.cast_mul,
        C_mul_monomial]

theorem packedEval_neg (p : SparseP) : packedEval (packedNeg p) = -packedEval p := by
  induction p with
  | nil => simp [packedNeg, packedEval]
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    change monomial (expPacked m) (((109 - c % 109) % 109 : ℕ) : k109) + packedEval (packedNeg p) = _
    rw [ih, packedEval_cons, nat_neg_cast109, map_neg, neg_add]

theorem packedEval_add (p q : SparseP) : packedEval (packedAdd p q) = packedEval p + packedEval q :=
  packedEval_mergeAddP p q

theorem packedEval_sub (p q : SparseP) : packedEval (packedSub p q) = packedEval p - packedEval q := by
  rw [packedSub, packedEval_add, packedEval_neg, sub_eq_add_neg]

theorem packedEval_mulRaw {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    packedEval (packedMulRaw p q) = packedEval p * packedEval q := by
  induction p with
  | nil => simp [packedMulRaw, packedEval]
  | cons a p ih =>
    rcases a with ⟨a1, a2⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    rw [packedMulRaw, List.flatMap_cons, packedEval_append, packedEval_cons]
    change packedEval (q.map fun b ↦ (a1 + b.1, (a2 * b.2) % 109)) +
      packedEval (packedMulRaw p q) = (monomial (expPacked a1) (a2 : k109) + packedEval p) * packedEval q
    rw [ih hp.2, add_mul]
    congr 1
    have hp1 := hp.1
    clear ih hp
    induction q with
    | nil => simp [packedEval]
    | cons b q ihq =>
      rcases b with ⟨b1, b2⟩
      simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hq
      simp only [List.map_cons, packedEval_cons, mul_add]
      rw [ihq hq.2]
      congr 1
      rw [expPacked_add hsum hp1 hq.1, ZMod.natCast_mod, Nat.cast_mul, monomial_mul_monomial]

theorem allPackedLe_take {p : SparseP} {b n : ℕ} (hp : allPackedLe p b = true) :
    allPackedLe (p.take n) b = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  exact hp t (List.mem_of_mem_take ht)

theorem allPackedLe_drop {p : SparseP} {b n : ℕ} (hp : allPackedLe p b = true) :
    allPackedLe (p.drop n) b = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  exact hp t (List.mem_of_mem_drop ht)

theorem packedEval_fastMulAuxP (n : ℕ) {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    packedEval (fastMulAuxP n p q) = packedEval p * packedEval q := by
  induction n generalizing p with
  | zero =>
    simp only [fastMulAuxP, packedEval_normP]
    exact packedEval_mulRaw hsum hp hq
  | succ n ih =>
    match p with
    | [] => simp [fastMulAuxP, packedEval]
    | [(a, c)] =>
      simp only [allPackedLe, List.all_cons, List.all_nil, Bool.and_true] at hp
      simp only [fastMulAuxP]
      by_cases h0 : (c % 109 == 0) = true
      · have hc : (c : k109) = 0 := by rw [← ZMod.natCast_mod, beq_iff_eq.mp h0, Nat.cast_zero]
        simp [h0, hc, packedEval]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, packedEval_cons, packedEval_nil, add_zero]
        clear ih
        induction q with
        | nil => simp [packedEval]
        | cons b q ihq =>
          rcases b with ⟨b1, b2⟩
          simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hq
          simp only [List.map_cons, packedEval_cons, mul_add]
          rw [ihq hq.2]
          congr 1
          rw [expPacked_add hsum hp hq.1, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
            monomial_mul_monomial]
    | x :: y :: rest =>
      simp only [fastMulAuxP, packedEval_mergeAddP]
      rw [ih (allPackedLe_take hp), ih (allPackedLe_drop hp), ← add_mul,
        ← packedEval_append, List.take_append_drop]

theorem packedEval_mul {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    packedEval (packedMul p q) = packedEval p * packedEval q :=
  packedEval_fastMulAuxP 12 hsum hp hq

/-- Exact partial derivative on packed sparse polynomials (preserves sorted order!). -/
def packedDeriv (v : Fin 6) (p : SparseP) : SparseP :=
  p.filterMap fun t ↦
    let d := getDigit t.1 v
    if d == 0 then none else some (t.1 - packedX v, (t.2 * d) % 109)

theorem packedEval_deriv (v : Fin 6) {p : SparseP} (hp : allPackedLe p 31 = true) :
    packedEval (packedDeriv v p) = pderiv v (packedEval p) := by
  unfold packedDeriv
  induction p with
  | nil => simp [packedEval]
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    have hmlt : m < 1073741824 := (getDigit_of_packedLe hp.1).1
    simp only [List.filterMap_cons, packedEval_cons, map_add]
    rw [← ih hp.2]
    by_cases hd : (getDigit m v == 0) = true
    · have hd0 : expPacked m v = 0 := beq_iff_eq.mp hd
      simp only [hd, ↓reduceIte]
      have hzero : pderiv v (monomial (expPacked m) (c : k109)) = 0 := by
        ext e
        rw [coeff_pderiv, coeff_monomial]
        split_ifs with h
        · have hv := congrArg (fun f : Fin 6 →₀ ℕ ↦ f v) h
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hv
          omega
        · simp
      rw [hzero, zero_add]
    · have hpos : 0 < getDigit m v := Nat.pos_of_ne_zero (fun h ↦ hd (beq_iff_eq.mpr h))
      simp only [hd, Bool.false_eq_true, ↓reduceIte, packedEval_cons]
      congr 1
      ext e
      rw [coeff_pderiv, coeff_monomial, coeff_monomial]
      have hsub := expPacked_sub_X hmlt v hpos
      have hiff : expPacked (m - packedX v) = e ↔ expPacked m = e + Finsupp.single v 1 := by
        constructor
        · intro he; rw [← hsub, he]
        · intro he
          have : expPacked (m - packedX v) + Finsupp.single v 1 = e + Finsupp.single v 1 :=
            hsub.trans he
          exact add_right_cancel this
      by_cases h1 : expPacked (m - packedX v) = e
      · have h2 : expPacked m = e + Finsupp.single v 1 := hiff.mp h1
        rw [ite_eq_left h1, ite_eq_left h2, ZMod.natCast_mod, Nat.cast_mul]
        have hev : getDigit m v = e v + 1 := by
          have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f v) h2
          simp only [expPacked_apply, Finsupp.add_apply, Finsupp.single_eq_same] at this
          exact this
        rw [hev, Nat.cast_add, Nat.cast_one]
      · have h2 : ¬ expPacked m = e + Finsupp.single v 1 := fun h ↦ h1 (hiff.mpr h)
        rw [ite_eq_right h1, ite_eq_right h2, zero_mul]

/-- One step of exact mod-`Q` reduction on packed sparse polynomials (`X0^2 ↦ X3^2 + 107 X1^2 + 2 X4^2`). -/
def reduceQStepP (p : SparseP) : SparseP :=
  p.flatMap fun t ↦
    if 2 ≤ t.1 % 32 then
      [(t.1 - 2 + 65536, t.2 % 109),
       (t.1 - 2 + 64, (107 * t.2) % 109),
       (t.1 - 2 + 2097152, (2 * t.2) % 109)]
    else [(t.1, t.2 % 109)]

def reduceQIterP : ℕ → SparseP → SparseP
  | 0, p => normP p
  | n + 1, p => reduceQIterP n (normP (reduceQStepP p))

theorem reducePolyQ_packedEval_reduceQStepP {p : SparseP} (hp : allPackedLe p 29 = true) :
    reducePolyQ (2 : k109) (packedEval (reduceQStepP p)) =
      reducePolyQ (2 : k109) (packedEval p) := by
  induction p with
  | nil => simp [reduceQStepP, packedEval]
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    rw [reduceQStepP, List.flatMap_cons, packedEval_append]
    change reducePolyQ (2 : k109)
        (packedEval (if 2 ≤ m % 32 then
          [(m - 2 + 65536, c % 109), (m - 2 + 64, (107 * c) % 109), (m - 2 + 2097152, (2 * c) % 109)]
        else [(m, c % 109)]) + packedEval (reduceQStepP p)) =
      reducePolyQ (2 : k109) (monomial (expPacked m) (c : k109) + packedEval p)
    rw [reducePolyQ_add, reducePolyQ_add, ih hp.2]
    congr 1
    by_cases h2 : 2 ≤ m % 32
    · simp only [h2, ↓reduceIte, packedEval_cons, packedEval_nil, add_zero, ZMod.natCast_mod,
        Nat.cast_mul]
      obtain ⟨hmlt, hmd⟩ := getDigit_of_packedLe hp.1
      have h0 := hmd 0; have h1 := hmd 1; have h2' := hmd 2
      have h3 := hmd 3; have h4 := hmd 4; have h5 := hmd 5
      have hde := packed_decompose hmlt
      have h0ge : 2 ≤ getDigit m 0 := h2
      have h29lt : 29 < 32 := by decide
      have hd_sub := digit_base32 (a0 := getDigit m 0 - 2) (a1 := getDigit m 1)
        (a2 := getDigit m 2) (a3 := getDigit m 3) (a4 := getDigit m 4) (a5 := getDigit m 5)
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) h0) h29lt)
        (Nat.lt_of_le_of_lt h1 h29lt) (Nat.lt_of_le_of_lt h2' h29lt)
        (Nat.lt_of_le_of_lt h3 h29lt) (Nat.lt_of_le_of_lt h4 h29lt)
        (Nat.lt_of_le_of_lt h5 h29lt)
      have hm_sub : m - 2 = (getDigit m 0 - 2) + 32 * (getDigit m 1 + 32 * (getDigit m 2 +
          32 * (getDigit m 3 + 32 * (getDigit m 4 + 32 * getDigit m 5)))) := by
        conv_lhs => rw [hde]
        exact Nat.sub_add_comm h0ge
      rw [← hm_sub] at hd_sub
      have hm_sub_le : packedLe (m - 2) 29 = true := by
        simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq]
        have g0 : (m - 2) % 32 = getDigit m 0 - 2 := hd_sub.2.1
        have g1 : ((m - 2) / 32) % 32 = getDigit m 1 := hd_sub.2.2.1
        have g2 : ((m - 2) / 1024) % 32 = getDigit m 2 := hd_sub.2.2.2.1
        have g3 : ((m - 2) / 32768) % 32 = getDigit m 3 := hd_sub.2.2.2.2.1
        have g4 : ((m - 2) / 1048576) % 32 = getDigit m 4 := hd_sub.2.2.2.2.2.1
        have g5 : ((m - 2) / 33554432) % 32 = getDigit m 5 := hd_sub.2.2.2.2.2.2
        rw [g0, g1, g2, g3, g4, g5]
        exact ⟨⟨⟨⟨⟨⟨hd_sub.1, Nat.le_trans (Nat.sub_le _ _) h0⟩, h1⟩, h2'⟩, h3⟩, h4⟩, h5⟩
      have hm_ge2 : 2 ≤ m :=
        calc 2 ≤ getDigit m 0 := h0ge
          _ ≤ getDigit m 0 + 32 * (getDigit m 1 + 32 * (getDigit m 2 +
                32 * (getDigit m 3 + 32 * (getDigit m 4 + 32 * getDigit m 5)))) :=
            Nat.le_add_right _ _
          _ = m := hde.symm
      let e0 : Fin 6 →₀ ℕ := expPacked (m - 2)
      have hm_eq : expPacked m = e0 + Finsupp.single 0 2 := by
        have hadd := expPacked_add (a := m - 2) (b := 2) (ba := 29) (bb := 2)
          (by decide) hm_sub_le (by decide)
        have h2e : expPacked 2 = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
        rw [Nat.sub_add_cancel hm_ge2] at hadd
        rw [hadd, h2e]
      have h3_eq : expPacked (m - 2 + 65536) = e0 + Finsupp.single 3 2 := by
        have hadd := expPacked_add (a := m - 2) (b := 65536) (ba := 29) (bb := 2)
          (by decide) hm_sub_le (by decide)
        have h3e : expPacked 65536 = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
        rw [hadd, h3e]
      have h1_eq : expPacked (m - 2 + 64) = e0 + Finsupp.single 1 2 := by
        have hadd := expPacked_add (a := m - 2) (b := 64) (ba := 29) (bb := 2)
          (by decide) hm_sub_le (by decide)
        have h1e : expPacked 64 = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
        rw [hadd, h1e]
      have h4_eq : expPacked (m - 2 + 2097152) = e0 + Finsupp.single 4 2 := by
        have hadd := expPacked_add (a := m - 2) (b := 2097152) (ba := 29) (bb := 2)
          (by decide) hm_sub_le (by decide)
        have h4e : expPacked 2097152 = Finsupp.single 4 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
        rw [hadd, h4e]
      rw [hm_eq, h3_eq, h1_eq, h4_eq]
      have hdiff : monomial (e0 + Finsupp.single 0 2) (c : k109) -
          (monomial (e0 + Finsupp.single 3 2) (c : k109) +
            monomial (e0 + Finsupp.single 1 2) ((107 : k109) * (c : k109)) +
            monomial (e0 + Finsupp.single 4 2) ((2 : k109) * (c : k109))) =
          monomial e0 (c : k109) * qMap (2 : k109) := by
        have h107 : (107 : k109) = -(2 : k109) := by decide
        rw [h107]
        unfold qMap d0 d1
        have hs0 : monomial (e0 + Finsupp.single 0 2) (c : k109) = monomial e0 (c : k109) * X 0 ^ 2 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
        have hs3 : monomial (e0 + Finsupp.single 3 2) (c : k109) = monomial e0 (c : k109) * X 3 ^ 2 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
        have hs1 : monomial (e0 + Finsupp.single 1 2) (-(2 : k109) * (c : k109)) =
            -(C (2 : k109)) * (monomial e0 (c : k109) * X 1 ^ 2) := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← C_mul_monomial, map_neg, neg_mul]
        have hs4 : monomial (e0 + Finsupp.single 4 2) ((2 : k109) * (c : k109)) =
            C (2 : k109) * (monomial e0 (c : k109) * X 4 ^ 2) := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← C_mul_monomial]
        rw [hs0, hs3, hs1, hs4]
        ring
      have hsub0 : reducePolyQ (2 : k109) (monomial e0 (c : k109) * qMap (2 : k109)) = 0 := by
        rw [reducePolyQ_mul_eq]
        have hq0 : reducePolyQ (2 : k109) (qMap (2 : k109)) = 0 := by
          have hq : qMap (2 : k109) = X 0 ^ 2 - quadRepQ (2 : k109) := (X0_sq_sub_quadRepQ 2).symm
          rw [hq, reducePolyQ_sub, X_pow_eq_monomial, reducePolyQ_monomial, map_one, one_mul,
            reducePolyQ_of_deg0_le_one 2 (quadRepQ 2) (fun e he ↦
              Nat.le_trans (Nat.le_of_eq (quadRepQ_deg0_eq_zero 2 e
                (MvPolynomial.mem_support_iff.mp he))) (Nat.zero_le 1))]
          unfold reduceMonQ
          simp
        rw [hq0, mul_zero]
        simp [reducePolyQ]
      have hres := congrArg (reducePolyQ (2 : k109)) hdiff
      rw [reducePolyQ_sub, hsub0, sub_eq_zero] at hres
      simpa only [add_assoc, Nat.cast_ofNat] using hres.symm
    · simp [h2, packedEval_cons, packedEval_nil, ZMod.natCast_mod]

/-- Sorted mod-`Q` reduction step: splits `e0 < 2` vs `e0 ≥ 2` and merges 4 shifted sorted lists
with zero sorting! -/
def reduceQStepSorted (p : SparseP) : SparseP :=
  let keep := p.filter fun t ↦ decide (t.1 % 32 < 2)
  let big := p.filter fun t ↦ decide (2 ≤ t.1 % 32)
  let t3 := big.map fun t ↦ (t.1 - 2 + 65536, t.2 % 109)
  let t1 := big.map fun t ↦ (t.1 - 2 + 64, (107 * t.2) % 109)
  let t4 := big.map fun t ↦ (t.1 - 2 + 2097152, (2 * t.2) % 109)
  mergeAddP (mergeAddP keep t3) (mergeAddP t1 t4)

theorem reducePolyQ_packedEval_reduceQStepSorted {p : SparseP} (hp : allPackedLe p 29 = true) :
    reducePolyQ (2 : k109) (packedEval (reduceQStepSorted p)) =
      reducePolyQ (2 : k109) (packedEval p) := by
  rw [← reducePolyQ_packedEval_reduceQStepP hp]
  congr 1
  clear hp
  unfold reduceQStepSorted
  simp only [packedEval_mergeAddP]
  induction p with
  | nil => simp [reduceQStepP, packedEval]
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    rw [reduceQStepP, List.flatMap_cons, packedEval_append]
    change packedEval (List.filter (fun t ↦ decide (t.1 % 32 < 2)) ((m, c) :: p)) +
      packedEval ((List.filter (fun t ↦ decide (2 ≤ t.1 % 32)) ((m, c) :: p)).map
        fun t ↦ (t.1 - 2 + 65536, t.2 % 109)) +
      (packedEval ((List.filter (fun t ↦ decide (2 ≤ t.1 % 32)) ((m, c) :: p)).map
        fun t ↦ (t.1 - 2 + 64, (107 * t.2) % 109)) +
       packedEval ((List.filter (fun t ↦ decide (2 ≤ t.1 % 32)) ((m, c) :: p)).map
        fun t ↦ (t.1 - 2 + 2097152, (2 * t.2) % 109))) =
      packedEval (if 2 ≤ m % 32 then
        [(m - 2 + 65536, c % 109), (m - 2 + 64, (107 * c) % 109), (m - 2 + 2097152, (2 * c) % 109)]
      else [(m, c % 109)]) + packedEval (reduceQStepP p)
    by_cases h2 : 2 ≤ m % 32
    · have hlt : ¬ m % 32 < 2 := by omega
      simp only [List.filter_cons, h2, hlt, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, packedEval_cons, packedEval_nil, add_zero]
      linear_combination ih
    · have hlt : m % 32 < 2 := by omega
      simp only [List.filter_cons, h2, hlt, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, packedEval_cons, packedEval_nil, add_zero, ZMod.natCast_mod]
      linear_combination ih

theorem allPackedLe_mulRaw {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    allPackedLe (packedMulRaw p q) (bp + bq) = true := by
  rw [allPackedLe, List.all_eq_true] at hp hq ⊢
  intro t ht
  rw [packedMulRaw, List.mem_flatMap] at ht
  rcases ht with ⟨a, ha, ht⟩
  rw [List.mem_map] at ht
  rcases ht with ⟨b, hb, rfl⟩
  exact packedLe_add hsum (hp a ha) (hq b hb)

theorem allPackedLe_mono {p : SparseP} {b1 b2 : ℕ} (hle : b1 ≤ b2)
    (hp : allPackedLe p b1 = true) : allPackedLe p b2 = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  obtain ⟨hlt, hd⟩ := getDigit_of_packedLe (hp t ht)
  simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hlt, Nat.le_trans (hd 0) hle⟩, Nat.le_trans (hd 1) hle⟩,
    Nat.le_trans (hd 2) hle⟩, Nat.le_trans (hd 3) hle⟩, Nat.le_trans (hd 4) hle⟩,
    Nat.le_trans (hd 5) hle⟩

/-- Single-pass mod-`Q` reduction step using accumulators (traverses `p` once, zero kernel duplication). -/
def reduceQSplitAcc : SparseP → SparseP → SparseP → SparseP → SparseP → SparseP
  | [], keep, t3, t1, t4 =>
    mergeAddP (mergeAddP keep.reverse t3.reverse) (mergeAddP t1.reverse t4.reverse)
  | (m, c) :: rest, keep, t3, t1, t4 =>
    if Nat.ble 2 (m % 32) then
      reduceQSplitAcc rest keep
        ((m - 2 + 65536, c % 109) :: t3)
        ((m - 2 + 64, (107 * c) % 109) :: t1)
        ((m - 2 + 2097152, (2 * c) % 109) :: t4)
    else
      reduceQSplitAcc rest ((m, c % 109) :: keep) t3 t1 t4

def reduceQStepFast (p : SparseP) : SparseP :=
  reduceQSplitAcc p [] [] [] []

private theorem packedEval_reverse (p : SparseP) : packedEval p.reverse = packedEval p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.reverse_cons, packedEval_append, ih, packedEval_cons, packedEval_cons,
      packedEval_nil, add_zero, add_comm]

private theorem allPackedLe_reverse {p : SparseP} {b : ℕ} (hp : allPackedLe p b = true) :
    allPackedLe p.reverse b = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  exact hp t (List.mem_reverse.mp ht)

private theorem packedEval_reduceQSplitAcc (p keep t3 t1 t4 : SparseP) :
    packedEval (reduceQSplitAcc p keep t3 t1 t4) =
      packedEval keep + packedEval t3 + packedEval t1 + packedEval t4 +
        packedEval (reduceQStepP p) := by
  induction p generalizing keep t3 t1 t4 with
  | nil =>
    simp only [reduceQSplitAcc, packedEval_mergeAddP, packedEval_reverse, reduceQStepP,
      List.flatMap_nil, packedEval_nil, add_zero]
    ring
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    rw [reduceQSplitAcc, reduceQStepP, List.flatMap_cons, packedEval_append]
    change packedEval _ = _ + (_ + packedEval (reduceQStepP p))
    by_cases h2 : 2 ≤ m % 32
    · have hb : Nat.ble 2 (m % 32) = true := Nat.ble_eq.mpr h2
      simp only [hb, h2, ↓reduceIte, ih, packedEval_cons, packedEval_nil, add_zero]
      ring
    · have hb : Nat.ble 2 (m % 32) = false := by
        cases h : Nat.ble 2 (m % 32)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h2
      simp only [hb, Bool.false_eq_true, h2, ↓reduceIte, ih, packedEval_cons, packedEval_nil,
        add_zero]
      ring

theorem reducePolyQ_packedEval_reduceQStepFast {p : SparseP} (hp : allPackedLe p 29 = true) :
    reducePolyQ (2 : k109) (packedEval (reduceQStepFast p)) =
      reducePolyQ (2 : k109) (packedEval p) := by
  rw [reduceQStepFast, packedEval_reduceQSplitAcc]
  simp only [packedEval_nil, zero_add]
  exact reducePolyQ_packedEval_reduceQStepP hp

end SeedPolynomialArithmetic

section SeedSparseReduction

open QcrPfaffianSeed QcrPfaffianFamily

private theorem packedLe_sub2 {m b : ℕ} (hb : b ≤ 29) (hm : packedLe m b = true)
    (h2 : 2 ≤ m % 32) : packedLe (m - 2) b = true := by
  obtain ⟨hmlt, hmd⟩ := getDigit_of_packedLe hm
  have h0 := hmd 0; have h1 := hmd 1; have h2' := hmd 2
  have h3 := hmd 3; have h4 := hmd 4; have h5 := hmd 5
  have hde := packed_decompose hmlt
  have h0ge : 2 ≤ getDigit m 0 := h2
  have hblt : b < 32 := Nat.lt_of_le_of_lt hb (by decide)
  have hd_sub := digit_base32 (a0 := getDigit m 0 - 2) (a1 := getDigit m 1)
    (a2 := getDigit m 2) (a3 := getDigit m 3) (a4 := getDigit m 4) (a5 := getDigit m 5)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) h0) hblt)
    (Nat.lt_of_le_of_lt h1 hblt) (Nat.lt_of_le_of_lt h2' hblt)
    (Nat.lt_of_le_of_lt h3 hblt) (Nat.lt_of_le_of_lt h4 hblt)
    (Nat.lt_of_le_of_lt h5 hblt)
  have hm_sub : m - 2 = (getDigit m 0 - 2) + 32 * (getDigit m 1 + 32 * (getDigit m 2 +
      32 * (getDigit m 3 + 32 * (getDigit m 4 + 32 * getDigit m 5)))) := by
    conv_lhs => rw [hde]
    exact Nat.sub_add_comm h0ge
  rw [← hm_sub] at hd_sub
  simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq]
  have g0 : (m - 2) % 32 = getDigit m 0 - 2 := hd_sub.2.1
  have g1 : ((m - 2) / 32) % 32 = getDigit m 1 := hd_sub.2.2.1
  have g2 : ((m - 2) / 1024) % 32 = getDigit m 2 := hd_sub.2.2.2.1
  have g3 : ((m - 2) / 32768) % 32 = getDigit m 3 := hd_sub.2.2.2.2.1
  have g4 : ((m - 2) / 1048576) % 32 = getDigit m 4 := hd_sub.2.2.2.2.2.1
  have g5 : ((m - 2) / 33554432) % 32 = getDigit m 5 := hd_sub.2.2.2.2.2.2
  rw [g0, g1, g2, g3, g4, g5]
  exact ⟨⟨⟨⟨⟨⟨hd_sub.1, Nat.le_trans (Nat.sub_le _ _) h0⟩, h1⟩, h2'⟩, h3⟩, h4⟩, h5⟩

private theorem allPackedLe_reduceQSplitAcc {p keep t3 t1 t4 : SparseP} {b : ℕ} (hb : b ≤ 29)
    (hp : allPackedLe p b = true)
    (hk : allPackedLe keep (b + 2) = true) (h3 : allPackedLe t3 (b + 2) = true)
    (h1 : allPackedLe t1 (b + 2) = true) (h4 : allPackedLe t4 (b + 2) = true) :
    allPackedLe (reduceQSplitAcc p keep t3 t1 t4) (b + 2) = true := by
  induction p generalizing keep t3 t1 t4 with
  | nil =>
    exact allPackedLe_mergeAddP _ _ _
      (allPackedLe_mergeAddP _ _ _ (allPackedLe_reverse hk) (allPackedLe_reverse h3))
      (allPackedLe_mergeAddP _ _ _ (allPackedLe_reverse h1) (allPackedLe_reverse h4))
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    rw [reduceQSplitAcc]
    by_cases h2 : 2 ≤ m % 32
    · have hble : Nat.ble 2 (m % 32) = true := Nat.ble_eq.mpr h2
      simp only [hble, ↓reduceIte]
      have hsub := packedLe_sub2 hb hp.1 h2
      have hle3 : packedLe (m - 2 + 65536) (b + 2) = true :=
        packedLe_add (by omega) hsub (by decide)
      have hle1 : packedLe (m - 2 + 64) (b + 2) = true :=
        packedLe_add (by omega) hsub (by decide)
      have hle4 : packedLe (m - 2 + 2097152) (b + 2) = true :=
        packedLe_add (by omega) hsub (by decide)
      exact ih hp.2 hk
        (by simp only [allPackedLe, List.all_cons, Bool.and_eq_true]; exact ⟨hle3, h3⟩)
        (by simp only [allPackedLe, List.all_cons, Bool.and_eq_true]; exact ⟨hle1, h1⟩)
        (by simp only [allPackedLe, List.all_cons, Bool.and_eq_true]; exact ⟨hle4, h4⟩)
    · have hble : Nat.ble 2 (m % 32) = false := by
        cases h : Nat.ble 2 (m % 32)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) h2
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      have hle0 : packedLe m (b + 2) = true := by
        have h' := allPackedLe_mono (p := [(m, c)]) (b1 := b) (b2 := b + 2) (by omega)
          (by simp [allPackedLe, hp.1])
        simpa [allPackedLe] using h'
      exact ih hp.2
        (by simp only [allPackedLe, List.all_cons, Bool.and_eq_true]; exact ⟨hle0, hk⟩) h3 h1 h4

theorem allPackedLe_reduceQStepFast {p : SparseP} {b : ℕ} (hb : b ≤ 29)
    (hp : allPackedLe p b = true) : allPackedLe (reduceQStepFast p) (b + 2) = true :=
  allPackedLe_reduceQSplitAcc hb hp rfl rfl rfl rfl

/-- Fast mod-`Q` iteration with ZERO runtime `allPackedLe` checks! -/
def reduceQIterFast : ℕ → SparseP → SparseP
  | 0, p => p
  | n + 1, p => reduceQIterFast n (reduceQStepFast p)

theorem reducePolyQ_reduceQIterFast (n : ℕ) {p : SparseP} {b : ℕ} (hbn : b + 2 * n ≤ 31)
    (hp : allPackedLe p b = true) :
    reducePolyQ (2 : k109) (packedEval (reduceQIterFast n p)) =
      reducePolyQ (2 : k109) (packedEval p) := by
  induction n generalizing p b with
  | zero => rfl
  | succ n ih =>
    simp only [reduceQIterFast]
    have hb29 : b ≤ 29 := by omega
    rw [ih (b := b + 2) (by omega) (allPackedLe_reduceQStepFast hb29 hp),
      reducePolyQ_packedEval_reduceQStepFast (allPackedLe_mono hb29 hp)]

/-- Check that every coefficient is divisible by 109. -/
def checkZeroP (p : SparseP) : Bool := p.all fun t ↦ t.2 % 109 == 0

theorem packedEval_eq_zero_of_checkZeroP {p : SparseP} (h : checkZeroP p = true) :
    packedEval p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [checkZeroP, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hc : (t.2 : k109) = 0 := by rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
    rw [packedEval_cons, hc, map_zero, zero_add]
    exact ih h.2

/-- The two row triples of Pfaffians used in the six paired-sign-invariant `4 × 4` Jacobian minors. -/
def j4EvenRows : Fin 2 → Fin 3 → Fin 5 :=
  ![![2, 3, 4], ![1, 3, 4]]

/-- The three paired-sign-invariant 4-column subsets (dropping `(0,3)`, `(1,4)`, `(2,5)`). -/
def j4EvenCols : Fin 3 → Fin 4 → Fin 6 :=
  ![![1, 2, 4, 5], ![0, 2, 3, 5], ![0, 1, 3, 4]]

/-- The 4 polynomials entering the `r`-th Jacobian block (`3` Pfaffians and the quadric `Q`). -/
def familyJ4Block {R : Type*} [CommRing R] (t : Fin 42 → R) (r : Fin 2) :
    Fin 4 → MvPolynomial (Fin 6) R :=
  ![familyPf t (j4EvenRows r 0), familyPf t (j4EvenRows r 1),
    familyPf t (j4EvenRows r 2), familyQ t]

/-- The 6 paired-sign-invariant `4 × 4` Jacobian minors of `(pf, Q)`. -/
def familyJ4Even {R : Type*} [CommRing R] (t : Fin 42 → R) (idx : Fin 6) :
    MvPolynomial (Fin 6) R :=
  let r : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  (Matrix.of fun i j : Fin 4 ↦ pderiv (j4EvenCols c j) (familyJ4Block t r i)).det

/-- The 11 smoothness generators: 5 quartic Pfaffians followed by 6 degree-10 `4 × 4` minors. -/
def familySmoothGen {R : Type*} [CommRing R] (t : Fin 42 → R) (gi : Fin 11) :
    MvPolynomial (Fin 6) R :=
  if h : gi.val < 5 then familyPf t ⟨gi.val, h⟩
  else familyJ4Even t ⟨gi.val - 5, by omega⟩

theorem map_familyB {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin 42 → R)
    (i j : Fin 5) :
    MvPolynomial.map f (familyB t i j) = familyB (fun k ↦ f (t k)) i j := by
  exact congrFun (congrFun (QcrCurveIncidence.map_familyB f t) i) j

theorem map_familyPf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin 42 → R)
    (i : Fin 5) :
    MvPolynomial.map f (familyPf t i) = familyPf (fun k ↦ f (t k)) i := by
  fin_cases i <;>
    simp [familyPf, pf5, map_familyB]

theorem map_familyQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin 42 → R) :
    MvPolynomial.map f (familyQ t) = familyQ (fun k ↦ f (t k)) := by
  simp [familyQ, qMap, d0, d1]

theorem map_familyJ4Even {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin 42 → R)
    (idx : Fin 6) :
    MvPolynomial.map f (familyJ4Even t idx) = familyJ4Even (fun k ↦ f (t k)) idx := by
  unfold familyJ4Even
  dsimp only
  rw [RingHom.map_det (MvPolynomial.map f)]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  change MvPolynomial.map f (pderiv _ (familyJ4Block t _ i)) = _
  rw [map_pderiv6]
  simp only [Matrix.of_apply]
  congr 1
  fin_cases i
  · exact map_familyPf f t _
  · exact map_familyPf f t _
  · exact map_familyPf f t _
  · exact map_familyQ f t

theorem map_familySmoothGen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 42 → R) (gi : Fin 11) :
    MvPolynomial.map f (familySmoothGen t gi) = familySmoothGen (fun k ↦ f (t k)) gi := by
  unfold familySmoothGen
  split_ifs with h
  · exact map_familyPf f t _
  · exact map_familyJ4Even f t _

/-- Integer-to-`ℕ` reduction modulo 109. -/
def mod109 (z : ℤ) : ℕ := (z % 109).toNat

theorem mod109_cast (z : ℤ) : ((mod109 z : ℕ) : k109) = (z : k109) := by
  unfold mod109
  have hnn : 0 ≤ z % 109 := Int.emod_nonneg z (by decide)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  exact ZMod.intCast_mod z 109

/-- Executable packed-polynomial construction of the 11 smoothness generators at `tinySeedZ` mod 109. -/
def seedZPacked : Fin 4 → SparseP :=
  ![[(2, 1), (65536, 1)], [(64, 1), (2097152, 1)], [(2048, 1)], [(67108864, 1)]]

def seedPPacked : Fin 3 → SparseP :=
  ![[(32769, 1)], [(1048608, 1)], [(33555456, 1)]]

def seedQPacked : SparseP :=
  [(2, 1), (64, 2), (65536, 108), (2097152, 107)]

def seedPolyNPacked (i j : Fin 3) : SparseP :=
  packedAdd (packedAdd
    (packedScale (mod109 (paramN tinySeedZ 0 i j)) (seedZPacked 0))
    (packedScale (mod109 (paramN tinySeedZ 1 i j)) (seedZPacked 1)))
    (packedAdd
      (packedScale (mod109 (paramN tinySeedZ 2 i j)) (seedZPacked 2))
      (packedScale (mod109 (paramN tinySeedZ 3 i j)) (seedZPacked 3)))

def seedMPacked (a b : Fin 6) : SparseP :=
  match a.val, b.val with
  | 0, 1 => seedPPacked 2
  | 0, 2 => packedNeg (seedPPacked 1)
  | 1, 0 => packedNeg (seedPPacked 2)
  | 1, 2 => seedPPacked 0
  | 2, 0 => seedPPacked 1
  | 2, 1 => packedNeg (seedPPacked 0)
  | 3, 4 => packedNeg (seedPPacked 2)
  | 3, 5 => seedPPacked 1
  | 4, 3 => seedPPacked 2
  | 4, 5 => packedNeg (seedPPacked 0)
  | 5, 3 => packedNeg (seedPPacked 1)
  | 5, 4 => seedPPacked 0
  | _, _ =>
    if h1 : a.val < 3 ∧ 3 ≤ b.val then
      seedPolyNPacked ⟨a.val, h1.1⟩ ⟨b.val - 3, by have := b.isLt; omega⟩
    else if h2 : 3 ≤ a.val ∧ b.val < 3 then
      packedNeg (seedPolyNPacked ⟨b.val, h2.2⟩ ⟨a.val - 3, by have := a.isLt; omega⟩)
    else []

-- Preserve the original proof dictionary in the exported equation types.
section
set_option linter.auxLemma false in
attribute [local instance 2000] MonomialModQ._proof_1

def seedBPacked (i j : Fin 5) : SparseP :=
  packedAdd (packedAdd
    (seedMPacked i.castSucc j.castSucc)
    (packedScale (mod109 (seedC_row j)) (seedMPacked i.castSucc 5)))
    (packedScale (mod109 (seedC_row i)) (seedMPacked 5 j.castSucc))

end

def seedPf4Packed (a b c d : Fin 5) : SparseP :=
  packedAdd (packedSub
    (packedMul (seedBPacked a b) (seedBPacked c d))
    (packedMul (seedBPacked a c) (seedBPacked b d)))
    (packedMul (seedBPacked a d) (seedBPacked b c))

def seedPfPacked : Fin 5 → SparseP
  | ⟨0, _⟩ => seedPf4Packed 1 2 3 4
  | ⟨1, _⟩ => packedNeg (seedPf4Packed 0 2 3 4)
  | ⟨2, _⟩ => seedPf4Packed 0 1 3 4
  | ⟨3, _⟩ => packedNeg (seedPf4Packed 0 1 2 4)
  | ⟨4, _⟩ => seedPf4Packed 0 1 2 3

/-- Single-pass tree multiplication: traverses `p` ONCE (linear!) and maps over `q`.
Putting a computed polynomial on the LEFT and a literal/small polynomial on the RIGHT avoids all
call-by-name duplication in the Lean kernel! -/
private def mulTerms (q : SparseP) : SparseP → List SparseP
  | [] => []
  | (a, c) :: rest =>
    let c' := c % 109
    if c' == 0 then mulTerms q rest
    else (q.map fun b ↦ (a + b.1, (c' * b.2) % 109)) :: mulTerms q rest

private def mergePairLayer : List SparseP → List SparseP
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAddP x y :: mergePairLayer rest

private def mergeTree : ℕ → List SparseP → SparseP
  | 0, ls => ls.foldl mergeAddP []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | n + 1, ls => mergeTree n (mergePairLayer ls)

private def packedMulLinear (p q : SparseP) : SparseP :=
  mergeTree 10 (mulTerms q p)

private theorem packedEval_mergePairLayer (ls : List SparseP) :
    ((mergePairLayer ls).map packedEval).sum = (ls.map packedEval).sum := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [mergePairLayer, List.map_cons, List.sum_cons, packedEval_mergeAddP,
      packedEval_mergePairLayer rest, add_assoc]

private theorem allPackedLe_mergePairLayer (ls : List SparseP) (b : ℕ)
    (hls : ls.all (fun p ↦ allPackedLe p b) = true) :
    (mergePairLayer ls).all (fun p ↦ allPackedLe p b) = true := by
  match ls with
  | [] => rfl
  | [x] => exact hls
  | x :: y :: rest =>
    simp only [List.all_cons, Bool.and_eq_true] at hls
    simp only [mergePairLayer, List.all_cons, Bool.and_eq_true]
    exact ⟨allPackedLe_mergeAddP x y b hls.1 hls.2.1, allPackedLe_mergePairLayer rest b hls.2.2⟩

private theorem packedEval_foldl_mergeAddP (ls : List SparseP) (init : SparseP) :
    packedEval (ls.foldl mergeAddP init) = packedEval init + (ls.map packedEval).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, packedEval_mergeAddP, add_assoc]

private theorem allPackedLe_foldl_mergeAddP (ls : List SparseP) (init : SparseP) (b : ℕ)
    (hinit : allPackedLe init b = true) (hls : ls.all (fun p ↦ allPackedLe p b) = true) :
    allPackedLe (ls.foldl mergeAddP init) b = true := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hls
    exact ih (mergeAddP init x) (allPackedLe_mergeAddP init x b hinit hls.1) hls.2

private theorem packedEval_mergeTree (n : ℕ) (ls : List SparseP) :
    packedEval (mergeTree n ls) = (ls.map packedEval).sum := by
  induction n generalizing ls with
  | zero =>
    simp only [mergeTree, packedEval_foldl_mergeAddP, packedEval_nil, zero_add]
  | succ n ih =>
    match ls with
    | [] => simp [mergeTree, packedEval]
    | [x] => simp [mergeTree]
    | x :: y :: rest =>
      simp only [mergeTree, ih, packedEval_mergePairLayer]

private theorem allPackedLe_mergeTree (n : ℕ) (ls : List SparseP) (b : ℕ)
    (hls : ls.all (fun p ↦ allPackedLe p b) = true) :
    allPackedLe (mergeTree n ls) b = true := by
  induction n generalizing ls with
  | zero => exact allPackedLe_foldl_mergeAddP ls [] b rfl hls
  | succ n ih =>
    match ls with
    | [] => rfl
    | [x] =>
      simp only [mergeTree]
      simpa only [List.all_cons, List.all_nil, Bool.and_true] using hls
    | x :: y :: rest => exact ih _ (allPackedLe_mergePairLayer _ b hls)

private theorem packedEval_shiftScale {m c : ℕ} {g : SparseP} {bm bg : ℕ} (hsum : bm + bg < 32)
    (hm : packedLe m bm = true) (hg : allPackedLe g bg = true) :
    packedEval (g.map fun b ↦ (m + b.1, (c % 109 * b.2) % 109)) =
      monomial (expPacked m) (c : k109) * packedEval g := by
  induction g with
  | nil => simp [packedEval]
  | cons t g ih =>
    rcases t with ⟨b1, b2⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hg
    simp only [List.map_cons, packedEval_cons, mul_add, ih hg.2]
    congr 1
    rw [expPacked_add hsum hm hg.1, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      monomial_mul_monomial]

private theorem packedEval_mulTerms (q p : SparseP) {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    ((mulTerms q p).map packedEval).sum = packedEval p * packedEval q := by
  induction p with
  | nil => simp [mulTerms, packedEval]
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    simp only [mulTerms]
    by_cases h0 : (c % 109 == 0) = true
    · have hc : (c : k109) = 0 := by rw [← ZMod.natCast_mod, beq_iff_eq.mp h0, Nat.cast_zero]
      simp [h0, ih hp.2, packedEval_cons, hc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        packedEval_cons, add_mul, ih hp.2, packedEval_shiftScale hsum hp.1 hq]

private theorem allPackedLe_mulTerms (q p : SparseP) {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    (mulTerms q p).all (fun r ↦ allPackedLe r (bp + bq)) = true := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    simp only [mulTerms]
    split_ifs
    · exact ih hp.2
    · simp only [List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih hp.2⟩
      rw [allPackedLe, List.all_eq_true] at hq ⊢
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨b, hb, rfl⟩
      exact packedLe_add hsum hp.1 (hq b hb)

private theorem packedEval_mulLinear {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    packedEval (packedMulLinear p q) = packedEval p * packedEval q := by
  rw [packedMulLinear, packedEval_mergeTree, packedEval_mulTerms q p hsum hp hq]

private theorem allPackedLe_mulLinear {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    allPackedLe (packedMulLinear p q) (bp + bq) = true :=
  allPackedLe_mergeTree 10 _ _ (allPackedLe_mulTerms q p hsum hp hq)

def det3Packed (a00 a01 a02 a10 a11 a12 a20 a21 a22 : SparseP) : SparseP :=
  packedAdd (packedSub
    (packedMulLinear (packedSub (packedMulLinear a11 a22) (packedMulLinear a12 a21)) a00)
    (packedMulLinear (packedSub (packedMulLinear a10 a22) (packedMulLinear a12 a20)) a01))
    (packedMulLinear (packedSub (packedMulLinear a10 a21) (packedMulLinear a11 a20)) a02)

/-- Cofactor expansion along row 3 (`∇Q`, each entry has only 1 monomial!).
Computed `3 × 3` minors are placed on the LEFT of `packedMulLinear` so they are traversed ONCE! -/
def det4Packed (M : Fin 4 → Fin 4 → SparseP) : SparseP :=
  packedAdd (packedSub (packedAdd
    (packedNeg (packedMulLinear (det3Packed (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3)) (M 3 0)))
    (packedMulLinear (det3Packed (M 0 0) (M 0 2) (M 0 3) (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3)) (M 3 1)))
    (packedMulLinear (det3Packed (M 0 0) (M 0 1) (M 0 3) (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3)) (M 3 2)))
    (packedMulLinear (det3Packed (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)) (M 3 3))

def seedJ4BlockPacked (r : Fin 2) : Fin 4 → SparseP
  | ⟨0, _⟩ => seedPfPacked (j4EvenRows r 0)
  | ⟨1, _⟩ => seedPfPacked (j4EvenRows r 1)
  | ⟨2, _⟩ => seedPfPacked (j4EvenRows r 2)
  | ⟨3, _⟩ => seedQPacked

def seedJ4Packed (idx : Fin 6) : SparseP :=
  let r : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let f0 := seedJ4BlockPacked r 0
  let f1 := seedJ4BlockPacked r 1
  let f2 := seedJ4BlockPacked r 2
  let f3 := seedJ4BlockPacked r 3
  let row : Fin 4 → SparseP := ![f0, f1, f2, f3]
  det4Packed fun i j ↦ packedDeriv (j4EvenCols c j) (row i)

def seedGenPacked (gi : Fin 11) : SparseP :=
  if h : gi.val < 5 then seedPfPacked ⟨gi.val, h⟩
  else seedJ4Packed ⟨gi.val - 5, by omega⟩

/-- The seed parameters cast into `𝔽₁₀₉`. -/
def tinySeed109 : Fin 42 → k109 := fun j ↦ (tinySeedZ j : k109)

private theorem packedEval_seedZ (k : Fin 4) :
    packedEval (seedZPacked k) = (z k : MvPolynomial (Fin 6) k109) := by
  have e0 : expPacked 2 = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e1 : expPacked 64 = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e2 : expPacked 2048 = Finsupp.single 2 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e3 : expPacked 65536 = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e4 : expPacked 2097152 = Finsupp.single 4 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e5 : expPacked 67108864 = Finsupp.single 5 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  fin_cases k <;>
    simp [seedZPacked, packedEval, z, z0, z1, z2, z3, X_pow_eq_monomial, e0, e1, e2, e3, e4, e5]

private theorem packedEval_seedP (k : Fin 3) :
    packedEval (seedPPacked k) = (p k : MvPolynomial (Fin 6) k109) := by
  have h0 : expPacked 32769 = Finsupp.single 0 1 + Finsupp.single 3 1 := by
    ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have h1 : expPacked 1048608 = Finsupp.single 1 1 + Finsupp.single 4 1 := by
    ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have h2 : expPacked 33555456 = Finsupp.single 2 1 + Finsupp.single 5 1 := by
    ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  fin_cases k <;>
    simp [seedPPacked, packedEval, p, p0, p1, p2, X, monomial_mul_monomial, h0, h1, h2]

private theorem packedEval_seedQ : packedEval seedQPacked = familyQ tinySeed109 := by
  have h108 : (108 : k109) = -1 := by decide
  have h107 : (107 : k109) = -2 := by decide
  have hs : tinySeed109 41 = 2 := by decide
  simp only [seedQPacked, packedEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.cast_one, Nat.cast_ofNat, h108, h107, familyQ, qMap, d0, d1, hs]
  have e0 : expPacked 2 = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e1 : expPacked 64 = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e3 : expPacked 65536 = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e4 : expPacked 2097152 = Finsupp.single 4 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  rw [e0, e1, e3, e4]
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, map_neg, map_ofNat]
  ring

private theorem packedEval_seedPolyN (i j : Fin 3) :
    packedEval (seedPolyNPacked i j) = polyN (paramN tinySeed109) i j := by
  simp only [seedPolyNPacked, packedEval_add, packedEval_scale,
    packedEval_seedZ, mod109_cast, polyN, Fin.sum_univ_four]
  have hp : ∀ k : Fin 4, ((paramN tinySeedZ k i j : ℤ) : k109) = paramN tinySeed109 k i j :=
    fun _ ↦ rfl
  simp only [hp]
  ring

private theorem packedEval_seedM (a b : Fin 6) :
    packedEval (seedMPacked a b) = familyM tinySeed109 a b := by
  have hc : tinySeed109 0 = 1 := by decide
  fin_cases a <;> fin_cases b <;>
    simp [seedMPacked, familyM, calM, hc, packedEval_seedP, packedEval_seedPolyN,
      packedEval_neg, packedEval_nil]

private theorem packedEval_seedB (i j : Fin 5) :
    packedEval (seedBPacked i j) = familyB tinySeed109 i j := by
  simp only [seedBPacked, packedEval_add, packedEval_scale,
    packedEval_seedM, mod109_cast, familyB, skewBlock]

private theorem seedBPacked_bound : ∀ i j : Fin 5, allPackedLe (seedBPacked i j) 2 = true := by
  decide +kernel

private theorem packedEval_seedPf (i : Fin 5) :
    packedEval (seedPfPacked i) = familyPf tinySeed109 i := by
  have hpf4 : ∀ a b c d : Fin 5,
      packedEval (seedPf4Packed a b c d) =
        familyB tinySeed109 a b * familyB tinySeed109 c d -
        familyB tinySeed109 a c * familyB tinySeed109 b d +
        familyB tinySeed109 a d * familyB tinySeed109 b c := by
    intro a b c d
    simp only [seedPf4Packed, packedEval_add, packedEval_sub,
      packedEval_mul (bp := 2) (bq := 2) (by decide) (seedBPacked_bound _ _) (seedBPacked_bound _ _),
      packedEval_seedB]
  fin_cases i <;> simp [seedPfPacked, packedEval_neg, hpf4, familyPf, pf5]

private theorem allPackedLe_compressAuxP (a c : ℕ) (p : SparseP) (b : ℕ)
    (ha : packedLe a b = true) (hp : allPackedLe p b = true) :
    allPackedLe (compressAuxP a c p) b = true := by
  induction p generalizing a c with
  | nil =>
    simp only [compressAuxP]
    split_ifs <;> simp [allPackedLe, ha]
  | cons t p ih =>
    rcases t with ⟨m, d⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    simp only [compressAuxP]
    split_ifs
    · exact ih a (c + d) ha hp.2
    · exact ih m d hp.1 hp.2
    · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
      exact ⟨ha, ih m d hp.1 hp.2⟩

private theorem allPackedLe_compressP (p : SparseP) (b : ℕ) (hp : allPackedLe p b = true) :
    allPackedLe (compressP p) b = true := by
  cases p with
  | nil => rfl
  | cons t p =>
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    exact allPackedLe_compressAuxP t.1 t.2 p b hp.1 hp.2

private theorem allPackedLe_mergeSortP (n : ℕ) (p q : SparseP) (b : ℕ)
    (hp : allPackedLe p b = true) (hq : allPackedLe q b = true) :
    allPackedLe (mergeSortP n p q) b = true := by
  induction n generalizing p q with
  | zero =>
    simp only [mergeSortP, allPackedLe, List.all_append, Bool.and_eq_true]
    exact ⟨hp, hq⟩
  | succ n ih =>
    cases p with
    | nil => exact hq
    | cons a p =>
      cases q with
      | nil => exact hp
      | cons c q =>
        simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp hq
        simp only [mergeSortP]
        split_ifs
        · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
          exact ⟨hp.1, ih p (c :: q) hp.2 (by simp [allPackedLe, hq.1, hq.2])⟩
        · simp only [allPackedLe, List.all_cons, Bool.and_eq_true]
          exact ⟨hq.1, ih (a :: p) q (by simp [allPackedLe, hp.1, hp.2]) hq.2⟩

private theorem allPackedLe_sortP (n : ℕ) (p : SparseP) (b : ℕ) (hp : allPackedLe p b = true) :
    allPackedLe (sortP n p) b = true := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    simp only [sortP]
    split_ifs
    · exact hp
    · exact allPackedLe_mergeSortP _ _ _ b (ih _ (allPackedLe_take hp)) (ih _ (allPackedLe_drop hp))

private theorem allPackedLe_normP {p : SparseP} {b : ℕ} (hp : allPackedLe p b = true) :
    allPackedLe (normP p) b = true :=
  allPackedLe_compressP _ b (allPackedLe_sortP _ p b hp)

private theorem allPackedLe_neg {p : SparseP} {b : ℕ} (hp : allPackedLe p b = true) :
    allPackedLe (packedNeg p) b = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  rw [packedNeg, List.mem_map] at ht
  rcases ht with ⟨a, ha, rfl⟩
  exact hp a ha

private theorem allPackedLe_add {p q : SparseP} {b : ℕ}
    (hp : allPackedLe p b = true) (hq : allPackedLe q b = true) :
    allPackedLe (packedAdd p q) b = true :=
  allPackedLe_mergeAddP p q b hp hq

private theorem allPackedLe_sub {p q : SparseP} {b : ℕ}
    (hp : allPackedLe p b = true) (hq : allPackedLe q b = true) :
    allPackedLe (packedSub p q) b = true :=
  allPackedLe_add hp (allPackedLe_neg hq)

private theorem allPackedLe_fastMulAuxP (n : ℕ) {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    allPackedLe (fastMulAuxP n p q) (bp + bq) = true := by
  induction n generalizing p with
  | zero => exact allPackedLe_normP (allPackedLe_mulRaw hsum hp hq)
  | succ n ih =>
    match p with
    | [] => rfl
    | [(a, c)] =>
      simp only [allPackedLe, List.all_cons, List.all_nil, Bool.and_true] at hp
      simp only [fastMulAuxP]
      split_ifs
      · rfl
      · rw [allPackedLe, List.all_eq_true] at hq ⊢
        intro t ht
        rw [List.mem_map] at ht
        rcases ht with ⟨b, hb, rfl⟩
        exact packedLe_add hsum hp (hq b hb)
    | x :: y :: rest =>
      simp only [fastMulAuxP]
      exact allPackedLe_mergeAddP _ _ _ (ih (allPackedLe_take hp)) (ih (allPackedLe_drop hp))

private theorem allPackedLe_mul {p q : SparseP} {bp bq : ℕ} (hsum : bp + bq < 32)
    (hp : allPackedLe p bp = true) (hq : allPackedLe q bq = true) :
    allPackedLe (packedMul p q) (bp + bq) = true :=
  allPackedLe_fastMulAuxP 12 hsum hp hq

private theorem allPackedLe_deriv (v : Fin 6) {p : SparseP} {b : ℕ}
    (hp : allPackedLe p b = true) :
    allPackedLe (packedDeriv v p) b = true := by
  rw [allPackedLe, List.all_eq_true] at hp ⊢
  intro t ht
  rw [packedDeriv, List.mem_filterMap] at ht
  rcases ht with ⟨⟨m, c⟩, hm, hsome⟩
  by_cases hd : (getDigit m v == 0) = true
  · simp [hd] at hsome
  · have hpos : 0 < getDigit m v := Nat.pos_of_ne_zero fun h ↦ hd (beq_iff_eq.mpr h)
    simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    obtain ⟨hmlt, hmd⟩ := getDigit_of_packedLe (hp (m, c) hm)
    have hsub := expPacked_sub_X hmlt v hpos
    have hdig : ∀ i : Fin 6, getDigit (m - packedX v) i ≤ b := by
      intro i
      have hi := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) hsub
      simp only [Finsupp.add_apply, expPacked_apply] at hi
      have hle : getDigit m i ≤ b := hmd i
      omega
    have hlt' : m - packedX v < 1073741824 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmlt
    have h0 := hdig 0; have h1 := hdig 1; have h2 := hdig 2
    have h3 := hdig 3; have h4 := hdig 4; have h5 := hdig 5
    simp only [getDigit] at h0 h1 h2 h3 h4 h5
    simp only [packedLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hlt', h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

private theorem det_fin4_cofactor_row3 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      -(M 3 0 * (M 0 1 * (M 1 2 * M 2 3 - M 1 3 * M 2 2) -
                 M 0 2 * (M 1 1 * M 2 3 - M 1 3 * M 2 1) +
                 M 0 3 * (M 1 1 * M 2 2 - M 1 2 * M 2 1))) +
      M 3 1 * (M 0 0 * (M 1 2 * M 2 3 - M 1 3 * M 2 2) -
               M 0 2 * (M 1 0 * M 2 3 - M 1 3 * M 2 0) +
               M 0 3 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)) -
      M 3 2 * (M 0 0 * (M 1 1 * M 2 3 - M 1 3 * M 2 1) -
               M 0 1 * (M 1 0 * M 2 3 - M 1 3 * M 2 0) +
               M 0 3 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)) +
      M 3 3 * (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
               M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
               M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-! ### Kronecker-Substitution Engine (Native GMP Verification in the Lean Kernel) -/

/-- Interpret a base-32 packed sparse list as a polynomial over `ℕ`. -/
noncomputable def kronPolyNat (p : SparseP) : MvPolynomial (Fin 6) ℕ :=
  (p.map fun t ↦ monomial (expPacked t.1) t.2).sum

/-- Interpret parallel monomial/coefficient lists as a polynomial over `ℕ`. -/
noncomputable def kronZipNat (ms cs : List ℕ) : MvPolynomial (Fin 6) ℕ :=
  ((List.zip ms cs).map fun t ↦ monomial (expPacked t.1) t.2).sum

theorem map_kronPolyNat_k109 (p : SparseP) :
    MvPolynomial.map (Nat.castRingHom k109) (kronPolyNat p) = packedEval p := by
  induction p with
  | nil => simp [kronPolyNat, packedEval]
  | cons t p ih =>
    change MvPolynomial.map (Nat.castRingHom k109) (monomial (expPacked t.1) t.2 + kronPolyNat p) =
      monomial (expPacked t.1) (t.2 : k109) + packedEval p
    rw [map_add, map_monomial, ih]
    rfl

theorem map_kronZipNat_k109 (ms cs : List ℕ) :
    MvPolynomial.map (Nat.castRingHom k109) (kronZipNat ms cs) =
      packedEval ((List.zip ms cs).filter fun t ↦ t.2 != 0) := by
  induction ms generalizing cs with
  | nil => simp [kronZipNat, packedEval]
  | cons m ms ih =>
    cases cs with
    | nil => simp [kronZipNat, packedEval]
    | cons c cs =>
      simp only [kronZipNat, List.zip_cons_cons, List.map_cons, List.sum_cons, map_add,
        map_monomial, List.filter_cons]
      by_cases hc : c = 0
      · subst hc
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, map_zero, zero_add]
        exact ih cs
      · have hne : (c != 0) = true := by simp [hc]
        simp only [hne, ↓reduceIte, packedEval_cons]
        rw [← ih cs]
        rfl

private def mixedWeights (r0 r : ℕ) : Fin 6 → ℕ :=
  ![1, r0, r0 * r, r0 * r ^ 2, r0 * r ^ 3, 0]

private def mixedSlot (r0 r : ℕ) (e : Fin 6 →₀ ℕ) : ℕ :=
  e 0 + r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4)))

private def slot10 (m : ℕ) : ℕ :=
  getDigit m 0 + 11 * (getDigit m 1 + 11 * (getDigit m 2 + 11 * (getDigit m 3 + 11 * getDigit m 4)))

private def slot16 (m : ℕ) : ℕ :=
  getDigit m 0 + 3 * (getDigit m 1 + 17 * (getDigit m 2 + 17 * (getDigit m 3 + 17 * getDigit m 4)))

private noncomputable def kronHom (B r0 r : ℕ) : MvPolynomial (Fin 6) ℕ →+* ℕ :=
  MvPolynomial.eval₂Hom (RingHom.id ℕ) (fun i ↦ B ^ (mixedWeights r0 r i))

private theorem kronHom_monomial (B r0 r : ℕ) (e : Fin 6 →₀ ℕ) (c : ℕ) :
    kronHom B r0 r (monomial e c) = c * B ^ (mixedSlot r0 r e) := by
  unfold kronHom
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.id_apply]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ e.support) _ (fun _ _ ↦ pow_zero _)]
  simp only [Fin.prod_univ_six, mixedWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, ← pow_mul, ← pow_add]
  congr 1
  have hw5 : (![1, r0, r0 * r, r0 * r ^ 2, r0 * r ^ 3, 0] : Fin 6 → ℕ) 5 = 0 := rfl
  rw [hw5]
  unfold mixedSlot
  ring

private theorem base_expansion_inj {B : ℕ} (hB : 1 < B) :
    ∀ (N : ℕ) (f g : ℕ → ℕ),
      (∀ s < N, f s < B) → (∀ s < N, g s < B) →
      (∑ s ∈ Finset.range N, f s * B ^ s) = (∑ s ∈ Finset.range N, g s * B ^ s) →
      ∀ s < N, f s = g s := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ s hs; omega
  | succ N ih =>
    intro f g hf hg heq
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have hpull : ∀ h : ℕ → ℕ,
        (∑ s ∈ Finset.range N, h (s + 1) * B ^ (s + 1)) + h 0 * B ^ 0 =
        B * (∑ s ∈ Finset.range N, h (s + 1) * B ^ s) + h 0 := fun h ↦ by
      rw [pow_zero, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_succ']
      ring
    rw [hpull f, hpull g] at heq
    have h0 : f 0 = g 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ N)),
        Nat.mod_eq_of_lt (hg 0 (Nat.zero_lt_succ N))] at hm
      exact hm
    have hq : (∑ s ∈ Finset.range N, f (s + 1) * B ^ s) =
        (∑ s ∈ Finset.range N, g (s + 1) * B ^ s) := by
      have hd := congrArg (· / B) heq
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ N)),
        Nat.div_eq_of_lt (hg 0 (Nat.zero_lt_succ N)), add_zero, add_zero] at hd
      exact hd
    have htail := ih (fun s ↦ f (s + 1)) (fun s ↦ g (s + 1))
      (fun s hs ↦ hf (s + 1) (Nat.succ_lt_succ hs))
      (fun s hs ↦ hg (s + 1) (Nat.succ_lt_succ hs)) hq
    intro s hs
    cases s with
    | zero => exact h0
    | succ k => exact htail k (Nat.lt_of_succ_lt_succ hs)

private theorem mixedSlot_inj {r0 r D : ℕ}
    {e1 e2 : Fin 6 →₀ ℕ} (hd1 : e1.degree = D) (hd2 : e2.degree = D)
    (h10 : e1 0 < r0) (h11 : e1 1 < r) (h12 : e1 2 < r) (h13 : e1 3 < r) (_h14 : e1 4 < r)
    (h20 : e2 0 < r0) (h21 : e2 1 < r) (h22 : e2 2 < r) (h23 : e2 3 < r) (_h24 : e2 4 < r)
    (heq : mixedSlot r0 r e1 = mixedSlot r0 r e2) : e1 = e2 := by
  have step : ∀ {b x1 y1 x2 y2 : ℕ}, x1 < b → x2 < b → x1 + b * y1 = x2 + b * y2 →
      x1 = x2 ∧ y1 = y2 := by
    intro b x1 y1 x2 y2 hx1 hx2 h
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hx1
    have hm := congrArg (· % b) h
    have hd := congrArg (· / b) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hm
    rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hx2, zero_add, zero_add] at hd
    exact ⟨hm, hd⟩
  obtain ⟨e0, h1⟩ := step h10 h20 heq
  obtain ⟨e1', h2⟩ := step h11 h21 h1
  obtain ⟨e2', h3⟩ := step h12 h22 h2
  obtain ⟨e3', e4'⟩ := step h13 h23 h3
  have hd1' : e1 0 + e1 1 + e1 2 + e1 3 + e1 4 + e1 5 = D := by
    rw [← hd1, Finsupp.degree_eq_sum, Fin.sum_univ_six]
  have hd2' : e2 0 + e2 1 + e2 2 + e2 3 + e2 4 + e2 5 = D := by
    rw [← hd2, Finsupp.degree_eq_sum, Fin.sum_univ_six]
  have e5' : e1 5 = e2 5 := by omega
  ext i; fin_cases i
  · exact e0
  · exact e1'
  · exact e2'
  · exact e3'
  · exact e4'
  · exact e5'

private noncomputable def polyCoeffSum (P : MvPolynomial (Fin 6) ℕ) : ℕ :=
  MvPolynomial.eval (fun _ ↦ 1) P

private theorem polyCoeffSum_eq_sum (P : MvPolynomial (Fin 6) ℕ) :
    polyCoeffSum P = ∑ e ∈ P.support, P.coeff e := by
  unfold polyCoeffSum
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e _
  simp

private theorem polyCoeffSum_kronPolyNat (p : SparseP) :
    polyCoeffSum (kronPolyNat p) = (p.map Prod.snd).sum := by
  induction p with
  | nil => simp [kronPolyNat, polyCoeffSum]
  | cons t p ih =>
    change polyCoeffSum (monomial (expPacked t.1) t.2 + kronPolyNat p) = t.2 + (p.map Prod.snd).sum
    rw [polyCoeffSum, map_add, MvPolynomial.eval_monomial, ← polyCoeffSum, ih]
    simp

private theorem polyCoeffSum_kronZipNat (ms cs : List ℕ) :
    polyCoeffSum (kronZipNat ms cs) = ((List.zip ms cs).map Prod.snd).sum := by
  induction ms generalizing cs with
  | nil => simp [kronZipNat, polyCoeffSum]
  | cons m ms ih =>
    cases cs with
    | nil => simp [kronZipNat, polyCoeffSum]
    | cons c cs =>
      change polyCoeffSum (monomial (expPacked m) c + kronZipNat ms cs) =
        c + ((List.zip ms cs).map Prod.snd).sum
      rw [polyCoeffSum, map_add, MvPolynomial.eval_monomial, ← polyCoeffSum, ih]
      simp

private theorem kronHom_eq_sum (B r0 r : ℕ) (P : MvPolynomial (Fin 6) ℕ) :
    kronHom B r0 r P = ∑ e ∈ P.support, P.coeff e * B ^ (mixedSlot r0 r e) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact kronHom_monomial B r0 r e (P.coeff e)

private theorem kronHom_injective {B r0 r D : ℕ} (hB : 1 < B)
    {P Q : MvPolynomial (Fin 6) ℕ}
    (hP_hom : P.IsHomogeneous D) (hQ_hom : Q.IsHomogeneous D)
    (hP_bd : ∀ e ∈ P.support, e 0 < r0 ∧ e 1 < r ∧ e 2 < r ∧ e 3 < r ∧ e 4 < r)
    (hQ_bd : ∀ e ∈ Q.support, e 0 < r0 ∧ e 1 < r ∧ e 2 < r ∧ e 3 < r ∧ e 4 < r)
    (hP_coeff : ∀ e, P.coeff e < B) (hQ_coeff : ∀ e, Q.coeff e < B)
    (heq : kronHom B r0 r P = kronHom B r0 r Q) : P = Q := by
  classical
  let N := r0 * r ^ 4
  have hslot_lt : ∀ e : Fin 6 →₀ ℕ, e 0 < r0 → e 1 < r → e 2 < r → e 3 < r → e 4 < r →
      mixedSlot r0 r e < N := by
    intro e h0 h1 h2 h3 h4
    unfold mixedSlot N
    have h4' : e 4 + 1 ≤ r := h4
    have h3' : e 3 + r * e 4 + 1 ≤ r ^ 2 := by
      have h3le : e 3 + 1 ≤ r := h3
      have hm : r * e 4 + r ≤ r * r := by
        simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left r h4'
      calc e 3 + r * e 4 + 1 = (e 3 + 1) + r * e 4 := by ring
        _ ≤ r + r * e 4 := Nat.add_le_add_right h3le _
        _ = r * e 4 + r := add_comm _ _
        _ ≤ r * r := hm
        _ = r ^ 2 := (sq r).symm
    have h2' : e 2 + r * (e 3 + r * e 4) + 1 ≤ r ^ 3 := by
      have h2le : e 2 + 1 ≤ r := h2
      have hm : r * (e 3 + r * e 4) + r ≤ r * r ^ 2 := by
        simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left r h3'
      calc e 2 + r * (e 3 + r * e 4) + 1 = (e 2 + 1) + r * (e 3 + r * e 4) := by ring
        _ ≤ r + r * (e 3 + r * e 4) := Nat.add_le_add_right h2le _
        _ = r * (e 3 + r * e 4) + r := add_comm _ _
        _ ≤ r * r ^ 2 := hm
        _ = r ^ 3 := by ring
    have h1' : e 1 + r * (e 2 + r * (e 3 + r * e 4)) + 1 ≤ r ^ 4 := by
      have h1le : e 1 + 1 ≤ r := h1
      have hm : r * (e 2 + r * (e 3 + r * e 4)) + r ≤ r * r ^ 3 := by
        simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left r h2'
      calc e 1 + r * (e 2 + r * (e 3 + r * e 4)) + 1 =
            (e 1 + 1) + r * (e 2 + r * (e 3 + r * e 4)) := by ring
        _ ≤ r + r * (e 2 + r * (e 3 + r * e 4)) := Nat.add_le_add_right h1le _
        _ = r * (e 2 + r * (e 3 + r * e 4)) + r := add_comm _ _
        _ ≤ r * r ^ 3 := hm
        _ = r ^ 4 := by ring
    have h0le : e 0 + 1 ≤ r0 := h0
    have hm : r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) + r0 ≤ r0 * r ^ 4 := by
      simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left r0 h1'
    have hfin : e 0 + r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) + 1 ≤ r0 * r ^ 4 :=
      calc e 0 + r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) + 1
          = (e 0 + 1) + r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) := by ring
        _ ≤ r0 + r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) := Nat.add_le_add_right h0le _
        _ = r0 * (e 1 + r * (e 2 + r * (e 3 + r * e 4))) + r0 := add_comm _ _
        _ ≤ r0 * r ^ 4 := hm
    omega
  let fP : ℕ → ℕ := fun s ↦ ∑ e ∈ P.support.filter (fun e ↦ mixedSlot r0 r e = s), P.coeff e
  let fQ : ℕ → ℕ := fun s ↦ ∑ e ∈ Q.support.filter (fun e ↦ mixedSlot r0 r e = s), Q.coeff e
  have hfiber : ∀ (R : MvPolynomial (Fin 6) ℕ)
      (hR_bd : ∀ e ∈ R.support, e 0 < r0 ∧ e 1 < r ∧ e 2 < r ∧ e 3 < r ∧ e 4 < r),
      kronHom B r0 r R =
        ∑ s ∈ Finset.range N,
          (∑ e ∈ R.support.filter (fun e ↦ mixedSlot r0 r e = s), R.coeff e) * B ^ s := by
    intro R hR_bd
    rw [kronHom_eq_sum]
    have hmaps : ∀ e ∈ R.support, mixedSlot r0 r e ∈ Finset.range N := fun e he ↦ by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hR_bd e he
      exact Finset.mem_range.mpr (hslot_lt e h0 h1 h2 h3 h4)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  have hfilt : ∀ (R : MvPolynomial (Fin 6) ℕ) (hR_hom : R.IsHomogeneous D)
      (hR_bd : ∀ e ∈ R.support, e 0 < r0 ∧ e 1 < r ∧ e 2 < r ∧ e 3 < r ∧ e 4 < r)
      (e : Fin 6 →₀ ℕ), e.degree = D →
      e 0 < r0 → e 1 < r → e 2 < r → e 3 < r → e 4 < r →
      (∑ e' ∈ R.support.filter (fun e' ↦ mixedSlot r0 r e' = mixedSlot r0 r e), R.coeff e') =
        R.coeff e := by
    intro R hR_hom hR_bd e hed h0 h1 h2 h3 h4
    by_cases he : e ∈ R.support
    · have hsing : R.support.filter (fun e' ↦ mixedSlot r0 r e' = mixedSlot r0 r e) = {e} := by
        ext e'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he', hse⟩
          obtain ⟨h0', h1', h2', h3', h4'⟩ := hR_bd e' he'
          have hed' : e'.degree = D := by
            rw [Finsupp.degree_eq_weight_one]
            exact hR_hom (MvPolynomial.mem_support_iff.mp he')
          exact mixedSlot_inj hed' hed h0' h1' h2' h3' h4' h0 h1 h2 h3 h4 hse
        · rintro rfl; exact ⟨he, rfl⟩
      rw [hsing, Finset.sum_singleton]
    · have hemp : R.support.filter (fun e' ↦ mixedSlot r0 r e' = mixedSlot r0 r e) = ∅ := by
        ext e'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he' hse
        obtain ⟨h0', h1', h2', h3', h4'⟩ := hR_bd e' he'
        have hed' : e'.degree = D := by
          rw [Finsupp.degree_eq_weight_one]
          exact hR_hom (MvPolynomial.mem_support_iff.mp he')
        have := mixedSlot_inj hed' hed h0' h1' h2' h3' h4' h0 h1 h2 h3 h4 hse
        subst this
        exact he he'
      rw [hemp, Finset.sum_empty, MvPolynomial.notMem_support_iff.mp he]
  have hf_lt : ∀ (R : MvPolynomial (Fin 6) ℕ) (hR_hom : R.IsHomogeneous D)
      (hR_bd : ∀ e ∈ R.support, e 0 < r0 ∧ e 1 < r ∧ e 2 < r ∧ e 3 < r ∧ e 4 < r)
      (hR_coeff : ∀ e, R.coeff e < B) (s : ℕ),
      (∑ e ∈ R.support.filter (fun e ↦ mixedSlot r0 r e = s), R.coeff e) < B := by
    intro R hR_hom hR_bd hR_coeff s
    by_cases hne : (R.support.filter (fun e ↦ mixedSlot r0 r e = s)).Nonempty
    · obtain ⟨e, he⟩ := hne
      rw [Finset.mem_filter] at he
      obtain ⟨h0, h1, h2, h3, h4⟩ := hR_bd e he.1
      have hed : e.degree = D := by
        rw [Finsupp.degree_eq_weight_one]; exact hR_hom (MvPolynomial.mem_support_iff.mp he.1)
      rw [← he.2, hfilt R hR_hom hR_bd e hed h0 h1 h2 h3 h4]
      exact hR_coeff e
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      omega
  rw [hfiber P hP_bd, hfiber Q hQ_bd] at heq
  have hfeq := base_expansion_inj hB N fP fQ
    (fun s _ ↦ hf_lt P hP_hom hP_bd hP_coeff s)
    (fun s _ ↦ hf_lt Q hQ_hom hQ_bd hQ_coeff s) heq
  ext e
  by_cases he : e ∈ P.support ∨ e ∈ Q.support
  · rcases he with he | he
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hP_bd e he
      have hed : e.degree = D := by
        rw [Finsupp.degree_eq_weight_one]; exact hP_hom (MvPolynomial.mem_support_iff.mp he)
      have hs := hfeq (mixedSlot r0 r e) (hslot_lt e h0 h1 h2 h3 h4)
      dsimp only [fP, fQ] at hs
      rw [hfilt P hP_hom hP_bd e hed h0 h1 h2 h3 h4,
        hfilt Q hQ_hom hQ_bd e hed h0 h1 h2 h3 h4] at hs
      exact hs
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hQ_bd e he
      have hed : e.degree = D := by
        rw [Finsupp.degree_eq_weight_one]; exact hQ_hom (MvPolynomial.mem_support_iff.mp he)
      have hs := hfeq (mixedSlot r0 r e) (hslot_lt e h0 h1 h2 h3 h4)
      dsimp only [fP, fQ] at hs
      rw [hfilt P hP_hom hP_bd e hed h0 h1 h2 h3 h4,
        hfilt Q hQ_hom hQ_bd e hed h0 h1 h2 h3 h4] at hs
      exact hs
  · push Not at he
    rw [MvPolynomial.notMem_support_iff.mp he.1, MvPolynomial.notMem_support_iff.mp he.2]

private theorem coeff_le_polyCoeffSum (P : MvPolynomial (Fin 6) ℕ) (e : Fin 6 →₀ ℕ) :
    P.coeff e ≤ polyCoeffSum P := by
  by_cases he : e ∈ P.support
  · rw [polyCoeffSum_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact Nat.zero_le _

private theorem coeff_mul_monomial_le (P : MvPolynomial (Fin 6) ℕ) (M : ℕ)
    (hP : ∀ e, P.coeff e ≤ M) (d : Fin 6 →₀ ℕ) (c : ℕ) (e : Fin 6 →₀ ℕ) :
    (P * monomial d c).coeff e ≤ M * c := by
  by_cases hde : d ≤ e
  · rw [← tsub_add_cancel_of_le hde, MvPolynomial.coeff_mul_monomial]
    exact Nat.mul_le_mul_right c (hP (e - d))
  · have h0 : (P * monomial d c).coeff e = 0 := by
      clear hP
      induction P using MvPolynomial.induction_on' with
      | monomial a b =>
        rw [monomial_mul_monomial, MvPolynomial.coeff_monomial]
        have hne : a + d ≠ e := fun heq ↦ hde (heq ▸ le_add_self)
        exact ite_eq_right hne
      | add P1 P2 h1 h2 =>
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
    rw [h0]
    exact Nat.zero_le _

private theorem coeff_mul_le_max_mul_sum (P Q : MvPolynomial (Fin 6) ℕ) (M : ℕ)
    (hP : ∀ e, P.coeff e ≤ M) (e : Fin 6 →₀ ℕ) :
    (P * Q).coeff e ≤ M * polyCoeffSum Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    have hsum : polyCoeffSum (monomial d c) = c := by
      simp [polyCoeffSum, MvPolynomial.eval_monomial]
    rw [hsum]
    exact coeff_mul_monomial_le P M hP d c e
  | add Q1 Q2 h1 h2 =>
    have hsum : polyCoeffSum (Q1 + Q2) = polyCoeffSum Q1 + polyCoeffSum Q2 := map_add _ _ _
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsum, Nat.mul_add]
    exact Nat.add_le_add h1 h2

private def isDescSlots (slotFn : ℕ → ℕ) : ℕ → SparseP → Bool
  | _, [] => true
  | prev, (m, _) :: rest =>
    let s := slotFn m
    Nat.ble s prev && isDescSlots slotFn s rest

private def isDescList (slotFn : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, m :: rest =>
    let s := slotFn m
    Nat.ble s prev && isDescList slotFn s rest

/-- Native kernel-GMP bit-shift (`Nat.shiftLeft` calls `lean_nat_shiftl` / `mpz_mul_2exp`
directly in Lean's kernel — pure memcpy, zero multiplications!). -/
private def fastShift (v bits n : ℕ) : ℕ := v <<< (bits * n)

private theorem fastShift_eq (v bits n : ℕ) : fastShift v bits n = v * (2 ^ bits) ^ n := by
  rw [fastShift, Nat.shiftLeft_eq, pow_mul]

private def isDescSparse (slotFn : ℕ → ℕ) : SparseP → Bool
  | [] => true
  | (m, _) :: rest =>
    let s := slotFn m
    Nat.ble s 1048575 && isDescSlots slotFn s rest

private def isDescMons (slotFn : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    let s := slotFn m
    Nat.ble s 1048575 && isDescList slotFn s rest

private def isStrictDescList (slotFn : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, m :: rest =>
    let s := slotFn m
    Nat.ble (s + 1) prev && isStrictDescList slotFn s rest

private def isStrictDescMons (slotFn : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    let s := slotFn m
    Nat.ble s 1048575 && isStrictDescList slotFn s rest

private theorem slot_lt_of_isStrictDescList (slotFn : ℕ → ℕ) (prev : ℕ) (ms : List ℕ)
    (h : isStrictDescList slotFn prev ms = true) :
    ∀ m ∈ ms, slotFn m < prev := by
  induction ms generalizing prev with
  | nil => intro m hm; cases hm
  | cons m0 ms ih =>
    simp only [isStrictDescList, Bool.and_eq_true, Nat.ble_eq] at h
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · omega
    · exact Nat.lt_trans (ih (slotFn m0) h.2 m hm') (by omega)

private theorem isDescList_of_isStrictDescList (slotFn : ℕ → ℕ) (prev : ℕ) (ms : List ℕ)
    (h : isStrictDescList slotFn prev ms = true) :
    isDescList slotFn prev ms = true := by
  induction ms generalizing prev with
  | nil => rfl
  | cons m0 ms ih =>
    simp only [isStrictDescList, isDescList, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    exact ⟨by omega, ih _ h.2⟩

private theorem isDescMons_of_isStrictDescMons (slotFn : ℕ → ℕ) (ms : List ℕ)
    (h : isStrictDescMons slotFn ms = true) :
    isDescMons slotFn ms = true := by
  cases ms with
  | nil => rfl
  | cons m0 ms =>
    simp only [isStrictDescMons, isDescMons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, isDescList_of_isStrictDescList slotFn (slotFn m0) ms h.2⟩

private theorem coeff_kronZipNat_eq_zero_of_not_mem (r0 r : ℕ) (slotFn : ℕ → ℕ)
    (hslot : ∀ m, slotFn m = mixedSlot r0 r (expPacked m))
    (ms cs : List ℕ) (e : Fin 6 →₀ ℕ) (hne : ∀ m ∈ ms, slotFn m < mixedSlot r0 r e) :
    (kronZipNat ms cs).coeff e = 0 := by
  induction ms generalizing cs with
  | nil => simp [kronZipNat]
  | cons m ms ih =>
    cases cs with
    | nil => simp [kronZipNat]
    | cons c cs =>
      change (monomial (expPacked m) c + kronZipNat ms cs).coeff e = 0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        ih cs (fun m' hm' ↦ hne m' (List.mem_cons_of_mem m hm')), add_zero]
      have hne' : expPacked m ≠ e := by
        intro heq
        have hlt := hne m (List.mem_cons_self ..)
        rw [hslot, heq] at hlt
        omega
      exact ite_eq_right hne'

private theorem coeff_kronZipNat_le (r0 r : ℕ) (slotFn : ℕ → ℕ)
    (hslot : ∀ m, slotFn m = mixedSlot r0 r (expPacked m))
    (ms cs : List ℕ) (M : ℕ)
    (hstrict : isStrictDescMons slotFn ms = true)
    (hcs : cs.all (fun c ↦ Nat.ble c M) = true) (e : Fin 6 →₀ ℕ) :
    (kronZipNat ms cs).coeff e ≤ M := by
  have hgo : ∀ (prev : ℕ) (l1 l2 : List ℕ), isStrictDescList slotFn prev l1 = true →
      l2.all (fun c ↦ Nat.ble c M) = true → (kronZipNat l1 l2).coeff e ≤ M := by
    intro prev l1
    induction l1 generalizing prev with
    | nil => intro _ _ _; simp [kronZipNat]
    | cons m ms ih =>
      intro l2 hst hl2
      cases l2 with
      | nil => simp [kronZipNat]
      | cons c cs =>
        simp only [isStrictDescList, Bool.and_eq_true, Nat.ble_eq] at hst
        simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hl2
        change (monomial (expPacked m) c + kronZipNat ms cs).coeff e ≤ M
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
        by_cases he : expPacked m = e
        · subst he
          rw [ite_eq_left rfl, coeff_kronZipNat_eq_zero_of_not_mem r0 r slotFn hslot ms cs _
            (fun m' hm' ↦ by rw [← hslot]; exact slot_lt_of_isStrictDescList slotFn (slotFn m) ms hst.2 m' hm'),
            add_zero]
          exact hl2.1
        · rw [ite_eq_right he, zero_add]
          exact ih (slotFn m) cs hst.2 hl2.2
  cases ms with
  | nil => simp [kronZipNat]
  | cons m ms =>
    cases cs with
    | nil => simp [kronZipNat]
    | cons c cs =>
      simp only [isStrictDescMons, Bool.and_eq_true] at hstrict
      simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hcs
      change (monomial (expPacked m) c + kronZipNat ms cs).coeff e ≤ M
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
      by_cases he : expPacked m = e
      · subst he
        rw [ite_eq_left rfl, coeff_kronZipNat_eq_zero_of_not_mem r0 r slotFn hslot ms cs _
          (fun m' hm' ↦ by rw [← hslot]; exact slot_lt_of_isStrictDescList slotFn (slotFn m) ms hstrict.2 m' hm'),
          add_zero]
        exact hcs.1
      · rw [ite_eq_right he, zero_add]
        exact hgo (slotFn m) ms cs hstrict.2 hcs.2

/-- Balanced divide-and-conquer Kronecker evaluation (`O(N log N)` bignum work, binary `fastPow`!).
Each node `(low, val)` represents `val * base ^ low`. Merging `(s1, v1)` and `(s2, v2)` with
`s1 ≥ s2` produces `(s2, v1 * base ^ (s1 - s2) + v2)`. -/
private def kronNodeVal (base : ℕ) (nd : ℕ × ℕ) : ℕ :=
  nd.2 * base ^ nd.1

private def isDescNodes : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, (s, _) :: rest => Nat.ble s prev && isDescNodes s rest

private def isDescNodeList : List (ℕ × ℕ) → Bool
  | [] => true
  | (s, _) :: rest => Nat.ble s 1048575 && isDescNodes s rest

private def mergeKronLayer (bits : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | (s1, v1) :: (s2, v2) :: rest =>
    (s2, fastShift v1 bits (s1 - s2) + v2) :: mergeKronLayer bits rest

private def kronTreeAux (bits : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | 0, ls => ls.foldl (fun acc nd ↦ acc + fastShift nd.2 bits nd.1) 0
  | _ + 1, [] => 0
  | _ + 1, [(s, v)] => fastShift v bits s
  | n + 1, ls => kronTreeAux bits n (mergeKronLayer bits ls)

private def kronSparseLeaves (slotFn : ℕ → ℕ) : SparseP → List (ℕ × ℕ)
  | [] => []
  | (m, c) :: rest => (slotFn m, c) :: kronSparseLeaves slotFn rest

private def kronZipLeaves (slotFn : ℕ → ℕ) : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _, [] => []
  | m :: ms, c :: cs => (slotFn m, c) :: kronZipLeaves slotFn ms cs

private def kronHorner (bits : ℕ) (slotFn : ℕ → ℕ) (p : SparseP) : ℕ :=
  kronTreeAux bits 14 (kronSparseLeaves slotFn p)

private def kronHornerZip (bits : ℕ) (slotFn : ℕ → ℕ) (ms cs : List ℕ) : ℕ :=
  kronTreeAux bits 14 (kronZipLeaves slotFn ms cs)

private theorem isDescNodes_weaken {a b : ℕ} (hab : a ≤ b) {ls : List (ℕ × ℕ)}
    (h : isDescNodes a ls = true) : isDescNodes b ls = true := by
  cases ls with
  | nil => rfl
  | cons x rest =>
    rcases x with ⟨s, v⟩
    simp only [isDescNodes, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    exact ⟨le_trans h.1 hab, h.2⟩

private theorem isDescNodes_mergeKronLayer (bits prev : ℕ) (ls : List (ℕ × ℕ))
    (h : isDescNodes prev ls = true) :
    isDescNodes prev (mergeKronLayer bits ls) = true := by
  match ls with
  | [] => rfl
  | [_] => exact h
  | (s1, v1) :: (s2, v2) :: rest =>
    simp only [isDescNodes, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [mergeKronLayer, isDescNodes, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨le_trans h.2.1 h.1, isDescNodes_mergeKronLayer bits s2 rest h.2.2⟩

private theorem isDescNodeList_mergeKronLayer (bits : ℕ) (ls : List (ℕ × ℕ))
    (h : isDescNodeList ls = true) :
    isDescNodeList (mergeKronLayer bits ls) = true := by
  match ls with
  | [] => rfl
  | [_] => exact h
  | (s1, v1) :: (s2, v2) :: rest =>
    simp only [isDescNodeList, isDescNodes, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [mergeKronLayer, isDescNodeList, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨le_trans h.2.1 h.1, isDescNodes_mergeKronLayer bits s2 rest h.2.2⟩

private theorem sum_mergeKronLayer (bits : ℕ) (ls : List (ℕ × ℕ))
    (h : isDescNodeList ls = true) :
    ((mergeKronLayer bits ls).map (kronNodeVal (2 ^ bits))).sum =
      (ls.map (kronNodeVal (2 ^ bits))).sum := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | (s1, v1) :: (s2, v2) :: rest =>
    simp only [isDescNodeList, isDescNodes, Bool.and_eq_true, Nat.ble_eq] at h
    have hrest : isDescNodeList rest = true := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        rcases y with ⟨s3, v3⟩
        simp only [isDescNodes, isDescNodeList, Bool.and_eq_true, Nat.ble_eq] at h ⊢
        exact ⟨le_trans (le_trans h.2.2.1 h.2.1) h.1, h.2.2.2⟩
    simp only [mergeKronLayer, List.map_cons, List.sum_cons, kronNodeVal, fastShift_eq]
    rw [sum_mergeKronLayer bits rest hrest, add_mul, mul_assoc, ← pow_add,
      Nat.sub_add_cancel h.2.1, add_assoc]

private theorem kronTreeAux_eq (bits n : ℕ) (ls : List (ℕ × ℕ))
    (h : isDescNodeList ls = true) :
    kronTreeAux bits n ls = (ls.map (kronNodeVal (2 ^ bits))).sum := by
  induction n generalizing ls with
  | zero =>
    have hfold : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
        xs.foldl (fun acc nd ↦ acc + fastShift nd.2 bits nd.1) init =
          init + (xs.map (kronNodeVal (2 ^ bits))).sum := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rcases x with ⟨s, v⟩
        rw [List.foldl_cons, ih, fastShift_eq, List.map_cons, List.sum_cons, kronNodeVal, add_assoc]
    simpa only [kronTreeAux, zero_add] using hfold ls 0
  | succ n ih =>
    match ls with
    | [] => simp [kronTreeAux]
    | [(s, v)] => simp [kronTreeAux, kronNodeVal, fastShift_eq]
    | x :: y :: rest =>
      simp only [kronTreeAux]
      rw [ih _ (isDescNodeList_mergeKronLayer bits _ h), sum_mergeKronLayer bits _ h]

private theorem isDescNodes_kronSparseLeaves (slotFn : ℕ → ℕ) (prev : ℕ) (p : SparseP)
    (h : isDescSlots slotFn prev p = true) :
    isDescNodes prev (kronSparseLeaves slotFn p) = true := by
  induction p generalizing prev with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    simp only [isDescSlots, Bool.and_eq_true] at h
    simp only [kronSparseLeaves, isDescNodes, Bool.and_eq_true]
    exact ⟨h.1, ih _ h.2⟩

private theorem isDescNodeList_kronSparseLeaves (slotFn : ℕ → ℕ) (p : SparseP)
    (h : isDescSparse slotFn p = true) :
    isDescNodeList (kronSparseLeaves slotFn p) = true := by
  cases p with
  | nil => rfl
  | cons t p =>
    rcases t with ⟨m, c⟩
    simp only [isDescSparse, Bool.and_eq_true] at h
    simp only [kronSparseLeaves, isDescNodeList, Bool.and_eq_true]
    exact ⟨h.1, isDescNodes_kronSparseLeaves slotFn (slotFn m) p h.2⟩

private theorem kronHorner_eq (bits r0 r : ℕ) (slotFn : ℕ → ℕ)
    (hslot : ∀ m, slotFn m = mixedSlot r0 r (expPacked m))
    (p : SparseP) (hdesc : isDescSparse slotFn p = true) :
    kronHorner bits slotFn p = kronHom (2 ^ bits) r0 r (kronPolyNat p) := by
  rw [kronHorner, kronTreeAux_eq bits 14 _ (isDescNodeList_kronSparseLeaves slotFn p hdesc)]
  clear hdesc
  induction p with
  | nil => simp [kronSparseLeaves, kronPolyNat]
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    change c * (2 ^ bits) ^ slotFn m + ((kronSparseLeaves slotFn p).map (kronNodeVal (2 ^ bits))).sum =
      kronHom (2 ^ bits) r0 r (monomial (expPacked m) c + kronPolyNat p)
    rw [map_add, kronHom_monomial, hslot, ih]

private theorem isDescNodes_kronZipLeaves (slotFn : ℕ → ℕ) (prev : ℕ) (ms cs : List ℕ)
    (h : isDescList slotFn prev ms = true) :
    isDescNodes prev (kronZipLeaves slotFn ms cs) = true := by
  induction ms generalizing prev cs with
  | nil => rfl
  | cons m ms ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [isDescList, Bool.and_eq_true] at h
      simp only [kronZipLeaves, isDescNodes, Bool.and_eq_true]
      exact ⟨h.1, ih _ cs h.2⟩

private theorem isDescNodeList_kronZipLeaves (slotFn : ℕ → ℕ) (ms cs : List ℕ)
    (h : isDescMons slotFn ms = true) :
    isDescNodeList (kronZipLeaves slotFn ms cs) = true := by
  cases ms with
  | nil => rfl
  | cons m ms =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [isDescMons, Bool.and_eq_true] at h
      simp only [kronZipLeaves, isDescNodeList, Bool.and_eq_true]
      exact ⟨h.1, isDescNodes_kronZipLeaves slotFn (slotFn m) ms cs h.2⟩

private theorem kronHornerZip_eq (bits r0 r : ℕ) (slotFn : ℕ → ℕ)
    (hslot : ∀ m, slotFn m = mixedSlot r0 r (expPacked m))
    (ms cs : List ℕ) (hdesc : isDescMons slotFn ms = true) :
    kronHornerZip bits slotFn ms cs = kronHom (2 ^ bits) r0 r (kronZipNat ms cs) := by
  rw [kronHornerZip, kronTreeAux_eq bits 14 _ (isDescNodeList_kronZipLeaves slotFn ms cs hdesc)]
  clear hdesc
  induction ms generalizing cs with
  | nil => simp [kronZipLeaves, kronZipNat]
  | cons m ms ih =>
    cases cs with
    | nil => simp [kronZipLeaves, kronZipNat]
    | cons c cs =>
      change c * (2 ^ bits) ^ slotFn m + ((kronZipLeaves slotFn ms cs).map (kronNodeVal (2 ^ bits))).sum =
        kronHom (2 ^ bits) r0 r (monomial (expPacked m) c + kronZipNat ms cs)
      rw [map_add, kronHom_monomial, hslot, ih]

private theorem isDescSparse_deriv (v : Fin 6) (r0 r : ℕ) (slotFn : ℕ → ℕ)
    (hslot : ∀ m, slotFn m = mixedSlot r0 r (expPacked m))
    (p : SparseP) (hp : allPackedLe p 31 = true)
    (hdesc : isDescSparse slotFn p = true) :
    isDescSparse slotFn (packedDeriv v p) = true := by
  have hsub : ∀ {m : ℕ}, m < 1073741824 → 0 < getDigit m v →
      slotFn (m - packedX v) + mixedWeights r0 r v = slotFn m := by
    intro m hm hpos
    rw [hslot, hslot]
    have hexp := expPacked_sub_X hm v hpos
    have happly : ∀ i : Fin 6, expPacked (m - packedX v) i + (Finsupp.single v 1) i = expPacked m i :=
      fun i ↦ by rw [← Finsupp.add_apply, hexp]
    have h0 := happly 0; have h1 := happly 1; have h2 := happly 2
    have h3 := happly 3; have h4 := happly 4
    unfold mixedSlot mixedWeights
    rw [← h0, ← h1, ← h2, ← h3, ← h4]
    fin_cases v <;> simp <;> ring
  have hgo : ∀ (l : SparseP) (prev : ℕ), allPackedLe l 31 = true →
      isDescSlots slotFn prev l = true →
      isDescSlots slotFn (prev - mixedWeights r0 r v) (packedDeriv v l) = true := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons t l ih =>
      intro prev hl hd
      rcases t with ⟨m, c⟩
      simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hl
      simp only [isDescSlots, Bool.and_eq_true, Nat.ble_eq] at hd
      simp only [packedDeriv, List.filterMap_cons]
      by_cases h0 : (getDigit m v == 0) = true
      · simp only [h0, ↓reduceIte]
        have hstep : isDescSlots slotFn prev l = true := by
          clear ih
          cases l with
          | nil => rfl
          | cons y ls =>
            simp only [isDescSlots, Bool.and_eq_true, Nat.ble_eq] at hd ⊢
            exact ⟨le_trans hd.2.1 hd.1, hd.2.2⟩
        exact ih prev hl.2 hstep
      · have hpos : 0 < getDigit m v := Nat.pos_of_ne_zero fun h ↦ h0 (beq_iff_eq.mpr h)
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        simp only [isDescSlots, Bool.and_eq_true, Nat.ble_eq]
        have hlt := (getDigit_of_packedLe hl.1).1
        have hs := hsub hlt hpos
        have hle : slotFn (m - packedX v) ≤ prev - mixedWeights r0 r v := by omega
        have hEq : slotFn (m - packedX v) = slotFn m - mixedWeights r0 r v := by omega
        refine ⟨hle, ?_⟩
        rw [hEq]
        exact ih (slotFn m) hl.2 hd.2
  cases p with
  | nil => rfl
  | cons t l =>
    rcases t with ⟨m, c⟩
    simp only [allPackedLe, List.all_cons, Bool.and_eq_true] at hp
    simp only [isDescSparse, Bool.and_eq_true, Nat.ble_eq] at hdesc
    simp only [packedDeriv, List.filterMap_cons]
    by_cases h0 : (getDigit m v == 0) = true
    · simp only [h0, ↓reduceIte]
      have hdesc' : isDescSparse slotFn l = true := by
        cases l with
        | nil => rfl
        | cons y ls =>
          rcases y with ⟨m2, c2⟩
          simp only [isDescSlots, isDescSparse, Bool.and_eq_true, Nat.ble_eq] at hdesc ⊢
          exact ⟨le_trans hdesc.2.1 hdesc.1, hdesc.2.2⟩
      exact isDescSparse_deriv v r0 r slotFn hslot l hp.2 hdesc'
    · have hpos : 0 < getDigit m v := Nat.pos_of_ne_zero fun h ↦ h0 (beq_iff_eq.mpr h)
      simp only [h0, Bool.false_eq_true, ↓reduceIte, isDescSparse, Bool.and_eq_true, Nat.ble_eq]
      have hlt := (getDigit_of_packedLe hp.1).1
      have hs := hsub hlt hpos
      have hEq : slotFn (m - packedX v) = slotFn m - mixedWeights r0 r v := by omega
      rw [hEq]
      exact ⟨by omega, hgo l (slotFn m) hp.2 hdesc.2⟩

private def packedDeg (m : ℕ) : ℕ :=
  m % 32 + (m / 32) % 32 + (m / 1024) % 32 + (m / 32768) % 32 +
    (m / 1048576) % 32 + (m / 33554432) % 32

private theorem packedDeg_eq_degree (m : ℕ) :
    packedDeg m = (expPacked m).degree := by
  rw [Finsupp.degree_eq_sum]
  simp only [Fin.sum_univ_six, expPacked_apply, getDigit, packedDeg]

private theorem kronPolyNat_isHomogeneous (D : ℕ) (p : SparseP)
    (hp : p.all (fun t ↦ packedDeg t.1 == D) = true) :
    (kronPolyNat p).IsHomogeneous D := by
  induction p with
  | nil => simp [kronPolyNat, isHomogeneous_zero]
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [kronPolyNat, List.map_cons, List.sum_cons]
    refine IsHomogeneous.add ?_ (ih hp.2)
    have hdeg : (expPacked t.1).degree = D := by rw [← packedDeg_eq_degree]; exact hp.1
    exact isHomogeneous_monomial t.2 hdeg

private theorem kronZipNat_isHomogeneous (D : ℕ) (ms cs : List ℕ)
    (hms : ms.all (fun m ↦ packedDeg m == D) = true) :
    (kronZipNat ms cs).IsHomogeneous D := by
  induction ms generalizing cs with
  | nil => simp [kronZipNat, isHomogeneous_zero]
  | cons m ms ih =>
    cases cs with
    | nil => simp [kronZipNat, isHomogeneous_zero]
    | cons c cs =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hms
      simp only [kronZipNat, List.zip_cons_cons, List.map_cons, List.sum_cons]
      refine IsHomogeneous.add ?_ (ih cs hms.2)
      have hdeg : (expPacked m).degree = D := by rw [← packedDeg_eq_degree]; exact hms.1
      exact isHomogeneous_monomial c hdeg

private theorem deg0_le_of_kronPolyNat (k : ℕ) (p : SparseP)
    (hp : p.all (fun t ↦ Nat.ble (t.1 % 32) k) = true) :
    ∀ e ∈ (kronPolyNat p).support, e 0 ≤ k := by
  induction p with
  | nil => intro e he; simp [kronPolyNat] at he
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hp
    intro e he
    simp only [kronPolyNat, List.map_cons, List.sum_cons] at he
    have hmem := Finset.mem_union.mp (MvPolynomial.support_add he)
    rcases hmem with h1 | h2
    · have := MvPolynomial.support_monomial_subset h1
      rw [Finset.mem_singleton] at this
      subst this
      exact hp.1
    · exact ih hp.2 e h2

private theorem deg0_le_of_kronZipNat (k : ℕ) (ms cs : List ℕ)
    (hms : ms.all (fun m ↦ Nat.ble (m % 32) k) = true) :
    ∀ e ∈ (kronZipNat ms cs).support, e 0 ≤ k := by
  induction ms generalizing cs with
  | nil => intro e he; simp [kronZipNat] at he
  | cons m ms ih =>
    cases cs with
    | nil => intro e he; simp [kronZipNat] at he
    | cons c cs =>
      simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hms
      intro e he
      simp only [kronZipNat, List.zip_cons_cons, List.map_cons, List.sum_cons] at he
      have hmem := Finset.mem_union.mp (MvPolynomial.support_add he)
      rcases hmem with h1 | h2
      · have := MvPolynomial.support_monomial_subset h1
        rw [Finset.mem_singleton] at this
        subst this
        exact hms.1
      · exact ih cs hms.2 e h2

private theorem deg0_le_mul {P Q : MvPolynomial (Fin 6) ℕ} {a b : ℕ}
    (hP : ∀ e ∈ P.support, e 0 ≤ a) (hQ : ∀ e ∈ Q.support, e 0 ≤ b) :
    ∀ e ∈ (P * Q).support, e 0 ≤ a + b := by
  intro e he
  have hmem := MvPolynomial.support_mul P Q he
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨e1, he1, e2, he2, rfl⟩
  simp only [Finsupp.add_apply]
  exact Nat.add_le_add (hP e1 he1) (hQ e2 he2)

private theorem deg0_le_add {P Q : MvPolynomial (Fin 6) ℕ} {a : ℕ}
    (hP : ∀ e ∈ P.support, e 0 ≤ a) (hQ : ∀ e ∈ Q.support, e 0 ≤ a) :
    ∀ e ∈ (P + Q).support, e 0 ≤ a := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hP e h1
  · exact hQ e h2

private theorem deg0_le_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 6) ℕ) {a : ℕ}
    (hf : ∀ i ∈ s, ∀ e ∈ (f i).support, e 0 ≤ a) :
    ∀ e ∈ (∑ i ∈ s, f i).support, e 0 ≤ a := by
  classical
  induction s using Finset.induction with
  | empty => intro e he; simp at he
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact deg0_le_add (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coord_le_of_isHomogeneous {R : Type*} [CommSemiring R] {D : ℕ}
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous D)
    (e : Fin 6 →₀ ℕ) (he : e ∈ P.support) (i : Fin 6) : e i ≤ D := by
  have hd : e.degree = D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.degree_eq_sum] at hd
  calc e i ≤ ∑ j : Fin 6, e j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = D := hd

private theorem kronPolyNat_deriv_isHomogeneous (v : Fin 6) (D : ℕ) (p : SparseP)
    (hp : allPackedLe p 31 = true) (hdeg : p.all (fun t ↦ packedDeg t.1 == D + 1) = true) :
    (kronPolyNat (packedDeriv v p)).IsHomogeneous D := by
  apply kronPolyNat_isHomogeneous
  rw [List.all_eq_true]
  intro t ht
  rw [packedDeriv, List.mem_filterMap] at ht
  rcases ht with ⟨⟨m, c⟩, hm, hsome⟩
  by_cases h0 : (getDigit m v == 0) = true
  · simp [h0] at hsome
  · have hpos : 0 < getDigit m v := Nat.pos_of_ne_zero fun h ↦ h0 (beq_iff_eq.mpr h)
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    have hlt := (getDigit_of_packedLe (List.all_eq_true.mp hp (m, c) hm)).1
    have hmd : (expPacked m).degree = D + 1 := by
      rw [← packedDeg_eq_degree]
      exact beq_iff_eq.mp (List.all_eq_true.mp hdeg (m, c) hm)
    have hexp := expPacked_sub_X hlt v hpos
    have hdeg' : (expPacked (m - packedX v)).degree + 1 = (expPacked m).degree := by
      have := congrArg (Finsupp.degree (σ := Fin 6)) hexp
      simpa only [map_add, Finsupp.degree_single] using this
    rw [beq_iff_eq, packedDeg_eq_degree]
    dsimp only
    omega

/-- Literal unreduced Pfaffians at `tinySeedZ` mod 109 (sorted descending by `slot10`). -/
private def seedPfRaw_0 : SparseP := [
  (4194304,103), (3145760,3), (2162688,95), (2129921,6), (2099200,19), (35652608,104), (2097216,97),
  (2097154,95), (69206016,23), (1114144,1), (1081377,5), (1050656,6), (1048672,3), (1048610,1),
  (68157472,6), (131072,2), (98305,8), (67584,10), (33620992,106), (65600,95), (65538,8),
  (67174400,13), (34817,106), (33588225,108), (32833,6), (32771,8), (67141633,108), (4096,96),
  (33557504,2), (2112,19), (2050,10), (67110912,81), (33555520,104), (33555458,106),
  (100664320,108), (128,103), (66,95), (67108928,23), (4,2), (67108866,13), (134217728,99)]
private def seedPfRaw_1 : SparseP := [
  (4194304,95), (3145760,106), (2162688,108), (2129921,6), (2099200,32), (35652608,1), (2097216,86),
  (2097154,108), (69206016,106), (1114144,1), (1081377,4), (1050656,6), (34604064,108),
  (1048672,106), (1048610,1), (68157472,103), (131072,9), (98305,5), (33620992,6), (65600,108),
  (65538,18), (67174400,1), (34817,103), (32833,6), (32771,5), (67141633,5), (4096,91),
  (33557504,108), (2112,32), (67110912,107), (33555520,1), (33555458,6), (100664320,108), (128,95),
  (66,108), (67108928,106), (4,9), (67108866,1), (134217728,20)]
private def seedPfRaw_2 : SparseP := [
  (4194304,99), (3145760,1), (2162688,77), (2129921,103), (2099200,15), (35652608,1), (2097216,89),
  (2097154,77), (69206016,86), (1114144,108), (1050656,103), (34604064,5), (1048672,1),
  (1048610,108), (68157472,2), (131072,71), (98305,103), (67584,47), (33620992,106), (65600,77),
  (65538,33), (67174400,9), (34817,5), (33588225,4), (32833,103), (32771,103), (67141633,106),
  (4096,107), (2112,15), (2050,47), (67110912,17), (33555520,1), (33555458,106), (100664320,1),
  (128,99), (66,77), (67108928,86), (4,71), (67108866,9), (134217728,93)]
private def seedPfRaw_3 : SparseP := [
  (4194304,4), (3145760,105), (2162688,104), (2129921,1), (2099200,96), (35652608,5), (2097216,8),
  (2097154,104), (69206016,10), (1114144,103), (1081377,107), (1050656,2), (1048672,105),
  (1048610,103), (68157472,106), (131072,106), (98305,98), (67584,92), (33620992,107), (65600,104),
  (65538,102), (67174400,103), (34817,107), (33588225,106), (32833,1), (32771,98), (67141633,2),
  (4096,6), (33557504,104), (2112,96), (2050,92), (67110912,107), (33555520,5), (33555458,107),
  (100664320,104), (128,4), (66,104), (67108928,10), (4,106), (67108866,103), (134217728,4)]
private def seedPfRaw_4 : SparseP := [
  (4194304,12), (3145760,2), (2162688,29), (2129921,2), (2099200,92), (35652608,105), (2097216,22),
  (2097154,29), (69206016,8), (1114144,2), (1081377,108), (1050656,1), (34604064,106), (1048672,2),
  (1048610,2), (68157472,5), (131072,21), (98305,10), (67584,91), (33620992,1), (65600,29),
  (65538,42), (67174400,2), (34817,107), (32833,2), (32771,10), (67141633,2), (4096,5),
  (33557504,4), (2112,92), (2050,91), (67110912,105), (33555520,105), (33555458,1), (100664320,5),
  (128,12), (66,29), (67108928,8), (4,21), (67108866,2), (134217728,2)]
private def seedPfRaw : Fin 5 → SparseP := ![seedPfRaw_0, seedPfRaw_1, seedPfRaw_2, seedPfRaw_3, seedPfRaw_4]
/-- Reduced smoothness generators (sorted descending by `slot16` for witnesses, and `slot10` copy for J4). -/
private def smoothGenRed_0 : SparseP := [
  (4194304,83), (3145760,5), (2162688,105), (2129921,22), (2099200,39), (35652608,98), (2097216,81),
  (69206016,49), (1114144,2), (1081377,5), (1050656,6), (1048672,1), (68157472,6), (131072,12),
  (98305,16), (67584,20), (33620992,103), (65600,57), (67174400,26), (34817,106), (33588225,108),
  (32833,99), (67141633,108), (4096,96), (33557504,2), (2112,108), (67110912,81), (33555520,1),
  (100664320,108), (128,30), (67108928,106), (134217728,99)]
private def smoothGenRed_1 : SparseP := [
  (4194304,20), (3145760,108), (2162688,70), (2129921,16), (2099200,32), (35652608,13),
  (2097216,14), (69206016,108), (1114144,2), (1081377,4), (1050656,6), (34604064,108),
  (1048672,104), (68157472,103), (131072,36), (98305,10), (33620992,12), (65600,35), (67174400,2),
  (34817,103), (32833,105), (67141633,5), (4096,91), (33557504,108), (2112,32), (67110912,107),
  (33555520,98), (100664320,108), (128,24), (67108928,104), (134217728,20)]
private def smoothGenRed_2 : SparseP := [
  (4194304,101), (3145760,108), (2162688,68), (2129921,91), (35652608,104), (2097216,66),
  (69206016,104), (1114144,107), (1050656,103), (34604064,5), (1048672,3), (68157472,2),
  (131072,66), (98305,97), (67584,94), (33620992,103), (65600,22), (67174400,18), (34817,5),
  (33588225,4), (32833,6), (67141633,106), (4096,107), (2112,30), (67110912,17), (33555520,7),
  (100664320,1), (128,11), (67108928,68), (134217728,93)]
private def smoothGenRed_3 : SparseP := [
  (4194304,91), (3145760,93), (2162688,73), (2129921,88), (2099200,62), (35652608,1), (2097216,32),
  (69206016,107), (1114144,97), (1081377,107), (1050656,2), (1048672,8), (68157472,106),
  (131072,96), (98305,87), (67584,75), (33620992,105), (65600,16), (67174400,97), (34817,107),
  (33588225,106), (32833,23), (67141633,2), (4096,6), (33557504,104), (2112,21), (67110912,107),
  (33555520,9), (100664320,104), (128,2), (67108928,22), (134217728,4)]
private def smoothGenRed_4 : SparseP := [
  (4194304,45), (3145760,6), (2162688,8), (2129921,22), (2099200,56), (35652608,107), (2097216,72),
  (69206016,12), (1114144,4), (1081377,108), (1050656,1), (34604064,106), (1048672,107),
  (68157472,5), (131072,84), (98305,20), (67584,73), (33620992,2), (65600,108), (67174400,4),
  (34817,107), (32833,91), (67141633,2), (4096,5), (33557504,4), (2112,19), (67110912,105),
  (33555520,103), (100664320,5), (128,38), (67108928,4), (134217728,2)]
private def smoothGenRed_5 : SparseP := [
  (8390656,58), (41944064,108), (75497472,89), (7342112,51), (40895520,23), (74448928,36),
  (6359040,70), (39912448,35), (73465856,89), (6326273,69), (39879681,27), (73433089,21),
  (6295552,47), (39848960,45), (6293568,29), (73402368,40), (39846976,101), (106955776,27),
  (73400384,30), (140509184,94), (5310496,46), (38863904,19), (72417312,11), (5277729,89),
  (38831137,56), (72384545,94), (5247008,16), (38800416,70), (5245024,84), (72353824,93),
  (38798432,58), (105907232,105), (72351840,16), (139460640,60), (4327424,76), (37880832,62),
  (71434240,40), (4294657,45), (37848065,24), (71401473,66), (4263936,28), (37817344,104),
  (4261952,45), (71370752,50), (37815360,106), (104924160,49), (71368768,30), (138477568,103),
  (4231169,87), (37784577,102), (4229185,89), (71337985,33), (37782593,106), (104891393,14),
  (71336001,66), (138444801,54), (4200448,96), (37753856,92), (4198464,57), (71307264,103),
  (37751872,97), (104860672,64), (4196480,30), (71305280,4), (138414080,58), (37749888,74),
  (104858688,70), (171967488,64), (71303296,49), (138412096,96), (205520896,50), (3278880,54),
  (36832288,59), (70385696,20), (3246113,15), (36799521,104), (70352929,33), (3215392,43),
  (36768800,44), (3213408,78), (70322208,17), (36766816,61), (103875616,52), (70320224,38),
  (137429024,81), (3182625,7), (36736033,13), (3180641,54), (70289441,85), (36734049,80),
  (103842849,34), (70287457,105), (137396257,17), (3151904,85), (36705312,32), (3149920,31),
  (70258720,65), (36703328,90), (103812128,67), (3147936,22), (70256736,10), (137365536,6),
  (36701344,65), (103810144,81), (170918944,47), (70254752,100), (137363552,35), (204472352,23),
  (2295808,105), (35849216,81), (69402624,74), (2263041,62), (35816449,15), (69369857,100),
  (2232320,21), (35785728,89), (2230336,89), (69339136,37), (35783744,3), (102892544,45),
  (69337152,14), (136445952,39), (2199553,56), (35752961,53), (2197569,53), (69306369,95),
  (35750977,62), (102859777,33), (69304385,98), (136413185,73), (2168832,55), (35722240,71),
  (2166848,53), (69275648,79), (35720256,72), (102829056,101), (2164864,41), (69273664,37),
  (136382464,30), (35718272,24), (102827072,76), (169935872,24), (69271680,9), (136380480,3),
  (203489280,77), (2136065,39), (35689473,103), (2134081,39), (69242881,21), (35687489,82),
  (102796289,95), (2132097,43), (69240897,80), (136349697,107), (35685505,79), (102794305,83),
  (169903105,83), (69238913,38), (136347713,3), (203456513,59), (2105344,72), (35658752,72),
  (2103360,32), (69212160,43), (35656768,91), (102765568,30), (2101376,32), (69210176,58),
  (136318976,7), (35654784,23), (102763584,64), (169872384,79), (2099392,90), (69208192,100),
  (136316992,71), (203425792,8), (35652800,8), (102761600,54), (169870400,11), (236979200,100),
  (69206208,87), (136315008,31), (203423808,96), (270532608,57), (1247264,33), (34800672,73),
  (68354080,51), (1214497,95), (34767905,34), (68321313,55), (1183776,3), (34737184,44),
  (1181792,74), (68290592,27), (34735200,57), (101844000,97), (68288608,41), (135397408,46),
  (1151009,104), (34704417,40), (1149025,71), (68257825,54), (34702433,77), (101811233,85),
  (68255841,31), (135364641,33), (1120288,54), (34673696,105), (1118304,31), (68227104,107),
  (34671712,86), (101780512,61), (1116320,8), (68225120,18), (135333920,13), (34669728,5),
  (101778528,100), (168887328,58), (68223136,107), (135331936,6), (202440736,53), (1087521,84),
  (34640929,63), (1085537,17), (68194337,68), (34638945,42), (101747745,70), (1083553,3),
  (68192353,86), (135301153,52), (34636961,93), (101745761,82), (168854561,40), (68190369,30),
  (135299169,60), (202407969,70), (1056800,74), (34610208,9), (1054816,86), (68163616,31),
  (34608224,40), (101717024,5), (1052832,51), (68161632,69), (135270432,70), (34606240,49),
  (101715040,54), (168823840,62), (1050848,20), (68159648,58), (135268448,89), (202377248,88),
  (34604256,73), (101713056,62), (168821856,40), (235930656,58), (68157664,13), (135266464,82),
  (202375264,26), (269484064,74), (198720,105), (33752128,81), (67305536,74), (165953,62),
  (33719361,15), (67272769,100), (135232,21), (33688640,89), (133248,100), (67242048,37),
  (33686656,12), (100795456,45), (67240064,32), (134348864,39), (102465,56), (33655873,53),
  (100481,15), (67209281,95), (33653889,73), (100762689,33), (67207297,102), (134316097,73),
  (71744,55), (33625152,71), (69760,53), (67178560,79), (33623168,75), (100731968,101), (67776,45),
  (67176576,11), (134285376,30), (33621184,105), (100729984,87), (167838784,24), (67174592,54),
  (134283392,56), (201392192,77), (38977,39), (33592385,103), (36993,84), (67145793,21),
  (33590401,105), (100699201,95), (35009,9), (67143809,61), (134252609,107), (33588417,39),
  (100697217,57), (167806017,83), (67141825,71), (134250625,17), (201359425,59), (8256,72),
  (33561664,72), (6272,95), (67115072,43), (33559680,59), (100668480,30), (4288,75), (67113088,54),
  (134221888,7), (33557696,84), (100666496,80), (167775296,79), (2304,36), (67111104,88),
  (134219904,107), (201328704,8), (33555712,74), (167773312,16), (234882112,100), (67109120,24),
  (134217920,44), (201326720,5), (268435520,57)]

end SeedSparseReduction

/-! ### Kronecker Verification of the Six Degree-10 `4 × 4` Jacobian Minors -/

section SeedJacobianChecks

open QcrPfaffianSeed QcrPfaffianFamily

/-- Decode a fixed-width natural-number table, least significant entry first. -/
def decodeNatTable (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, data => data % base :: decodeNatTable base n (data / base)

/-- Decode the packed monomial/coefficient records of a sparse certificate. -/
def decodeSparseTable (base coeffBase : ℕ) (n data : ℕ) : SparseP :=
  (decodeNatTable base n data).map (fun v ↦ (v / coeffBase, v % coeffBase))

def decodeNatBlocks (base : ℕ) (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap (fun (n, data) ↦ decodeNatTable base n data)

def decodeSparseBlocks (base coeffBase : ℕ) (blocks : List (ℕ × ℕ)) : SparseP :=
  blocks.flatMap (fun (n, data) ↦ decodeSparseTable base coeffBase n data)

private def smoothGenRed_6 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317744096597943813339571864976191764402321016780431167678000056726149581070797448724605884715324426675002281602841743765839800483620882485521076893463686738620480913847116526683648715819399298945870364693639021552494683771402178687586604726902893858848283289492814819144286702317716214112017002113726478310319159424786428648460458994308481123),
    (32, 8124690413625192082748760859324799125377879652557950892636353333646403896018739583176172578353958670711852405072384633965365703717267506632096577256125918976081115231702168594978285267789897280295556786911562275566071328732784444157015600826591281228025807082482353219141553896151316456068028298933952438320176418256009511890342339206673126666305),
    (32, 8005442938828397983787625963391730199335858777077999718901837974896699476521906940681015954247537747735304467395258080753937010715038035507712277493981745378416276857363984951931517984686880026225447799651146636698152174506906049485587364220605454509729841000551712989936582865204531842792276908313546721377416991626187423434941635041054297423903),
    (32, 15543237411284341607619199141845367317828632770536141676343621530061029526995783266327077362147197278066899203923379970598043649112800140572424730696827949962594732391170502309097531887257419307182133591372877633204211028935377888694435767246490747133935125645016914614182093185509976112954652133777665648646811949766989951733374552124991883063312),
    (32, 239661829582978054290561021131802088546842824875049953451225661348206914460439662811434004489570963330359740569907128222074639564764082299769439748340424581459168752805959289955098860390234885868527556660206169979181032035951606688882438096842757224075552909355619488104698715788881556031218114127339566850988168436448172690979493662792434319459),
    (32, 3957810003000297981448513882341988742077113906113948196333635816881916101415653564386518650783306197127825808592981619606772092877278502750202930429035434068727979471230123609533525066295936895953396435700798384083849166439868462047423173258910681302506765326832117232258372497885811179240562335236617503354616133127467068580249915620876979273777),
    (32, 123462624028751909463477027323048513593653688365875896573198582036167350638999884776424512413442108893706484476216976342817617398648755188606440116956333048805912459989216946477093587099806820694141477801529151324045762319492387302845033754147373015270107549100104731279342228715888563237662013306698292550635112958884406499096165817594935382115),
    (32, 7669176269477542704737281820531845937424145791005681391394547248069695287428285591783781431858097886156098070711382222918189765425720032506671009822833343930718430838679826037643640641997024172171801648921010299138556138749106785650506276742744768342432019167964553777428818829895190195442594153210044381383883905031737599754720666297235365179627),
    (32, 3834828899463379373219116985092362620040808126053928023190587964321360739112617859435469904402921541336092856684378907236366184385196941668905419528261711045898829196548083373279543069358404195007680898013114874364255834903782545185624467138802009866077277153507438291816816798317234108236817951248049071470367971969573810018544853588976018268174),
    (32, 15300563872983580454021867224781995616802981262707432389604661109573316363110193771871780230029412323345408642528206995956305022616121537938073816575469079553240508783874290678776334497481951570250985750352017194944425797805402021101954525108815674186180941581981825493734545384943522569095321173154462499767277017325766147880179229409359360819400),
    (32, 488655240643246990215564236760566538342232023355480500155321816040084076653869538685842548680704461453684773050068619440981563559925899956007227442981285136436734540349186828694501997170320037289708075065357157642757130069934873042241975362725944480987183410050703118530365192647964825104699983343585624703096479372539648547189327222003474446),
    (17, 8498209915990949034334988671957760949362639383486567303740000921554437656398880901136066268017266664356243179970882363139057353109013928624253335330772792836737000666168267818098245717)])
private def smoothGenRed_7 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 3894516973066101677683965413025003856101402678232422138962942888390322133304745367514704323184964901913347718218564649219924705872952450095399713585243802352490713376630472129954165664942834826267524525017377195661798458009196794658044675617645210934325884207817270527177645736174780336111113164687385391778982034460095940468487776894981),
    (32, 2006532951392044702736255583261981856202153135163145905144608232987865093007388802160532282408561999512163965294932211189204784961753790618439262356225926014601192211063401612002257329611138102991237187667718119423385483451337712285284943817169572913409549791897224740829408449393100548985944725667249706446468001344186557789310390632532),
    (32, 177341186475761414706266895977975272794932202450414883978114834138437581988364327513528955172368032132129719945424202466635369706417725355945428875993532719975377210662270602606020734159307942651663924220086466240832932037391715538574851063602072078104735810930005816348097285316754494647661743512182107672598672824277538453336300462163),
    (32, 1947424875719376730352684553179033622894625912335549731867526820701749018407910420836517645141614838477292592819606509296388964376973177224995836177792897577176237338834633111059829930576326211135899204050231946412642415670877244718960925529899495104005589665635624389480232892239824643019434799602595732766826663701467685310784698585295),
    (32, 116599833973050560154523424458199544346742114593699484116110491652327297392430277883605045794456728712315784684035931793022615142662668287099988063766158111566155236891200913959791677829135912133355432273257645393613628115090629543343960021319315066322307949206886480624825500720680990546963353103300708392832416512607761788016974499879),
    (32, 5454115393079334940897826781622639063224789581900588398927128494325649089417842139579267055689742911698201895536855918346254473827697788442073918046781342899824279048583244087930360860362721425346467338778362666706650753707242915251979245386259939007737525612649410685400932392376003825573137040139707457216072921401122955514676282392764),
    (32, 59335591712634082838378932358273245707378654633706527252116255145184428147218154438092785943171248471093216655496344741712836558088299697945771902919479725249075941745816254152617140134749531223899380365418441055666468754527243342361985966459831599577059402733119087635722339110635315127679996255714956680026509518297167699664047309017),
    (32, 10737735327687715234557794667657647913978658005535518177009280664812242754168906791623740085309025575586236075294704542119601102643843067391947365648286145550017406741536418311610534284742653258062335712224501414630452003767293328662456914217625179429949966366633346620144618445524982963995671501497225686655308796854162485182178712236050),
    (32, 3564396081975538568120504389469799278515810610169537556068253466680057764058275706630900223121454390323712874003151901803070627072466808123328820321867416742248879070019052502331672578841861536645281472395358037882859989933206423160614071357047168587967674702068738671875456214695597056818266550435541318874224420821382143304571511906336),
    (32, 3560922258358582548398439572700837347791674581166045078428035845362981280353773431547651366306330561957489060300179577361446588652667916920409610939979905953463209830030545740138191652120470978578113774419338254515168893496984399685436599500219250945344662456410687831164374291906113619731636563503277314908298271724304178419255585685592),
    (10, 1146750953989983179989879441810952916552016664660916446020145684911757118737954225445204054738234235052128)])
private def smoothGenRed_8 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317778813404379585263282659285351955932779150759824823059535314242344532759954836051377556054247876145609714733726006588261901611804561329659317717973631675906794018746381857148045962056532432333015849582573245761467477906317637004141891586050566953448210853510458649946893558631943740682165055010417757247632077241431992611751439967709298722),
    (32, 8124690487509677573633948621225083466590943174950592889828732066637933846693658816493788391373961330619665085532630210101983020804034858334843481012393925783921544776176770016455364674611326612787176383677354557219918250785383702259374160604303872970140995720703073413192270729411649755903934482910888847278969890979689790474780830729756643176454),
    (32, 8005442960192586559126941814146163607571873121599587116347861570562796186595731675791507458869886874812326485852891495156901168473897121620873382769846157881272463245595691772288615968934530579821795199463204854538667269014212410644421372311106764561740806868484452068825694109944812387028434188392596011472016416875153244419270757193875254935583),
    (32, 7896703773275017680880739130119357775584233983957438707482926119724088089185506371213463562742014634737607076147687811385690468142366941073727857569217279163891110439418231258092586013335206154541869088776163388231004128756733524459799444459562056167047767653777981252987843189551444739574112623166071861688367299103501247653416389114906326478954),
    (32, 239887909265408813525494025628396250560452746456694357025829296200897631158133205111984138651784447975064858679344262208832082251637764384725476648658369814627353368805804099068167055385193851989794740268285200262258515421374614765480453489698825643385191758825236435745935624811912168735374218606098117868892295994252496233812923915114056253644),
    (32, 134656160856983501708953244192164868517759350656962077281077420150282377269849853498139557836181234393488612481740365861142975452125704944068635883973847126740008180584195288214853266367482249135642702876129409853161782728131777820393959148352321648013531183873986495676373084705871357860725755196888283089331214048237822920708985446849785495641),
    (32, 3946842428852144095956907972418776843844552906909320245707191154295129783449925849826813850848147946795420467284650238896240836307808664491811871238901404324242918880899706808958288836792823136021495067329828351881133454862285066026532242752034419107050312581384183391152220446505336548980040247561505134421020364175215662598422840081477527670880),
    (32, 15412577342730652068764197843552893958083101930840136752225515106543977672780268616154940423118426386082179442691727675608467366664674635448762454538991312851583878809842051851604868162800246968755166302086077154595898321644498322470906909029693550048035007147360614613768339434370358249025903658254419816998631278624735012558501748509340588183684),
    (32, 7654256210951314594873257548540941533300122964663636209142195435359088122120686057410406791707644530425045630350739016542134833919242971777795393602534433703764663538418919832121605483868423948339107674792188101197518286003533232628239678013147462858854663173979443788998219201120906563970924344577283071074228786544612481585361324767504551129092),
    (32, 3823642406586156278462181515926084494051481493077906383038461166967496499694258822298422485533848389505483319043925257061373235342448432381166657613716038279777476758031190097820287332946961660230194533360310035219759078895829609182647295934239341010428258368591469520048247843216193651706454328881330151542723184874634294805126547730885423407188),
    (13, 381072913105629627584249069443986222680850789212465477734550239710639856045611781449560278567803898757847080122967948222013709941538627666002)])
private def smoothGenRed_9 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317748547470564501869310215360927895342191115856990660370250105577187055728563358059548948628874481182247773396986576702332274874247768535235161199119694682502881368957901515632209387658336074463098224097265728843918024710379053583064455061425971993243753350355832006731454560687429905781651731741615466659761989830802137070486034916812521490),
    (32, 8124690423417111845675368190183894211371345251400693725301247922916346005101978897912347702025043643563430289280000074933141785135707327222078293089419679424027878302978636161663087149718370286224137684768936786763377004474653594442664298291839437004857354277798558788691532207952426554125014308127802669412874956028063308227892806673510644592718),
    (32, 358909274113838336779822513176968927123428767375042487525152426436859299267466921166115321725610592683478220560067696910900569745203945045529266578702345683428581787074325240350440713596478868384797186544184752515352395408541116433617526505416943122763247736118509063774106185439527999657892700915558082689030292353152038683182610186039244095497),
    (32, 11720083606528357135851429020233640660726647810139977245032155433547732841595686219461122933661809002330246399052827827886382374690702553044126846362803653213519666975213192280652182067333873451350758224977212707998560093617185252346788094915065461913273119382330271793520210969469460213886626424190235804207250490391011417516052637671055929380941),
    (32, 23182311017526937116563717851091364858671778562103598042785035430119297317863841819518925089950185922625611123197848221860192377025155662165382159790523716705190486996278389955026095184539791416350550073715295608843474399907428174275211774910156541325936543605741999141137390772821218503971028121274478973259259602922484861501290658823133152157835),
    (32, 3958036082293238332850005100559432375967039930286974638563941821948058482362170126166266226648850128658791590498919893832993018252816034978526123587298093069385208754218162588739409872311376925003430318845527395059736470752524017792580848188008035825050944583220172183827057561468315207621664982140290282806514748210209091968281892714078035509356),
    (32, 123688644570173676916698869884116356753631999972958158609711156335622677037070140886754804145940558374702919762256422905758387032960204908016889019487732646816588044567740674412580898783941499953348442395933479495567318341829862211764086374336958815553003562127176103010099246913304303006115408419317761422955738689988561181535607900047646404642),
    (32, 3849522922982849913342581932613993665103287667591152294631437888581785992874412130911718017365195481383257271845352325538273113155413807984283936034726590098757677507801138260023386624000501628537262577506792899279033681013671508852650281917263308876627706397475828464139662002331489727591592603989728593945444196495168200188557275449066965700822),
    (32, 22954557538642578595971649381724241622904088475816401719379277825977775682345880121033278627082820466355001821606207939723791094442131584693711173313956103459460684366319994381867571735431905630024691935977716945356715383501137582407537199085914911970064437956528694494726295757525056975889119712067908209201245033505410228672774673214255040299173),
    (32, 11477410014817124542515303934333597744267247129154832722197378038681512951573694207405183619717018107519040735770352153577939215010045534523090363744250547221434252737724319388228455932592472901855295483711695100600293414622285350409597170894614279956605837785386232039254090737417679705564035810163847023999772041541187806403915983793430452764843),
    (32, 3824094584755876507482701879405375806146210834099243171914956096852847779355710306706814586916625239833280450223579433221595907715667165781940971289295877291332060830638845365048397252939905717857239784301754851137688299865575035514626527446795003086737105506187015761053417494210559648402415144744620584690411280102006848866164167139968382279764),
    (22, 13023468831162962873081272958945218203618227520550030191004182848581231040480562398669192812663892732126934035911531772552670579131892015261335807624145611516892589003544410618942152589187986258787285901102037814568482635872923809710096459)])
private def smoothGenRed_10 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 7455211657662877988094683401993859711381335709046711223121765980407532756991723059685371335744012381374619321830530921500522553074046924983375699847003521401374875035167948049057124523093654010275080542916898956604773679606517579030356141929948826446008026169562039049700216386533766399557098789584932297702889127468952665693528921210939),
    (32, 226132954817813283633535587629335558261117376883488624902232020247146297048984731051998347686673559060945093045530765870578426373451540318681745450996885534662929633788119739200399102739816936222849227701494289139589476203288280067706594316876302161454294570362129132276351580855176919275912742089765597896517114293190165381417552318467),
    (32, 175602614203270361702271958481752614687642968148930507101992888985885211784766702500414046443942713504754583071586760166104516527818003931760784577733517895435791599570390403945746384838037777076043032040353944817267540683129848737619589948100134626595232755757552081064816419142211579436833177301201823206754379342638621906563091398761),
    (32, 3727719615297822297798837897347008295537439225161248440626242789408275090069739595680829123737473880422955989279688030538780056218343514461181359919222490717410784521746915230292845312076819514939037019189639698374644837008290636314055326156853435491732054329865423293008591464917666637329833678025694799870983068734540032714446309953636),
    (32, 1896894541788916705088409902944414402848393329592273439798466228425112310432914133238612791968630815507601631303749360150472426343198201901366391738723968247730600422603386570166212859076086575973351565108080061530296337041293563430721928642516419083438606730500745391725085379858339948337244332385164224286417899992461674965497362518103),
    (32, 9014810080992269770738125725931762852219707096969499727231685240262869876108836269984520482905166155152955519606159848319324826278702384890949592201892897563635628629225632590317953037199209704358078658761943652407582170182807087538552147079534425321473625802905153761383674100847142462108400648254585622481624111521225582009086875140237),
    (32, 59230321037653032162189587093728517450480272778277853814166286544123156773577644711292970514493279996269035718178227135781587168632718199539407516564598517358220189696517622727649707398022922612144558009587255577723657199810283742522395286959163908493734339474903392568888020433764814025158660042142061930982937436889783246788440907975),
    (32, 13912375068896636484207295882519321326483619723825524328648077617064853567886939894934738513086539014299500558845705183212570972619805532636264453887117355800676822799913465299284312877995029831107360718577367889324625508705901795840334890269415125452109687838912566668116070408229620611955444714199619108428671218560037890881877192805),
    (32, 1783996111567871938073724071499943276998399434172030447895453359830662777247286373854499566452568509992163815661806947872457453183399991328931841633585006395888716548032593660236426343737826561118007356391582566215802519528964612531550463248729057955679524815852823696902509518834773823651167989119931935418989922566184246615788845277328),
    (32, 1780522258105489254174236024148378059845068590816777113091743205307781037497782343146765396703775535198596595750370477343176881441964532860061716692935166152497464086192794455952522050949568761046558167587495498134711933356074912115465679486844324835772503689357840761761766365515074202466041211069923123364980654349507975154816380182609),
    (10, 1720125059322518588408177341898327319896168519356612584334877364282110006925038260953418203476870482509863)])
private def smoothGenRedData : Fin 11 → SparseP :=
  ![smoothGenRed_0, smoothGenRed_1, smoothGenRed_2, smoothGenRed_3, smoothGenRed_4, smoothGenRed_5, smoothGenRed_6, smoothGenRed_7, smoothGenRed_8, smoothGenRed_9, smoothGenRed_10]
private def j4Red10_0 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317832223875820101281104185850245329746534271692245751355660547875333968151359223449444865066491139322889441851852910584193750284717732171033310617093039087882849606382431943554954441732298262807021372347738389214193133400841936529970919924330753440994556283167511579099869578954439872322346440724736700727961727985520107749300768304871505978),
    (32, 8124690394931527077836268073838221932699007533996247120080728324409593137429661280768364374204584452322659441467589979210930353584418793650780250535040301514202269795874324274093034525637401470761282019124093504517749285561615139936456272939263349257324817923698551753521150964476189623149338670917709104684443555424714269384014934167308963164176),
    (32, 358909280345060005049443457116718061382953111583099269869062876661454418324663955270858510547629741100779482109037393972151779797104785970289564055388276863207009031699790116159109963032319501134520862128266667703508122008769472012062173898962474454368633133143426383453294041982192766575887148448318551136776514830194823375322304533567631523898),
    (32, 11720083617210451424330291166686219431441239387741389085324829838555266784709646189554763068204576458236883249806494575762435880394563597331761706341697755851838784863138197734043889489902645442712186868996770529836551447405437157153218854425304645052363196381284607238622653610848210755433677403916580850090435302971754774630364613414141462843457),
    (32, 23182311043341998311360148155742084770509075238340260036514901667901970080272703907122562056352733285280769223258117829708352398098584894009668090219531767995418788114703569938699601185471399292247891592523757323655878787148593670968110972041228531422044561354561855902679932059270043755781782533508019695769722953141088973098858394056961128669410),
    (32, 3958036036894337607614734683252552851242061165464334117381007889623847731507346225593420080564714266922048485988281047290033301562245808743978137774610118316629546425831548904397234837404997869531031214562354208089478671409839952297008538431938298104044374461169635077957972035605141538254845894171963229379480515921980408973445467313229330907208),
    (32, 123688640119301057083116249510409235111730422019800345566057720223100905809132834928243005397224378524451113709874803023858760340957532043800983781669629216395453283132731079712790845466856409977988681935948939396731968289988270194475618445456392473955514460289255600606323040677432132896265273403570958834309340014899386161643281843770993422410),
    (32, 26882490855275161972260526991932079402263666383082051409071293238205485064450372186762413318349389067361626266263689891193807497526725463503404880386741177842693398002376578571893357740681661265248443449085244132921254265811329550284528749284348756769244603243301479399586596063969868717445617404257715321266486719089175073281057026036592722579652),
    (32, 11477636143180935422642789463899822708367459917975940275941729772807805924924253309005854214625420354166321139744294291078859144651293719100502225924742040133195226465928107552916297950312225388046097514176533280232692565172576534399998202230344835980998852060393104504056881386845948797707929503192296153216265725917303212692692293293397839474701),
    (32, 7647022277115554032204170866924336041457302040614671001247308581466034837925895018408844265779854552590878732262110018628942022080108534775584438046039643830514804492613079510803789234222752277120812595989404368658055198878898470935300769554872533654568578105802001435051632759396881603910414211539228028985217980799162886380240660685683064856621),
    (15, 1799565949872104901826976292273700350193276567826783931909881782770968849925677351467431649472223305198753428800674763476558427176054006877818255627488637774995463)])
private def j4QWit_0 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 167018235066107709846974516391138649025388196374776085762216866236419955520301258406702690624637572643136449857108978783465700292100228192871749314182657301115839212702444296877176984085333489056224102361086588749435665907732871592110207591868393365651420118389499525779364092390862175605360948410720910747677530260280587222451707183114),
    (32, 3673708734342640384980394762983342097899665804224199203245144423196820030182309645929518584704927013740893587190113033531325426444793937864892748088242755585773763897385242508102527148939125266167802763005378109226092459157062150145100951345081555451294607457754033396777036783997072812678032866697294658338489466326394369421811896291428),
    (32, 1841256919479850835418926546283015097542377999008682450929017843092014237142646162527977536783822088601225942116570563599586614926382014281495468926260281543930751505869742512445100251204826943054279733441975578917038796751795567831695697929315704137659782102231382405354698002130230716410055076804181925830191681063589717357713948672219),
    (32, 55753103021563588837389829032257379381013338408268205318086394614345512771648931617872800475804422334333471832048215143188654297546699939181589770769390984016298448800037962403396145967330291048445302621565183107047259410872930246767250273691770310345957789488894092924028573156799440273706061616511933217367567667146566930215978668164),
    (32, 7124876866886528830848300207682147816324870369768557809927937482076214209537112913398985383206612273989219370448253962981688837127198993562952862337187632528686027190513928749095665978052545122997442164625033268726633011380183157191498915338411148406008913859380024426739212214822603527342967606477228270873064141911728848465931100500270),
    (32, 3560708313749212954059136662077441689215070730336621003376031249878035829803084430794890460101341307124929988908711291893082603591739175827317222481513788600549178978575326953711521796575540487331584787599317394604457147905430232842969263095334137264036038468852189971608758254573139739980409802949334804083195943210934619019888772522140),
    (5, 35917875787345791864664018206185277952405055664570684)])
private def j4QPos_0 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 25374873733338128859355289772289843070969937881628259128113190761848445237361694138827189996607542858164207713049519071929411538433592011445994323817523185374219029649082664921809592918753715722462829968095762879549090103493003710571879058296678606778738224029593901303483862084943800979426724628640084168294848167970009783895408470920837073213516931868362261756872817030539252171158962063960362727915201248773528668784699303973116624559301153674415725325757420399290776947213697583772114703),
    (32, 13066276738099065594288325159713974394171204783061892618037232442883396325658515528626227597878714308643618908141256323405869179024337645214907855131148076718472029333036628326344258601994772253885591333257226172728849052041964615493189421825965012359518883169530013031307673162322761167979158085015990994925778823890424853973545208517732788246374130869566156103289459866783452185820703453202279114150219647986740197649880979217469120935721001662357644560983362647342489074713873426741215117),
    (32, 48533733955579544802540732358060868733740074036057513462334082944553793214740301581190721311392172977572221057215617237544672675530078362850777595508004165758826500446405184241615623528881979361342356108132667619770788036547624598253925005773584405231950633829881516898571480428622024243763605964480230006940092808864544988390012571103970112977929056647899025398640744560623478549701308956833302253265608018565933504359751711602880646868928141853712472404877431256824267289490897066264776296),
    (32, 60423493519031782835439746014337252774929014891463978532631706982655000361247139097115541263999808913708426885641693506872880592785789305250236945488906581060367969545028567406857386247276069814996811322345433318740481550258891286394511328393553006415687778027588496356076582216771646844118163094849984419887217937378006674000675538453155731034966067734758469170395598638760318184771191240896293009689660184149562475038755935509572856507544178584042209059714027062333850244959998479587911039),
    (32, 24267629700600263518457433638486970917387681366750815170294287184947877258449820036569317705090048461475734604501318648035907998513052302334224118426320486044752913099798995590125038331246146543876357045623002446459518124714930541274004594047312094169979725188475767610446375640048551373520775689395840765424835172820493024087057410223010486434118247213634862190801881943839014373119629976725026178249151094294370127940179365715158504802512336432168225648875404102325444307123674808974387102),
    (32, 24255246695826046936889618767346190023211639752477625181186773255749364854779901658160977117676220461808333687083458138129308663091719770043609295313154668598944479062216299571687388570118124929064577724359347372394774754922473004772508815885257584509688131812724713626817808836629138849435287704987838711391853547350375698545784567956205607412831706600830852103053935717886341490303742970367467374831237487055739536802849752169100199880545356216995384199334592761303875405022164209130604222),
    (32, 48114146768948024586117268446317386291291281332665533948207894697186328732508646744777212664020741144869381843658063765244565180049044481189018531595891206263737451207164696938609132873798187970203442669717923796480918701385390512593710998357209568868221248554811963548398143030327936582785528013382075312264541971452097439995543046649189995736125440232614688251917376508529539442037959245998508920869528051616543019193907201950306647479024290390731493882015613633767895641666961366992804054),
    (32, 11948083193399113205783633471464909313410074289965706058771286042965268318700312500006329618536816732499162802090789059660375661408927482468238719558970062016332475849184160214862568244475085036151979947403868795363195709117470676531994509380149820216152484123764918074779628260462035393024736639218816494225682431837288752129667606923218109674695512983545070025407753234801299318553773865479239074946672592728146414892210706256537794694687893483710003006523900125669653775492900984149224039),
    (32, 23870647090913648967023810890417477727444936679841879289799838603769273713355774906697519047302382787675459407919360582861198447692844036217990031867472144461430456664768979493669883012598969202460829141444130647567604033305300916622543118089674592711473443175388207254730466083591735034475356049672513395336725545224270596529630923376330188311108272653204700620456957812122059853682215081281246977906316251446453525726716931382743603404510350988465251476705049983079069103910301834024074067),
    (5, 28948029211076504433710424728670901873107389820565442172838852099030210620680)])
private def j4QNeg_0 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 13439221243693235664554819875817639421540086359554253171996373256246232975335975363136889030322747446785659866421664713509917869711336765683697795955172408055161159203093473753149403408000795159987837433137606918518332901618447817962899103454398551904865611822644133261554809478440993990992738035753463007406404442483409860165322074835259728176532159391827029525771685024623253594159170100212335189805391176844666791244833923473576922680356176323990269564220611680526283604071149316486883773),
    (32, 12739887042318999310198156763594102368982036172344555810457642926904449160280569362550748622786040582920559329916645062575829417145697828028810185652827528730838124444726496754254489692925160380759787851013830873840615845184043411660643207796202654218449423872545759250281715886956727089058767384635748266351231573934428086810891174390005297154208106931828461944666084453553902502685663472534590258346028954984678756349873164640962121736568957367042747966153225229800538941733459046728473028),
    (32, 12693993971969236625040711678195907596715778987225267160878653121053044415396922608197897108331174428068967714856157578418154684612352279763054110793055000696011796974484615541629861965740829825001446898299252030251474489762013150650538616698992230605119452812620719941878986938029501840556967785642805574630317070720806094206512108565895424419216247546359667098594343408644150916530159235855507367963545269947855626038931190892196432024798077262986753278747027852018483347873843037537639213),
    (32, 12681677142844563539363372116435587399056022200230397769908407702923804505439777615054411729597372297941758079420624968981600851471776052714717064189538771485601477837069869340611740805055237222385765794366600457346075786887633382060138145634483483479842629807092899749072491516141740200208069386106529409798042032548795308616466660474311242968804221454918893853075218636085959012837627289618253109054997093803885139441347337297449314457377856950580679872996276052162404002821172748055292861),
    (32, 386830520322472590894586926162810819536904938305436007710395712918645713890628008792251049643425201716509075155546058961444280483851031120050317815044037896762606711471426645211890172818893577166402535303511625513986922101920807251154226878313313805877576382666458245087810986921403091833625720947579084200035745280884421479371383829301614450314844601746842763299393519734969381228554670100388059051676346340895584075629474274563116133670816001311411448426693489709058169377080647573431275),
    (32, 47787801155142714134822347705437653971170690261140043456823207825625546660764850461821008284337365968834891916978799937656674420924961083367390792273917395770090077715265736856115038126483511278760943612610978642668201914351404403364440285433039156669619046546666979214661077655470569582067964848392518074988145164220598250074925684437254250535676584503285687871697203504379109120789010848192830053811669990670670898272891954285273689095082535799378093986458954433066558892857889137697452815),
    (32, 1525239571948940582957585283179882035497571640479803454719872903185563399134202496160901318551705989092578878933904272872008793925403895003862761258683663481485453735844899795854522372030549422648960020398199204007135668463752803957283827290013291655046176277991815918924880569029445096410265326741227634292345628737275695966645992973623494440461582399380936716751365582640349833468119978840710702493539389414463596516402598691380665435195643141857553230750327926633947299760817852949080),
    (21, 9487608734061628159162048260662723062399680763474888048932549108885717136401698940791106591245754684410223131258923072507455596973843891130961527501807256241272242334371951343670546513506684203418630782688008638480007259992477905253780129046179252636259020302500792731525667600085895407168015151521098149023293090367067722)])
private def j4Red10_1 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317744096597943813339571864976191764402321016780431167678000056726149581070797448724605884715324426675002281602841743765839800483620882485521076893463686738620480913847116526683648715819399298945870364693639021552494683771402178687586604726902893858848283289492814819144286702317716214112017002113726478310319159424786428648460458994308481123),
    (32, 8124690413625192082748760859324799125377879652557950892636353333646403896018739583176172578353958670711852405072384633965365703717267506632096577256125918976081115231702168594978285267789897280295556786911562275566071328732784444157015600826591281228025807082482353219141553896151316456068028298933952438320176418256009511890342339206673126666305),
    (32, 8005442938828397983787625963391730199335858777077999718901837974896699476521906940681015954247537747735304467395258080753937010715038035507712277493981745378416276857363984951931517984686880026225447799651146636698152174506906049485587364220605454509729841000551712989936582865204531842792276908313546721377416991626187423434941635041054297423903),
    (32, 15543237411284341607619199141845367317828632770536141676343621530061029526995783266327077362147197278066899203923379970598043649112800140572424730696827949962594732391170502309097531887257419307182133591372877633204211028935377888694435767246490747133935125645016914614182093185509976112954652133777665648646811949766989951733374552124991883063312),
    (32, 239661829582978054290561021131802088546842824875049953451225661348206914460439662811434004489570963330359740569907128222074639564764082299769439748340424581459168752805959289955098860390234885868527556660206169979181032035951606688882438096842757224075552909355619488104698715788881556031218114127339566850988168436448172690979493662792434319459),
    (32, 3957810003000297981448513882341988742077113906113948196333635816881916101415653564386518650783306197127825808592981619606772092877278502750202930429035434068727979471230123609533525066295936895953396435700798384083849166439868462047423173258910681302506765326832117232258372497885811179240562335236617503354616133127467068580249915620876979273777),
    (32, 123462624028751909463477027323048513593653688365875896573198582036167350638999884776424512413442108893706484476216976342817617398648755188606440116956333048805912459989216946477093587099806820694141477801529151324045762319492387302845033754147373015270107549100104731279342228715888563237662013306698292550635112958884406499096165817594935382115),
    (32, 7669176269477542704737281820531845937424145791005681391394547248069695287428285591783781431858097886156098070711382222918189765425720032506671009822833343930718430838679826037643640641997024172171801648921010299138556138749106785650506276742744768342432019167964553777428818829895190195442594153210044381383883905031737599754720666297235365179627),
    (32, 3834828899463379373219116985092362620040808126053928023190587964321360739112617859435469904402921541336092856684378907236366184385196941668905419528261711045898829196548083373279543069358404195007680898013114874364255834903782545185624467138802009866077277153507438291816816798317234108236817951248049071470367971969573810018544853588976018268174),
    (32, 15300563872983580454021867224781995616802981262707432389604661109573316363110193771871780230029412323345408642528206995956305022616121537938073816575469079553240508783874290678776334497481951570250985750352017194944425797805402021101954525108815674186180941581981825493734545384943522569095321173154462499767277017325766147880179229409359360819400),
    (32, 488655240643246990215564236760566538342232023355480500155321816040084076653869538685842548680704461453684773050068619440981563559925899956007227442981285136436734540349186828694501997170320037289708075065357157642757130069934873042241975362725944480987183410050703118530365192647964825104699983343585624703096479372539648547189327222003474446),
    (17, 8498209915990949034334988671957760949362639383486567303740000921554437656398880901136066268017266664356243179970882363139057353109013928624253335330772792836737000666168267818098245717)])
private def j4QWit_1 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 358675970943363928180752664310629804122138740816921068953165064155424852992180656213172127217821720303147657232605003337161017346446356911397664547084391844330606349709510072187034685467037547407164058217389059268867197576917664630744114639137349622013828294229498978908225732722089902597444670943693436756324547590286136142556674311759251898472),
    (32, 4066075596708350896408604544221420482812940517786170760594199164345958210250801145462421068439133281339379062774567882826101433759837722755742560133452106394794248738797132812900800518785448960742493135870161019504686640592794681167683394811064086608145057331147814287248159428858274971042985499769431255924422975812537189497725540337424399602008),
    (32, 7780956496641645043609556159120494284215878536721444748340231676364499929750894640299057471812159567069318959875394905103181285767695646757233130949576799962786053513007458054987284001819705592564407740624988903492631201655637815410738345710343105656039171761920045391963986681076863381560421195680838898101585297754677409674867173601327301394601),
    (32, 11589642316167433619840607468642611832794895237946371371195239033825222029296859261683008412641749661183345371657147864898728174660963227535410096185717941606180397570490535645285092310449679344480126576266337895550330948053190645241355168371912185343787931216035721192839802562623867658087114773498748496828249914659591757554192491376622491144346),
    (32, 11484862814972929002140282867402327458216985703245731926676384885319472794223942096136321919991223131899175500922415730162882151598904678583538648500891272294912653508211633009982408518305704920697283115387235263741183908700759808755868730922564267014552280922874358467982808803016430787940818085792698233425112415036360274356623420556731604029545),
    (32, 3830854957484038284065829384116779242313457019510020381803778987650715230094121500638166008166444183061059351936054360855575383802723542354196653900883309274117757995560543301900742002041191877256715199903296532987145581472157491371708378940708314303253960021814931861731241389703782234190448550895046439389915864402316434221476078552700222971922),
    (32, 7650275234979793981418928513800269634005598932404794965829206887642585515471626981128693003319816044840598615006966891243877126783471103197888802593301575148974947399151984563768330770058023009353773284172112085484869985663960302399180201944303425113808929422606808622759498540788087934086436843196386603601552655931559611540204914018266959184199),
    (32, 22939856177303234824014002784891994832803593024329553866177311046637880257723136171410508122902077957762460140819167005889380342674919558417173923657589350432430844908985840464687950940228472718975584824589358037184459997412485904454816354144515840276298803132953422173133142369600846155894036079090490724451460915010548080885120972262516329546193),
    (20, 2757826135192941076041991880827842524686732383007050571934061856650533996368321465694002668087380884965717448954754888406397976677834274996097215252268203841039401753701274156649121591084377824308657015975619139362919)])
private def j4QPos_1 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 25363240451006520971907187379271658354485538718994435338719805648217674370177503844948116548352729926367730052521259557220554547550956602481326187109375320312165980730758079445507809591466338078842404640693905335318076129109620932888764243869564715824231792735594710981017545576914548029316098918766234257376509198667717013159679255887915446115873213788042443704398266856822504462600428810035503050142970012031049848305903307226376102051878649568011353157612975118010045381206087085500399617),
    (32, 816617460266699909600343923449979402379838831333011720226290063256724565237469433437690073808752797962982498175539682092448104348344799382040992534707622717655307811798241562813111412413810430739814946963503673204037115487147308069301079095171298906880953917102563312004602026176961515975881313377347645727930149132755690384873711482431272159050255684455592651384897555300723692419780929230101928079365436504640679069437877109183614889291286728033888898116969010756447529784954341700936691),
    (32, 48510445701181891811543577885943965054629296366957584853698237664194214367907325174711817562197195402936882879633730964837744239111332739324420421021534722266735842616848943187783448609907424711056234867569513125211553982070584946062787184974243392248685647191972521993475071784063919919043844598436852610427720770022770276031329192729617477225756194538946343936547624844046214404626740939007954906000539225262998989064033956983347381047187173923090152068598695964712839565048338872462684539),
    (32, 12681633032431501305616772781013016311507365875523027679667126709591917844729517611847536516801532411573574785098669934327458905329930740367705049977445354139038937163727500467358781094860812350095287013276977578014738546331168825413243961036469408484846193562583718637298278623044882461405730870300321801624318080906247804078807728099640116184267615122680276942657207145860109085366138568912781315303501039907914077578132388491175750868552984464842204454047645182117160273696000406323105984),
    (32, 12321049670822227884962544470803259765818923124150290443688857913656399109268189889538140060033192497144247017433036008748028003919892520969095413439923225800802570685846009340027344889985591729652344631515662208856491810132618355480292335950804462162871388695465479666806945333506331802334669698520266810530609086223995261434409602291353427545839944239307840438510631179664363965880262669990841433995453566546092238668904034419092098955196686523136688247420723272641212168548912615059914922),
    (32, 59029522342538116044239721094915685037928750190401748945484353390244443827270189687754430877035068352350947644038945241533208726707521829617150207102653133231711523245738166715236290541469251153895914974392290254766892911514451100951340179083270233398257806345885136014949490079190606125478688575207842619950962218499818434277154192506964277076567346065275386382095935868324851117834104561631760492786008543193500524651828020668991830943372637938469716237150067923929769853460667822516620),
    (32, 35696940466831735266544669564968983988790036252088007412373543805164216506952961090593097403058235403321548872932424926420852766394706118881769484439680013075301431082614307909938981839237020343526235647685422300908763597703986037807678710830671293061845815622471333615280516454151608878382125058259109722912465897852511425507220895929299131230794085592251786340657759745085661019099935949019036960813821112330465989849430740959536489587737254432772868183390157227946799946900952939820880),
    (32, 11959010635134248683659730417193599330545705692838877417009634428829830364693439006542703954228029590465411686564506513752499143878380962658391716378508791578844692787532930213688928863475144037283655764172052518990951165900710707083171421546409734069449410133022582409329360611049044873794066205245503135138393669555065806894339651090447062465007762551947740637246403949845274783010334258139677239236622049954824113227698680777786224873560256029439414447196268813627972451943128465726306656),
    (32, 47752835600519883370407494815281655460738882484646756310114324585584377211770545869439414515476132235724671771783852348564554138631095559350520241694426634085122083413996359481512211986705028143174248618149161433830404377292659421303278125163783248364173208719125368938928077816550340179139867799084075996664243903833140525469917588310010901460808328626164014782252088478501706767116181265619400252508601012263519316549565863524726244399745529369292175227673955980033703101353297692077210809),
    (21, 12650140925972406710582379416752109682256303895718660553950873208277573058296738576351494599036237008303571928202177766878066250605741133729565899981149058851679538404375758038760889115291828505429557612040254885814461435024959730964645062069903394761907661239828572584160302876732629374312761265573441090457239353077159782)])
private def j4QNeg_1 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 1493368787348508372907810889840817661755362980357843784740048510752713264078898589307499817189588725774266813168866275693792063864909979907098550228896977307311348104254633920362013641400581097477696860785220338956072287245784319633100516777880752786896095356118604243397176047990866146475994553432038550422087235260653667926973056902724272043894210160908296333121906719430196037398939276557954462226600655496699553673987896655130000451762251375194628691274842715619712413399613167555629745),
    (32, 793329029907560936523041206426222061740950220056927087863371084416455737038173907268919514940674632740710809677343617569707305788905568748460677471856439759558429027352942856569878729005258282647408668590193011286541136426033753538254011716105122989740161949679103012835592482772316027388449419052948924614964485965445219374276799412852536947765582960191370529548323931145948292460698424661728322271341361802093221906720210708051118969517489371394855398502030510095535597046568255995510785),
    (32, 747413937393758213740929641405609523665980689267181402017841333395336280590437157111572282155128777875710947305787185658837683978824849904604304211209093233440614669328492997459157897436011326348571827658652860112183537549021210275182375151599399574154726637235228115641016097663119028985141086860557775158734929623382794466692547460890514550819388402359369619132306707778407327397776649896126426861815055546861788505323218404438351987557636850112326179445618153923505570021243593541344849),
    (32, 408685529124408950778853443835062595153017037352473896050915369674458179137578186274896247796785914492863270257552854159885789361519222104259867438790629692037582411601550293549417302130930133570102992272569283864851322504565155207052166570711108208527559379967713719308403461928357563308649624289803367201903341617756215785594209691913718209743770348219989035033599628743250977571111785191141365157506234124362957802173787422631559325231521532091353870931500191262934947372847823312673958),
    (32, 24245046957939535367205789199403469243028163135045196089569007590450641992357872235922565558986268233988929169513534347497663386566233992400818036804254149401984972679211624851984301493851474500163817621088702897617907578579271076930881438999829893524366815649409045673394665658990724129181303321137373380720336856271764379534206130520233168920082574139424291065451029418073698079114768617823421515528082467222665154033663514516285658089094456473221750643927329174899333479334674313901984324),
    (32, 11994660060739134112038385444747041941219492602351643666851658071270037147754005720381276770924587531492885667265418658677159244498577763707036173470639079993096359499067956274287497960224761971762049151512437852060407011609400269465387717055222716630363203974779938974771585964469438878706897398369732313813629365760178349329767243321683210383973627020921598534752450390824527755923565634644475662217722582652845288485635437910485334251426782992024942963283646822885077230173915993830588417),
    (32, 59700121329159949533105916745385698592292802183255351021910813380686696877092959444823848138968348158743348568107572156213338897549033731617474478620534411364480145840551684639611096430930836095355941861612287555883736871635212047710192640929904666434583026873063261674540930914671618179770749762919804618849811215798449896715145218460258057042884487400571570399831764407354023236666124541609909034263973083131641130532946206500258862124536986382257763324974144652358616784371176789097279495),
    (32, 11937861459458521787466790368692406797260241185980603670712995876460544043446149497115550273182770937584591720019144817869372315094125868928003038587388987711330892052840372603680866454799028901783242408736091030280836457707608183313225667559825249534837115333015606202437204906518732038203772139609827770710898210207262268419050425088983523896493730857374196127116398189906835126931693560289202302537990856654400334097946105000493871301192117595543560288451802616664169171137152246698009191),
    (32, 23871308691102621819855788436305735683852272675695971799972441443518234372661498387570150507676395860097059339909175447993308874476805058034786711810424032058333225606698263868320805943907944753761687578695506387840742412646790400757026550465338344093784886113463877172059537538108689270055578479838703168682440061567990704172927577351121609786621474286906459302348550792069123580824633062058166738719156339746449200620482321681231565742813003357181096548780780173487640421743534014187176392),
    (21, 12650143847735530221730422838811716553870218562300528157719660423951244693800567301571866368109002246193599566767206230375960623364716757464349857717088997951000457233795736313678256564581113620571827675059129166979914512394682332434767879540447252133925418846785775039256208993756851399176521440706327225383006403741889356)])
private def j4Red10_2 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 3894516973066101677683965413025003856101402678232422138962942888390322133304745367514704323184964901913347718218564649219924705872952450095399713585243802352490713376630472129954165664942834826267524525017377195661798458009196794658044675617645210934325884207817270527177645736174780336111113164687385391778982034460095940468487776894981),
    (32, 2006532951392044702736255583261981856202153135163145905144608232987865093007388802160532282408561999512163965294932211189204784961753790618439262356225926014601192211063401612002257329611138102991237187667718119423385483451337712285284943817169572913409549791897224740829408449393100548985944725667249706446468001344186557789310390632532),
    (32, 177341186475761414706266895977975272794932202450414883978114834138437581988364327513528955172368032132129719945424202466635369706417725355945428875993532719975377210662270602606020734159307942651663924220086466240832932037391715538574851063602072078104735810930005816348097285316754494647661743512182107672598672824277538453336300462163),
    (32, 1947424875719376730352684553179033622894625912335549731867526820701749018407910420836517645141614838477292592819606509296388964376973177224995836177792897577176237338834633111059829930576326211135899204050231946412642415670877244718960925529899495104005589665635624389480232892239824643019434799602595732766826663701467685310784698585295),
    (32, 116599833973050560154523424458199544346742114593699484116110491652327297392430277883605045794456728712315784684035931793022615142662668287099988063766158111566155236891200913959791677829135912133355432273257645393613628115090629543343960021319315066322307949206886480624825500720680990546963353103300708392832416512607761788016974499879),
    (32, 5454115393079334940897826781622639063224789581900588398927128494325649089417842139579267055689742911698201895536855918346254473827697788442073918046781342899824279048583244087930360860362721425346467338778362666706650753707242915251979245386259939007737525612649410685400932392376003825573137040139707457216072921401122955514676282392764),
    (32, 59335591712634082838378932358273245707378654633706527252116255145184428147218154438092785943171248471093216655496344741712836558088299697945771902919479725249075941745816254152617140134749531223899380365418441055666468754527243342361985966459831599577059402733119087635722339110635315127679996255714956680026509518297167699664047309017),
    (32, 10737735327687715234557794667657647913978658005535518177009280664812242754168906791623740085309025575586236075294704542119601102643843067391947365648286145550017406741536418311610534284742653258062335712224501414630452003767293328662456914217625179429949966366633346620144618445524982963995671501497225686655308796854162485182178712236050),
    (32, 3564396081975538568120504389469799278515810610169537556068253466680057764058275706630900223121454390323712874003151901803070627072466808123328820321867416742248879070019052502331672578841861536645281472395358037882859989933206423160614071357047168587967674702068738671875456214695597056818266550435541318874224420821382143304571511906336),
    (32, 3560922258358582548398439572700837347791674581166045078428035845362981280353773431547651366306330561957489060300179577361446588652667916920409610939979905953463209830030545740138191652120470978578113774419338254515168893496984399685436599500219250945344662456410687831164374291906113619731636563503277314908298271724304178419255585685592),
    (10, 1146750953989983179989879441810952916552016664660916446020145684911757118737954225445204054738234235052128)])
private def j4QWit_2 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 222652437897591558976372349105921709937081883022623902727536528972191424091810543915610235481420016387906755266781158502210584121904175081407694831750014101918098343912907458890445582545259634117819455733736258668750325230691343559904914579778993261936989002945398085700562269426763679481501661550768285136547385531987305361275235598393),
    (32, 166912941644394617516731391987461911304829906239866529262820296370308873009851781681441278900578977195156344759198917922989275815895894573178374159021572542514590488789025091664935108419235479219226769628094561859316181008954659179603986361417925012131490969836781760839234420268632320209547530992500099853767461584641599025844163182601),
    (32, 113119296326838097600856188885155282973153752462166905810932249358099813977998195385225649299532498325317450146206178955536199141902910971621340347088675453846761671248492123585430309116554466695639191279703783600774551253028833997123059500060673441578477659963385626247982306044172506843349003097452353665013463417593627741508614500443),
    (32, 111278742958108914881467264625121741272463734496602964613979990057657882902029552335672807145224604431737611583808255591381093704816045854240946569744730185687134025786061339058282301421804618038231700294177064954457429243662580466883455602786699311787057769833291080584996583690300404284267468452934976252680520507728644971149444513921),
    (32, 59115096602030895622196730486121284501322587901800508759455366591841571464039792353125872864067536486224065455292873276628367483193335230526340767405519029250871752495198958952100617474094312768934000152784860731528717964402554705984618446610571637657527278797099316796362727757476250416345278864721063769278858292508161003163448524842),
    (32, 5396742508854283666748611497754227177655925369271394645058341981310173556022721693913505345877859491056295939710422065012234077081315365253518072606389840929144893037690583227028738431539896176995963784550023848191890678135687881241539987425474663293424211635079733515780694866302165076187413605138580194984638103630767739152454261936488),
    (32, 1783884163807755731072191190705810512780741973429176412153785860477855171291247943519521493874718650151284281758607624604307296419078215400139070119718878697900656733248952369355440305112081427031489867459453271433575595097697966659230947997330318070857417401926108591299992800237186404488409493552817602644986545276842437591618268828217),
    (32, 112275178953620552320750640238501318644838057096175798360741197528013426300697918594077363213891449005714967932130356268281013988166880639694212998552257099427221482002340026491791856145751656377331377114892296723402219474266370246899331604369952122367290558044316696880322471217026625069990014553535784260038320786647149940794597409),
    (17, 64836212979252264824664536841520022648874562372481898466297769970648485267726273303891256633295991746507625738342893567560508481482065844943642653036489412152433806291798533087569)])
private def j4QPos_2 : SparseP :=
  (decodeSparseBlocks 2251799813685248 8388608 [(32, 3123688978050762174614494704814431866802632515309668277764469239929396095378028990637540903692219272988739223747132176858127218073918804875063431212376951118710085216785388102300858905207675326282660277307504000826401807226574832159290118268069921787344398848856398401717313789266432107390246483600522712418800069458704796815839994708130269271429064028781339253855416239749785769109286556513990604693633408943953859027339169071639076098929441147003179287370893648313914842853703623947321345),
    (32, 2309280499099047803491424970731550384526794536226430400195406090975757253948835412036411390374307152046159150437977030713716502668747076901019804327114566268857298443203687974584313160113923613688357159696443194358299444786571072432360820490305636543416127293874831561343612965255154729372829422845520361652116634747416444066184893452127197759376999748850329913891205489633123700592403716170139735828493935340710844276541962356139933822863201456782721751306453112673114566594315368452643476),
    (32, 145461357962799703060181688901687040296223275451147033886269583054320452990237049501749150307736659131908935054684754936546093578828048554651305253583855592646217512006030913112314859966558222206851695010344187489293817804770077515286985428727190081663321238963947223153437857707841052918869013443096599570888221084376187179627424029039439116329503638265848275436176156877083480907835621333724950668302963031106547356303109766027805945008116361554613966965010085585028481996129637208206619104),
    (32, 25409931044870090026811651814270763806826349004135565806425639735791314267673409081831255390059288772083758875158237767157200716290247619367186270364370150649316896120456808832834658823987415379029125179051846193567974829281471183103893256171172576037916107741689216022455933060222819850000433077626265644796764745308064069673289920173636130430189923139402836497151470494218209837274242148969254615269671462796625042236333811570146627217594009366643008426326470499667947567939604813554407158),
    (32, 932467241592752972271727604798478694469820409216830252344947782925800925042008505054962319140060087076955354939653326069910271976080848418000288544754192380810513245449075459047406649443226591137889792777666185435807126299959071253386741861979969147485406324888047232807585068322750696826659822315912592895179672474082278419198215703054324847688485556784862503696832149767546818606894174708398424770324258259250085240375420058352365365423929961679341913567654435500275258948799520732872706),
    (32, 769382666726214416215297622390702786938116734611407843608123775706490224878612352411610839041314452789164138744504635043466899475756625595452060714381611939211281253587954148495950470632447696687479064723243909374383475634178236625666700664277777542486714753474342093025437608504850693149318662561649426509913393320091345031326168107474134425837930084207629134529992160129439814614107653228869014882384089588215799205782582234475722636115117862031043650356312782023538870740134290224702942),
    (32, 23987908514491852242665093408370851289956364971445331558590218933520955544435268468383064572476307980627430958163676944905474385639219277197308081159161895852235649762653279186060851862749886546879735345841173613799411801640347620886702826156937074254862773737728733586343436002928306742899437725090039509894984822806794018980602010451869984695030485080959919710784917754688545581563532697162588423615673407145814953469068841349895394238753248769334097872497661369159277966813953726893108715),
    (32, 47787826810197900355267329835873399141997243073471001016585491625353416480377777686578471551017493446899177638578179960621864239430742017581025083909076668441430947757817159479463464656779861897865970077509149557100617533144030402112754649437145922973420080627491241772325603182443675840917246374124298460032760553766276201253845976838445522221197316030696547226401778515992095610563057597725991555655152817770672394334075963324973108224493494673451548612781821457570542407170561602893547291),
    (31, 42402686123070652786111848016898842925615549283906140254113996466038149401856830167033127899546278035511780945189201140134943523903242240113585604361130100419711329900974028633705544976993240383132689758134175032507736027439796252344215818367607374275517446517119800132971362250337284536456344802817503517266299564607821064814847043999331950680378774617396351568153780756527626530653953782814119463568124972055177582190333632826753857973447576293475513389532015801354922747689)])
private def j4QNeg_2 : SparseP :=
  (decodeSparseBlocks 2251799813685248 8388608 [(32, 26901752743697494474164424991837349051594708679242712906840910211499250299347533318025800052902102512683359976742211447927284437150763595550566020645753439074904013233898492228019176801101060945142790938583046668247369693373504697499639748935483607232581555919280740030545595327995110654330508003273744487155102105498864797122687563027498245376795234392294936731931940305781293879071840469841873730412611978163377136876128658128177946638860759045364803671104145186025385912717917065513533441),
    (32, 26179130070825334970364660841176008193378029612803668376587594291103154007968704313477306255417257691359340979438456064683697092306798837165124938819205936975298270836412097164958330018706554360782833606951511471378701376613760145038664761442140098968496556215646742643143374101697965286818372478290980292248423309346710838365527668793171373478709255168537509631501202534378288329757686573112887651846962300865442693800859611038398504929194964086342777642525535265389349706368601920137645493),
    (32, 73197618577552948013261626190997398368088016563463602798017441499915222485726181896829877360717468106792546943652132301774998297961020699150620438828251830831756280785670845798432505019505462596759096479241336502976196997796139598829381357868142053046589051590241420534300332189344230831989522192938085630723969387601826182522032680064847515122002978165669590164858194639276780885668872805311312444965477966917563058919150639441388327835307292393766413796875912581762578562630763553636068384),
    (32, 1515315489534606142437606415157285521987471875573901097557435976556925769009632093039389234238446046614961236598421960767573079041975359786432653834006432930476607201055185275405934182608179527725408819351314271881126455230253828468202803580194173960114551572761892745268721708134164143510607296270384258229045059516781763161601013299456499715836297535133953722782566773111821102206148634705836580745337800052456007707900771996155857228988698435758286227542858113960986909255907270578008851),
    (32, 24757151582601160833997578801698399193178417453958582937438093366423711639836468337292142356450010506772667833386761784832391308591202335378522128084165177471450787653448316158212281643410466980651771903860913753281968051286181255662538613666177656821738399342312645560533426168940075055436724720807621405730013559707218345098621543343664720993840234719634589021996819479378985263683933191134724873763952440182256647609760160278498973090476706883423522365902577079380859881048603354678520495),
    (32, 48533847960119879193536572361531902910099530104708347575875383591039204655298051885790633872293866162065879383652612192633253714210708669545321003765558587813677220624179751243837145337103075890347575313763035527773188034102682132615662418125252219245551857074252124435731767193721561900313124180731637989084312353015290590021665037089297009184407021847756508417239695345125848682621042771525008773253542555534397453863579418831508929051581631869777409825386289756775425433960572174618288547),
    (32, 120099642750528086527741483694888810401492789477398526452051759860365960866538190694863229564477664205674982138199737371022891534491200901177534240428840212653244721298510320863027818756330462088173867242986698806910017593772953352599329962568183879594826878734061028583966717547448141040360766444691343076487429686419966619314998575846443313990210850933437182208250342587419183278796431058107992963958581753708798384878847133100953341818130382948611424280111913738480243312695694348410780566),
    (32, 48127629395956517656013879887055297894749699607527051953744649978624415943600896488791108538684676870213249301809256302250489644452211766071109027271467623136950024724427989763041422069802506411326041345093375014556203576906933866005763083309492218986919431218163739909648034576468559609760817496985694726258841983296699584609934266374027547207765311804549408993291690670425198812509108604435517883039850216612932173758260485411332521232434079555459017776969613538572958754206490344554497),
    (32, 95483860338617399893275654874582202596561663914981406929407086512687896070714850771003538828379567772280598385519308464481206206392721374534351782662766134581309051998300179677377083625977140733774031390180171698720220295068310110102542667774595087882368520112003174920005580587119876925095961118913165061876292085167130323198294657980327022242096209885054023556609676356867856950820088866071936619756523397977330180302570113193179798583215784612416526480250055945943394816004770857624882583),
    (15, 145548618868009547806374809681802124687745003975645832471811165122494023000137921264064164336799465682635988490692452567591656578655952475543565055852883805550069988021360570872728317513871828321341258525257064027809507382524942362)])
private def j4Red10_3 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317778813404379585263282659285351955932779150759824823059535314242344532759954836051377556054247876145609714733726006588261901611804561329659317717973631675906794018746381857148045962056532432333015849582573245761467477906317637004141891586050566953448210853510458649946893558631943740682165055010417757247632077241431992611751439967709298722),
    (32, 8124690487509677573633948621225083466590943174950592889828732066637933846693658816493788391373961330619665085532630210101983020804034858334843481012393925783921544776176770016455364674611326612787176383677354557219918250785383702259374160604303872970140995720703073413192270729411649755903934482910888847278969890979689790474780830729756643176454),
    (32, 8005442960192586559126941814146163607571873121599587116347861570562796186595731675791507458869886874812326485852891495156901168473897121620873382769846157881272463245595691772288615968934530579821795199463204854538667269014212410644421372311106764561740806868484452068825694109944812387028434188392596011472016416875153244419270757193875254935583),
    (32, 7896703773275017680880739130119357775584233983957438707482926119724088089185506371213463562742014634737607076147687811385690468142366941073727857569217279163891110439418231258092586013335206154541869088776163388231004128756733524459799444459562056167047767653777981252987843189551444739574112623166071861688367299103501247653416389114906326478954),
    (32, 239887909265408813525494025628396250560452746456694357025829296200897631158133205111984138651784447975064858679344262208832082251637764384725476648658369814627353368805804099068167055385193851989794740268285200262258515421374614765480453489698825643385191758825236435745935624811912168735374218606098117868892295994252496233812923915114056253644),
    (32, 134656160856983501708953244192164868517759350656962077281077420150282377269849853498139557836181234393488612481740365861142975452125704944068635883973847126740008180584195288214853266367482249135642702876129409853161782728131777820393959148352321648013531183873986495676373084705871357860725755196888283089331214048237822920708985446849785495641),
    (32, 3946842428852144095956907972418776843844552906909320245707191154295129783449925849826813850848147946795420467284650238896240836307808664491811871238901404324242918880899706808958288836792823136021495067329828351881133454862285066026532242752034419107050312581384183391152220446505336548980040247561505134421020364175215662598422840081477527670880),
    (32, 15412577342730652068764197843552893958083101930840136752225515106543977672780268616154940423118426386082179442691727675608467366664674635448762454538991312851583878809842051851604868162800246968755166302086077154595898321644498322470906909029693550048035007147360614613768339434370358249025903658254419816998631278624735012558501748509340588183684),
    (32, 7654256210951314594873257548540941533300122964663636209142195435359088122120686057410406791707644530425045630350739016542134833919242971777795393602534433703764663538418919832121605483868423948339107674792188101197518286003533232628239678013147462858854663173979443788998219201120906563970924344577283071074228786544612481585361324767504551129092),
    (32, 3823642406586156278462181515926084494051481493077906383038461166967496499694258822298422485533848389505483319043925257061373235342448432381166657613716038279777476758031190097820287332946961660230194533360310035219759078895829609182647295934239341010428258368591469520048247843216193651706454328881330151542723184874634294805126547730885423407188),
    (13, 381072913105629627584249069443986222680850789212465477734550239710639856045611781449560278567803898757847080122967948222013709941538627666002)])
private def j4QWit_3 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 167021491585589028428431815102415207739254623855738618178706511302526932944958785621969059216672808328724239861464370737881083106867568447363024582353913591952632393797570629235523111162626987428273041107415092992572888155422231110062637118943865227939026979332706793551862854518339535671833803586877205648419100181228025794689216282715),
    (32, 5454111972047303422816968120806726297005745266074561118475217777489824814434296331100504723362512858759538126798465346289767745298970840673575312612607300885931257061958255048550499796950985634137932855044792980683643624232746035768899382185308043637106533668811198117660346244130534282862627484590419585518050224076684268056799089004843),
    (32, 1841256933988044352885067445315092847867472138180731080711905998512154673126700414512690281802436829005682410072516440568846710180232120594363674334119322633333350480726984049146538490778791685344258645906428550084609338883164691723809888036855952380706180432889441543998919166629433061782225648810118236240038956975898143635261251133644),
    (32, 55749790023757605113860453370073355456558382213134160367380161902705499115459847620175971135303233632287790127184713605038530517151424429689650274141879506677164919401240997075127375215583163243228324087484012460004250263987662771982191705680865639132627545261033392077469297071790869494493416824872328481391484610203406940329476100241),
    (32, 3564178861675146321181243696331470580138464482338595891903991305595284622346237357424920849545180729927918158733662385969826268352432817606449136217738820008405831117326045222823203464861004135508195797908727207691377199818408962744068769288623954288589100089913510374847339084866092601696688207551762000739418962930379206191578291122224),
    (32, 3560708287219944809359550844425117521938667025560017873904307172836458204248117038741255166431762634751589518440681694731140726459482960516361266375787055659300718674469123262391169796373653079101336013774542643618153365472367525308855323962217323382419517453082036791160510148308507164877510048512762510163264722734522809584646359097365),
    (4, 1045347764076311794550042592300548940120350)])
private def j4QPos_3 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 25363218418195940396266230689649808595947171504105708853321637144751353358138018699047330790048409810096262824228245533983459271489662525202169150625193116550817499388887893584967584594627318271727584718344007492099033703300032543085120980293560340700005512739952921339732635421993597137182502318920341098063601361165286605191680609597168789109281155036149237512515970904587327922690465793690067396632915212786862292833697530316106189025947014387393261118797317494790535356506681063873159867),
    (32, 24989524354801844495497968732954928903238748564349369133159939557208753193023579857088334685121458981778270093943285395657752805269931421667995407339949821073432959809370465257829495513710932569568246357755166145338538593672435562648758750285662155452338298725378767564280072505387627545789423811586686084072854434515604371908165056043887896169254068097299634885992180448374057580324601481660290215744933235510920527774216120753965665554268477670319534476615074449522160265688493861345770496),
    (32, 36564571403916090130246864976467725327333533504962629317090922096008781536261882117709287900120547405762976181222435547819018531887500338587445223961826471150684519753410943531899277219261778600428172930631891562858102309564553417892350100211904019241193531067041972559762363998722117877681349824923694883122643227927380974498068769150707086359966316177029811513230071383428161129535163402183556605018092290319366026374434009349501665142373755639909187542107812692423579351963959770653526596),
    (32, 24616557910975633090164225202879030390412562851153637692538948572897169873787390179168737464940978284040713783950016428340208882279646337419593575577236266291398767584527404911558971776592755959900062408633786104303360080141544088487764033451971747943544000086866105081413063210675814905865743191984073585214662427474670488737660341922784670809640133405972065031215350010066096487404102005380493107229540561864368385336424913503647629296132822310632863093763502499001807799905043808835821850),
    (32, 397052240066392167520317079055690498822264926095692700964382844511319678373245048242175963620024240602993848553567032416242219510524297307106260174910837406324689458743268219673019176952599146426402477364099408412810045912051073289125263379999388470722168263362613265312743865943154669854596128977733194545943976627048218789520996267101359567679893262603195176223465637510036404584160820756276116002774923616270111204584253730349889138536239813455707683933899179544976244914044454496961034),
    (32, 48125801982743000055893668589374153936917333181237767574031907776145096213218991902614297576753609670576625679876145617233113350775964051160628399403137765147519423584452247891077089537443701882843298940157864140187544398707006877781293051509724919327767609320311227239382834501895420697046580466029387273183455057111171106767014128954888849102574263258994477196107493399660569159930772449475234775594963906504055406241495342584406190250907917799594067646870348432312348536727012972236083020),
    (32, 83920376744191608438261370043420735230776358320725499445662544396701582073102770804740592249282972287043750857049543363017811040050450997839820351338296217930241641127772103518665282955195716002100414361870962018852172327523906694466882820222177098783896638088507130916243989231974494089808683169000432704386037925854370008033352395552348022874487583433759293179792898591561146645548013344480062230549972375570190940950116508789554958018354290062806004645379841671507331870518301887695985746),
    (32, 11958988580155385423796836692992441944318985724633821774986239395040213280456945893651653257137319363936072865331757688488426554935587998477976971572179418119261389175481310969184759243352468895550542489499602005827222970370471837530954174101923415377128964370254082279404061426042246757259503406951770427477474217647265632417191596178295790534830389284149124451623575231363239655795139423011701793644472209502969502954154051953284013173771762547946169905972111889401952367268501060352901894),
    (32, 11935678176984450607533952986821060202467302078901585919826837632683564467978892954734732730071108554773132422180639156701197590023144248777012028515593049550078027455746860674942663582715953025836108067258015967382053249914257357573223297332488408280446751750545654691489985909338254516707014065935960083345850747797776041005024985752728039807261592571648375620720166035618267580746287293561412582884345207865680057708066036569839279947553491017101391682559462332639573622958481694298997530),
    (7, 110088003563021271211861917943998154453767143549987307621145522352808588872452153897973984813122889459979410)])
private def j4QNeg_3 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 25409111438908306401734496890559616461075894299274128120565817922489373439039700624534802040159159961137583242313904230332673254755047522207365169236409485606806494230016900230966440633071800345611872821712807535511527994050442174101856293657257637442506415201148619771053202593597330376321203838789129410575664326011144277628175354898003650963950041000629863241103386071285724045807366999813538669138890868558504973978870294872018631183095169025101083096542996326291232749495731675338030813),
    (32, 1143007270920222359601996706188458606033621940475600661678334085444658494141302387987055889955754561293635129664712119433377341467375040653571551694820209213046713426669923127540533697755521432962765570275586294586877992416097893601890212083683800684915960202705067210104969373780549676206438874112495707484753376269726977255821879579714036210979360864984944146546492053739294944048667191150730904982010994182850699939480691113905209498065232583936924601074748823933259357262821657674314570),
    (32, 12716576583213506392127714906138183036883809474713965609447912750629455855631748019869855755647848076884213732141113532960926145218659878197272300320199440396150469993975665353001747949477084162661123060213385427838017354394961628643168272915613113226724205951121512214719176442847699218113024449061829509132882332426256093219701736051738728252930016578662814454997468695227376906836655559946675278328269232162132716720741722599354487223240273601695774698160682590317745493803791267825648434),
    (32, 12682382865319572639239907797821704886583655121969161529881477209791684655486601287262780024434941363195798623744242081753476764956557798547020794377446641571169953132710165895690618713462079968635668136927132656677066331959731464501852897789131872879254489670512549292271276346414845363006506598259070365489522025186127979612650178109772750993681503813031739292112553471683899512067059921141298037227832181173469253651605571906773924848491103972566771818606917871882985627930555960123005273),
    (32, 12321755322001152844556350797711808607456517627492637636894922180104743569942673647711642715510940598432410133978894238033219793242655583851644405129750671657079132703723625203757337984662242508793395932959959091441355267982400316962837196793957546481034933066383692727267706606557964217558589973790236149261295111233445995670610341988088553654185340007071875360104645687409190915606802403026075318070944611648047032910673794689755324409884171786788588136266298139706721942877712295225909996),
    (32, 11959716339070669694267510973812646104647040077677009667966644127594974818973113753142030783366570475387756442175078233307516827329063783145674204211924874495247134539090523103273317275362473410112742026138517675445832081852715888454078092913639185452740310625009859291199304241684898708086197291786838768940762517126772922596997580910775365476490293070883328909955001333814141610246370306097156885273445800770019184936424776076352336219188328310269276624643402116709584355437556079343958284),
    (32, 23872058506509447308732027984304083194399418583437328622848624194811154617246142287214059595858124419614220969882359453256186546738905444039801215373850980925755703025116583853558803686857183457924772410406284700921299033109945443050348774063078497008271352481862288891056301860699561316139469952914744415343541544665913053965921279265784622737309316648569879407632891852178777497512236151252150231380004175152516316135549888739077488906704575339598024585848708192148408483689636071789846197),
    (19, 2494800981725547324840078670064573041089525620092653782379951260880439227323955151407134698348513827740066988643622245481051087840391680457593079848651729246742818209483014702769756776646111750163182676820837619941133031489857280472423138651236080853836047824040506078644249700773729910397775)])
private def j4Red10_4 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 12067317748547470564501869310215360927895342191115856990660370250105577187055728563358059548948628874481182247773396986576702332274874247768535235161199119694682502881368957901515632209387658336074463098224097265728843918024710379053583064455061425971993243753350355832006731454560687429905781651731741615466659761989830802137070486034916812521490),
    (32, 8124690423417111845675368190183894211371345251400693725301247922916346005101978897912347702025043643563430289280000074933141785135707327222078293089419679424027878302978636161663087149718370286224137684768936786763377004474653594442664298291839437004857354277798558788691532207952426554125014308127802669412874956028063308227892806673510644592718),
    (32, 358909274113838336779822513176968927123428767375042487525152426436859299267466921166115321725610592683478220560067696910900569745203945045529266578702345683428581787074325240350440713596478868384797186544184752515352395408541116433617526505416943122763247736118509063774106185439527999657892700915558082689030292353152038683182610186039244095497),
    (32, 11720083606528357135851429020233640660726647810139977245032155433547732841595686219461122933661809002330246399052827827886382374690702553044126846362803653213519666975213192280652182067333873451350758224977212707998560093617185252346788094915065461913273119382330271793520210969469460213886626424190235804207250490391011417516052637671055929380941),
    (32, 23182311017526937116563717851091364858671778562103598042785035430119297317863841819518925089950185922625611123197848221860192377025155662165382159790523716705190486996278389955026095184539791416350550073715295608843474399907428174275211774910156541325936543605741999141137390772821218503971028121274478973259259602922484861501290658823133152157835),
    (32, 3958036082293238332850005100559432375967039930286974638563941821948058482362170126166266226648850128658791590498919893832993018252816034978526123587298093069385208754218162588739409872311376925003430318845527395059736470752524017792580848188008035825050944583220172183827057561468315207621664982140290282806514748210209091968281892714078035509356),
    (32, 123688644570173676916698869884116356753631999972958158609711156335622677037070140886754804145940558374702919762256422905758387032960204908016889019487732646816588044567740674412580898783941499953348442395933479495567318341829862211764086374336958815553003562127176103010099246913304303006115408419317761422955738689988561181535607900047646404642),
    (32, 3849522922982849913342581932613993665103287667591152294631437888581785992874412130911718017365195481383257271845352325538273113155413807984283936034726590098757677507801138260023386624000501628537262577506792899279033681013671508852650281917263308876627706397475828464139662002331489727591592603989728593945444196495168200188557275449066965700822),
    (32, 22954557538642578595971649381724241622904088475816401719379277825977775682345880121033278627082820466355001821606207939723791094442131584693711173313956103459460684366319994381867571735431905630024691935977716945356715383501137582407537199085914911970064437956528694494726295757525056975889119712067908209201245033505410228672774673214255040299173),
    (32, 11477410014817124542515303934333597744267247129154832722197378038681512951573694207405183619717018107519040735770352153577939215010045534523090363744250547221434252737724319388228455932592472901855295483711695100600293414622285350409597170894614279956605837785386232039254090737417679705564035810163847023999772041541187806403915983793430452764843),
    (32, 3824094584755876507482701879405375806146210834099243171914956096852847779355710306706814586916625239833280450223579433221595907715667165781940971289295877291332060830638845365048397252939905717857239784301754851137688299865575035514626527446795003086737105506187015761053417494210559648402415144744620584690411280102006848866164167139968382279764),
    (22, 13023468831162962873081272958945218203618227520550030191004182848581231040480562398669192812663892732126934035911531772552670579131892015261335807624145611516892589003544410618942152589187986258787285901102037814568482635872923809710096459)])
private def j4QWit_4 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(32, 358675931775684872523431356304047580859962620764822436562549858406338643301758805425273109074362478233632219517881765328395410249942830832332536341187573156359593351134608856974085844048796593548012440781575247077414705539505578518593409790671138856389206055325185115120852813579090846809830583458722721671663274238783190546163657254538328670217),
    (32, 4066075600269048991946445537552466919019528620957478540222512850726490757966501843254079848774420543440538741003778087903035694862017355914385731567091107395002851932255565711058748996398842300325191110645151747202401161018167358292739163079108197274443297127190001956371594800387390104708121769019041110078602519521738012657398051776581935042817),
    (32, 3957802682093740808480440729389131196227125702867334697101533101098304378101337493324155068898861500874025482127870662453221198687442523365129712014807715303623181949148870839768863619557547016046457110432798797390851560625621499984781033178691826109142882761483727048232010920223981656398353341233052178544000291855927382122317966558632809201824),
    (32, 3943108669256364555990584770639779666082314370658396289711579948132004969112852520363874344215007016332037304890198713840603795314442377870210710504115066610025976536016085966372204289930147162484389595020619765721573001626524454435242222020005263723702603717688671131844110353501700490525194381969111309772522667679706480534098810004968319225946),
    (32, 3838329157379765651080864955701490324568658844514511311503489760831343322347462267736060060142361728430701370917924616049439889953497907023917414326942339522409803834180150276485574092203305089700107117378397303398696772752896031022524106832555306350162790664735549486132073193766470292940914327129896562859571042654676006613273297334485089915244),
    (32, 3830862044942326645705319479828003670442923530973068875292036920362832819895797648994026113196266504432358308107057668244466137197291609165276119232522308228288320330889637179076894532002298299203387230740851728067206964419611238591843839706371330659062011548514972948954705040835168546408690845561871030073231164548761780212996833666621967040769),
    (32, 15296823008014750157020462226843906514044573496249737243593640431862316321517268834559866503117980408074858161916789345787629066471044692169746445322782651728769314007471858663892597116495378342257953409685672660923248236023923782826090180608667123040188849248770303572421694501664837988360796138986531171042098060215774869590556793781354387087466),
    (32, 22939856221811961022971608710765561545343614660516412286528547329616164914669909179894271561418073002337752040833896377436524528818282207822470815495523970591511438091042076712506952846169986035301460606547773330103121911297971556246657663218316428657616247205334998518080676932530922828017570774251513223289312550592241404560361581724163760980713),
    (20, 2757826132062672213787469110146266344099692828636365421761788215158627397640025509158324988701074060675093244959203252522363838476353056151601981894617875255846474847951937444136133798799974610660063781625820059164764)])
private def j4QPos_4 : SparseP :=
  (decodeSparseBlocks 2251799813685248 4194304 [(32, 37298143205180162734789655816251773764642520515440302106755416706521898271696282852722922792368691507816003518152220748723499638067700951213674104307693870094450672036362413607679363595207295414158643417538716343265028302003551291618442065319512311617276514495922104945836576360100372075574073061375270700142956729636903657703992790517261164411810997283599776804794105235193504140835720668782389885191052142286328356667132764338461872010184983878317916793709577687884310372456195175785431041),
    (32, 781651911290441048984527773925810800707977685617273092262932876428980840513728610383966961505462188144443137692407949119805018594231089622261187898759557318484300276655505148165544766578940831167325639053908420538840620694889214186475934873661779071804763769008474121619416027250849997500090728204592085247416619594063872272921273346912581298479436706528430970341035132906914119606066137819484909768679052282388112523918908185311671423668411576981999127461405933212430151301415583617122305),
    (32, 746686171637063720149386755720777270661926549546550416329479499891896317509400561363396100026930198978769199688761216205383347535467395550815505552723169950871329032671542307173370557907741503363827975336000901085322594246142412910860230945553605634080841912267064953628904871222607004194583028778214535642291070810703262150122400985041750360018775722446309046559662871245428877356782844333459323720209577929175701392286549182060259918566237298924329816745116526714389149315107386256720250),
    (32, 24255224606598800563458683126004505886212576145139406438572729973088776136822006242877937259157763809700137271482934611463112029496031778241615730948090786149690262338122396746827871045121512786287547618880844416438868079733107580109729957778492619649105597511542783082845076524709419701419107882736110632809333488187470518580258012262612987030732279338104156369823800204615280120401206031824401256405731553266674379916050676896132875729741027983648320662645765525175848731534901023051110957),
    (32, 48807670752536352606167768305517402934388765339106202076746128840347796079637222326212300589290997216758024005091036073474708686093852569445332976263069579118891759108945981582835134513456566551274346792595692588797836080096186133304691853546272536841397082429308663780675227683771384946650247547522339639382074902283546932115526100647468657224414921430284681002148862406988118949665108837254937758728665079009282431430626684431040932180661013589916558159544560654535755131435071540563994),
    (32, 83570698644964187282642496266973210807278908707882712416677073567020832672977189269417366492973983834892533721105461640264208560673570440602117053099592447567482962284529029185647063224587288623894473985142239808346311126947039058362489263206522743496128289316765307169770855382167409738457134821123325871866905593848661977118843269954084586696956057892149305053799851144768690041069814713451167555469808481546104078831175435347898210098389176452634720784539278033299687385259354445589311534),
    (32, 1481133514838240575608528513444438271293275165795571110899484296820853976308207847583546034642575804835161233386919787024227871693770413234442473294843392407826963826921163833184594237270842239448288953611470806862360202122954278843050711320543644083762420592427245783927978846075644844061680927437571714294851449324217678753717833238041208668050242126861963480235266184997523223432245154036955068402311961918191063663012514024431539690871946204379330424358824301727804491305108769867996),
    (21, 3162535584930958200693626805454100255329170328986892748172546940895313098520037698755492756580218466041027118896091121882308290163543099294496754813811907036560452372797798888602339989368746930085970813827465184900878126543447074452524782336378960700661035012984331669663913775637904067140081289726571694241035170617516511)])
private def j4QNeg_4 : SparseP :=
  (decodeSparseBlocks 4503599627370496 8388608 [(32, 57674081820823226272073002686991723883054454774276675337815345633003673046335736269202884096397953653257167737966116171257437863782313847896356024872496691561933372745173541926420353889060181207701830961165989362278874878337570772061642980808154530305654275297560158945439481206641732525842260910257764393910292196409150119300110640068955824164788888177465116753268161660253726252255307055626796732133540669775022433321056014979266269787443933508298637830029262103341723121177681577018165923999164471),
    (32, 158592521487397412364973154271444498466650235138897901668555230356281513841900072983888971054335992570238224075844106086723342803560003307727515313126961982455246584299860655492142616445712087552342916917143717493883139643214074138214077884129419108798281701562408974357952120747267244767595699615663459290998531041355890455696015672347002620704468997703187046982378191610241712133122832047830840868199382452779251251836534837307847969845888833949998054496306406831255717193031051891397455468384237668),
    (32, 3260177108143817448984637906049185198527494192107246411405621480198947724893135057152505712271317773684109229853315426762442946721624914426981578767527653080469206458416744035561865304082166512642312406786141426075827624988657038928868342678230252109558399717814244609841040595419164798640128021349693410321548260090416724069652110398820357817309128610473852999645672646680810426560461692194014271398873635057320110602274799126215554050186974575495187853535455403863125348589839967683369121238482945),
    (32, 53115519732970525156894161403406002281625759746974891154666709386223347501228692139507541644818692447413321642518937136625755933006174334087201727629381213096178992343893236502845302744037336743246961970269196354322430757676342797742473828698526117687800055375693321339909427233244476665858677420673781063072356370094064227483000043365399888866256967901829169960384718925712458952822893007373021340780779157497676445737496450414802173264647606035831530708128820800265194811538041977058228760113189268),
    (32, 52965343463134042070752946429593443590280853759232528496972759798081609886928108188172394792940490062634133600709007012227745812082886427297247646175163684717172262651657843467581865530540535322115360488598421399585135487497406378120708788063564780572665104640105269349553400849366220873566120922763161139676319386595804055415481918157561198128815640908309793427525385923623451510448488383484606488671882211128117505030805599721937145854041917602713477878549677723666908739294729557491667954373260629),
    (32, 155391795495356288384124368718425154459525940070044390890029210978443344984395587840206812607365579215703806462491836544534530203100815611137805778886754962255411464654877968947778453107095769736918405178325783507333864118519171063246508581533547760168879401022540304653951389874593363446961618608399907822113333833052682739639623694287044040573708574082824658546199640153042456696134599266145387728961309263728715703604890644337686477930225691629338302976183980927471713246513882697042160968748840356),
    (32, 51469739085720501176806415050221768069437222864458137776687724259846054452238871186958805951772543278469050147530626831544880190527339912872935272575423886149571293384022476316469546248162501682147631243176873948692984533806292128945992462958399266698857403278946433671786961919173943726503715510048296381240737472357731123910372086146475802594526469325002137299207330972973685961009361218561299378891076380533719268567926151832626787596371500931539573963600904934825915000220865205834481499667171603),
    (32, 112635544762126504830616738656047630027316727141068138964139395464957001235583036868693582817372190404274768114467033041550330279054152089503516722521720554161687195002356330131533154984304055096548818058509025482387629137581750692417739544795129611032148859970375873286790308513428149205569221733445160325063565282861637559004296586288497998576028904349947006394513343672371332567178390747936400247000336626613813909088434848656919536454394565630775780330138420515388785740185619638195670337087930),
    (32, 102582800334957807652991232454206910408391737067251094306021354425470603882440026028158786609204607652497432790615035441084483126007929838842039223992606112239801875775579482906749917295999275831271202826509496445379538524943992586797552205762214364808470611971288019834914103226687937484644491883388849747379759539933533447748035854060447728247638348212953033395065280836037834831023279244548621249045406108853193069958709861243629016060148257114767345452850471062195006560584929702233415382804510036),
    (32, 51272724552552816706756935770902218952373825593810124747949584785722300479445648215927474449990450597600983952745445648377381551811468347091298050112205247810733461833035660082423416903024789573174460755172562333123920418490151295681522303222787966148183605186210979780553312947080233268567804128394442619067973299594027340244614146661308238512840958247687753432341143746827559014502247373381020891407760610908027465207830870950166086375644041690347540254084867133106569989097005657729865068379932896),
    (32, 358833300160400841440835469620309047254201938782647551617458968988509207793387445238379328404174888409825787129492968254567125687777147198399415637564750688140427467597775288817055195530375867838670544943317511614871802810446120700374808257068045407195392419773468464558145201102851120388067363500059129208002305079714449824620648876490457967764266757782223297639299440293112760133197585280786879276041987444304589832131832794482101098116354770373566496538185021647358189946728343089118763513825722369),
    (11, 7729075103621266702470916739027683026623586932528425501052435804123354439614445658400853528600531805858826373989438779297665881079448176578312945661007549015961448487059458)])
private def j4Red10_5 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 7455211657662877988094683401993859711381335709046711223121765980407532756991723059685371335744012381374619321830530921500522553074046924983375699847003521401374875035167948049057124523093654010275080542916898956604773679606517579030356141929948826446008026169562039049700216386533766399557098789584932297702889127468952665693528921210939),
    (32, 226132954817813283633535587629335558261117376883488624902232020247146297048984731051998347686673559060945093045530765870578426373451540318681745450996885534662929633788119739200399102739816936222849227701494289139589476203288280067706594316876302161454294570362129132276351580855176919275912742089765597896517114293190165381417552318467),
    (32, 175602614203270361702271958481752614687642968148930507101992888985885211784766702500414046443942713504754583071586760166104516527818003931760784577733517895435791599570390403945746384838037777076043032040353944817267540683129848737619589948100134626595232755757552081064816419142211579436833177301201823206754379342638621906563091398761),
    (32, 3727719615297822297798837897347008295537439225161248440626242789408275090069739595680829123737473880422955989279688030538780056218343514461181359919222490717410784521746915230292845312076819514939037019189639698374644837008290636314055326156853435491732054329865423293008591464917666637329833678025694799870983068734540032714446309953636),
    (32, 1896894541788916705088409902944414402848393329592273439798466228425112310432914133238612791968630815507601631303749360150472426343198201901366391738723968247730600422603386570166212859076086575973351565108080061530296337041293563430721928642516419083438606730500745391725085379858339948337244332385164224286417899992461674965497362518103),
    (32, 9014810080992269770738125725931762852219707096969499727231685240262869876108836269984520482905166155152955519606159848319324826278702384890949592201892897563635628629225632590317953037199209704358078658761943652407582170182807087538552147079534425321473625802905153761383674100847142462108400648254585622481624111521225582009086875140237),
    (32, 59230321037653032162189587093728517450480272778277853814166286544123156773577644711292970514493279996269035718178227135781587168632718199539407516564598517358220189696517622727649707398022922612144558009587255577723657199810283742522395286959163908493734339474903392568888020433764814025158660042142061930982937436889783246788440907975),
    (32, 13912375068896636484207295882519321326483619723825524328648077617064853567886939894934738513086539014299500558845705183212570972619805532636264453887117355800676822799913465299284312877995029831107360718577367889324625508705901795840334890269415125452109687838912566668116070408229620611955444714199619108428671218560037890881877192805),
    (32, 1783996111567871938073724071499943276998399434172030447895453359830662777247286373854499566452568509992163815661806947872457453183399991328931841633585006395888716548032593660236426343737826561118007356391582566215802519528964612531550463248729057955679524815852823696902509518834773823651167989119931935418989922566184246615788845277328),
    (32, 1780522258105489254174236024148378059845068590816777113091743205307781037497782343146765396703775535198596595750370477343176881441964532860061716692935166152497464086192794455952522050949568761046558167587495498134711933356074912115465679486844324835772503689357840761761766365515074202466041211069923123364980654349507975154816380182609),
    (10, 1720125059322518588408177341898327319896168519356612584334877364282110006925038260953418203476870482509863)])
private def j4QWit_5 : SparseP :=
  (decodeSparseBlocks 34359738368 128 [(32, 222652444115388780480441629602376125467479996482951247281765538787608173558088501154428159338140862947702105301407979416008532973813720960293428861338488376621882481354445700781222674490384449684995274707430845680365024808384493124983659247509670715740527551850255314652798122742250448234055351933772087887100395734918510211319407312980),
    (32, 166912946618632394761004805393993810162961241770677845142440930947366132210473013462683971138962628106860403182947816993574913211478101595317743393484012645380935647329711991261367944359189973099452869487304820784478235911550183202529869528320396538894312455331927322156254380781147906121504543636645022196127850515922190591122534039558),
    (32, 1893522539886595096465619297687127899211141799763041403381104989950869588379302827664704635715600213366164274577763440465815121612816491806221659212616085403898190593226261786651772097409001371069377394092930770980913764796082423879860808255200099035080359313864633136090850007837750914367513274588501411980909360933555883291088395448425),
    (32, 9013071399598702345771088810032856533120175980403323171618119362199556939862507319140039730095941154811813797332349222744024997914132717480336144338975388476706199239079340009054893915273240145892924677052763115251063436303695599770867258999131539333501447277584949163528805912244163230184793125121663583793336494312051720581450660323469),
    (32, 59118389443809600804921463958009127832201236250919753657078755899412875050281325337968295211324613578161799275651500786242303978855406926893453527258691097492958111596279352890589521851284347907747070456092348607884541654043903600104126125055589342631253910589273527735027203358623185156890976268876160353747128639232945121769625247802),
    (32, 7177142502215986424176730494270888474157322664746638869861688566587094013630161222685043254290246055522731048369072015856619686687392938091589276131050785866981333444033796656982858238064283074699913811851717623493932228419352638375951160484568314589116259196956116882243111243082456913365715286003211451284678365303867656763058516144205),
    (32, 3589440240136624736590977703058202763461454987583566557852654636057679129905617900221906199276572031632788598408812457913222278450417939736191487130035292970723014065676352483167551021234131788261623018078788395334826679634511314299723029108367938792732076418740492630376031303769934992094896604174880199590940674349714971936164040736),
    (32, 118860810697334645174987514054373755242324934170701126211902144560859862142174672467969235939113737699754393248678373198023048303712122592934587198386955884125680097583479545764693782573256916545766204420087676825181357561276713251142537816775778733131233090904594527068320751424934835309408469904099558673458363379105529069023010869),
    (20, 3945103184485385541541374577911186051482656393507436946807031004523303165033988926100257475084697690268218132473697503710119410086339220595805398854296475125818654526257471215036418904885283097164045464713314633)])
private def j4QPos_5 : SparseP :=
  (decodeSparseBlocks 2251799813685248 8388608 [(32, 3754569428348987193412261929836743363726663681320178663905685744119660463507813729102465846946025913924583561070468485516772507923204460616537577479229129956167366281296160089556413092328387940747239515428882787099792077208406953441473739187774438078869924849085458360643893215815678124770550367104778038271834031418259252122322477923486000065358294990745849367750429412462061413307401344245390600860318672233517170786465231436362157740924932734220055107231794886109832668107783384101552129),
    (32, 3008636606603450048977450305654732990192214430061734059675295525247898801171001129661855530150140357042040064895238196959188040606833043091017731274496533690263570287144302304472142828415547858933048953649240974152574692766375600040963905664952284849188624141248220440831063685211062529229299461657947443972036524084839925718500041740088258738760868729355407925214323468987107087235651235373774639625072542983426963515546392316394119430359337414299428815885034045320694094300025406669073401),
    (32, 2284514586652547034238446532470041918909016150208458727939208036200352606733609565073530335946630570413777089350859690591589503838999192813213008112509531912350595329750945459387560010591355285409380449334803394995826712181351612352044881992559887770494271941343653958209421927036423656943268330344152095078307398564017622490340983882716234154424854730375700348555242142111859461483245893327953824044089437884048109111749428731495538831914887371672952919606924556487065023607687923155540612),
    (32, 1588069518801397329133355829297093559270993869465473703379750627626064774039769296109869420991611172981813823620648381704426024201803418712086806001765293443151161271092601548995659997499249556788561282504302584488001135028908275634045604557037117968931379685342630256666440146044438117164874581081132324210772841127220084174998926190055200171041923703225508170782476621331100480788640955661612988728175658481286788965616436067849153487839597379189039743955198144267627454059375552193483415),
    (32, 1538537637383587327892079447916654706239328673532887393975503943501347766466955807470739320365433237588809852321623038537338654165326670440499538697179670996193561641229121848293238367460812126937496540901175699977892340529900288611863249420714889665015764043280407227128957625458109053926251741759811102167183048871170665056649707285077803623230138352991408725659629746382272230478275575245456412115470202364236416018421207404420508981935560890860773161353120015164892874983629983603288325),
    (32, 24688675897945820295548549572287243961357528448729288591337776900937314085839810818396201305905904399418112273854605022689263456554889564279814040816176631059292034293864290909189590142288973829615789244551003437781532797402537774944197399971287241179122421134154821689776244359154500115290220100225221669051655915056113006560035741595235268999581662623523550333210108583154808651621702473638990964401223755323492306032316153866964796208959807839628516251447365051993211740025923283057848120),
    (32, 747439592584760169017876323409153882033776245117506848771049763435394186950918791836983400354849257671468470349829800942220915337911788670160268586378457932952880001143000124538839203397806997955931842272901279208333961879207415907596647148627311698938722325019013352007508419878978509611877913853279090003261223755344770333215157235981489227902901018829185402527359307669325260026219075906661818602428405584635726566366315244246802292472570420968961073428072820698159340953954544022339926),
    (32, 47787870883201004997648316943562303968447666071049253071375327047708258872348547282783173644807823579803229609656818426062753262722100843075067303007906026489386094133543770448118341525272208505067357324969609948032179231299690669521374009222551221349925724653333649542779008053192654095889262533881449933143567101016712752361411360273663858925585682218742631812307613623053863260984573046370419234373778927884289313285693257594604621943643454990153506947107598260469014815034059000595932046),
    (25, 487871981561999406413976424254951994918142337436824338967419600639773947499974013170528141860861801436455636975472596676252048219712185590110836530999480571641824212463527588457370131061462918865594626769453212675984867705722931873183600661978980980126700866073774116882943089806762765263910469162253318721545720629185520972945073090560108842086060804881438045814973276744029653318024)])
private def j4QNeg_5 : SparseP :=
  (decodeSparseBlocks 2251799813685248 8388608 [(32, 26855175890186599108592548532354952506150505169357201437763037635868434331856382972625201857221953689848916726048017645073062943675316513281806211511495392739462603168678785791828505757933913751625440620174679830690903424471847356817618986123537185707985280121663022714736478776850967463729682139754998599634476699391531049851086499075096499393758447151578686443597093055741603462847382442495283962046270909162123491434082588236614539664253326442133981527171085105507378155512612733442877408),
    (32, 97720247324751540713337056818014777470387539259144205747066389336179430479454522592150174685725746120348531859351220406504601637326210563905941275203049537969263849906386257885737868822127643646886031412875275059435887638797285901740884850576456773706638293811109573717612627776552900692576906850726419711160978255630547888216194759807708051732946161080750490934896762124817891089266421599532535802337712869465216111077031129909250506548603634094782159859547480781124321458197198289776934914),
    (32, 73127687116932348018280684288939272134743496437464609955138147050492314588802997432653250520718173425367672089986886609850863656768954087941059636566235987202742257710082361648512099167103873206443148912574078913104685536780438052785494344963895309586000271380261379430907176889448206942468391722469229637148783578244068861635633984141473498713360038983372795659218073264449132240873333835825441497148875641323732274888628730622190548861944797524541839669794063810859750354567893174442757960),
    (32, 96974270503412925519146531402316617771951295377054674691133335998870227147937026711245106347525375880973000797023216571200289022589653066906697105831026657381275597719047907380292032368945170055493234252486923383063400535572077866282584252999139019531338485081768783400548360474980793475502881509926317605941578158082017540848183833876469234699785640630205650437958914872926222403899896231116358943012742162496505885928985654622707097309496661348548342189830572140146442460968675608959063311),
    (32, 24666821099695025452260542390962313462253718664534494596489697387549796692986215443884749427302909931964395349319316911005139847126318409000946752100990649212733907613490045538980362902266732713553211016104793302894462170243182157035679890300312387547558180855180254388698081614787634339072202787300565893163658898273095366898546161490084686913146511131581244686181218577989018926955307502400787644448084753237678729233811019014704597830106353063183762692571723073700984314373046505354297346),
    (32, 48490093915878816318443325794377390462564180146096585536566846450900878995820935703929184638360236414557896717177085646702063561348860402969229129682074757581951684742781784563284442326718101181072434164075864445270404207817116854817691247315204468859189017817712928892304111141782164973952833509288433752444544838804197823990266775241844770763446819333036565514322264102961671432076258718673598535711092779536932126501854982181091600393997019584004406953251714067177706040569508353620070723),
    (32, 94792520277678186700245231914606579681700809855124479250493698169010518895460175984454187316594560146998226330233598151779576089861628226802566201907427734184048068747783551430215597840644063605680836314232956201768646761341926013089425138102419001381980977513547424942354532995600175296298039100083587543157127059906467101779444986090479604517035410042272802586466186399035801709665917064934310319764780940548295790955496208220413557988697862226680193256172300228700999618543946066558978),
    (32, 71659176050771173575014085517641489648040548835885344461603151749173000308801201933566952642378449647657707561815037096046247674403683872861897949681765184219955823464568773550235408549138242179767269771092697946034386075820827438462253733618744309823108222455183471365647503526410052285125279371084132690002327517700735148463082724727691386022578507407526603501973224090737001092218228590514516258405460801343253049092757601529974761076792017763294015482443133133714809953474600778090060398),
    (32, 23874311503968140284966531398379809611310553864309305989162700161900053111713074902139574582055794571253362559627864674144237872876325915081870761254949167800718716044066011116385014577591308708140028271549730596799345422301737958966647598433371047514260924299412913136478607342138701236497683150394029807349867268900324559217645063508503859748011046346281081958012705837999395069403736936577436480433890212638120907246559901893352091468173478839711871832470304116265230832805672914706830128),
    (25, 162624110175832223872935310307257455690016315201525465739872467356746374061976701274839625324574556374991328710155503704734133407716374750581015145320900095753247053943426783588143055834347478695491342788839441406683662907183870041751415041229276381272007064138968956747653666115147967782583275093511746591370292691774808200631028004476680056460305109590490828793031435842010973496552)])
private def j4Red10Data : Fin 6 → SparseP := ![j4Red10_0, j4Red10_1, j4Red10_2, j4Red10_3, j4Red10_4, j4Red10_5]
private def j4QWitData : Fin 6 → SparseP := ![j4QWit_0, j4QWit_1, j4QWit_2, j4QWit_3, j4QWit_4, j4QWit_5]
private def j4QPosData : Fin 6 → SparseP := ![j4QPos_0, j4QPos_1, j4QPos_2, j4QPos_3, j4QPos_4, j4QPos_5]
private def j4QNegData : Fin 6 → SparseP := ![j4QNeg_0, j4QNeg_1, j4QNeg_2, j4QNeg_3, j4QNeg_4, j4QNeg_5]
private def smoothPivotMons_0 : List ℕ :=
  (decodeNatBlocks 536870912 [(32, 31039037096875368330951856975535540841461044075787198573381672238028495761082322964486931029006708748102946090941670966552197065860289313780737463187260862302742426700110193921039167202687984439193924556074615693293868738796194781832172936512009274037919905704929047239116980224),
    (32, 593850524007716232848877078822916143951996831518270905311571584303246405082161480610473156514564718373864492658577852512338847542966762762003314643316314719144786092468938421751050091795750753011861824047895671994697479299358978622869485618062328738738333196782165136856105094176),
    (32, 731227659355669602677661471878302089491703272134774629112073451576726518389629402391795649727337356353291703258888641803529398095769650286585350293391722599345349643736232956885017306402460589626416954802175517745115909417188358270480137338357290053296295681895740602103938155648),
    (32, 868881502700478495514615662899374715911735068696792640292994959320441316616464866640145647904832604114638292944232698940843929620850070966936072874309547579471120863456427306130614176678538277155383635240468942032533652426434853766467191605918015756137221594548496644334171455648),
    (32, 155666641597816793629472071141764598436493619657849773093840660938317987139292933471375612620586054169152266821592812553579955093656204933789330179895969412418599401016611109666532193856182822379457651546323559552058083341559994260912179775077561147786376913801437875492658118657),
    (32, 296930267066262219462677791894285162612267291961716729193133673899543954432101940262975680246099855655335999944722942328702497440272934874717088456005297585861312328100350572043644850885640550345673273706570872605336044845648514365844749365292389161428964089075542100727016064032),
    (32, 151235121631015551933758866052196567579144368003300278573517382732094189947131605089463135895678214702395824991255366596363929853949856798121560381037031498607066593554214262149404523256949113264745578767482813700662325691242979379908275781956912300834045141240138982699461249120),
    (32, 150706860381451888801216450029532121445207505410368728251859940156581423221643749202242772126016604131299062525053130757283981629466735358837912371510116094125966418298958797414361570395910063270185106749950157430576695427805757308301871386673494718150712323048586381875627557952),
    (32, 147080308604481776648688037297426379604579840248139637349360191658656426117974619657964430608086623472720205528921971790461832604355901599234269502948752101559438597918509001955978306704392197010002895411420554106574602042521785988303126582830044481912084963725942714968670477312),
    (32, 288343934072927202481893758049946943780353512552006593448653204619882393410783626449564355796565496944609770928098873053218117147109334495380925139827011622925378163462052399078892197578845310354922980463498722891978209332389869163752049269803176038356000018897212312004762731552),
    (32, 1280752970929110689447839637915948094734185154356223316758823485475066362111235291794303412845167100964158022743394794940473837564899130928121055522423327862905073770331154812491441407005135872159830001028249083193610864750142120884653086330210631660101002972117378067113842903136),
    (32, 851708836713808461553047595210698278247907509877372368804034020761118194573828239013322999005763886693185834910984560389875169034522870208263746241952975653599252534179830960201108870064947797173883048754324642605817981399917563362281791414939589509991332102039204859291521515680),
    (32, 425737838281765302254519683483751820836429491367171403126431460501139061966392770513484612570280830625993358234016432302911083275071594938546704576905833572782197727111248612431118656707536684631668603942734635679517602693318249722938875401648799565276693477389908870255666667520),
    (32, 850903867995683303711099092037791570232415593057712043577988976766149923228079647093315687338620040564055250940676053895298508382048370830780800512265724502122596413512972076693678600943562103300095606392848369340789203735416921244470672872897450803553238622504250276007827805184),
    (18, 10297196506179270222490362826829447403361384402818690968621227282887614357118330641580405897568776819996739855541250976719286244463138871020502524802063406208)])
private def smoothPivotMons_1 : List ℕ :=
  (decodeNatBlocks 536870912 [(32, 31039037096875368330951856975535540841461044075787198573381672238028495761082322964486931029006708748102946090941670966552197065860289313780737463187260862302742426700110193921039167202687984439193924556074615693293868738796194781832172936512009274037919905704929047239116980224),
    (32, 168407787617685585895326933740873005242971926822720550062478321291417311989768232716285784794746932123848283024503505147332690440277057556793887013393603424478934922830810608078909829870539593246246165253627111403626403476078694281819477047073086818358770347964548036717676858400),
    (32, 731227659355669602677661471878302089491703272134774629112073451576726518389629402391795649727337356353291703258888641803529398095769650286585350293391722599345349643736232956885017306402460589626416954802175517745115909417188358270480137338357290053296247324623184372741452072000),
    (32, 301630109146656332210629456597624064411290606960531663522525170784658767862232289365652898710119300945033819110654076481558258848447900559291588765303032397150415963360711512254079779362252590322636423436063837573748727807736621727651882281978559075116568397261766720394718347488),
    (32, 297752004645272106264443519183707778187577400995490522383898656014509024244594931573879552486832724701008080517457851228549543439258015937059035208663826380409363066562415447644254621692215086765484437197849333047448693587718950110731915048545054885465567468757761403121335074880),
    (32, 13312955380164939816155176722847616299848310861780555978792516251760873341334913027426740933919787007453328077247063040487254234203443736650855477662483983119463458831571509346257922570979166453859608344550803702343788702462273680919354028764675217883330528683588673050441289760),
    (32, 576946180927087918167958512191875275626666578305404075564625660408912706821440973784977939861145873589728001520668321244253637507055112004949604180700635077152090632148123868761826769894054723793303221413422922525066822624902185312591690946830804301967886058482860774382885671008),
    (32, 860026846801101759253182123415153580459668923965950023850970980730987428323167478415122481869696722511340175283836491722593180851150836076588501977000469225507951293145598910142103185784332940905518269194503033624977526737906720141710226610712821891406826162744043112926718072832),
    (32, 576124442027335152870969418868642556960402899053487048961115998408566447962510602071678414915831926992717487707903239943106085755342877833160080796695382411248280988588045510088135128351857521550886220314894093899685276431746609359046534007794476582122652120636860615211717035200),
    (32, 146811985698440057368038536239790810266082541000506248753922944993717863556913568319130756668011709036427471325962773385091056726309062781318821322874770127750935603613512775560467726853999596677581033318054923134076931221860679523383555797973952418694008164194333723297283311680),
    (32, 4709853261790371977857973442655251740072401752513185241604689769017346226223966207433821053202389424979674391935589131401468569066421089449537509478573518931828703848830762457263360859636219310235059491644670133105695178173424564715761953735617077564413569997571967126378515488),
    (32, 713501577375288522699753811924028502500109349208746823345584445059626835700687294697962068940908072302332737886785955966145053200723113282539432063994250211203001781868211490837694345475652673633129812760897065160426152327248215354999876753759180246605275163474186835808719274208),
    (32, 142648788637680534952974832207858348747230588593590142829036913452432628925813291276051811446143855991669595974631297320879549560786256418785397064858745535671132428915916089184651869950153873273995285524410664849180286798825121928952661211363930143038331164405564207667004572768),
    (32, 320258485340642110444694562385398417482743842719328420046105748098874504046971573313840329221696538438882290103112101523138258634881324108576289921010357360029688689163975668675302341266385544160837384431532156929282982158274036047211228579678614638324877070058921149379839040),
    (32, 567529723943186332162665089949141332803103243197026602625926188369085734373083629213112046435867871277054611696525249136494391501334525836524489857078783269839787347773883250862985225425572143321064554984030972808022656157979849882327257390072500223192314409934265026520652260352),
    (32, 992704138747918139806840099507891510218778645733593307320164577298238871641253998019716517316323535180518696761984929532702668632616405938357282620716265732832624523467255558011843859730548824726431648945617255449918482493141524989246073367516226932315132972866444143483045347456),
    (20, 2967964822284143019897164788063039545326077229734380042600298302123670671008523756127265040306681935710089376444546805119579298010770395216596409921301559202435250781721463808)])
private def smoothPivotMons_2 : List ℕ :=
  (decodeNatBlocks 536870912 [(32, 31039037096875368330951856975535540841461044075787198573381672238028495761082322964486931029006708748102946090941670966552197065860289313780737463187260862302742426700110193921039167202687984439193924556074615693293868738796194781832172936512009274037919905704929047239116980224),
    (32, 168407787617685585895326933740873005242971926822720550062478321291417311989768232716285784794746932123848283024503505147332690440277057556793887013393603424478934922830810608078909829870539593246246165253627111403626403476078694281819477047073086818358770347964548036717676858400),
    (32, 731227659355669602677661471878302089491703272134774629112073451576726518389629402391795649727337356353291703258888641803529398095769650286585350293391722599345349643736232956885017306402460589626416954802175517745115909417188358270480137338357290053296247324623184372741452072000),
    (32, 301630109146656332210629456597624064411290606960531663522525170784658767862232289365652898710119300945033819110654076481558258848447900559291588765303032397150415963360711512254079779362252590322636423436063837573748727807736621727651882281978559075116568397261766720394718347488),
    (32, 297752004645272106264443519183707778187577400995490522383898656014509024244594931573879552486832724701008080517457851228549543439258015937059035208663826380409363066562415447644254621692215086765484437197849333047448693587718950110731915048545054885465567468757761403121335074880),
    (32, 13312955380164939816155176722847616299848310861780555978792516251760873341334913027426740933919787007453328077247063040487254234203443736650855477662483983119463458831571509346257922570979166453859608344550803702343788702462273680919354028764675217883330528683588673050441289760),
    (32, 576946180927087918167958512191875275626666578305404075564625660408912706821440973784977939861145873589728001520668321244253637507055112004949604180700635077152090632148123868761826769894054723793303221413422922525066822624902185312591690946830804301967886058482860774382885671008),
    (32, 860026846801101759253182123415153580459668923965950023850970980730987428323167478415122481869696722511340175283836491722593180851150836076588501977000469225507951293145598910142103185784332940905518269194503033624977526737906720141710226610712821891406826162744043112926718072832),
    (32, 576124442027335152870969418868642556960402899053487048961115998408566447962510602071678414915831926992717487707903239943106085755342877833160080796695382411248280988588045510088135128351857521550886220314894093899685276431746609359046534007794476582122652120636860615211717035200),
    (32, 146811985698440057368038536239790810266082541000506248753922944993717863556913568319130756668011709036427471325962773385091056726309062781318821322874770127750935603613512775560467726853999596677581033318054923134076931221860679523383555797973952418694008164194333723297283311680),
    (32, 4709853261790371977857973442655251740072401752513185241604689769017346226223966207433821053202389424979674391935589131401468569066421089449537509478573518931828703848830762457263360859636219310235059491644670133105695178173424564715761953735617077564413569997571967126378515488),
    (32, 713501577375288522699753811924028502500109349208746823345584445059626835700687294697962068940908072302332737886785955966145053200723113282539432063994250211203001781868211490837694345475652673633129812760897065160426152327248215354999876753759180246605275163474186835808719274208),
    (32, 142648788637680534952974832207858348747230588593590142829036913452432628925813291276051811446143855991669595974631297320879549560786256418785397064858745535671132428915916089184651869950153873273995285524410664849180286798825121928952661211363930143038331164405564207667004572768),
    (32, 320258485340642110444694562385398417482743842719328420046105748098874504046971573313840329221696538438882290103112101523138258634881324108576289921010357360029688689163975668675302341266385544160837384431532156929282982158274036047211228579678614638324877070058921149379839040),
    (32, 567529723943186332162665089949141332803103243197026602625926188369085734373083629213112046435867871277054611696525249136494391501334525836524489857078783269839787347773883250862985225425572143321064554984030972808022656157979849882327257390072500223192314409934265026520652260352),
    (32, 992704138747918139806840099507891510218778645733593307320164577298238871641253998019716517316323535180518696761984929532702668632616405938357282620716265732832624523467255558011843859730548824726431648945617255449918482493141524989246073367516226932315132972866444143483045347456),
    (20, 2967964822284143019897164788063039545326077229734380042600298302123670671008523756127265040306681935710089376444546805119579298010770395216596409921301559202435250781721463808)])

private def det3PN {R : Type*} [CommSemiring R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R × R :=
  (a00 * (a11 * a22) + a01 * (a12 * a20) + a02 * (a10 * a21),
   a00 * (a12 * a21) + a01 * (a10 * a22) + a02 * (a11 * a20))

private def det4PN {R : Type*} [CommSemiring R] (M : Fin 4 → Fin 4 → R) : R × R :=
  let d0 := det3PN (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3)
  let d1 := det3PN (M 0 0) (M 0 2) (M 0 3) (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3)
  let d2 := det3PN (M 0 0) (M 0 1) (M 0 3) (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3)
  let d3 := det3PN (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
  (M 3 0 * d0.2 + M 3 1 * d1.1 + M 3 2 * d2.2 + M 3 3 * d3.1,
   M 3 0 * d0.1 + M 3 1 * d1.2 + M 3 2 * d2.1 + M 3 3 * d3.2)

private theorem map_det4PN_fst {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (M : Fin 4 → Fin 4 → R) :
    f (det4PN M).1 = (det4PN fun i j ↦ f (M i j)).1 := by
  simp [det4PN, det3PN]

private theorem map_det4PN_snd {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (M : Fin 4 → Fin 4 → R) :
    f (det4PN M).2 = (det4PN fun i j ↦ f (M i j)).2 := by
  simp [det4PN, det3PN]

private theorem det4PN_sub_eq_det {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    (det4PN M).1 - (det4PN M).2 = (Matrix.of M).det := by
  rw [det_fin4_cofactor_row3]
  simp only [det4PN, det3PN, Matrix.of_apply]
  ring

private def seedQPacked10 : SparseP :=
  [(2097152, 107), (65536, 108), (64, 2), (2, 1)]

private theorem seedQPacked10_eq :
    packedEval seedQPacked10 = familyQ tinySeed109 := by
  have h108 : (108 : k109) = -1 := by decide
  have h107 : (107 : k109) = -2 := by decide
  have hs : tinySeed109 41 = 2 := by decide
  simp only [seedQPacked10, packedEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.cast_one, Nat.cast_ofNat, h108, h107, familyQ, qMap, d0, d1, hs]
  have e0 : expPacked 2 = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e1 : expPacked 64 = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e3 : expPacked 65536 = Finsupp.single 3 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  have e4 : expPacked 2097152 = Finsupp.single 4 2 := by ext i; fin_cases i <;> simp [expPacked_apply, getDigit]
  rw [e0, e1, e3, e4]
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, map_neg, map_ofNat]
  ring

private def seedJ4BlockRaw10 (r : Fin 2) : Fin 4 → SparseP
  | ⟨0, _⟩ => seedPfRaw (j4EvenRows r 0)
  | ⟨1, _⟩ => seedPfRaw (j4EvenRows r 1)
  | ⟨2, _⟩ => seedPfRaw (j4EvenRows r 2)
  | ⟨3, _⟩ => seedQPacked10

private def kronBase10 : ℕ := 2 ^ 40
private def kronBase16 : ℕ := 2 ^ 36

private def kronQPos10 : ℕ := fastShift 2 40 22 + fastShift 1 40 2
private def kronQNeg10 : ℕ := fastShift 2 40 29282 + fastShift 1 40 2662

private def kronQPos16 : ℕ := fastShift 2 24 6 + fastShift 1 24 2
private def kronQNeg16 : ℕ := fastShift 2 24 29478 + fastShift 1 24 1734

private def sparseCoeffSum (p : SparseP) : ℕ :=
  p.foldl (fun acc t ↦ acc + t.2) 0

private theorem sparseCoeffSum_eq (p : SparseP) :
    sparseCoeffSum p = (p.map Prod.snd).sum := by
  have h : ∀ (l : SparseP) (init : ℕ), l.foldl (fun acc t ↦ acc + t.2) init =
      init + (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons t l ih => intro init; simp [List.foldl_cons, ih, add_assoc]
  simpa only [sparseCoeffSum, zero_add] using h p 0

private def zipCoeffSum : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | _ :: ms, c :: cs, acc => zipCoeffSum ms cs (acc + c)

private theorem zipCoeffSum_eq (ms cs : List ℕ) :
    zipCoeffSum ms cs 0 = ((List.zip ms cs).map Prod.snd).sum := by
  have h : ∀ (l1 l2 : List ℕ) (init : ℕ),
      zipCoeffSum l1 l2 init = init + ((List.zip l1 l2).map Prod.snd).sum := by
    intro l1
    induction l1 with
    | nil => intro l2 init; simp [zipCoeffSum]
    | cons m ms ih =>
      intro l2 init
      cases l2 with
      | nil => simp [zipCoeffSum]
      | cons c cs => simp [zipCoeffSum, ih, add_assoc]
  simpa only [zero_add] using h ms cs 0

private def checkJ4Kron (idx : Fin 6) : Bool :=
  let r : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let M : Fin 4 → Fin 4 → SparseP := fun i j ↦ packedDeriv (j4EvenCols c j) (seedJ4BlockRaw10 r i)
  let Mk : Fin 4 → Fin 4 → ℕ := fun i j ↦ kronHorner 40 slot10 (M i j)
  let Mc : Fin 4 → Fin 4 → ℕ := fun i j ↦ sparseCoeffSum (M i j)
  let kp := (det4PN Mk).1
  let kn := (det4PN Mk).2
  let cp := (det4PN Mc).1
  let cn := (det4PN Mc).2
  let red10 := j4Red10Data idx
  let red16 := smoothGenRedData ⟨idx.val + 5, by omega⟩
  let qwit := j4QWitData idx
  let qp := j4QPosData idx
  let qn := j4QNegData idx
  let k_lhs := kp + kronHorner 40 slot10 qwit * kronQNeg10 + 109 * kronHorner 40 slot10 qn
  let k_rhs := kn + kronHorner 40 slot10 red10 + kronHorner 40 slot10 qwit * kronQPos10 +
    109 * kronHorner 40 slot10 qp
  let c_lhs := cp + sparseCoeffSum qwit * 3 + 109 * sparseCoeffSum qn
  let c_rhs := cn + sparseCoeffSum red10 + sparseCoeffSum qwit * 3 + 109 * sparseCoeffSum qp
  isDescSparse slot10 red10 && isDescSparse slot10 qwit &&
  isDescSparse slot10 qp && isDescSparse slot10 qn &&
  red10.all (fun t ↦ packedDeg t.1 == 10) &&
  red16.all (fun t ↦ packedDeg t.1 == 10) &&
  qwit.all (fun t ↦ packedDeg t.1 == 8) &&
  qp.all (fun t ↦ packedDeg t.1 == 10) &&
  qn.all (fun t ↦ packedDeg t.1 == 10) &&
  decide (c_lhs < 1099511627776) && decide (c_rhs < 1099511627776) &&
  (k_lhs == k_rhs) &&
  checkZeroP (packedSub (normP red16) (normP red10))

private theorem seedJ4Kron_0 : checkJ4Kron 0 = true := by decide +kernel
private theorem seedJ4Kron_1 : checkJ4Kron 1 = true := by decide +kernel
private theorem seedJ4Kron_2 : checkJ4Kron 2 = true := by decide +kernel
private theorem seedJ4Kron_3 : checkJ4Kron 3 = true := by decide +kernel
private theorem seedJ4Kron_4 : checkJ4Kron 4 = true := by decide +kernel
private theorem seedJ4Kron_5 : checkJ4Kron 5 = true := by decide +kernel

private theorem seedJ4Kron_all (idx : Fin 6) : checkJ4Kron idx = true := by
  have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 := by
    rcases idx with ⟨n, hn⟩
    interval_cases n <;> simp
  rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact seedJ4Kron_0
  · exact seedJ4Kron_1
  · exact seedJ4Kron_2
  · exact seedJ4Kron_3
  · exact seedJ4Kron_4
  · exact seedJ4Kron_5

end SeedJacobianChecks

/-! ### Exact Degree-16 Witness Checks -/

section SeedWitnessChecks

open QcrPfaffianSeed QcrPfaffianFamily

private def smoothPivotMons_3 : List ℕ :=
  (decodeNatBlocks 536870912 [(32, 172847692147006604988747178241817554574860409584626687471781405821251181658046562446165486111324086689774927994085226800295665154923047991646021428672165197220440878668571731491215182537959535486846349693022618510029031263819613180554004356893796054405247436689324963463872643072),
    (32, 22989350978435798327975991913565050563984535673301089104970542249095315642131026895317007002111905767591426231915194730937753115590875345473013979124194751813791160687234459825250435157943329855390042556170121854536309790735173963302769328008045580767254747835844146120491010144),
    (32, 160098162092912063623948987046777048292613182566083959364307387514783939287502629614332388962009987141777315575488402338366451964506667542780710647547889426323069412451166538545649122807557076972395792552060117789637351968852153042871547018037956156084773564058009451364743252000),
    (32, 14403018512879400837859316791528249438905321093124352481272536907162394739112722048501279824522328514188228092529951593989540680235801371074469184363624324173027119665501755241197100775392732019195890157085721483909334775211792726354795201570651874829750421622405261752757519360),
    (32, 864173275000976554184479613828485435031568534583699374631980557841189291927757803899771670053505677343680055272007733565469324600304988875831267412655251152337364383194474274500053953919285279190247084972591897284559329330085709642552503956671385841324863288280536348080662054944),
    (32, 434600879271955841259449206115402551498056281161288282472955108384181719251932568504916828782506482443568303371844526831687877431351625073843724919094440778353301039048443461128705250237504831339157424112612525497683188855247869792677596751827750489073094603869371996145273798688),
    (32, 5548360494633632733936394520093833477455501564712478199719972807685087165364640312682622097120195802938654966453681993823794180406928410018564246078367278520937198681907166637594645721534461032406344800657308354650197426210228178604925594893233610824656715277915511557894246464),
    (32, 1139212637992103770381278835012382078621066780390875843043901539792785046645937394641222469227017944416384845730617653837524163407656101914826978235927724230944856411100539441094602792072822926524167141955208348878667098361751359375394075949063624492728798332992388911917325091872),
    (32, 142657173200200310381731418300465041290288324499030299279909235384730359811442950430889032256804980819076766793864465420171136152453936782505152282606983962610624371439651614274128901069737069469097072595528934459404486933484108800525668259813106177765706969786677236708943079456),
    (32, 425737839074214151466955034105990691697885193875477959784109628513200956864704084906277970191080394842458530990938053365445196779497833264370717414058709489164075739136176633200612451704983394285954702767081899607579408834182092157848775072270182816475463654535308116855615589376),
    (32, 1276321451226464271125873386810745494734343966649888281971706116529674324991055509383445739116058305559563285746308287837507997455082270611180498090823773417425550093736466776877775432657674569758502406558162860828940260439149627524079822033753610239699307051902614555813440721920),
    (3, 116056878863148420595450880)])
private def smoothPivotMons_4 : List ℕ :=
  (decodeNatBlocks 536870912 [(32, 302183525404522198648643079896391310649322351198824405266533092169806433391456435177568324960401684570199791392593450297100848064199765124067286058367161101826574175063755959090238736681255330960633167813496595898071843332394213523674501485295639192746402493383058079442416959488),
    (32, 1143644158751353862765478395723385788577021538411207720350894333292349869656715420491716003859147817600280921233639767477596030926467538131981061557893318935704814982830680339175052605635046662695234660999052795086076586148830478002100038325322695978526403755778532869025076218880),
    (32, 1701755803318129966516440595605370012651417200042366543742124836470351336042405818363452093078881133797485807314204270384079032211460636632738251757846034239931789802703532634895274413794281386978351588191086582125119973924137940876808826112244281704976462517089371126926611058688)])
private def smoothPivotMons_5 : List ℕ :=
  (decodeNatBlocks 268435456 [(32, 330186098227534410402019505169528720420279155553296152817437076564527780069415392767469912881262749338096383690829762122131407119654776218629596990556945380743093178547122099436892943182484126932348114858339283122057354677751233514225900697357779080509017964851390054400),
    (1, 201326592)])
private def smoothPivotMons_6 : List ℕ :=
  (decodeNatBlocks 268435456 [(32, 134141377094904235797777311464076197311038109041435898948236235079215940609557227546925686491214997105339858621246617241057268798349677197132155749172189723387776560502658606114793289549313966044185917186839336863471793984137160768674088635747455208454368038373497503744),
    (28, 76309369462280905520450452613100434329969359065091205975111589453136633859071202132003898875148891272264698615961316828293358773560602704827597330502344634375493192949746624565042161063875024737216706645105170815738959864990463217894432)])
private def smoothPivotMons_7 : List ℕ :=
  (decodeNatBlocks 268435456 [(32, 134141377094904235797777311464076197311038109041435898948236235079215940609557227546925686491214997105339858621246617241057268798349677197132155749172189723387776560502658606114793289549313966044185917186839336863471793984137160768674088635747455208454368038373497503744),
    (28, 76309369462280905520450452613100434329969359065091205975111589453136633859071202132003898875148891272264698615961316828293358773560602704827597330502344634375493192949746624565042161063875024737216706645105170815738959864990463217894432)])
private def smoothPivotMons_8 : List ℕ :=
  (decodeNatBlocks 268435456 [(32, 134141377094904235797777311464076197311038109041435898948236235079215940609557227546925686491214997105339858621246617241057268798349677197132155749172189723387776560502658606114793289549313966044185917186839336863471793984137160768674088635747455208454368038373497503744),
    (28, 76309369462280905520450452613100434329969359065091205975111589453136633859071202132003898875148891272264698615961316828293358773560602704827597330502344634375493192949746624565042161063875024737216706645105170815738959864990463217894432)])
private def smoothPivotMons_9 : List ℕ := (decodeNatBlocks 268435456 [(14, 7565185213193309250185606538907729892206028874678689919303114562452321608229149262895187558871505577653179778892562432)])
private def smoothPivotMons_10 : List ℕ :=
  (decodeNatBlocks 268435456 [(32, 330186098227534410402019505169528720420279345153526583891133290934756387234318253208182084515257075372886209407334583822326823927883999569964597535946190533299788038386166362299510318049399531942784170158059067663045923540222534014662105128744327668321047377162738335744),
    (1, 201326592)])
private def smoothPivotMons : Fin 11 → List ℕ :=
  ![smoothPivotMons_0, smoothPivotMons_1, smoothPivotMons_2, smoothPivotMons_3, smoothPivotMons_4, smoothPivotMons_5, smoothPivotMons_6, smoothPivotMons_7, smoothPivotMons_8, smoothPivotMons_9, smoothPivotMons_10]
private def smoothWit_0_0 : List ℕ :=
  (decodeNatBlocks 128 [(32, 2791408596198415721333904541836222990308913819268747536970563606172),
    (32, 6656066113869797834549869093427324430498723377890238798604696180563),
    (32, 1183932614128674268502395716439121789053485432962183589298006907733),
    (32, 3260053692905306975415369846669697380142998683412867765427164794593),
    (32, 14468232473992215411966757239475433534440623651517422063856520924556),
    (32, 3821481399253894106083339637282341815970539748111307984241521514601),
    (32, 8746720581222919396783978101223900158646791891659546497867782133936),
    (32, 21660369155279828923892274517583816161100160515678875979481895607454),
    (32, 14150792492042245191908635019244389837852691148418110352959278324226),
    (32, 8047272090810638533284838036669179328473099115570178501619246197789),
    (32, 5388696509917615631454470372854084075859760696451185552788260881637),
    (32, 19726702007530425757779474005849980713023656668606191043375251256677),
    (32, 9951765273230873223405990505953067381028260785122119603943985349762),
    (32, 65951829841537514758099292641557415267363837846790206124539389094),
    (18, 47972172297551615568152558248932693095)])
private def smoothWit_0_1 : List ℕ :=
  (decodeNatBlocks 128 [(32, 17315389394086374258106739601849558083188992103288150531521743546061),
    (32, 17652171078826281816649280507448192426954923008844278288932790159372),
    (32, 9341974064164447034281073962229322317700271403543236419159190986823),
    (32, 9547392734472165542875239825704427116232946339044677376316654607238),
    (32, 2187040078019626021485783143692447979845272246985553816472722630252),
    (32, 5797121921801569278170824102660843318640050825200027405454010392629),
    (32, 3612477725372997613601560363597297084727421796150357841793314937045),
    (32, 4430309720654644692744181685291221857478295058045676974858734168888),
    (32, 8813787154981245234085352948211912558289083873263431834922163415084),
    (32, 2131733990232811300884364995373183784899034092629303416041308621350),
    (32, 4514989389659781566619665961102710762246239806687788852495211815842),
    (32, 8168032084051508748374463704699828981374634392763864292358418640900),
    (32, 12564295496021716388360136453686186308714757039365070164528613754331),
    (32, 15759807074238536398090013778730906277383668319922312920801647578826),
    (32, 10428609216388155788473371314079274099660719190014736250634540135734),
    (32, 3000674289441048705990521519400723251208906597350991787747079022003),
    (20, 548748233815554915130199263786175828861321)])
private def smoothWit_0_2 : List ℕ :=
  (decodeNatBlocks 128 [(32, 2200793819305599564780327711650926512511772427556604279799013863062),
    (32, 6906340863117800805101291079208733305354390357021167719751183141512),
    (32, 15514212796808101070408302359436550412391183262961738126076522421474),
    (32, 10239642189875667813173878371154731852126043662553581435953173652547),
    (32, 6655038024095108216432780699687047331141956131333547350124289240886),
    (32, 22889265984848505827219613688553583601934764643283712539333477253331),
    (32, 13548496521465476354581997901672503408643599560328759813856551154560),
    (32, 6476073792995315858841136140734968054471296547840635650999520166362),
    (32, 17357190381044046789072503136230407541837997742063449407635369482566),
    (32, 5139786117747213012750842045470138458102872557788436666569797668524),
    (32, 8852919728137377490727559450377609175946323881711063857298947821249),
    (32, 6153372284811082229275904245597960007785563412252200377353333150472),
    (32, 17634416291444549586623757113592743788651365998691373829804464193705),
    (32, 19751713077997994865383448956279576625382286916200829095908799516838),
    (32, 15486174084264076006945344536146234122865784300858249370932487623623),
    (32, 18148716467715545638073140277428024827775485472858407607897928229189),
    (20, 63558651685009451651620024006532396046293)])
private def smoothWit_0_3 : List ℕ :=
  (decodeNatBlocks 128 [(32, 13535930681616679038422639903194250181701498363097832312741342451275),
    (32, 17083847710178084570518744458411842980712810284984726018898723451738),
    (32, 2131495578756470746199440141026783382518381245094938100902506213258),
    (32, 7613952834950027430001292254192912311459490255484395237374299931997),
    (32, 12475876559925827715726718683689667215068985399407076044699798904793),
    (32, 9393744291329986799813455244388172110012253081595917599112057057334),
    (32, 8028033337185639813497999196104794817646816893692117365014998127772),
    (32, 18904071608191356870556108040373383265372440009345718686229781344331),
    (32, 8866373437519233151640045751785052844557869464115637446358556496201),
    (32, 4593171043960039893402073251295089662718318948505185834744848834330),
    (32, 21402599654762964456122988017859796302214277900003688841828371915843),
    (3, 1401769)])
private def smoothWit_0_4 : List ℕ :=
  (decodeNatBlocks 128 [(32, 11459796921685784102605025611534362802986625748664715451132934727590),
    (32, 11934386095616845870222140581713437290921462327955690318968346780708),
    (32, 12047705890533563368861227986044506126658218174914113138172177737357)])
private def smoothWit_0_5 : List ℕ := (decodeNatBlocks 128 [(32, 7749742765749401763894545756175182319737721638982657646111359575328), (1, 99)])
private def smoothWit_0_6 : List ℕ := (decodeNatBlocks 128 [(32, 9528787851509694348294561245093467508564891983441876395007083540037), (28, 78486824419615532206807383575619708934330981312065028277900)])
private def smoothWit_0_7 : List ℕ := (decodeNatBlocks 128 [(32, 12306915948183004970041854169695153549387898516176905431824792456863), (28, 61276133473377634048931347855975857735787427491572645914626)])
private def smoothWit_0_8 : List ℕ := (decodeNatBlocks 128 [(32, 10135559001090813933854548252502636376191792009013310956333974798668), (28, 11866125926448501547240040693501280248327185750243620579585)])
private def smoothWit_0_9 : List ℕ := (decodeNatBlocks 128 [(14, 173915401112827376703351805088)])
private def smoothWit_0_10 : List ℕ := (decodeNatBlocks 128 [(32, 21023198150314545187563275310384721941237075943218810119556548949295), (1, 21)])
private def smoothWit_0 : Fin 11 → List ℕ :=
  ![smoothWit_0_0, smoothWit_0_1, smoothWit_0_2, smoothWit_0_3, smoothWit_0_4, smoothWit_0_5, smoothWit_0_6, smoothWit_0_7, smoothWit_0_8, smoothWit_0_9, smoothWit_0_10]
private def smoothWit_1_0 : List ℕ :=
  (decodeNatBlocks 128 [(32, 16604337586764279293156438342074085246094911767417277166435373303121),
    (32, 4022042571458195177848951099099378699969774681391945288014927413931),
    (32, 21816099742044913978181446148918280388028289124853634007103977324778),
    (32, 21507657318073778468441157391832127042865691383841253354012330534432),
    (32, 18369174761344508204418398927408695544115524851754194793629817511787),
    (32, 22157886745523894546126157028473650778529221031272702296016261518444),
    (32, 6389753274467176566450491473971521587427579156621388854143815916136),
    (32, 9287863438490179403930730972574460630183816194382324111493701820843),
    (32, 18960521005985387008811450899831186312680102164857937743445515306058),
    (32, 10563372050277237539517936886188430620637642597612874822146308546512),
    (32, 306337667173206587910724138785029988986717294554768053851153154751),
    (32, 5594052034063100490002430985748474074943325490549655422023869668065),
    (32, 1819009079992439382567514151037594211664843764149167890147533023570),
    (32, 20659831752922622566277568637202042989044119272387448607161409478440),
    (18, 45954657437052345724437544052050996870)])
private def smoothWit_1_1 : List ℕ :=
  (decodeNatBlocks 128 [(32, 12716128726646211511499011940894652721175396941319431835837425508736),
    (32, 16038863732253888019805746370034523477329405241023515278961607266114),
    (32, 11726223197095075177481992789415516674700735169109790834508872143509),
    (32, 13197855188907596838962387843904716920948424618695727497206857783430),
    (32, 11089108271480972529535658632635156366194207328109754356812033886924),
    (32, 17749725839887198525991383627597179794447746590341236078823429495377),
    (32, 6030024517047279895588302980920336247648672154614897433678501990508),
    (32, 11744326195675525918565850527262310941267195887827332985747735110093),
    (32, 16743207199073513549267360958137354202700562727078195371624602028906),
    (32, 9937943866203052790489203171110556324343465168602989814511020893222),
    (32, 36831888196078590757920897198738938319743892982795537502365348882),
    (32, 10541105217949452929134294775322682244114270383379949507764299194820),
    (32, 6652250116453000479327953196606678077396217303413410753361823663201),
    (32, 21946649111080953818927033798446078363733130061032417738150544421564),
    (32, 13922624133559871121595743099613183502331321208080293060348719934227),
    (32, 7512928199403934969928964561002010255756187908697229112788667352681),
    (20, 39586080173731138866297593158782235852855)])
private def smoothWit_1_2 : List ℕ :=
  (decodeNatBlocks 128 [(32, 10567091207576123146994422364261883582455462848736483632747114563814),
    (32, 5564519845983779433363122926740438832155587956254608778364557062505),
    (32, 13342215935377865565108376850331649241104218006290049768570285813072),
    (32, 14844315212854872964868308828132898737426741610021687352142079592914),
    (32, 4446608906226710931866729062885446092497101976053273724266612847119),
    (32, 20091244067193097679724760084836764958120213452292885600559701533570),
    (32, 9987281373302102936227207910568636052091555228125436330783628277095),
    (32, 660227994135567829683412369101093738705844418984404174719609873096),
    (32, 4980406417447180661624930157220706745963851059395588527773255472801),
    (32, 18969396966045600863182294525513210688320374784703240287880860647555),
    (32, 133828317910843389334813431613517721108063292033031706436669334058),
    (32, 19691761588210144203411606589866600793510613301895831514327640254107),
    (32, 18604372952290280791562729133800820607441642308696931396633468343007),
    (32, 11688932089932521013997321585828121573488843650500001921480679973441),
    (32, 16527458135975245441505535453611336249150826014099020856132002508857),
    (32, 13291320227785794345857395925635845610186603529831411289916976155169),
    (20, 90024504155273266628836145715180093882390)])
private def smoothWit_1_3 : List ℕ :=
  (decodeNatBlocks 128 [(32, 17392225983491014169399786760988951102061984320017456735874662507175),
    (32, 8459276160841084434009457600613168958393999690161738864188373100565),
    (32, 16768664394957578866893621357691275749369634752584255799560097870492),
    (32, 12485117031636538869201562117304669593416033088207623036580696536476),
    (32, 13387088713957926189541115051284237388596958601746143780724887559525),
    (32, 14611184528235321972553624379801279110584540661551950810389307106665),
    (32, 7275079179116173571259538105509374534836387892825365029260729314471),
    (32, 9758489733756784656496432581713573497715549783170786059103171119679),
    (32, 9724349851240746037534378479807161653816895997824366106194319434192),
    (32, 4179621304711682031990927079082546616959230634708544996081757611720),
    (32, 482727862593842663344343557234605645519839804928785495234821761746),
    (3, 1138788)])
private def smoothWit_1_4 : List ℕ :=
  (decodeNatBlocks 128 [(32, 11182883392135411602858236870182990923338223149565787443251439670966),
    (32, 7493030358628131473976327453261360176604121208299947524600445939817),
    (32, 4881042975003469487939379577313509777609806472502777452529462782256)])
private def smoothWit_1_5 : List ℕ := (decodeNatBlocks 128 [(32, 16591950300251572179496313416258131486115906466542279055380281547922), (1, 88)])
private def smoothWit_1_6 : List ℕ := (decodeNatBlocks 128 [(32, 15643042875075339379549563985341876515417349674787572341895611276570), (28, 57439331957295315693391396913182164927754713794053010943037)])
private def smoothWit_1_7 : List ℕ := (decodeNatBlocks 128 [(32, 17325868819703241208599228373169020384103380975074759654872434750273), (28, 46044438088865656154145577249105240518835630394978374593805)])
private def smoothWit_1_8 : List ℕ := (decodeNatBlocks 128 [(32, 3466487872732426684053906350896384238546816193961199021326203317035), (28, 21389722615961496876877764868934110495247072016974718593454)])
private def smoothWit_1_9 : List ℕ := (decodeNatBlocks 128 [(14, 160430585310579663876690812842)])
private def smoothWit_1_10 : List ℕ := (decodeNatBlocks 128 [(32, 18826675133681599728827464670035923256346370580956123197496323855176), (1, 33)])
private def smoothWit_1 : Fin 11 → List ℕ :=
  ![smoothWit_1_0, smoothWit_1_1, smoothWit_1_2, smoothWit_1_3, smoothWit_1_4, smoothWit_1_5, smoothWit_1_6, smoothWit_1_7, smoothWit_1_8, smoothWit_1_9, smoothWit_1_10]
private def smoothWit_2_0 : List ℕ :=
  (decodeNatBlocks 128 [(32, 12848608590407185531564508263086058570672757774131838730500855849409),
    (32, 7027366759199334383275169085751190514230535836620165149166867057031),
    (32, 20546529620124046984258270350073829022895671133193746549749543182465),
    (32, 19860913950813362582519988330500142261977917587830280139690834696598),
    (32, 12133652758126173210175356033621379688439028300518223186006452374941),
    (32, 14357106667979722879671197002739663200858207529016772036446038050515),
    (32, 8107835911790244867839569672351670756666106191978722680818888786465),
    (32, 14956446107570001702410089138414179328945396315257985354144564074980),
    (32, 15492546404368016652122100103833389345398299362598656419560199572518),
    (32, 6350565602393058592895967603268660579366633488105824331332945812115),
    (32, 6987961362970161201257031268334569298277409532774967203402660173750),
    (32, 16806070213941804517117248403369341147747269192445492944619872387675),
    (32, 6408270014069133864013033132530905750659618863389091781371948427043),
    (32, 20179473057531162438282020471494327055265759120647182373530280685659),
    (18, 44984941144913338225061700403141724944)])
private def smoothWit_2_1 : List ℕ :=
  (decodeNatBlocks 128 [(32, 19977596544081066837049398520713194439103921426726420914095459930673),
    (32, 4986915108239405684708609108831300196275308822885518094983018748308),
    (32, 18393845910374777548420772200853491088135648271709795485141257195658),
    (32, 16034267769800881873928120534677608641817050553894384867313071106112),
    (32, 18687564671224545229465433744260117524554338205712796710719818933139),
    (32, 14832698877371087140217067461850597892639928561688002529280111224966),
    (32, 4366057550937765574085533095422947855628072672181270643887440494669),
    (32, 8575169098813950414641550124610808273064408586145905827773443115998),
    (32, 18348038754418063356310718469830906177999831193165834834969906531112),
    (32, 1984575982972194408764314239848534988869685125258161406603958616803),
    (32, 76118250044614444270923788068680513934367063411116430856903954866),
    (32, 13922624737480953653740541275177834665705859106556412435577096415692),
    (32, 10593214802945057907044623530607848489155953387777169061104148548806),
    (32, 14775475261022190123181294901154780566110165360028151322574850978715),
    (32, 16114429253662831361660646228878696358604053228926140105713487565110),
    (32, 20652916822701113205157939591969662712501541991399769756389943695941),
    (20, 377345232790566900019169753748961595768933)])
private def smoothWit_2_2 : List ℕ :=
  (decodeNatBlocks 128 [(32, 22031056635032413022799287363419849086954863763051075342751510256038),
    (32, 7798669032817172090629915301907944881341374577781573730297061207054),
    (32, 15535871160397436101705642730221594806206627359135619274721489202387),
    (32, 8543659838544484722752161656044303577830737045094605053749655006497),
    (32, 7515024681183329901034675489127167219556244454433499481075092819622),
    (32, 22239007229411673746678846234890155304094584289340713495880543249228),
    (32, 3728316274957530322060582300269035481872957631781888037215995500389),
    (32, 2128044357535123565364495239947047420042305867254851047456063775391),
    (32, 1385636145517847876822941884140587646732212675869405815270628709949),
    (32, 22057708628484876020610212639932485977929906237974727177826382638697),
    (32, 178840532938515595828848557545457646990602669068680320985129881298),
    (32, 20305530107472003601650751953451067834490388321451674551927981430311),
    (32, 13418230608739179046189791843472528626250663869642416273657406961246),
    (32, 855363132942544585909675511793107138198747073430443036410090441919),
    (32, 20986766886816001920649423249015767039041139209849017259610537438105),
    (32, 6248980092455317192495027303863884377100204899308276629275652404286),
    (20, 997159316814688981821794456252887645503505)])
private def smoothWit_2_3 : List ℕ :=
  (decodeNatBlocks 128 [(32, 11667226901042118685519379453193252222594445517719328151852697210841),
    (32, 21285357159062779257939952015687535356771065663365392272626813306015),
    (32, 9173099971596832587213777384504682991115094518304309512778840196925),
    (32, 544880622138638944513932102808169121434904320736596540011166965150),
    (32, 14279794548148284470730738088611800313367955926117385362257811630131),
    (32, 12244390279013368786856593154387351471564084115131374199068805916776),
    (32, 13779618215465477073601019958515495441653660710828579857725103926981),
    (32, 3837916489691573366664900790277763051845542459689702068731796776600),
    (32, 515763804174776161108189677637875235837745387368265312687482957972),
    (32, 4931112318183849938893465100560349447952275155297883845117816458815),
    (32, 19865649990573136924132040991697118017848246631449154144352733120319),
    (3, 26983)])
private def smoothWit_2_4 : List ℕ :=
  (decodeNatBlocks 128 [(32, 17076305915237986782152553144328290217831122131361096326574903705753),
    (32, 2688949342511298820559354246140513563281936499820529176845264437898),
    (32, 14262635858508640621222532374606020748728391581001112263870154216625)])
private def smoothWit_2_5 : List ℕ := (decodeNatBlocks 128 [(32, 3078323776077694563437209200427400134077215297472047888452868577285), (1, 95)])
private def smoothWit_2_6 : List ℕ := (decodeNatBlocks 128 [(32, 22187308294095908349945310380242059225293516205541636616478735979398), (28, 80977748614530871552482059959246207614973029130940353626271)])
private def smoothWit_2_7 : List ℕ := (decodeNatBlocks 128 [(32, 14002032422376047787220260609093935313941919305005463578497276449713), (28, 56622946972287700525780753540734536082304478987266054969626)])
private def smoothWit_2_8 : List ℕ := (decodeNatBlocks 128 [(32, 13388688353425102475759569557826877102139352010137332052270017634766), (28, 16180347054514980349001397665655099832532296050685108147133)])
private def smoothWit_2_9 : List ℕ := (decodeNatBlocks 128 [(14, 214327199929778119036122402314)])
private def smoothWit_2_10 : List ℕ := (decodeNatBlocks 128 [(32, 4142112253682641208833991575164605076027515542350805387228767576007), (1, 21)])
private def smoothWit_2 : Fin 11 → List ℕ :=
  ![smoothWit_2_0, smoothWit_2_1, smoothWit_2_2, smoothWit_2_3, smoothWit_2_4, smoothWit_2_5, smoothWit_2_6, smoothWit_2_7, smoothWit_2_8, smoothWit_2_9, smoothWit_2_10]
private def smoothWit_3_0 : List ℕ :=
  (decodeNatBlocks 128 [(32, 12869830047628944570550878004981160227635924457393596385581174444254),
    (32, 9574892505555042144081156108426740503049698649332404844367974499815),
    (32, 1846834949396665845256944177952507544845892025042532575088401192890),
    (32, 8775123589221138795163447848715007581410801944678190203395002232795),
    (32, 8321902494691489307241594997097248388675705100182459575938084024619),
    (32, 21360420405811634504962375848733122610959498606782860506244204504614),
    (32, 12589967146967372726457572832348377141075146325561078626977045531713),
    (32, 11734264413103188735048017690109796853844089916594163340308446256583),
    (32, 2040171826074614470952374079201127876896290807151203602749506773828),
    (32, 9633184391235777592503776998899651848305849975211815079699242410560),
    (32, 3803409836635985968121726294913488765196992412793323734186662973711),
    (32, 17440917280918338438523389358328076333539383155570553674779909070444),
    (32, 4545810596948673530667514085719938469279932731633987939857055685148),
    (32, 15961929273625425586219430892395525663593301515217638227397553180524),
    (18, 55877460973179683740289859395928187289)])
private def smoothWit_3_1 : List ℕ :=
  (decodeNatBlocks 128 [(32, 7853646630979206844455498469961548355996191012383420406267386945958),
    (32, 8778023919892681084099186411086463152158091017039179790304895680918),
    (32, 367132570514591145740290741364537634699199651669176872769242687654),
    (32, 2174486025525225894392789120283834373779918909898294763422426155414),
    (32, 3251180736554795235145379838841714702194397871298096554718602036913),
    (32, 10377895624807129359302562693498229743316190238585558551486373225484),
    (32, 6398692435798306930267358973295564244063935279058952542739162227557),
    (32, 9574502371150932809759634544490651587470756619430281447738607036178),
    (32, 2566067588960299382939664599747274551341338136945260720247588373579),
    (32, 20082611844495851156596178910215014555816848784427102440797862564247),
    (32, 24223015261362575091228571355482892515325732033508794599209333605),
    (32, 12288632799759048765992876958639011215063913501708386754696759667422),
    (32, 18585271402843778560124444221247286525557809160230840239837516137294),
    (32, 12286629380863382331983673113203375618722918262052786693052571048331),
    (32, 13503015881471953195188482589801276405719804868016135522087269158556),
    (32, 20128228881600522788142343294907170085372110697817761536640690168789),
    (20, 791122008513215729735129879884090133184513)])
private def smoothWit_3_2 : List ℕ :=
  (decodeNatBlocks 128 [(32, 21962050702117636150233289206426284663328062799930388641004863227355),
    (32, 7219635920741066082700336248468016851518858223089021390608643688234),
    (32, 19716597242591312933669160885935959443216103053513171239464602258602),
    (32, 5176205491023946941263930006823980007895069002554229177338645957984),
    (32, 2111353913629112962182331229580716001910797655326467152795685667948),
    (32, 2148519006431646212461834507052101823016096196060045193273840881241),
    (32, 9355084624217393814516348990298014436971964860186106613566649959117),
    (32, 19613843041367340090724884238045497617198115819754768867751574966956),
    (32, 488022429155863032433020816565273379469362627490886377466753128868),
    (32, 22712600616614529696655042986063256766806362139671108516916482365013),
    (32, 32113321122065716892921936694644267017240487206810810221971132633),
    (32, 169496393420664997524486792506825094996684493487090309778666285796),
    (32, 1687240524254840593709029854322742867365005961884494572287095216400),
    (32, 15505847130217769357539334642591367008219237679037963892751060814950),
    (32, 22656962464699758440581678272395061619312471189097324277439989715354),
    (32, 22864770254895729732772303853884197065626771973624471868551612018458),
    (20, 286120146609072150902420131079051615125516)])
private def smoothWit_3_3 : List ℕ :=
  (decodeNatBlocks 128 [(32, 13658961986942563470813397585589628724590309560069078933495961950875),
    (32, 17943041387538401589208888774665860341993386802790224187944292426626),
    (32, 9702669258867753211982844515961530200234351499095318959471195148967),
    (32, 5784005107393796424080018028937645985899133184803989519820248735971),
    (32, 19739035956588772122235898609155692354040231625304301474958383796160),
    (32, 10979490719298158141497231927062370627494195291399408484165502459241),
    (32, 1056501444465358475796659476646997297817459184866032423434968209371),
    (32, 10960960663090790835995283907120598109450370701658742969500820333418),
    (32, 7503907408155071443960272864769687106878861514454659674964063520595),
    (32, 983202894491925256988463556720709952012868551058065233705674331359),
    (32, 22665337069405376929233397681256438426550966307808817585711978758695),
    (3, 1181752)])
private def smoothWit_3_4 : List ℕ :=
  (decodeNatBlocks 128 [(32, 1951035040213876338466531797190056164634969641271647071397115642043),
    (32, 387852831337376878585607822146506621946317194210392499725165496418),
    (32, 19342599467856955515283536910127443553757979848178384877637362935530)])
private def smoothWit_3_5 : List ℕ := (decodeNatBlocks 128 [(32, 1650951299413162340376145846501638145237389757737332440395150107705), (1, 12)])
private def smoothWit_3_6 : List ℕ := (decodeNatBlocks 128 [(32, 13523240818774683154194654109933162367612484805667504944691053877377), (28, 27900185301190764474657893190337475206053555069569646882764)])
private def smoothWit_3_7 : List ℕ := (decodeNatBlocks 128 [(32, 17653498013321019763326838998731192885765817500429953573807700529251), (28, 4323927264624438118172472490891540876153175190148659752543)])
private def smoothWit_3_8 : List ℕ := (decodeNatBlocks 128 [(32, 6782372026988278687644147053800272248448308351995792248424054981309), (28, 1399609051419807027921528787695654699555177342532104284984)])
private def smoothWit_3_9 : List ℕ := (decodeNatBlocks 128 [(14, 263949021737924215747819832192)])
private def smoothWit_3_10 : List ℕ := (decodeNatBlocks 128 [(32, 765547656762700164184585343298694459630933512095950351466133980573), (1, 71)])
private def smoothWit_3 : Fin 11 → List ℕ :=
  ![smoothWit_3_0, smoothWit_3_1, smoothWit_3_2, smoothWit_3_3, smoothWit_3_4, smoothWit_3_5, smoothWit_3_6, smoothWit_3_7, smoothWit_3_8, smoothWit_3_9, smoothWit_3_10]
private def smoothWit_4_0 : List ℕ :=
  (decodeNatBlocks 128 [(32, 918290230023316836768386409691660490381867516148445596276761521608),
    (32, 19800555562680677016019098944547175858702279167068208570274883826358),
    (32, 7104896768192200005336046291034656401039127082493757021732384025097),
    (32, 13750129173352055557013939886889413810987790432245688911945151164589),
    (32, 19891129716829355280350472763778071431347487239983496446700808459750),
    (32, 3485764234961973328696609480443768673416923420848417592796370411190),
    (32, 7466230607733451854287377059370375403429952290437823957768381532743),
    (32, 22667612744717593761526061156618911580911715749221053917681598142352),
    (32, 700143630595259909715480068446588843913957762207197360501106055855),
    (32, 12559638396861870976905710169313873777221163603821878421148030101956),
    (32, 12812164002367308591073617813484687083298436512915977814260042436490),
    (32, 9709624662193959098281690366998670262542713814729741816473237675783),
    (32, 16798137473169683733886206168431154540264704370635480482695172191442),
    (32, 4083873899831424237513330461550405571032019951627092765617795260387),
    (18, 22349030917643654822270664706265592106)])
private def smoothWit_4_1 : List ℕ :=
  (decodeNatBlocks 128 [(32, 7068795193270150772487053730280375815778532958245504121320610525534),
    (32, 2398152099907104948829160566157762158374032259221616533667702299183),
    (32, 9097417970459708140532529600366780146705620135398424877186789973406),
    (32, 10050220867698339809659839292047041640300899101483098694614245418541),
    (32, 2349095328011347484114481717440323835805123055998766426932812690135),
    (32, 9708612002575390676815527747313816222587740340303134599708502305157),
    (32, 6237067938088101932611085923105850641023638422860056274899810370540),
    (32, 11394637690237238414181285295796584309273782204506300101456224735583),
    (32, 18838729779923330488412713731318050889586897507769891657714380833025),
    (32, 8120213875424554173915273188137616016773552941026417855676419690576),
    (32, 167547931666401517245028619672267288136828093034493640059258431648),
    (32, 9843411534791777779894147766278311082597853716290519494756870540008),
    (32, 6854595601436861471177658582458340249031875453355218192621977476792),
    (32, 19804262240805874703666770360555616613575231842147885124520872657958),
    (32, 18490539902725690415528303904524767613381049268551919418798865721870),
    (32, 15593825518032899581824365015530286023345151464609354889021907633888),
    (20, 131330238000545333491099670808579464314889)])
private def smoothWit_4_2 : List ℕ :=
  (decodeNatBlocks 128 [(32, 12455550202812096833020362618599509924134793027106353924049913635751),
    (32, 10868832430698163170203229577371395601372650414470868091599325704458),
    (32, 1225506310316285632115861211031315436523201414312823439493948436528),
    (32, 22154129232366808831821041799788864152118266266857549992706586068542),
    (32, 5814355747634969059302569940205756435510201575362176666379998595272),
    (32, 21091798593818716148326094815971105035798104984103984005577989506404),
    (32, 8426128583068458519286620767721478477304867152447677924037133504928),
    (32, 16921499930488295184750607873008600604608083638779765304187054955675),
    (32, 5279040352287162826063357015881871990061932241896483779438980421004),
    (32, 4441322662041487042300353334933390360333442530565947427159715460396),
    (32, 148713189734109052975489164453397959311812191175402195933058080023),
    (32, 3824160381223592691214713294275761686580939298190913042362283907551),
    (32, 13202593515763051728651089939963393241010409141674488474462041676349),
    (32, 21555510215154557760374105432492776344150132338330513962370922828432),
    (32, 17279452577319238512431415268481736547552492090068554100546327568051),
    (32, 11069004769266231269577999004414967698064157721225771160780884308570),
    (20, 203085830066730099880708016135127008067635)])
private def smoothWit_4_3 : List ℕ :=
  (decodeNatBlocks 128 [(32, 9192714226311530424996670694610685463603505351612742282877701043163),
    (32, 20474336254073508959757528168943945608332566514809516002193454444598),
    (32, 21866644072660227891181815254233603787386894782942266090181285090905),
    (32, 985726572449193587745570095344562505489438815099353901949687801536),
    (32, 2557738592530394256109094157830500066259989170299984955202507556065),
    (32, 2487566608880674502055338179300788894546469965521973907516936428957),
    (32, 278409128371002804876889343572684480373059944646994285671879117955),
    (32, 9966953535204624462624620284096112368524065617010813321780154509473),
    (32, 19820471340993018365429447135033445086485805563570063043730744039313),
    (32, 5008094062809018093274396161255112796274686383530431583505465594138),
    (32, 1860154231121723138756461457798560800424426393670275513777319593066),
    (3, 889033)])
private def smoothWit_4_4 : List ℕ :=
  (decodeNatBlocks 128 [(32, 12567508742191236204055370222079943852101209534251561916057117640589),
    (32, 2250646004544011147414070970858021025218317560390398880846819544037),
    (32, 5820606008138486685174508654409943589788155019085250917566793763640)])
private def smoothWit_4_5 : List ℕ := (decodeNatBlocks 128 [(32, 16127273978119249141062552901387090915677453159423034605029366833835), (1, 102)])
private def smoothWit_4_6 : List ℕ := (decodeNatBlocks 128 [(32, 20973710894530509575678011716891626588482965617114233979442741401231), (28, 37706116617272217180780281733975757428933272172743644796352)])
private def smoothWit_4_7 : List ℕ := (decodeNatBlocks 128 [(32, 17625208021931226378826887709599933233265680314770857556785698752189), (28, 30743857605790817562552218304116248809789307085454268036173)])
private def smoothWit_4_8 : List ℕ := (decodeNatBlocks 128 [(32, 18775768954588369623361542147026542066413706155241796699037899033898), (28, 46483831976451117965670540457735651737343173101639762374190)])
private def smoothWit_4_9 : List ℕ := (decodeNatBlocks 128 [(14, 116988369195406760682857695058)])
private def smoothWit_4_10 : List ℕ := (decodeNatBlocks 128 [(32, 10994305032817543242351696356964729425958890391286379725928549478952), (1, 27)])
private def smoothWit_4 : Fin 11 → List ℕ :=
  ![smoothWit_4_0, smoothWit_4_1, smoothWit_4_2, smoothWit_4_3, smoothWit_4_4, smoothWit_4_5, smoothWit_4_6, smoothWit_4_7, smoothWit_4_8, smoothWit_4_9, smoothWit_4_10]
private def smoothWitnessCoeffs : Fin 5 → Fin 11 → List ℕ :=
  ![smoothWit_0, smoothWit_1, smoothWit_2, smoothWit_3, smoothWit_4]
private def witQWit_0 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(25, 6340566201052052951839828045312477861385032468247703652857692684138642445023139211687535746070615645665696745359178418390549398668604340682560428326581083919661880019820189793973708713922698347763755934735499158251887539436686435676464747632131379248005064794968581734432)])
private def witQWit_1 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(25, 6340566209539270696800663970312317652502515555646170361634551227699795299253720060632469117236771978893282742415860007041281092985328799843068747721779509136711280876702544242756887646322148687611098228767620891173463881986795004239542353984838499410598450559955433947137)])
private def witQWit_2 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(25, 6340566211138311721043920710143060795868054343792086467923075161857422076279960178276485296252043942469663939376147073773238850784932933151023584406061250030425942876753766223397454551309460352430936981746250483867073180528793812600526809517783048247007496844135419084822)])
private def witQWit_3 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(25, 6340566206464191803664980948278530364728638341229641501539402599627998562518941995039419887674629175912687517653324452068983279021030737038575395012590677812800625905344955916407523142493212114629406979266450675522773296990163428912980732575272825758404794512938285137985)])
private def witQWit_4 : SparseP :=
  (decodeSparseBlocks 68719476736 128 [(25, 6340566207694223360880233650503123145197185159713971003896949705266071608063225316276279830690713150088542641248776970016332017650914203452013657742149528252785394363197860129108111231432354986423131242874950145929962467743684175824473961413911475590681902599172572315699)])
private def witQWitData : Fin 5 → SparseP := ![witQWit_0, witQWit_1, witQWit_2, witQWit_3, witQWit_4]
private def witQPosMons : List ℕ :=
  (decodeNatBlocks 1073741824 [(32, 723285605255934376243472726901171732161432491711886180987638631341609202852623755755761416946521053907344302943932671067366035852428243062419984235047336906909867614390634165971873765822746746542655749865664408357656587605068224709898502528238167705794525855799496630882199920495485255680),
    (32, 400332833418474853430770746387708143983764987470499134972918441626320904839037438216040271666471014846280956533772911511786218745981478986634219693812304413791601003497984883570538343577593302763688697114267778421695668506120384362138181066003832455093584968223103140244447959775543558144),
    (32, 1922415460503215466716262437434752216581308216103597958163237933254866228230003856960353008446165766538888098693090974044334223004112702851228923157086785929566381396450758823906604129458436645225873879145154777087943485263099244548324686534274977218231188742397394451757318511200185681984),
    (32, 694771765576327365836436806722340435822767194675482148393459804385330521705061215949716260088993990183807457765101477409754090182463619112216464904968496125334319389019487977736111161058497321029993583690700332602659940286880305856302266867091733251024099579552538474569108333736697724960),
    (32, 77064661564410315916299612702317313358778081656490583365616476223274684806406014351515218608814532805594679553758788746942741270388035155110494420073145805617859377402153571608874121740474134651505443596286193381047925141653630881018926106557970014247347755165214709240445068952355212384),
    (32, 76452428537192051406685995037103247982901501901747253591941489894919669142897805599319567527745088421296126679698778095007918116943988483482130413666679361397776487776077965239147312311994827558190911758824327028698184672974399315673135497067924237556951156244116929407048045931566042113),
    (32, 1294300679509182174268978133804593712638241374866942227487013239017471399629822464763606861815005448144041350808456060277254732883494026606856291400617608702313818503060290881801534557465783383756824794506067696766822471514330970622129525542704632346520454786354484114403143991084640667713),
    (32, 371800986893474975744419203833291577192218173098095620240472450317858413956802467080906242305430203573657681911256925699812842874090655690613825705155831341879648403707910112891142560144832174073605575777354565936559160950096633085737837834323641246708866440008993518147861000204106858560),
    (32, 66693000542294746606654495366054897583017133141649436687166644334810928186873825032150650108477302874959832680142280667410691922373843825906176109813168894464318659398073132976115054160169814281462070577226112971636152421256434884712840104287775044734516116729456308633840592972418191456),
    (32, 363733638800510697170558086201012867652729110285944058983949035581250352397105195709066459382696462316106859567637705865580869423270622671251144842305844283003088731638453780103918643523528094521949275489435201849986022910440869916933579036440908543389421642900331775732367187728298679328),
    (32, 1581005671854431818278658217610767165536789239976943065526683010640884858604686941301954368653672646730782016441349078842526379417273827334992203938745416970612176648435064461513008278307654440727678000520296427090732646488086719293994549059602798082425217819856617215146817114741837889601),
    (32, 971347907388088571437377565996119876038013338736351360747354713866141080950950004021633937742562229359173804109755848150995579887957844744236814964064536871655479718559196361017972872068653567859864774956423780080938123923198109205200139256358927340608497068631859858584985057964564021440),
    (32, 666500736952564815981023519019114504244747785286001130586110755557290221936000038946692441621568436264913075450072497180362088534148118063757749889208662355837131521076349556503583930566713746036324109126596441331939548200025932463960705359379224667362761544988338449147246068002965228544),
    (32, 57122362499409942449658868645367528439662839479996890195401242365384521282609646178960229181267598210763110059395832495841940476816754259897582060767344219640996669382882334272805319828249597276471247400588222907546184467253010903757125993579402632067431436483589241895623411012684777537),
    (32, 49370414423277337798793067247055980934456535349008224319297817141113630585792180983560543589850356636362089379524743011357564471085421986081345470170142366023393389929863295707720869665091802107892510475933725215368879990527562907009737223319198458334803166102127734711024135976739932352),
    (32, 353046576627094731789692648087193909594970009392501616551264103817657516290600665381520184216268267054951176439175084244512244989200423492752916953664794039685240746974794386187655662060781967967088189152183511339179139245396630404813480295640437359438660914266054824566987754542185250912),
    (32, 48181963761850813681237428995930699623171361040644800494424406648781948016231800495668474870662273584312900566565779533430579178812496956222501197446854414032642525682913665457236234395616172634257465217889915540932402102945372587249203275623523589678796464414980789097394615303873334305),
    (32, 352209539106034227354767510286347751664808732027418995051396966750095337905755396584568335780987747875023954851545529901263444899340532686206045181300105519378536951704047118448694596125877803743974026002691324214856951684662644962127131256203328266647445387100864401976480190320373465312),
    (32, 1874832371552560889132065752090065772084703463170020153486433352398096713916927406868319042608332015629659932000590376637199368357265380343741336626696512641269050819832784987722307755778144732440924729623290151512138419181563432206830671666918582771900023199343602976383344393132096626784),
    (32, 344439585319011539362513106054199409243257847844126838164673252188195553779035827572826039536115418538630303614468878416058435034579137114713955872697655592389428622535498446697271008654628184084249070381302131555254490946720492986591823463758147398933688150956865548396812378288044376160),
    (32, 343863366266439753142373617992734860737445648348251614512823877600989733023054036646145847021025222597816422389702727125038313259667863084125116781173281991814349400290925961875523950079042558689550202252375118506659343179607734466286505633440474280090369761911353229098717565953979387968),
    (32, 648079734115660507839244833082707607282224198899590878847595666319557402955801886602586635444927070600469560248416789170965176935195659098953495963051252074515247192778313870447546035789719919121730340394713925201413307740524144999385492744710904740862703845641996154171000771190238353472),
    (32, 1256864447937408903957702860339411030592904142203221638750267796634936563255762631777413510795306615658397624714434764159351346317230012602341610438686736266004308983588538542817519113615675691714527436200259856224428138013751467376039626151903278398223333813667925478298757354996413599745),
    (32, 38421971067454126011104765350072870419094850413506340301985645653393510256500187308172455634269424608711687498218164196935767157209466758490091698364288668615643540571312280831343295774661396234514932146991146455358332686380445348257532685709816206178892491973249825193775231788417880064),
    (32, 38161152598965405947102843892959655861577423458062187673342767678062378141934697766265711690861858003482006033033903297236386883692518699403652581551042397270531558519953600269446000998544527590006477257587742416108472804033485740539860587176946238088620089725104343731893505708926212161),
    (32, 2474415306021594303364720106021833760535522886429181525826124568653925918234428724886377472139613676718229491783910627879887650330519905474368821230668957977105652193660867998105547489346151521594869578639436425235183215277670678066626832177660503833048652192146445990077198338010132785152),
    (32, 640012948736614756929142520136175529015682558090972306219929916796939313486331011823469940996079314259773318453313174743758099653796444671996194804180055726575862946204310195481393077155730137205801419993678167734753545346136176809819192376324685963868859610916118112352712351351522199552),
    (32, 943689111507683543417276211126871859975166719091544750533133697976128040975881024609021579037301640461386287827177588347328637976778620296593396640292156496427468343366808635744374089603500643229362294056543774955624981798023597465580450305151923483626004047176564638693885775790237548576),
    (32, 638824496940685447817118662321958946064262889855225074142322390382836715536588298374765126469753363236213225315877378641616530885524441097494695142165052912628796991967880687456168111336333484424824705089007439985264933868015626621311885446805367703064351868111422640365585609440810404001),
    (32, 638302298424292264491482859611295330659592458606498133072127118079181370733031830159143801742651413868282246958728701170761373682173233305673216284131835533838084717846675903966386185295448372824310276781293056903625025197521934193296160421491035065057873136202901887001206877284511908000),
    (32, 2465474345137368564554505677133204907328511451699152075936146091672298620969590514789993510081833183525373216016481965641100271514517559745372536804145489668372217528673875974317867661472996470308316582844409730382722368488715424412665680270861123585392445659012208601433469832656397081696),
    (32, 28851334442898784563185663531961792219603307854446986828655312162813160724085271704384570803192353071078992729418317160755178333701055021628984353771436858814437992090751862781204460675219388975700535499421975716617856318783942222845606819485145515078577434734155619772675818421509750816),
    (32, 942203828119731170859141653688951276175538677863692358314318485945348613989031156203771689354520701266891404029802709210468051701866746009330404885611117613924656169912563878163302453407151223942313922752242619106577935430017659006035666569907502780118379108957094060235518210808239653153),
    (32, 631387388436471559942719839650815440632447284195260397079610540167071087078343242307130684486222834007134524128020008711201904841212033556116067548763467979681728695641840072228283604314798785525548725912403734904536017034223131002432612483128507713603665175197701872930925289163398843552),
    (32, 630496330946483841940597210873989797763127536625107095378252537526497123585717631514863516525104703369867948367715265702489018118827091742008851748695400791194519451038984583931223827788126714512446972224380589317444679628935517515234278438007182642482435476738766929312933137606561304576),
    (32, 629920111893912055192179313454489337497009254026800414873859267147984973848508988892778247365105971470479415228197518079534006135233920438466210313602886574620399690859439293281214539718535007670068397326948645808157451441881704934362073448319342169096489987271579948508200357509841813568),
    (32, 20523167881445786189430101933434241390379480754249181849707392703646752744603083228045240117891111782853061562516863481383472167221720450753630846593356480361656432517461123037972672479232391561184807208908705933991392397378427375450469022761320109575222490354198324993863356562473683008),
    (32, 1542939200693908156211300870319042317468280316036274865132709406049937723973829438713190771275375324954487452972099580217155369142627795863693415579552810831547690912413525077992081230539673981842056173427424768953983607681459845402075213246643087600515064912169757351767381377132651512001),
    (32, 1238110037103777268562540854829644776540936407798767381991948196486320540026722052661792721311672077136921175567973672082325849483811113751592525525229737965044771703565331077069543471142536535978522353713847838606848291412609308393686413521947446137853158482070813589145145187919699510336),
    (32, 1542380988486729237798771031701889092454513169664181827683516763059815929150108946209219937535942087236916240825408201700365187060927651957816018562699659445428560742582235914084222730617870211113697139034644660405838786752791254045925606373916926978080983527584767574101851015332900210753),
    (32, 3065039834907675196953184102236632710303090461280264560485272972438017298829313056117374877143071957054021045203005114555084309771067887458129111078504925747864073849775753925570551753205423429269689905927240119447927105938839129564850987893799991216231692926251179006931032247132181566464),
    (32, 2760228678162937701180193004814767381762734837360466126335775647038604099197706041641676080969510161839728214142015574430657591124321765865568245362640468528548175805564665276809142579637573984388411159498817674497874092072790972007782566499005734263649725574989186677110017635031162355714),
    (32, 19109911307813492364437560295386580359251196154932663832027591316248241846096007362548526640527891113354907542899231680726449250459139532682219879843242644299712234900649385236073863673267871859997345060456417335115211272970500113278582640259304238789794613972105265012076953761373784385),
    (32, 1237218979613789549503830171669353675787829125182153571441678218063514151529432047401332747199906359293996043308440580910294366477489823905741221214266400078456287625716064568135867555973968902034475987860280304507178661063681791272566577200540999472105008632083543858022177192336571768960),
    (32, 12510401336824461474562377110019046059272933694090705574136211039342037920843304332702698270381017268957044459174710369750670283213001552425482840881833563503618826756463588972416481971287204173430727162213811634903910002220022380547146514038908574153869541174015897611849950152605305024),
    (32, 11654796242050708646840374892849482931395239898911585941122324435528018790782931119430978630667116910119316045280952736863153950372822759147586864469536019063064855834416382507780865887871768945978237218796539446280357118870756621624142505466668545002809040868997232885319701602738964512),
    (32, 315853719959587233631710701690943921572946798870108298869695292295259977465518414680341635821468329442320276741151909020568635051886649620945638250154352326994070702849744651438635191914352154892323215396555312016519238064858748934553679022306289909047468818978079119321416651811211940897),
    (32, 1838251183779989601207725044672491873960514274648111505731478817163596658975325220825493499354235232347043234478757205063722483057953131848230576429156567236107124634359087931264220188111242082015857102296270313353605707355844039012669725786822365632442170467267145520845100325451238409376),
    (32, 10709719066543199723714175391351353987649819741060047256988475865896704227270785557198989666689309057078392972111261994487486832756426790144041661612516221357833421608932886303388528537418477177784710891902387483727269189509405600469456558300417008469745161579004260756732033212959850529),
    (32, 924043643184064190548285604401032717642040362283758426109209288395999637041701157159585313411103635619414415997491664130569974065295598361240396881991372696282686815522002519631677748622114857807658036350587013056671408556787227915428358475672661959328510165614236662030852020840053211424),
    (32, 1228314594567016157407184849624611317476039919195228767851102635828166002379788999493873460664525665478126360503368992642297162940822121492420573729644930167264848191703724543685415899725834373348139757307098440127325107378073618174625622592683704177737824683783577400506971153787184579745),
    (32, 314439900104785019645693520980663071765045076586173724665076495721292060969055426548842104940338487913842483752802983638178578577080295718748677977349551288167194604001174165676946771654740513152606949902874603966757807507748950807773178781584168955099244567752396363798418302495576100960),
    (32, 314367874992219118404253834894439854081212335315407174967015773395204308027688829558667562044416886037083288255568247176116539068173925359468324728670187308367235679277132408029532789910525481777833829095362191067808463742083307496962034705672031554625910522245048235145145839945499321377),
    (32, 2141369697057797996947119427197747423014597505294538007949799531314441393362180496064501948615301701272025909062098325897948651537947590188410191836029035501212623551401273631194240587639942723832559806357959419674987571033487101392231678354700868671364519541368234024716834962401284621601),
    (32, 1532234131107847930525849620806409637348731717349575447808151507012070564640613183102224721725749007485413786150235244359430081917264693622101261518688596838952903680378347682261957371944205860919103443894534776283864625426323198124385674755123080295381928078643275130096658367977700202784),
    (32, 3308622835221612118808743006258399295637909073235478803277867773719518443699758724600766128976849683862437695487093008701178578292490510894721577856174519068375847502714160796042938046822362051786165992211808573389309810241174687719259847232130218205138291868124787066713900204602426592),
    (32, 611777933803637942688917295654178610516772395206270007070819632473291969166939654918100446074934293491533240652025559717376568919871541526243476641840330293666081698305021241303047793946008337640072808721502891286578760857971502062600014094213824153197016960053957655986880589010206821377),
    (32, 1829626186193764931885092893600818724811170547572383336365182086961794925482097222983684941688336244858881377353797950482821165063544757362953650325647956492435042047654576993998948589611198859398181431095669916677489947670815603928335794178287936274759842427500854350330889882362225920001),
    (32, 915472666134018124648435547792183061777801383673389444414886160653602125164443284900959484843965979966449142651706593564903533625371901671377992327674658769350365544368653895029397081842055896102586832132438979593733206537829855970995469407756462220144813365828640058869443082864512204800),
    (32, 306111733543332024441881981683110487394785374305721289519076934662070153219418098905810952849816456948166722326704370261395442468257224658932596544974467304929113076878109551234863413536512197167429419236715214609783653183273802160863477491462828379049659864824633314029353937737032603776),
    (32, 1828734565989858685690885707603554585336126539737810758701131686340572727054622125693967194735601433047767032531973536650591870672650717677218523065288771885960693844192472592599836251297779975079887390031785679425644728431901226608934754625048096206486513553319111997730895600310510854209),
    (32, 2742087062786582116340721516674156943530781349247079186764108810741687642700891555494490499833007117825727614384708519264389899623377137634083302670481547891091571235082846300331326647499773072590495334891298086264983504943516435385406416237821005757040893301834035318094001792230722011201),
    (32, 1523662591343883339075385143796817308907247707712154859022831427352709699527169243955969689830341811924884775959186337140431285632395390265761943064625317132538312943167128979998622756228269452165856635458443227654215939439609320652780538923104119892737461203574556055589650290657860913472),
    (32, 609977249264351111213287477445245905567391153946530599056792581501909771281223382356161856117414010421289473909968458943564155456901559225882776740817178085882963795097483421149552507252359312855211532982051918163942868402726189607837610233992716633912954303672486683089660200364042983617),
    (32, 914266207492695947728817658490358647960460070011416895734126017437173604074055874073606217425207184332475492593496914303758631653823230990897599327823121776258268548662812841572455653711822832715932469562393753069990771553585884498747057622271946238472957149523794839328725865521697882369),
    (32, 598876512950415173624669938664382073061093490581904034350048062633966633954179469996797954214595655935919347881924039001363991272883906770011589451051719857477742405719177317139662024358329284296665667138857159251869060396061429793612728713736006598172413156929046571963213244950189184),
    (32, 1218518589316336519116332342566629127492914799456340244842577003616907448961628203510893569871715192557711048824370252901855434393723234705472710864015854967055065140935792483572385032168306893919674128724769399462205473024097020089288602066252378627191631744571569252746920351837727031680),
    (32, 3350258981151054463224231903088879304884540019774917246377882031086031385525792736199272788942404580068465842558674399890080401957306832145327809339145901076002182999557756048969581197516278393549179780195224841989608798623198453840879365913681924312467904852528557443170683787965339048001),
    (32, 1218239764569706323477815674430532957510628071890460400907101549053867634318281638648351332695172837424754976392113374047193121357270496192508775657081357063059663612851493989400801794389362420469531685724939192539457226861745791892207849699001264197600246192551990356840612894657304626177),
    (32, 3349980156404424267585715234952783134902253292209037402442406576522991570882446171336730551765862224935509770126417521035418088920854093632363874132211403172006781471473457554797997959737333920099037337195394635070475521558648583870923647541671904523853792462716420856114668646738868314176),
    (26, 3179557055622896357425849475004687444505620497382421083935552966511040134450026789728314506861882616522930702393013581327204023487566162165631429953020270703637780624121605552690284856852859422165156235689659631969001233627939239627776)])
private def witQPosCoeffs_0 : List ℕ :=
  (decodeNatBlocks 8192 [(32, 26650460711844930793977045079355512181295730925678516082066467253080359007588068382873004556109932913115566680417942042517665),
    (32, 34564781647439353301855566930287044594723374045549580148268957393762995263294619471876650244222872812760654710883382656959145),
    (32, 18947702760885221749819552370800028529193962514410213163283136302354861371288599681538055910761565622005735412830181855586361),
    (32, 59891602327528729692130500012277897832002585299008355752724269489944123817179495535058931894833857007017697905059826406556507),
    (32, 19795884017867970145172390970129195924706078201056322234185838029512103912643819439999690708698208751352882713495590220392528),
    (32, 16715587435090383194259078138101674192487452880719276428833055518577062880710587478749521163452554182957449004801621237499353),
    (32, 34770637773005921681917782118786669795426821008228503434382562422609175769572698420535857127571387872061046839791153881712862),
    (32, 71461735891451026361135490781043672264251730041234265572109746183317359416708521835486068571546634511769558574100938273048500),
    (32, 26217351352466395507553433791579502469448043477765603840512154947714451202282835909611614757312847098286603823887823612422983),
    (32, 22582290097023923508922267645687973532339200611282817650182301364742669305490833328756828303776080932475530188348314921732049),
    (32, 68411594719674300241800830570075588214581940402156240580968194110174273276346772538702631578205188683671006652947143474299922),
    (32, 140049352431786127215313783857050311947789508672803904365394058641682437460760764339312270598069979401608884070540149392475074),
    (32, 46833386504922916751968930101864843812575392143275063502231552998032900061998055591834757494543343783188141096080970667356465),
    (32, 19672940227356321992167598312807288073547587370726212237187942152422272708543118465732108762312669543783996940453153619724951),
    (32, 23538373501804684468275571384335166747320498831602586928366879450810094772233278026061716270285534855469809254682906241386977),
    (32, 56880325684661961748207137000748950689296387018268923814491646498238311891541470139092501162984394619955581733713303889783408),
    (32, 14180605918944912003003026722480490703522737225816017572637900742706706828169194752937356889884432551552212134043315111079588),
    (32, 34294802960236471743358945864652984612522658197468605302741889487419909809961047320828920413653268145955840984434615698220531),
    (32, 34399126814406286436405804721567972134788329656966657320096883555309787837813991767698251706584453993536020295116280343905810),
    (32, 55863700831793332278964715528118287022287235577321941383372323301235057886333846580986173688466040342384865166407934132840535),
    (32, 58425002734897676135175128049164766170761328711820816005594212260541384790608818344997456086501927267416719745084536759978789),
    (32, 91085342464370682279323088001310773273305650885700317614501233376967081680603460185546853594493573385634766933823329595321320),
    (32, 165401422053111443013651257796241755328293138467731379931044426086494507658797993723347293371052382884278240829254041793637491),
    (32, 19650077397545059256595311563150327918863838755313171520646730249559342353781531024140550007378741352392137447372792244408739),
    (32, 28056145109526103316096379644334147912304873699372317222246802878845047164726471333937255788734194017168576409971857698294320),
    (32, 77911664474441228140487864965111425672991088552633686149796107478180161233116978371336965352688709494465227622798633372403088),
    (32, 48713706038744293559214514883811571305055891646635140240640767479076380253529718673284037089864602109257695789911084306737119),
    (32, 59872487854708980174859024309334473489934025902239503944157295103527106992340749783578775919836917085434758923942504108451849),
    (32, 30472130779362846571586133804224792944887905745457958009352635720527875489037750590017873098890177514923476048258922468074531),
    (32, 64850745200374855337248154538000727179837264441505468792101666536223003141368910280437528004121300733804486927085674793700124),
    (32, 90238269636757950368229815582875132720969172988726525007658562739870275350279730840919217074368486375830132164041961893356),
    (32, 2296062064107776673706675079344651749342656398706565067552337369799104552989944344332644140818463287213690530286126286530343),
    (32, 52433053695357708155934167080110629719512683287613570355284840692922220134809504523632736646735296914982601136927847780958586),
    (32, 11900218059038524000779345831651992040886804702753285509959328738660290023559438811512975970149734489944802086493599869464169),
    (32, 33942454824886355639693886243650008629641534033220294486499424267789552799430904760708828975762797282156402273331355290977286),
    (32, 79061227356232040482825902092744076743004373303864932987209800044569705165521221068067200488640022559935955376768951780796855),
    (32, 6945156162244810512977305188142881866237333432902006527992781156285230076471397847604693842408296661143036124130212519597455),
    (32, 92142299222757189937104697944660341189335343260423322245480202855354983078950907243506374358727948131849915719340692464632964),
    (32, 72473092361164123230835572686469831973479771966439575920967997169839061427067503940468184262509658822362224041057387770335457),
    (32, 117412948453895026218844958919513384457790304502361662555851098480412435283064782171033982368476900956565580699963351320408121),
    (32, 46522028793033660584814866209816841127424154048928163283473105101091490377636449860036957205742711144483862130857708746828924),
    (32, 30208576903076142604343217327792579890357707932699608882938770130093352238147120575106778471534841752692396502884151500030063),
    (32, 19112356734952259467160362385034476886759861819904051148198964033809593488874135132940107945932412766345667191028452531036302),
    (32, 41422120015441545235198877393067905267601149776911126205595625782444440362935760203015314255763913655710342948532549841193357),
    (32, 16198156128162218147841103597337034465510152196502923703177566981449530819312753020138666545078531739364001422514299519871362),
    (32, 14153317108573313009789128220670109199310191109426319764161212834294122578815170313408902851174833750520960812943445548835964),
    (32, 17626761660450011272355532578255548095341686089973435484988788259222004076902272783184529178394854950339686949549880279688189),
    (32, 26031872999174027503290840981092057714101869549037512592414938677111532189564308987326631268352044999759148860986116328835145),
    (32, 5499396222930803748335747270798026336248547184119867791223602810803845814245379657949159313861806241256958805727537847673700),
    (32, 15617946983945349058381090188724589706192929415207813552433798176424687621954206314399295916713751444741324169446321422090832),
    (32, 81936069878519268120939474553071864801417172316502097570013111940763561994252021308602281611184080906898813810472689219945867),
    (32, 16466571369950101205098390249127928259388714977323881450557315143453510981122997783687181301752264904511169209732815854907419),
    (32, 2316069355622296105142179715051539169003050519536682426537554505157614084761445766353876389561882344839192564131826530394941),
    (32, 23122371412929897174342612091509795941955141354709139649947852450084978973740282463639773460069100302751696532353977220219133),
    (32, 18655741698725345742448645667499222230273783412603323735805353710364048179303298909019143675431982726707777663006831318417945),
    (32, 6240057553411258888086058520157709591074810023908259813412783686063403117752357201304756718851202713516112262002906724345110),
    (32, 25679118575207940916132245441308248879776611722275828571813716645641315545661052914792776580962108055089387945716328114069819),
    (32, 24730646062657963459117614283425412313166004874226995684716750611593506832676062019985576329076120291189382658958584820040542),
    (32, 22996445996775266955023128638288814631425404983449938737470027188010043490190082567908226211039800668137584420707082860880540),
    (32, 9854617201370283667302687098743360573908099760104677646609234488101580263025389348584168958424790522911358436475692255208598),
    (32, 22725755894606629515901375933737212043915791410326593235672390241384389242888783616412416823614896777181578179119960208147148),
    (32, 31511569543577428010254717792086567603479131218986887510763319891855602197996729358258705458852937282757600757112268395259013),
    (32, 17067577610674494862630311233739523156881879497609826668583412329357849139024999598602389978762819847438042156875324611527023),
    (32, 3491552577419342039874377442653786260173348018990259697573698149491677309669858602196503017155117649349589196367647635096074),
    (32, 49437376129944257597148795493458254757391682029809886403697102999950022995671498667394131465171006503666630718469285981274403),
    (32, 1241522569558511852349930985213699263406798618286149966272248608668843484605628328332348104377235077509073883689885833120902),
    (32, 21465325397294293137950652417301713756366460971148849676869756032768976859654321924708384260736601199508500844294273945387209),
    (32, 13883464088184345842200553047861144627231975294113053289179442666038108800033628327628781889168825618649879385926746698507622),
    (32, 35823819984759170000134713016785966006359674256769233972798833416151074364878308635765929746714439629107990952243812463469016),
    (32, 31610808964098666395764439686702008943273553866838871457041017923435630644768234290308440574988634878937438296156896027829688),
    (26, 5676602795849076880198906580861302487976193323194486577351624563913602325837072916532739860188340765)])
private def witQPosCoeffs_1 : List ℕ :=
  (decodeNatBlocks 8192 [(32, 26919166018264364823221643646827344608301476523153699612869516596143387740591648309949061335914148666352543594572713160294653),
    (32, 37248939576550578507961599931546081731207845136133940916762148770018125159876769424369920604261468984339367249513620193141618),
    (32, 20951886733238100235245197587538742014357685812507745282854026907577287097723969179876803414736723304300938191238579280160821),
    (32, 67329125030710416425102260229615354187333734670586305378723525189493186527678841689460490526747995217777365203660939310662806),
    (32, 17398988750113076981496164890210482507673807059223872420336858187242731895942551466673225129392361502912332935490892596595255),
    (32, 17108190312477897920248592851503815110930343204843811051923121819196041418203913959874663240884979744070795731487337971230030),
    (32, 42103609599006740808784435366425101874080903057965858231547894848861888650019557915673104892169090712771659698540451861047416),
    (32, 71605376042333527323962800236923227051946818590693640416369980689427609610445827032111382768701711124814512716511069509887954),
    (32, 27932338624924451836264679443774250884045604527725662479582036810322357218617817749012695623871751183398794774871588157287196),
    (32, 23780131343888928662403759626293471159116804869081959823342427271354297250179370447386578961838975417324580260401437864552489),
    (32, 66365275181053766216552283174397900108864548288435679771098969120633925120873955745831365752938569144668245303740459498791921),
    (32, 129038712010652155356199315215616459570568352635689903574671863206359149255900576147080282682820820164217745072392676205601616),
    (32, 43238702992178395698016800247869147917072609158421491746261904684351861091263407802923628203721058657050148889267089343647532),
    (32, 21035818341842120428227377653915379382917074904521194430147233976704820063283780063123372092992296976877293516854151909452392),
    (32, 22547079584931877161501615432447795187901850673242555364608819538892685624864181031691134728860923459270813291917714788337887),
    (32, 55476446725981900453018796475562357285004416411708090278739336233318606354443607741646331707952479825604695735538466968521918),
    (32, 11948989674320666568886985078767175643169381183207253200478257583534946945263563226312589704164535045953861828790390358027764),
    (32, 35472856073543204781565076629110060801585961983439186491240320588346801181874409362191223432000212604406652021009919707538905),
    (32, 37580657881978664085297065503504729638922454728864845764955274999538989669362565368956302412963891404578413655204976909207175),
    (32, 63279917438210295011296859390294870986906348411858698763651803966270497639665148200752851443988627059899382113074454648621301),
    (32, 54603794862307939006244574648566240693510105284706483231247644681966543995857196433702945943604929021245613499885936536456459),
    (32, 94886053651282070643932937335527109204937708759642846734382462285726145095834287033723882325468881321532778742596395858103339),
    (32, 154908444513066573606337391233976951091176053737222720280377243731908158393514523100124471905788292255310548419643540475710444),
    (32, 21198875056027366630582353986963379946437270905522420978200690904559833898012969938895390657628121045736025479541228899348810),
    (32, 33158814642538741728913470376548905194423861725351926659059363825089359175984757145519349258569347685560284597901785360697953),
    (32, 73779192178570574501585352712414366289229614533810486417026720047563824140264151185282645437730765790880392916605304803960487),
    (32, 47680697611335344012885589915133295772202062683042357999308135399197787960094812309531214319290764933762314942452185831499684),
    (32, 61979707112843106769216437342963481483093215250592842928064147606665760972738988881840050930000731890209584947318036414490501),
    (32, 29005105157717668655859615365275354608235979642909669242964382494767495949951233874165841306720898706150342017489264104916071),
    (32, 66957924077620315912261660879731222745135912080639193171168788178963969247734645416334214920203015110860699026016785670572404),
    (32, 47494921918914262932829560071644412435918977230830670237801285802504337372394376976147973373434683705723653015976647093967),
    (32, 3304216285587876873177609884137315281892565582702211699921708845061212708119433776096657374293498968585349734826880804410),
    (32, 54044006897196077831001197764528229623632355081637490202899110427472139880364548416530755359814731431027693428474541757628709),
    (32, 16548731869644917844044823399034958119644105122859508897918570331137031589624194905811914828503703122623696994994746064261015),
    (32, 39602892849607591839193541967870949358588298119709966611938371655289935916079097630151521537896591170658197671446400502736267),
    (32, 90237567832827112601996206566678960669603443596263946370721737845317537341845383492163195848751783768253710072147827697592495),
    (32, 6841840865181839344236075735548171684202166729371403033114109133976031121578400737686549076814159654792404151705561285080270),
    (32, 89146112616722638599885653552358446946354278226550351695066206536351406055563233135369673154304953040604819258411501056828391),
    (32, 70469465662452228490452378891889335830002218131806037216685793450763876933796272645300003120210430817066301868474619677003860),
    (32, 117639407242639728463440963097602510497025403449987384534423068296307159037898936665367395164080019832594586938231469199363923),
    (32, 35841757513242954949980305956565593110546300507101540476162136855662140730858586761065195194470477965002203333949361716243322),
    (32, 27771525761630868262489445131650996704169159394662837571557705306864634336728169650975264945632247067925187178579565054033981),
    (32, 19112871284220154566891067757312194943730561480116607051679082143912617685968498622993028881639750661852943268253801658695703),
    (32, 50407935964619431459268501969879625748118563753960399230100909208539553387122915851455834542206490508768911114794236296702649),
    (32, 17768834858732076838477261446215957034524133677727456915126270317662397708749225408786588553818950636915412536490833410394727),
    (32, 13677837644059442982494676020130013936644232734029110314904339831084221085745606541719459911861775247748108830330695239525846),
    (32, 17173143046785495662234586633546778111362333561838865712491431167059088580684574185591956536726066371728463418667499935146938),
    (32, 22271605216561913547449847333801806535637805682390740503331355804528195035206940649430568503100799031535851128527813990459411),
    (32, 2834615201563226504824823580486211521198194481637676994563504560408091758102387115942111872508762947019314673595857809580780),
    (32, 11878697889395747855259547486001832739184107760557116668512529164738984951824726887654606736496742209423703033560141244965292),
    (32, 70820671848015991785137478975044977503075765245238015777947343680432921611116339885775312470566166040215174171909597734102231),
    (32, 14710616245723563662966046321908797378487509659093832737904150552112508190436277089475344194993361463761164408066561591570182),
    (32, 2247326410067437169099235433138435165778791341841339285812680721052175724621823243093734505057416204237516816951652418461),
    (32, 22150938514396800103106029800914062132449443676225082690816013114688488814758368664872129435989709931705804666561361019117715),
    (32, 18427696692036492597700277218967435405641418835294806042591487172217217520663480968397398149669317607199025335688681140486552),
    (32, 8574154176422003941712256043640518034893927963899163713290601577614273182998938767810644046420836375031199241848151732339900),
    (32, 28034486046214919678721054409717422406643441748596943701358263463047207888570126272010775294052390468361161688137405689700890),
    (32, 21342489636195832207828653743310718418232469688758559690110741716024448132070652668377285662909490007555344445744399320875882),
    (32, 27066906517986294350825829393243363184539521063901002145426051484925817684579214832415098642152671174078027559812341934637550),
    (32, 9234809074687324953068956044622842612160047197285534051782530334307462335724487338925471949370045351234182408725220838950105),
    (32, 14255640888902657719804248213831082754247576533436772561889002760193482932699029658329172106788626821261861072581687471088539),
    (32, 24714437183100462996020830966031708299614614883883776038124673452811758730952029786100323997402471338008284404099944912339729),
    (32, 15683751402963545943039143801250661188749207374795823282468144113017157570398216176596916278887579334001996252795165001998605),
    (32, 351186206331199491748460018002092097199290865271306772310996451388278508893330727823895612069068340469680834647137980014977),
    (32, 47226889406626081504491395015631227821648932036616306253158820174717728964192849952188259167544944137534410518337064431575369),
    (32, 1780347068527196638734799294900971211597442169442207491609496811908648509725298940356081183394949511251023200749155003473),
    (32, 22167566237339163490516230059092840077118422067516190402700643005600576685147185908028546923129514712393870020843232458784780),
    (32, 16549082303677376807901799590720492421918578585988293283720137921767857514958407872293823393227797274258982082687671775741558),
    (32, 34274480175905244951137123196026349755557667361700214847759281827184906909805791465620556129856922364298309391900601606996509),
    (32, 29234927299710173995185989498694483341253598989901745850860480021270679027320338546482458189324773984767139998855059433834079),
    (26, 4992119106811497316021216781393839066047049224900669999345487961608647791699061672317661433361859178)])
private def witQPosCoeffs_2 : List ℕ :=
  (decodeNatBlocks 8192 [(32, 28510144729832484495057729981095527249900476847254242559648425490517525524526468667804302346677927957320073344390922369138907),
    (32, 35906948909418813156014994541036600994970855195932294715267910376691411910093555516771418135363449629792919266610887394477054),
    (32, 20270006427089556547151981581974086606207260054307019892005333757797103723862575949797660133878201738491116079836085510571728),
    (32, 57681867211016350833193539366829469925917956753908272903561862502938858039042510240853878861308148874265428254029598407369615),
    (32, 19154893337885970373745202922535905246923875703919227234379355782794703996188315646154680893938211671807321328277681468680248),
    (32, 19463456736717916297976491122227306917716367051482973855655687682407538418502259182955779978453519767866626285664224156632332),
    (32, 42600405271513400967908651900298329168059998334001194618005782563163514913748204478847278181117718398863463201729950018898039),
    (32, 62474469848702997216766184586539441218142111977885367049628101049294857916231136158246023572533342963932788913130584778098728),
    (32, 26155581743451657520247992307522886774059747187495513501184687985440018356468569139646850586957712883956396682532464714041952),
    (32, 16714689498468230650396285865047064980048060578966772963267289151881847329166977682955231075456138736424879623799637556635450),
    (32, 65848588117107248237112339497790019727797367427282188502862947016682291897624495567343949713907368019244039756959710149493602),
    (32, 125340637730897911769317124835380509556399084458328637517255834953566087698922133946258272005828745244727375000351330294637569),
    (32, 48300354099721508831296510255708379577013047566933734767166804380999782410729765903954164853028879065265043920189124742844404),
    (32, 20808567823964791440168398657073471283662161905878110257521148044607663588757254213077434196043633932749570226678892103666612),
    (32, 23558625485631718487826404550583466164156506023559408222088088041151397602089831316455918959499297844418419328176853964335645),
    (32, 47521694768151324132052794532774947421217237786033446666747963791289550271959936616010102603606246036973669472067787951246128),
    (32, 10999193331970096105790378543681952896569269302204631522679029466845991661553799175428289837680631779349471786112576176786729),
    (32, 31753241175071996961843620280612785748522271920305559586189933123526929101375619707434618392606367682425376412815503043020332),
    (32, 39481135862378034818645225848916950958465005255340500217372443725305243293961154872160079741113838690115654341731162473088530),
    (32, 54912754485232485125041720445515161717394328666986470094397061671549475993949690099996633108611577808289155590706268230617338),
    (32, 54582357660905836707653785289245341381171009493261641997544838303524603767196027653730407499608459388740853603154735585749868),
    (32, 93709009205324154966934696620597094084996511511357412019122972295999625341092427862644654736236978771581050580870561929104614),
    (32, 146934045921988956363164225644898488695764831155977131819807512346976405082129053093792915949049620949043316294610038292032337),
    (32, 18761526256117788901167391758925831576616900146351648705334111663316346966585237863602026215879851325192973717459522063069239),
    (32, 22292535627534244107217037092934739867048631287722858840831921220083316399071111683177877442262422358099863531765517478054738),
    (32, 77540345037670811466037066461024548404244839067583491880494331066776307287255693073354018032387937665476389351455601800250919),
    (32, 48631245462934945514823664286891257682448583029572487128868877157876097907926494307719952862125750306636029390285570363442786),
    (32, 61359596542834747261124262539128114546327545427654387018166153555050813361750510259823678060824634052319843132886015019230974),
    (32, 27745216954504897668232679539079655260421812449498317487742513440792856365534508224272636913377507146382238673777294727889958),
    (32, 61317755711583546015220587944463211519902300092589509172154724307383049182142542602872454408774013269096970756149946794436952),
    (32, 67706590714925664865624475703431502536565782631935083400037395252583928515536550644531687388866483391517732759244655013131),
    (32, 2709282498358069913562806133721695193073025396516056724902032699903798617887256926421831441662889415142986629591042287896001),
    (32, 53486921839756338341801423619322701314645814552831132120108108377813239122658141400174886673861861571010447480303241523012031),
    (32, 11074077145386470827363279987330788348022497398834835595776725345068285066488994691520322130826576670518948783715395900886625),
    (32, 37702487943299890198333084825284969156530698734464427932726004422625055916893268331574097693200280489566696513656668293907559),
    (32, 87758706324044869488437034742416702276213896130687009045282449093512144597377356260515541884946907618810013415397087284627618),
    (32, 6573362523252101765519254255367388505525486674348357313829422292539504440333141219321712740845305009385209435664216357066313),
    (32, 91666327996881551204356556491083545480454736989174768370273198016161985713505181219270060046119780740222615536445154723611645),
    (32, 69146791362814244507222286080880001748560370516219266076793577607481456253564070777556397484033401114844488181201241241383092),
    (32, 120759493885644236709757098575193681034306293002225777885965714849256019848860273216402552511389393469596225050357306412142232),
    (32, 42555652562754290305001723656111226749077185625010182190295810571715054264179217309820897432721378931655067904518908588714908),
    (32, 25374595169059872163293772957349208385022217172061703567328768275472526699180812101618250638674246588558955114593212313632846),
    (32, 17790035682920894606932136004066793292510091578603418971131319871332148561431983784280396884642965705194666751107759546007621),
    (32, 41421497098036934144615792098314892706611126877795055894284885738693410066358087074618076042556106912800751149412408458029636),
    (32, 16363621863248440547107601461509659694123149812203036887336489552744812944117621254998861226141114845678854214313689433090621),
    (32, 14194870118010279200476631890670994451951740148861249840666639999369425466834889853298312293292240054416807629780296546764163),
    (32, 15582560298900302576526441577660421508200229871799466425767563318356277309175060610017252609575189499332207422179868816425793),
    (32, 27311710671758062913074090277411469434877054214769898758906799628487405494041773166185460970705928715023364172116647797778280),
    (32, 4239462623999093052710788111867848023418046522447218802650012367938830543335041200138760688641259899289917576941964758729399),
    (32, 14419429986841949883788403488045742227352403107340169550983457990578720791668881817096899660997238481077983740712244939940505),
    (32, 86954871690653158764335092803709292704467315489637234680142074154404433597217771420425183631453761001717849232987596646122792),
    (32, 15330071209432471470389504703092249024066803853589262362086692495518372234520092255438286420676789875990159802829302056865976),
    (32, 2428931183868206838539174177710502114875664510942094523413084303179101469040303310550246987901514396050194297218359329618),
    (32, 28473181473869820558065709335097692646149348936847348023851755007514123446500171177995914311569969230273723321820126979563602),
    (32, 16630420516147584390305183142073541638753899402495001686965205951351237366024476083093997121364975648277116140397282524611081),
    (32, 11259739432427582717063049542493157046591979812414302402527535036923123790627225843776883513403807019597701458230352895788135),
    (32, 27807381694997462135308410872927838136862134230285006300288128747735665682945335270945387527866059258429482877301411575038493),
    (32, 27354116107574397824910525453432988491531769851028225966210250383809388276526407071520689083771498716073968156556634565903112),
    (32, 22708207392358582350630266695097716115492916549031628589565052341284297146081135014557172354814843281926896892950992980197940),
    (32, 10742923740367222962093478676282985340851714041346119259564619223370985579913275997203346317954341559448085274110111713256711),
    (32, 20267126171812898703063179026776433705960031406188655662232969836555956787176548040291725110500976691136009308587183618818953),
    (32, 26451068392207763354826157993104950420540929792660189283358389950495283613706462754912797893931853328964840658480394631931074),
    (32, 19692106768895369072828767606117086674268468086028811401856884401519735470342950178025531128211623081454359951034823213138242),
    (32, 1508034117861151573932745200094586978347888403097691887469645873447789445080536394939797141078465413564651928617465846301185),
    (32, 46855484366221376421444311407879810169711635186337674381129204766612851156986713184683901285466224266750749070220496703553864),
    (32, 1626517645843667584226954875942408154725678813139700863199564120091791213202993307421612557359651124956925493852556635172),
    (32, 26960489320138510485997400512011001013484229613519161393749337131797942764293120870501504309208806709777203737058421617950758),
    (32, 17209722150646693257207695494221777862651999793795974400965158317060548046091504306794592415915048549339110028395775107811027),
    (32, 38426450481292455544314455726692247443092639955058699129822814328638799392746982405959617653288939758360713309058176001245568),
    (32, 34358320351434326062305844849882855497789926498533239838607861601967173300607453782072691746579733821739403664681645841483440),
    (26, 9983337001371635354221710060783395943061001874565623182429157060301837265182720991404608355116777992)])
private def witQPosCoeffs_3 : List ℕ :=
  (decodeNatBlocks 8192 [(32, 27600723649991066408347523445235924775367996473619161949163836498212012678321710730672289511428893281217306806839339673010406),
    (32, 36505559279749915477475582019404690745867963856285760320655649424739743157872388864350382616423868439680148884992585214919616),
    (32, 23059567499377954553163324503887715963601702820873151498529048526406520334759830458688116911999022898046153971741161747761050),
    (32, 68010453130675897176721089231854548299154636334325476187846539561878374927091424467365822346273458110921229405714601326535603),
    (32, 20332462264542563117822083673804131928533847659579858910400107178936551919560736442093188435428290648676034214672306425981064),
    (32, 16694889094878214538485182843012357862973551916323023118171982597251639440492171161943323139725507820768475132162766842004872),
    (32, 39025956101257894590607981473762113633908999741541978082974100194277945167915621128082698607465084147592929343760393218222250),
    (32, 72493932264441125513988835466259885303163659631597055104151930677324980452578886681526383762889229027740441977532779120396513),
    (32, 24771687416127856067659266399118222998164561689742828317999916677594928979176974714136281578368565330791091353822100924795406),
    (32, 20329567043300306568241484415494613204358073639574958960583031800198218928471160625220385814236712443098752849779314510399502),
    (32, 68864504565723909274978474195399959225947711436079293757672063626091711617275774752638790960773574389570149294369632637199158),
    (32, 127943326045882616297114099225175241915501256066793615534744698095778585137030951843273675149809135316064916599715648504185630),
    (32, 49146878081513385303062684765153066986561337287504842188279975855723911509897554624952059534945559038471961424373320423755516),
    (32, 16863394270967822020028650159441195475468436756275126414248137661166468902305883943474989161137076075912122730057953941105457),
    (32, 19944088309463296345907978852950176477191480931572181520028529353022023774505381226689145047710279082434816558718016413338066),
    (32, 44216720031179501790871675519674722846607808777024116453843438174107985495999761826537371583609429085511828617553753035926044),
    (32, 11783697843377908434775521807919402552676656516457230240234378231110585111774967227810915233798364169482394041745376584854711),
    (32, 37558577674672322114446765301021711969712259560692030282303959163212911766106701692853348367835008176299310919437041320805904),
    (32, 40224899408005393528997240135592381602436441604524117699053905413157508150307580627614509205546636102484677747726781783746325),
    (32, 56028425155031537126794508109789624620550396349491041214301075405379581489191905989575553365134654877233109650879945224923694),
    (32, 51772905147312382126376678430931991393863203122552508167223761670815185025238971956750908990511597149433847137663054876846948),
    (32, 87448810710960484118275225599603423111585222989677746754241560805326986607820988911505472235771845287763371233088285021457451),
    (32, 158749445316080152383118953970906318922021928718375965187466546361112933069072992105780012729432703361815817497473574720940587),
    (32, 18347912222606945412620835885601075800283782375770307448510336487015835221701558397518700959935435134890977970136667507044312),
    (32, 32022607037000213105014991882081132278635569288560056298397896089448960572374882975326469149204282424142324055328512768952847),
    (32, 82146554234790991761665126517741383357125995894400380189821646280697480811122805762316899440552468017894518702311939795461721),
    (32, 45656264147627264613381171967973234030606903364050765935962637910478148964401662480001650835774907294399167707291473063208530),
    (32, 63859781728748445519337803002119063877389501002292347652309410341110012430704276724211404947708451311296027752362594660435758),
    (32, 34376394202363064909191472875677631489525087095318925211498149183925308747677399577739914700789119716666449898076090089604206),
    (32, 61545694746284911986810983005095472522567456681294401436201395046225241530156326730780256060765073536239428404916933202872896),
    (32, 68896928097043781077658054176825738556265714203907573746533540572837288639696965109110739501860681209590883424735203372306),
    (32, 1986338343909712438952576817925476750778472385930468975404255216061924281067501067116624300987495862963432606630572330592015),
    (32, 54788168964258807589074309967048369009002195052022486525916222032359753448910366150837165380345396969473648383627519882133803),
    (32, 12520003386721216880633907402614620322170503973231555726688470646972185936358559492665681914636883441856620814664163617582965),
    (32, 34004373328528939425795101913983077134930656166259248491970056808811077851598864016376626257584971725259331285725229798958128),
    (32, 80590025056592281899305870414988580807687206740654214615667239236877491814498615386760481698532673613046709040639260181506354),
    (32, 7833702266053238195954572606952260755041849625710833597567082471179325429727545067910881578465342062808852937065476829320282),
    (32, 89311510347954319440846507339313673759427890489280458383954176063214898583890183239201173787588180595583928745880138175955978),
    (32, 68361605849294511192771183071175325969118912317273281081132364105805884780817302386035634303654759823370294669275811380949255),
    (32, 115449803123325257271443631202444481767654581765225009084924278593545800678475419433242259666110057672018860059580214446927276),
    (32, 44394239761278185531696081956846291707904392272303078986723765394194123968805646865881388276428388744966742449892417177291682),
    (32, 23411717080435532195886024692763272919587745915141747246020884203666746495038103919656081454057267468849672408396361139863647),
    (32, 18616647965866952208084096261830817324070661379867613532078147810693136197056492264747391541706167017884240181802358958366788),
    (32, 42599098862886457199491096013585255871152608412301395099560431979368265664137877220643613418683183436103657646351275418192358),
    (32, 14421593429320249258873465563933427014409952091080206975462125385593615295801048903922190648885298360781057527148131836307895),
    (32, 15661154319475600150863013553907660868615527446272126462552199370833010497297207955909274450444050512258628802597664497845682),
    (32, 15231160014439898681913882189682172660112055869910161102738908782163717419456250886294016273904295555488391377552824005813216),
    (32, 23449348312104083337478800289739337175802184389634385609781173444186098809451348536317381954071685632231051556893422171088925),
    (32, 2855346462478304295048712403322341244684480641612507845896129758706090929151797466084937682577866799246553601670875143594850),
    (32, 16939874872914736323711699460198847074922804903869615074934631875098003091958652650975042986190012526358538237309512305402645),
    (32, 89538311842083781513710456672414934583083011734350677139527768971560683195437430692202846455327651584019522019503365307975130),
    (32, 15082230716403402455099389083768590859042273338115317833450695537723794755485192499064432994139348423343914603070663542026419),
    (32, 2668462445243460215218965638258153301012732042449796043336304717637890815932874905796058936235188944464164978311640744735),
    (32, 28720265562590636314315692098658567179604069512474315833870788876960705536885191875454225452670784952589849520752890793615580),
    (32, 22518235193496238626656388882159743044066022249621670528627849978741913433436674979719843852119533699964038327185421539025245),
    (32, 9090740310595357441103455883572313048852804912359853867407056934559508088707287381157925591896824864341639000556635930436798),
    (32, 25947657442631635087644209428799075664238626911740385066352568848543326071994178656396168709103540730372328193505586705433338),
    (32, 28944777005949915260603420751516842829878210161710480444344849750068893641941233936966489048637415719310596076323971459916545),
    (32, 27376312577054591918569428377484546142549185012132903470421853432194188826593107676722714092003977685406544375349864651457420),
    (32, 9875590431827993014990235129972143743216087631628860748894377945508662276618398592318080242099180587644907529112034529690750),
    (32, 21589613885403570260655683673394979859315577979395120558110333702820894536880832167307220604380075947121840679604427277239149),
    (32, 29859507130652731198866706544462555555831228267826796066121584323702681137065529752423906116788223903752694932044794286056499),
    (32, 21488636614763919196122408750263476601144042043340462196526854266107036224642339496568836608461689559293568871632271586820396),
    (32, 743688213977528422352435241120033944345795508220849287539396401080497232169363330688479007902239263984849843108499506561466),
    (32, 50925533765350579232116089627436399876213111340068645721756408384094948349274326231512455403815879328132129995840835159032171),
    (32, 2047657986819772585822462040770877046432107609685980444521835004844008381774960930128581745512079466720719235722642902191),
    (32, 28386156018313113963496460293869534352027730278035890574211542173379724588614415173142017376067657829045361557196252509085755),
    (32, 12748038225838357167516757883167705232914979726508109943012634864291101029019563536511793178724826655984350376061918195459606),
    (32, 38489120490485319675377009800481411323639390075860413421826184006252113574156069053414383308512167881520069793625488320627265),
    (32, 30784665572735353951889932344426365269071353757843217259291935679257037858835492138343333972110069170389070970887025766507893),
    (26, 7931671275045486606082665969682056202687359273228998565023281506672887992984597126730773066458071663)])
private def witQPosCoeffs_4 : List ℕ :=
  (decodeNatBlocks 8192 [(32, 31959753147595195777547737287090389390157710716175163090536862010220078183454274095378529009847693558908125381501622174638294),
    (32, 44067166108243283143066680950855141147918933670769637130120797409292669681238792627383184107555060049047307740828370231976927),
    (32, 20724484859019786206727851055236400583050749317089500550558244060687574578544082319774842557448789844586960836914185865521245),
    (32, 65428465544353055575454902425360236819112485434555801028280456717185186493856352693922202381994856070588269243233049192891112),
    (32, 20931456021931104113686438020735284356334746645021435974809503504680286090145109358990248086565570918535406615193854250608875),
    (32, 19215502849026110783775778085274659980349321692789770899295449876290626362285071644374680422690440411100796831669671366944142),
    (32, 36030689988590550998324037350074028539730237800522750656393655083265897241615846287294610383194603153846106899874041120237868),
    (32, 61401139044858936318917286530404028878195680357513050889013330718281984003037479695534130140707862612268873187598206936950760),
    (32, 25081570010762124751124382165285811064775355572310300360083713349776639343212638036078709936684255574071800316495178798451543),
    (32, 16384285129248359559355945948827704243161297655819791951282050468007977434978212571878705170028576510279396928536356058310889),
    (32, 59794823409995736097451047625995508891575949242458113248874653232275748995567787396787773232688733461773934487305149942440768),
    (32, 129905422515036202703302837978008667877213157864518917711591567129865252078779530336513588299677277575261978673043611954930605),
    (32, 51626221380490135317070806537589708626525163199023812931548895750371985703093006335712690332407805919381147490000710403305512),
    (32, 22192641085651224411168630357362584884218699701424598530937463213137813755535167894607202634838941105852257120143745087704198),
    (32, 24735465627546632941453663132341327553648366300506420477462145463880302853512216917291385439390058667549430483267420725381786),
    (32, 46633481492455431656083870441894231717957866594900788032808290971595437653085492744718360901747749729678057048828694307809951),
    (32, 12919696108511761933936833378757291918125908521148714069704975565563364085332711730769281388490003565739175279933421920570630),
    (32, 38157778192862517005248278303814866129668533899184761774602004211242508256216021487116499588613216837992209431320140711667216),
    (32, 38737231000835551493495374385070871352013490598317657766727641784741766599229307769348606509294692247341814131255486023673341),
    (32, 57474918698443570134940186849768970422603642995960698173684985289006137385856120480798112149496968079790232990808181407082539),
    (32, 58818150133833292374892621605765632467641692820148353754382315165402874900863714297934128371679590703237476005611158662753667),
    (32, 89701382557942613408241797317745092441174149490024489950709352469446727793037724742594303116114114399420702955043201930767434),
    (32, 141088094479596386912512504862674140584604033133430646080639662556003859194267180296943816432417077619888331841303717617773269),
    (32, 19526260576683068633207760705278948943494012258502884985655555605902998573160033989921579214086153966708879275718437491306373),
    (32, 27664319022676358079555913341547748406392628261091772835978798257632934046904636693070030179872032160727252590864256281168870),
    (32, 85679800893395758521859160440401349114651514216850374837787842073329404885083389590442943757786943799736746919511651740157558),
    (32, 49891459066364770679594808860194024620877878887533264330869476822190313110075479105852339620870848340864851992573416682555367),
    (32, 51939215956579668822586492537122715551969259598362853026672005435194219196377892104505571500340057301848683864581770029065933),
    (32, 26278289657483955032732194332130581332027503937029125966997325709120843064083602595870357634417772669671564808543924864984008),
    (32, 66379608601420407139214680642746542682669517781030326481906980536475572120574851575092567425463987602943894008591073041484238),
    (32, 67812403871865775012803968713137575358579893879425925766104363753136014130301421300037027012730855271447050756518573608325),
    (32, 953395504516191260206519881243969184246298486533269567974763730025677852757579967573516069799828770370214132861258502276613),
    (32, 60551985122997304050644388723654515024026206677706952173961907427303551218405066587125590317214895041648770728842362189529450),
    (32, 10867489576106832638156008455330694579297660096654115542051821981603580940939757977254558088389316015626885423105654028775059),
    (32, 36276927106923363264801592627359337781052751023167350023018381261356960941297616156769318653750486971856115438924117733549195),
    (32, 79598690698801195820051809771838810890717803037689214741480669459111389816651809964693550410118594307626862537457364948191412),
    (32, 5456932786112819628563303085129821433240027000725326263248046432043896706552592542593224429588964951445363632489095667979294),
    (32, 82576114896530244902247127309127570073287367034316980777966601326855202953553763648138963385182667202934951895947318932145044),
    (32, 72121903824606160002088742939103773118454144907814938540587464333476404939993408003092622228911685384966906125582666746925072),
    (32, 112537083136539598380436981098334026451798256323499728118718788032510804242867351497439908048860063872203557220327019293306487),
    (32, 39085118821221275790780007158483604543073567192938793143804539536302841738314907685791578394408906296438395649822728840760223),
    (32, 29443502246477182631882992106123668104098389786268438849235311025485965307195236475394090018725120525909863813333161698918487),
    (32, 18885030672355656773335406004210811493027274303692208313529159255485927218993503487169424878538236223728596173563853966123105),
    (32, 44912956153510339532497268033088966470316398942421576995320030354150632841903648661973515393189985336329781687595000966433853),
    (32, 20805545633317243176239503228657222937782147972801822391738947228601868226820998452413689240329676870177794907181480879975095),
    (32, 17045550424271722010293069606685682102549529775217871656983615644193414161412890213059909576612914456290918441543158421530240),
    (32, 16429248254310681013956079727929360839901733473147714478997540281291470151925551450062839041861545028998510535968759279420290),
    (32, 23779692134292924173068495911667804796609293854979465584683879738628365320659285335256936064942943887798325832483768549640184),
    (32, 4342492783511344525076474153997125001680585197333719847037292823941335652034374092544203044107250099670371481639061936964378),
    (32, 13799803480639319485003103052523841752987594410921958703905678863695449816119803525833420692986082553792460497099974549209662),
    (32, 74354067233809766117359811437128149068400108508229692821295346476576333394797852434617787962337973327556884385542965579949377),
    (32, 19359152714937315185393809517037813903860364111716693495933822132133802187398788028560363125149966678762414695926492028268522),
    (32, 2590353193672691643895354603665918720507734604073655373525173523815626360642721113440521789626323566414548880596454073313),
    (32, 25787243245146943694844921214586015284859725605887800221388846377880837524629295234376173634920585741303305071434607986516212),
    (32, 19295453694045222390861422731814678292773122321999063017039089983830435335336046322477856280514154268574157451857679066988896),
    (32, 10453996750220980270420419748736569488563433202959577141789281613798657515277618112714035592392079029868761796067750217024753),
    (32, 28550895627996290410823455354992786750022212437643443024674858930914593587666360281678684211712894445691814315266763124179688),
    (32, 22148353338273959450247424879017473394635328827678455157621257822163215330813758115219264038795055392173245508545030570099521),
    (32, 24918293118391374190162373969196499998217562804397909209068010078466429144174873497338540329884332763249567961398068909916649),
    (32, 15722005853454070487902205262777088725412352312439512036778395759483974481919869357195358401416895828727632283110990991738103),
    (32, 19977848602675608789305772551443797250288610135160353039292144416749344051498099971604213635180076101160422293153550338442088),
    (32, 27627187301651458979106304055845169569600385660696319114054486420903586512328259139368956242330084603429809665941030361392097),
    (32, 17956713803245093692207217726619707778435719173058021647448048338183403896106919153508930010300911561723851262889493986763092),
    (32, 2458302047747521055404983066250840593364230530703564713839832471449576889448706357288475710171658679105716504537069014393303),
    (32, 52288021048275090392276502504829061234426709295862576148713478644110400662780600277243810314957838299164882119226453357863143),
    (32, 1263397371642479667590075442852597003491236314865719313270004477665623420808793145565275464322806808272387080613182950516),
    (32, 26712711831517824217146239081336137184821232735400110859579891901360798959065610559843721125828641945395299251165960722210895),
    (32, 12933329788348221109238657805416014777946226717957854773510468834726974623091133555902156111414489058181623975441985466730270),
    (32, 45409595554558351214204207529840603180024258072925456413282764371199430390996669820903387442287483064016514977116227949822268),
    (32, 25185951943224679920879793277761389467774435265398273805216239485121356351234613531804321219432576357170821317523745350051575),
    (26, 3420691774142225823600202321163347284638671518408474878473005104067613313354773305062114589906305660)])
private def witQPosCoeffs : Fin 5 → List ℕ := ![witQPosCoeffs_0, witQPosCoeffs_1, witQPosCoeffs_2, witQPosCoeffs_3, witQPosCoeffs_4]

private def buildWitnessSparse (ti : Fin 5) (gi : Fin 11) : SparseP :=
  (List.zip (smoothPivotMons gi) (smoothWitnessCoeffs ti gi)).filter fun t ↦ t.2 != 0

private theorem seedPfRaw_check :
    ∀ i : Fin 5, allPackedLe (seedPfRaw i) 4 &&
      (seedPfRaw i).all (fun t ↦ packedDeg t.1 == 4) &&
      isDescSparse slot10 (seedPfRaw i) &&
      checkZeroP (packedSub (seedPfPacked i) (normP (seedPfRaw i))) = true := by
  decide +kernel

private theorem packedEval_seedPfRaw (i : Fin 5) :
    packedEval (seedPfRaw i) = familyPf tinySeed109 i := by
  have hc := seedPfRaw_check i
  simp only [Bool.and_eq_true] at hc
  have h0 := packedEval_eq_zero_of_checkZeroP hc.2
  rw [packedEval_sub, packedEval_normP, sub_eq_zero] at h0
  rw [← h0, packedEval_seedPf]

private theorem seedPfRaw_bound (i : Fin 5) : allPackedLe (seedPfRaw i) 4 = true := by
  have hc := seedPfRaw_check i
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.1

private theorem seedPfRaw_deg (i : Fin 5) :
    (seedPfRaw i).all (fun t ↦ packedDeg t.1 == 4) = true := by
  have hc := seedPfRaw_check i
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.2

private theorem seedPfRaw_desc10 (i : Fin 5) : isDescSparse slot10 (seedPfRaw i) = true := by
  have hc := seedPfRaw_check i
  simp only [Bool.and_eq_true] at hc
  exact hc.1.2

private theorem seedPfRed_check :
    ∀ i : Fin 5,
      checkZeroP (packedSub (normP (reduceQIterFast 2 (seedPfRaw i)))
        (normP (smoothGenRedData ⟨i.val, by omega⟩))) = true := by
  decide +kernel

private theorem reducePolyQ_smoothGenRed_pf (i : Fin 5) :
    reducePolyQ (2 : k109) (packedEval (smoothGenRedData ⟨i.val, by omega⟩)) =
      reducePolyQ (2 : k109) (familyPf tinySeed109 i) := by
  have h0 := packedEval_eq_zero_of_checkZeroP (seedPfRed_check i)
  rw [packedEval_sub, packedEval_normP, packedEval_normP, sub_eq_zero] at h0
  rw [← h0, reducePolyQ_reduceQIterFast 2 (b := 4) (by decide) (seedPfRaw_bound i),
    packedEval_seedPfRaw]

private theorem seedSmoothMeta_check :
    (∀ gi : Fin 11,
      (isDescSparse slot16 (smoothGenRedData gi) &&
      isStrictDescMons slot16 (smoothPivotMons gi) &&
      (smoothGenRedData gi).all (fun t ↦ Nat.ble (t.1 % 32) 1 &&
        (if gi.val < 5 then packedDeg t.1 == 4 else packedDeg t.1 == 10)) &&
      (smoothPivotMons gi).all (fun m ↦ Nat.ble (m % 32) 1 &&
        (if gi.val < 5 then packedDeg m == 12 else packedDeg m == 6))) = true) ∧
    (isStrictDescMons slot16 witQPosMons &&
      witQPosMons.all (fun m ↦ Nat.ble (m % 32) 2 && (packedDeg m == 16))) = true ∧
    decide ((List.finRange 11).foldl (fun acc gi ↦ acc + 108 * sparseCoeffSum (smoothGenRedData gi)) 0 < 16000000) = true := by
  decide +kernel

private def checkWitKron (ti : Fin 5) : Bool :=
  let k_terms := (List.finRange 11).foldl (fun acc gi ↦
    acc + kronHornerZip 24 slot16 (smoothPivotMons gi) (smoothWitnessCoeffs ti gi) *
      kronHorner 24 slot16 (smoothGenRedData gi)) 0
  let qwit := witQWitData ti
  let k_qwit := kronHorner 24 slot16 qwit
  let c_qwit := sparseCoeffSum qwit
  let k_qpos := kronHornerZip 24 slot16 witQPosMons (witQPosCoeffs ti)
  let k_target := fastShift 1 24 (slot16 (16 * packedX ti.succ))
  let k_lhs := k_terms + k_qwit * kronQNeg16
  let k_rhs := k_target + k_qwit * kronQPos16 + 109 * k_qpos
  isDescSparse slot16 qwit &&
  qwit.all (fun t ↦ Nat.ble (t.1 % 32) 0 && (packedDeg t.1 == 14)) &&
  (List.finRange 11).all (fun gi ↦ (smoothWitnessCoeffs ti gi).all fun c ↦ Nat.ble c 108) &&
  (witQPosCoeffs ti).all (fun c ↦ Nat.ble c 10000) &&
  decide (c_qwit * 3 < 700000) &&
  (k_lhs == k_rhs)

/-- Run the 5 Kronecker witness checks in three small batches (low peak RAM, fast wall-clock). -/
private theorem seedWitKron_batch1 :
    (checkWitKron 0 && checkWitKron 1) = true := by decide +kernel

private theorem seedWitKron_batch2 :
    (checkWitKron 2 && checkWitKron 3) = true := by decide +kernel

private theorem seedWitKron_batch3 :
    checkWitKron 4 = true := by decide +kernel

private theorem seedWitKron_all (ti : Fin 5) : checkWitKron ti = true := by
  have h1 := seedWitKron_batch1
  have h2 := seedWitKron_batch2
  have h3 := seedWitKron_batch3
  simp only [Bool.and_eq_true] at h1 h2
  have hti : ti = 0 ∨ ti = 1 ∨ ti = 2 ∨ ti = 3 ∨ ti = 4 := by
    rcases ti with ⟨n, hn⟩
    interval_cases n <;> simp
  rcases hti with rfl | rfl | rfl | rfl | rfl
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · exact h3

end SeedWitnessChecks

section SeedSmoothnessCertificate

open QcrPfaffianSeed QcrPfaffianFamily

private noncomputable def polyQPosNat : MvPolynomial (Fin 6) ℕ := X 0 ^ 2 + C 2 * X 1 ^ 2
private noncomputable def polyQNegNat : MvPolynomial (Fin 6) ℕ := X 3 ^ 2 + C 2 * X 4 ^ 2

private theorem polyQPosNat_isHomogeneous : polyQPosNat.IsHomogeneous 2 := by
  have h0 : ((X 0 : MvPolynomial (Fin 6) ℕ) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X ℕ 0).pow 2
  have h1 : (C 2 * (X 1 : MvPolynomial (Fin 6) ℕ) ^ 2).IsHomogeneous 2 := by
    simpa only [zero_add, one_mul] using (isHomogeneous_C (Fin 6) 2).mul ((isHomogeneous_X ℕ 1).pow 2)
  exact h0.add h1

private theorem polyQNegNat_isHomogeneous : polyQNegNat.IsHomogeneous 2 := by
  have h3 : ((X 3 : MvPolynomial (Fin 6) ℕ) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X ℕ 3).pow 2
  have h4 : (C 2 * (X 4 : MvPolynomial (Fin 6) ℕ) ^ 2).IsHomogeneous 2 := by
    simpa only [zero_add, one_mul] using (isHomogeneous_C (Fin 6) 2).mul ((isHomogeneous_X ℕ 4).pow 2)
  exact h3.add h4

private theorem polyCoeffSum_QPos : polyCoeffSum polyQPosNat = 3 := by
  simp [polyCoeffSum, polyQPosNat]

private theorem polyCoeffSum_QNeg : polyCoeffSum polyQNegNat = 3 := by
  simp [polyCoeffSum, polyQNegNat]

private theorem deg0_le_QPos : ∀ e ∈ polyQPosNat.support, e 0 ≤ 2 := by
  intro e he
  exact coord_le_of_isHomogeneous polyQPosNat_isHomogeneous e he 0

private theorem deg0_le_QNeg : ∀ e ∈ polyQNegNat.support, e 0 ≤ 0 := by
  intro e he
  unfold polyQNegNat at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · rw [X_pow_eq_monomial] at h1
    have hmem := MvPolynomial.support_monomial_subset h1
    rw [Finset.mem_singleton] at hmem
    subst hmem
    simp
  · rw [X_pow_eq_monomial, C_mul_monomial, mul_one] at h2
    have hmem := MvPolynomial.support_monomial_subset h2
    rw [Finset.mem_singleton] at hmem
    subst hmem
    simp

private theorem kronHom_QPos10 : kronHom (2 ^ 40) 11 11 polyQPosNat = kronQPos10 := by
  simp only [polyQPosNat, map_add, map_mul, map_pow, kronHom, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.id_apply, mixedWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, kronQPos10, fastShift_eq, one_mul, ← pow_mul]
  rw [add_comm]

private theorem kronHom_QNeg10 : kronHom (2 ^ 40) 11 11 polyQNegNat = kronQNeg10 := by
  simp only [polyQNegNat, map_add, map_mul, map_pow, kronHom, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.id_apply, mixedWeights, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, kronQNeg10, fastShift_eq, one_mul,
    ← pow_mul]
  have h1 : 40 * (11 * 11 ^ 3) * 2 = 40 * 29282 := by decide
  have h2 : 40 * (11 * 11 ^ 2) * 2 = 40 * 2662 := by decide
  rw [h1, h2, add_comm]

private theorem kronHom_QPos16 : kronHom (2 ^ 24) 3 17 polyQPosNat = kronQPos16 := by
  simp only [polyQPosNat, map_add, map_mul, map_pow, kronHom, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.id_apply, mixedWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, kronQPos16, fastShift_eq, one_mul, ← pow_mul]
  rw [add_comm]

private theorem kronHom_QNeg16 : kronHom (2 ^ 24) 3 17 polyQNegNat = kronQNeg16 := by
  simp only [polyQNegNat, map_add, map_mul, map_pow, kronHom, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.id_apply, mixedWeights, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, kronQNeg16, fastShift_eq, one_mul,
    ← pow_mul]
  have h1 : 24 * (3 * 17 ^ 3) * 2 = 24 * 29478 := by decide
  have h2 : 24 * (3 * 17 ^ 2) * 2 = 24 * 1734 := by decide
  rw [h1, h2, add_comm]

private theorem map_QPos_sub_QNeg :
    MvPolynomial.map (Nat.castRingHom k109) polyQPosNat -
      MvPolynomial.map (Nat.castRingHom k109) polyQNegNat = familyQ tinySeed109 := by
  have hs : tinySeed109 41 = 2 := by decide
  have h2 : (Nat.castRingHom k109) 2 = (2 : k109) := rfl
  simp only [polyQPosNat, polyQNegNat, map_add, map_mul, map_pow, map_X, map_C, h2,
    familyQ, qMap, d0, d1, hs]
  ring

private theorem reducePolyQ_mul_familyQ (f : MvPolynomial (Fin 6) k109) :
    reducePolyQ (2 : k109) (f * familyQ tinySeed109) = 0 := by
  have hs : tinySeed109 41 = 2 := by decide
  rw [familyQ, hs, reducePolyQ_mul_eq]
  have hq0 : reducePolyQ (2 : k109) (qMap (2 : k109)) = 0 := by
    have hq : qMap (2 : k109) = X 0 ^ 2 - quadRepQ (2 : k109) := (X0_sq_sub_quadRepQ 2).symm
    rw [hq, reducePolyQ_sub, X_pow_eq_monomial, reducePolyQ_monomial, map_one, one_mul,
      reducePolyQ_of_deg0_le_one 2 (quadRepQ 2) (fun e he ↦
        Nat.le_trans (Nat.le_of_eq (quadRepQ_deg0_eq_zero 2 e
          (MvPolynomial.mem_support_iff.mp he))) (Nat.zero_le 1))]
    unfold reduceMonQ
    simp
  rw [hq0, mul_zero]
  simp [reducePolyQ]

private theorem reducePolyQ_smoothGenRed_j4 (idx : Fin 6) :
    reducePolyQ (2 : k109) (packedEval (smoothGenRedData ⟨idx.val + 5, by omega⟩)) =
      reducePolyQ (2 : k109) (familyJ4Even tinySeed109 idx) := by
  have hc := seedJ4Kron_all idx
  unfold checkJ4Kron at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdesc_red, hdesc_qw⟩, hdesc_qp⟩, hdesc_qn⟩, hdeg_red10⟩, _⟩,
    hdeg_qw⟩, hdeg_qp⟩, hdeg_qn⟩, hclhs⟩, hcrhs⟩, hkron⟩, hred_eq⟩
  let r : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let M : Fin 4 → Fin 4 → SparseP := fun i j ↦ packedDeriv (j4EvenCols c j) (seedJ4BlockRaw10 r i)
  let Mnat : Fin 4 → Fin 4 → MvPolynomial (Fin 6) ℕ := fun i j ↦ kronPolyNat (M i j)
  have hblk_le : ∀ i : Fin 4, allPackedLe (seedJ4BlockRaw10 r i) 31 = true := by
    intro i; fin_cases i
    · exact allPackedLe_mono (by decide) (seedPfRaw_bound _)
    · exact allPackedLe_mono (by decide) (seedPfRaw_bound _)
    · exact allPackedLe_mono (by decide) (seedPfRaw_bound _)
    · change allPackedLe seedQPacked10 31 = true; decide
  have hblk_desc : ∀ i : Fin 4, isDescSparse slot10 (seedJ4BlockRaw10 r i) = true := by
    intro i; fin_cases i
    · exact seedPfRaw_desc10 _
    · exact seedPfRaw_desc10 _
    · exact seedPfRaw_desc10 _
    · change isDescSparse slot10 seedQPacked10 = true; decide
  have hblk_deg : ∀ i : Fin 4,
      (seedJ4BlockRaw10 r i).all (fun t ↦ packedDeg t.1 == if i.val < 3 then 4 else 2) = true := by
    intro i; fin_cases i
    · exact seedPfRaw_deg _
    · exact seedPfRaw_deg _
    · exact seedPfRaw_deg _
    · change seedQPacked10.all (fun t ↦ packedDeg t.1 == 2) = true; decide
  have hslot10 : ∀ m, slot10 m = mixedSlot 11 11 (expPacked m) := fun _ ↦ rfl
  have hMk : ∀ i j : Fin 4, kronHorner 40 slot10 (M i j) = kronHom (2 ^ 40) 11 11 (Mnat i j) := by
    intro i j
    exact kronHorner_eq 40 11 11 slot10 hslot10 (M i j)
      (isDescSparse_deriv (j4EvenCols c j) 11 11 slot10 hslot10
        (seedJ4BlockRaw10 r i) (hblk_le i) (hblk_desc i))
  have hMc : ∀ i j : Fin 4, sparseCoeffSum (M i j) = polyCoeffSum (Mnat i j) := fun i j ↦ by
    rw [sparseCoeffSum_eq, polyCoeffSum_kronPolyNat]
  let LHS : MvPolynomial (Fin 6) ℕ :=
    (det4PN Mnat).1 + kronPolyNat (j4QWitData idx) * polyQNegNat + C 109 * kronPolyNat (j4QNegData idx)
  let RHS : MvPolynomial (Fin 6) ℕ :=
    (det4PN Mnat).2 + kronPolyNat (j4Red10Data idx) + kronPolyNat (j4QWitData idx) * polyQPosNat +
      C 109 * kronPolyNat (j4QPosData idx)
  have hMhom : ∀ i j : Fin 4, (Mnat i j).IsHomogeneous (if i.val < 3 then 3 else 1) := by
    intro i j
    have hd := hblk_deg i
    by_cases hlt : i.val < 3
    · simp only [hlt, ↓reduceIte] at hd ⊢
      exact kronPolyNat_deriv_isHomogeneous (j4EvenCols c j) 3 _ (hblk_le i) hd
    · simp only [hlt, ↓reduceIte] at hd ⊢
      exact kronPolyNat_deriv_isHomogeneous (j4EvenCols c j) 1 _ (hblk_le i) hd
  have hdet3_hom : ∀ (j0 j1 j2 : Fin 4),
      ((det3PN (Mnat 0 j0) (Mnat 0 j1) (Mnat 0 j2) (Mnat 1 j0) (Mnat 1 j1) (Mnat 1 j2)
          (Mnat 2 j0) (Mnat 2 j1) (Mnat 2 j2)).1.IsHomogeneous 9) ∧
      ((det3PN (Mnat 0 j0) (Mnat 0 j1) (Mnat 0 j2) (Mnat 1 j0) (Mnat 1 j1) (Mnat 1 j2)
          (Mnat 2 j0) (Mnat 2 j1) (Mnat 2 j2)).2.IsHomogeneous 9) := fun j0 j1 j2 ↦ by
    have h3 : ∀ (a b : Fin 4), a.val < 3 → (Mnat a b).IsHomogeneous 3 := fun a b ha ↦ by
      simpa [ha] using hMhom a b
    constructor <;> unfold det3PN <;> dsimp only <;>
      exact (((h3 0 _ (by decide)).mul ((h3 1 _ (by decide)).mul (h3 2 _ (by decide)))).add
        ((h3 0 _ (by decide)).mul ((h3 1 _ (by decide)).mul (h3 2 _ (by decide))))).add
        ((h3 0 _ (by decide)).mul ((h3 1 _ (by decide)).mul (h3 2 _ (by decide))))
  have hdet4_hom : (det4PN Mnat).1.IsHomogeneous 10 ∧ (det4PN Mnat).2.IsHomogeneous 10 := by
    have h1 : ∀ j : Fin 4, (Mnat 3 j).IsHomogeneous 1 := fun j ↦ by simpa using hMhom 3 j
    constructor
    · unfold det4PN; dsimp only
      exact ((((h1 0).mul (hdet3_hom 1 2 3).2).add ((h1 1).mul (hdet3_hom 0 2 3).1)).add
        ((h1 2).mul (hdet3_hom 0 1 3).2)).add ((h1 3).mul (hdet3_hom 0 1 2).1)
    · unfold det4PN; dsimp only
      exact ((((h1 0).mul (hdet3_hom 1 2 3).1).add ((h1 1).mul (hdet3_hom 0 2 3).2)).add
        ((h1 2).mul (hdet3_hom 0 1 3).1)).add ((h1 3).mul (hdet3_hom 0 1 2).2)
  have hLHS_hom : LHS.IsHomogeneous 10 :=
    (hdet4_hom.1.add ((kronPolyNat_isHomogeneous 8 _ hdeg_qw).mul polyQNegNat_isHomogeneous)).add
      (by simpa only [zero_add] using (isHomogeneous_C (Fin 6) 109).mul (kronPolyNat_isHomogeneous 10 _ hdeg_qn))
  have hRHS_hom : RHS.IsHomogeneous 10 :=
    ((hdet4_hom.2.add (kronPolyNat_isHomogeneous 10 _ hdeg_red10)).add
      ((kronPolyNat_isHomogeneous 8 _ hdeg_qw).mul polyQPosNat_isHomogeneous)).add
      (by simpa only [zero_add] using (isHomogeneous_C (Fin 6) 109).mul (kronPolyNat_isHomogeneous 10 _ hdeg_qp))
  have hbd_hom : ∀ {P : MvPolynomial (Fin 6) ℕ}, P.IsHomogeneous 10 →
      ∀ e ∈ P.support, e 0 < 11 ∧ e 1 < 11 ∧ e 2 < 11 ∧ e 3 < 11 ∧ e 4 < 11 := fun hP e he ↦
    ⟨Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 0),
     Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 1),
     Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 2),
     Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 3),
     Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 4)⟩
  have hLHS_sum : polyCoeffSum LHS < 2 ^ 40 := by
    have hsum : polyCoeffSum LHS =
        (det4PN fun i j ↦ sparseCoeffSum (M i j)).1 +
          sparseCoeffSum (j4QWitData idx) * 3 + 109 * sparseCoeffSum (j4QNegData idx) := by
      unfold LHS
      simp only [polyCoeffSum, map_add, map_mul, MvPolynomial.eval_C]
      rw [← polyCoeffSum, ← polyCoeffSum, ← polyCoeffSum, ← polyCoeffSum,
        polyCoeffSum_QNeg, polyCoeffSum_kronPolyNat, polyCoeffSum_kronPolyNat,
        ← sparseCoeffSum_eq, ← sparseCoeffSum_eq]
      congr 2
      have := map_det4PN_fst (MvPolynomial.eval (fun _ : Fin 6 ↦ (1 : ℕ))) Mnat
      simpa only [polyCoeffSum, hMc] using this
    rw [hsum]; exact hclhs
  have hRHS_sum : polyCoeffSum RHS < 2 ^ 40 := by
    have hsum : polyCoeffSum RHS =
        (det4PN fun i j ↦ sparseCoeffSum (M i j)).2 + sparseCoeffSum (j4Red10Data idx) +
          sparseCoeffSum (j4QWitData idx) * 3 + 109 * sparseCoeffSum (j4QPosData idx) := by
      unfold RHS
      simp only [polyCoeffSum, map_add, map_mul, MvPolynomial.eval_C]
      rw [← polyCoeffSum, ← polyCoeffSum, ← polyCoeffSum, ← polyCoeffSum, ← polyCoeffSum,
        polyCoeffSum_QPos, polyCoeffSum_kronPolyNat, polyCoeffSum_kronPolyNat,
        polyCoeffSum_kronPolyNat, ← sparseCoeffSum_eq, ← sparseCoeffSum_eq, ← sparseCoeffSum_eq]
      congr 3
      have := map_det4PN_snd (MvPolynomial.eval (fun _ : Fin 6 ↦ (1 : ℕ))) Mnat
      simpa only [polyCoeffSum, hMc] using this
    rw [hsum]; exact hcrhs
  have hkron_eq : kronHom (2 ^ 40) 11 11 LHS = kronHom (2 ^ 40) 11 11 RHS := by
    have hl : kronHom (2 ^ 40) 11 11 LHS =
        (det4PN fun i j ↦ kronHorner 40 slot10 (M i j)).1 +
          kronHorner 40 slot10 (j4QWitData idx) * kronQNeg10 +
          109 * kronHorner 40 slot10 (j4QNegData idx) := by
      unfold LHS
      simp only [map_add, map_mul, kronHom_QNeg10,
        kronHorner_eq 40 11 11 slot10 hslot10 (j4QWitData idx) hdesc_qw,
        kronHorner_eq 40 11 11 slot10 hslot10 (j4QNegData idx) hdesc_qn]
      have hC : kronHom (2 ^ 40) 11 11 (C 109) = 109 := by simp [kronHom]
      rw [hC, map_det4PN_fst]
      simp only [hMk]
    have hr : kronHom (2 ^ 40) 11 11 RHS =
        (det4PN fun i j ↦ kronHorner 40 slot10 (M i j)).2 +
          kronHorner 40 slot10 (j4Red10Data idx) +
          kronHorner 40 slot10 (j4QWitData idx) * kronQPos10 +
          109 * kronHorner 40 slot10 (j4QPosData idx) := by
      unfold RHS
      simp only [map_add, map_mul, kronHom_QPos10,
        kronHorner_eq 40 11 11 slot10 hslot10 (j4Red10Data idx) hdesc_red,
        kronHorner_eq 40 11 11 slot10 hslot10 (j4QWitData idx) hdesc_qw,
        kronHorner_eq 40 11 11 slot10 hslot10 (j4QPosData idx) hdesc_qp]
      have hC : kronHom (2 ^ 40) 11 11 (C 109) = 109 := by simp [kronHom]
      rw [hC, map_det4PN_snd]
      simp only [hMk]
    rw [hl, hr]; exact hkron
  have hpoly_eq : LHS = RHS :=
    kronHom_injective (by decide) hLHS_hom hRHS_hom (hbd_hom hLHS_hom) (hbd_hom hRHS_hom)
      (fun e ↦ Nat.lt_of_le_of_lt (coeff_le_polyCoeffSum LHS e) hLHS_sum)
      (fun e ↦ Nat.lt_of_le_of_lt (coeff_le_polyCoeffSum RHS e) hRHS_sum) hkron_eq
  have hred_k109 : packedEval (smoothGenRedData ⟨idx.val + 5, Nat.add_lt_add_right idx.isLt 5⟩) =
      packedEval (j4Red10Data idx) := by
    have h0 := packedEval_eq_zero_of_checkZeroP hred_eq
    rw [packedEval_sub, packedEval_normP, packedEval_normP, sub_eq_zero] at h0
    exact h0
  have hcast := congrArg (MvPolynomial.map (Nat.castRingHom k109)) hpoly_eq
  have h109 : (Nat.castRingHom k109) 109 = 0 := by decide
  have hMcast : ∀ i j : Fin 4,
      MvPolynomial.map (Nat.castRingHom k109) (Mnat i j) =
        pderiv (j4EvenCols c j) (familyJ4Block tinySeed109 r i) := fun i j ↦ by
    rw [map_kronPolyNat_k109, packedEval_deriv (j4EvenCols c j) (hblk_le i)]
    congr 1
    fin_cases i
    · exact packedEval_seedPfRaw _
    · exact packedEval_seedPfRaw _
    · exact packedEval_seedPfRaw _
    · exact seedQPacked10_eq
  have hdet_eq :
      MvPolynomial.map (Nat.castRingHom k109) (det4PN Mnat).1 -
        MvPolynomial.map (Nat.castRingHom k109) (det4PN Mnat).2 =
      familyJ4Even tinySeed109 idx := by
    rw [map_det4PN_fst, map_det4PN_snd, det4PN_sub_eq_det]
    unfold familyJ4Even
    dsimp only
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simpa only [Matrix.of_apply] using hMcast i j
  have hdiff : familyJ4Even tinySeed109 idx - packedEval (j4Red10Data idx) =
      packedEval (j4QWitData idx) * familyQ tinySeed109 := by
    simp only [LHS, RHS, map_add, map_mul, map_C, h109, map_zero, zero_mul,
      add_zero, map_kronPolyNat_k109] at hcast
    rw [← hdet_eq, ← map_QPos_sub_QNeg]
    linear_combination hcast
  have hres := congrArg (reducePolyQ (2 : k109)) hdiff
  rw [reducePolyQ_sub, reducePolyQ_mul_familyQ, sub_eq_zero] at hres
  rw [hred_k109, ← hres]

private theorem reducePolyQ_smoothGenRed (gi : Fin 11) :
    reducePolyQ (2 : k109) (packedEval (smoothGenRedData gi)) =
      reducePolyQ (2 : k109) (familySmoothGen tinySeed109 gi) := by
  unfold familySmoothGen
  split_ifs with h
  · exact reducePolyQ_smoothGenRed_pf ⟨gi.val, h⟩
  · have hidx : (⟨(⟨gi.val - 5, by omega⟩ : Fin 6).val + 5, by omega⟩ : Fin 11) = gi := by
      ext; dsimp; omega
    simpa only [hidx] using reducePolyQ_smoothGenRed_j4 ⟨gi.val - 5, by omega⟩

/-! ### Kronecker Verification of the Five Degree-16 Witnesses -/

/-- Lift a packed sparse polynomial over `ℕ` into `MvPolynomial (Fin 6) R` for any ring `R`. -/
noncomputable def packedEvalOver (R : Type*) [CommRing R] (p : SparseP) :
    MvPolynomial (Fin 6) R :=
  (p.map fun t ↦ monomial (expPacked t.1) (t.2 : R)).sum

theorem map_packedEvalOver {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : SparseP) :
    MvPolynomial.map f (packedEvalOver R p) = packedEvalOver S p := by
  induction p with
  | nil => simp [packedEvalOver]
  | cons t p ih =>
    change MvPolynomial.map f (monomial (expPacked t.1) (t.2 : R) + packedEvalOver R p) =
      monomial (expPacked t.1) (t.2 : S) + packedEvalOver S p
    rw [map_add, map_monomial, map_natCast, ih]

theorem packedEvalOver_k109 (p : SparseP) : packedEvalOver k109 p = packedEval p := rfl

/-- The five universal degree-16 witness combinations in `MvPolynomial (Fin 6) (MvPolynomial (Fin 42) ℤ)`. -/
noncomputable def universalSmoothH (ti : Fin 5) :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 42) ℤ) :=
  ∑ gi : Fin 11,
    packedEvalOver (MvPolynomial (Fin 42) ℤ) (buildWitnessSparse ti gi) *
      familySmoothGen (X : Fin 42 → MvPolynomial (Fin 42) ℤ) gi

private theorem packedEval_targetMon (ti : Fin 5) :
    expPacked (16 * packedX ti.succ) = Finsupp.single ti.succ 16 := by
  ext i
  rw [expPacked_apply, Finsupp.single_apply]
  fin_cases ti <;> fin_cases i <;> decide

private theorem packedEvalOver_isHomogeneous {R : Type*} [CommRing R] (D : ℕ) (p : SparseP)
    (hp : p.all (fun t ↦ packedDeg t.1 == D) = true) :
    (packedEvalOver R p).IsHomogeneous D := by
  induction p with
  | nil => simp [packedEvalOver, isHomogeneous_zero]
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [packedEvalOver, List.map_cons, List.sum_cons]
    refine IsHomogeneous.add ?_ (ih hp.2)
    have hdeg : (expPacked t.1).degree = D := by
      rw [← packedDeg_eq_degree]; exact hp.1
    exact isHomogeneous_monomial (t.2 : R) hdeg

private theorem calM_isHomogeneous {R : Type*} [CommRing R] (c : R)
    (N : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) R))
    (q : Fin 3 → MvPolynomial (Fin 6) R)
    (hN : ∀ i j, (N i j).IsHomogeneous 2) (hq : ∀ i, (q i).IsHomogeneous 2)
    (a b : Fin 6) : (calM (C c) N q a b).IsHomogeneous 2 := by
  have h0 : (0 : MvPolynomial (Fin 6) R).IsHomogeneous 2 := isHomogeneous_zero _ _ _
  have hC : ∀ {f : MvPolynomial (Fin 6) R}, f.IsHomogeneous 2 → (C c * f).IsHomogeneous 2 :=
    fun hf ↦ by simpa only [zero_add] using (isHomogeneous_C (Fin 6) c).mul hf
  have hnegC : ∀ {f : MvPolynomial (Fin 6) R}, f.IsHomogeneous 2 → (-(C c) * f).IsHomogeneous 2 :=
    fun hf ↦ by simpa only [zero_add] using (isHomogeneous_C (Fin 6) c).neg.mul hf
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h0
  | ⟨0, _⟩, ⟨1, _⟩ => exact hC (hq 2)
  | ⟨0, _⟩, ⟨2, _⟩ => exact hnegC (hq 1)
  | ⟨0, _⟩, ⟨3, _⟩ => exact hC (hN 0 0)
  | ⟨0, _⟩, ⟨4, _⟩ => exact hC (hN 0 1)
  | ⟨0, _⟩, ⟨5, _⟩ => exact hC (hN 0 2)
  | ⟨1, _⟩, ⟨0, _⟩ => exact hnegC (hq 2)
  | ⟨1, _⟩, ⟨1, _⟩ => exact h0
  | ⟨1, _⟩, ⟨2, _⟩ => exact hC (hq 0)
  | ⟨1, _⟩, ⟨3, _⟩ => exact hC (hN 1 0)
  | ⟨1, _⟩, ⟨4, _⟩ => exact hC (hN 1 1)
  | ⟨1, _⟩, ⟨5, _⟩ => exact hC (hN 1 2)
  | ⟨2, _⟩, ⟨0, _⟩ => exact hC (hq 1)
  | ⟨2, _⟩, ⟨1, _⟩ => exact hnegC (hq 0)
  | ⟨2, _⟩, ⟨2, _⟩ => exact h0
  | ⟨2, _⟩, ⟨3, _⟩ => exact hC (hN 2 0)
  | ⟨2, _⟩, ⟨4, _⟩ => exact hC (hN 2 1)
  | ⟨2, _⟩, ⟨5, _⟩ => exact hC (hN 2 2)
  | ⟨3, _⟩, ⟨0, _⟩ => exact hnegC (hN 0 0)
  | ⟨3, _⟩, ⟨1, _⟩ => exact hnegC (hN 1 0)
  | ⟨3, _⟩, ⟨2, _⟩ => exact hnegC (hN 2 0)
  | ⟨3, _⟩, ⟨3, _⟩ => exact h0
  | ⟨3, _⟩, ⟨4, _⟩ => exact (hq 2).neg
  | ⟨3, _⟩, ⟨5, _⟩ => exact hq 1
  | ⟨4, _⟩, ⟨0, _⟩ => exact hnegC (hN 0 1)
  | ⟨4, _⟩, ⟨1, _⟩ => exact hnegC (hN 1 1)
  | ⟨4, _⟩, ⟨2, _⟩ => exact hnegC (hN 2 1)
  | ⟨4, _⟩, ⟨3, _⟩ => exact hq 2
  | ⟨4, _⟩, ⟨4, _⟩ => exact h0
  | ⟨4, _⟩, ⟨5, _⟩ => exact (hq 0).neg
  | ⟨5, _⟩, ⟨0, _⟩ => exact hnegC (hN 0 2)
  | ⟨5, _⟩, ⟨1, _⟩ => exact hnegC (hN 1 2)
  | ⟨5, _⟩, ⟨2, _⟩ => exact hnegC (hN 2 2)
  | ⟨5, _⟩, ⟨3, _⟩ => exact (hq 1).neg
  | ⟨5, _⟩, ⟨4, _⟩ => exact hq 0
  | ⟨5, _⟩, ⟨5, _⟩ => exact h0

private theorem familyB_isHomogeneous {R : Type*} [CommRing R] (t : Fin 42 → R) (i j : Fin 5) :
    (familyB t i j).IsHomogeneous 2 := by
  have hsq : ∀ i : Fin 6, ((X i : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := fun i ↦ by
    simpa only [one_mul] using (isHomogeneous_X R i).pow 2
  have hz : ∀ k : Fin 4, (z k : MvPolynomial (Fin 6) R).IsHomogeneous 2 := by
    intro k
    fin_cases k
    · exact (hsq 0).add (hsq 3)
    · exact (hsq 1).add (hsq 4)
    · exact hsq 2
    · exact hsq 5
  have hp : ∀ k : Fin 3, (p k : MvPolynomial (Fin 6) R).IsHomogeneous 2 := by
    intro k
    fin_cases k
    · exact (isHomogeneous_X R 0).mul (isHomogeneous_X R 3)
    · exact (isHomogeneous_X R 1).mul (isHomogeneous_X R 4)
    · exact (isHomogeneous_X R 2).mul (isHomogeneous_X R 5)
  have hpolyN : ∀ a b : Fin 3, (polyN (paramN t) a b).IsHomogeneous 2 := fun a b ↦
    IsHomogeneous.sum Finset.univ _ _ fun k _ ↦ by
      simpa only [zero_add] using (isHomogeneous_C (Fin 6) _).mul (hz k)
  have hM : ∀ a b : Fin 6, (familyM t a b).IsHomogeneous 2 :=
    calM_isHomogeneous (t 0) (polyN (paramN t)) p hpolyN hp
  unfold familyB skewBlock
  refine IsHomogeneous.add (IsHomogeneous.add (hM _ _) ?_) ?_
  · simpa only [zero_add] using (isHomogeneous_C (Fin 6) _).mul (hM _ _)
  · simpa only [zero_add] using (isHomogeneous_C (Fin 6) _).mul (hM _ _)

private theorem familyPf_isHomogeneous {R : Type*} [CommRing R] (t : Fin 42 → R) (i : Fin 5) :
    (familyPf t i).IsHomogeneous 4 := by
  have hpf4 : ∀ a b c d : Fin 5,
      (familyB t a b * familyB t c d - familyB t a c * familyB t b d +
        familyB t a d * familyB t b c).IsHomogeneous 4 := fun a b c d ↦
    (((familyB_isHomogeneous t a b).mul (familyB_isHomogeneous t c d)).sub
      ((familyB_isHomogeneous t a c).mul (familyB_isHomogeneous t b d))).add
      ((familyB_isHomogeneous t a d).mul (familyB_isHomogeneous t b c))
  fin_cases i
  · exact hpf4 1 2 3 4
  · exact (hpf4 0 2 3 4).neg
  · exact hpf4 0 1 3 4
  · exact (hpf4 0 1 2 4).neg
  · exact hpf4 0 1 2 3

private theorem familyQ_isHomogeneous {R : Type*} [CommRing R] (t : Fin 42 → R) :
    (familyQ t).IsHomogeneous 2 := by
  unfold familyQ qMap d0 d1
  have h0 : ((X 0 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R 0).pow 2
  have h3 : ((X 3 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R 3).pow 2
  have h1 : ((X 1 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R 1).pow 2
  have h4 : ((X 4 : MvPolynomial (Fin 6) R) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (isHomogeneous_X R 4).pow 2
  exact (h0.sub h3).add (by simpa only [zero_add] using (isHomogeneous_C (Fin 6) _).mul (h1.sub h4))

private theorem familyJ4Even_isHomogeneous {R : Type*} [CommRing R] (t : Fin 42 → R) (idx : Fin 6) :
    (familyJ4Even t idx).IsHomogeneous 10 := by
  unfold familyJ4Even
  dsimp only
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have hdeg : ∀ i : Fin 4,
      (pderiv (j4EvenCols ⟨idx.val % 3, by omega⟩ i)
        (familyJ4Block t ⟨idx.val / 3, by omega⟩ (σ i))).IsHomogeneous
        (if (σ i).val < 3 then 3 else 1) := by
    intro i
    have hsi : σ i = 0 ∨ σ i = 1 ∨ σ i = 2 ∨ σ i = 3 := by
      have := (σ i).isLt; omega
    rcases hsi with h | h | h | h <;> rw [h]
    · exact pderiv_isHomogeneous _ (familyPf_isHomogeneous t _)
    · exact pderiv_isHomogeneous _ (familyPf_isHomogeneous t _)
    · exact pderiv_isHomogeneous _ (familyPf_isHomogeneous t _)
    · exact pderiv_isHomogeneous _ (familyQ_isHomogeneous t)
  have hprod : (∏ i : Fin 4, pderiv (j4EvenCols ⟨idx.val % 3, by omega⟩ i)
      (familyJ4Block t ⟨idx.val / 3, by omega⟩ (σ i))).IsHomogeneous
      (∑ i : Fin 4, if (σ i).val < 3 then 3 else 1) :=
    IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ hdeg i
  have hsum : (∑ i : Fin 4, if (σ i).val < 3 then 3 else 1) = 10 := by
    rw [Equiv.sum_comp σ (fun k : Fin 4 ↦ if k.val < 3 then 3 else 1)]
    decide
  rw [hsum] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

private theorem foldl_finRange_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i ↦ acc + f i) 0 = ∑ i : Fin n, f i := by
  have h : ∀ (l : List (Fin n)) (init : ℕ),
      l.foldl (fun acc i ↦ acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [List.foldl_cons, ih, add_assoc]
  rw [h, zero_add, ← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [hfin]

private theorem seedSmoothH_eval (ti : Fin 5) :
    let ev : MvPolynomial (Fin 42) ℤ →+* k109 := eval₂Hom (Int.castRingHom k109) tinySeed109
    (MvPolynomial.map ev (universalSmoothH ti)).IsHomogeneous 16 ∧
    reducePolyQ (2 : k109) (MvPolynomial.map ev (universalSmoothH ti)) = X ti.succ ^ 16 := by
  intro ev
  have hmeta := seedSmoothMeta_check
  have hmeta1 : ∀ gi : Fin 11,
      isDescSparse slot16 (smoothGenRedData gi) = true ∧
      isStrictDescMons slot16 (smoothPivotMons gi) = true ∧
      (smoothGenRedData gi).all (fun t ↦ Nat.ble (t.1 % 32) 1) = true ∧
      (smoothGenRedData gi).all (fun t ↦ if gi.val < 5 then packedDeg t.1 == 4 else packedDeg t.1 == 10) = true ∧
      (smoothPivotMons gi).all (fun m ↦ Nat.ble (m % 32) 1) = true ∧
      (smoothPivotMons gi).all (fun m ↦ if gi.val < 5 then packedDeg m == 12 else packedDeg m == 6) = true := by
    intro gi
    have hg := hmeta.1 gi
    simp only [Bool.and_eq_true, List.all_eq_true] at hg ⊢
    exact ⟨hg.1.1.1, hg.1.1.2, fun t ht ↦ (hg.1.2 t ht).1, fun t ht ↦ (hg.1.2 t ht).2,
      fun m hm ↦ (hg.2 m hm).1, fun m hm ↦ (hg.2 m hm).2⟩
  have hmeta2 : isStrictDescMons slot16 witQPosMons = true ∧
      witQPosMons.all (fun m ↦ Nat.ble (m % 32) 2) = true ∧
      witQPosMons.all (fun m ↦ packedDeg m == 16) = true := by
    have hq := hmeta.2.1
    simp only [Bool.and_eq_true, List.all_eq_true] at hq ⊢
    exact ⟨hq.1, fun m hm ↦ (hq.2 m hm).1, fun m hm ↦ (hq.2 m hm).2⟩
  have hmeta3 : (∑ gi : Fin 11, 108 * polyCoeffSum (kronPolyNat (smoothGenRedData gi))) < 16000000 := by
    have h3 := of_decide_eq_true hmeta.2.2
    rw [foldl_finRange_eq_sum] at h3
    simpa only [polyCoeffSum_kronPolyNat, ← sparseCoeffSum_eq] using h3
  have hevX : (fun j : Fin 42 ↦ ev (X j)) = tinySeed109 := funext fun j ↦ by simp [ev]
  have hmap : MvPolynomial.map ev (universalSmoothH ti) =
      ∑ gi : Fin 11, packedEval (buildWitnessSparse ti gi) * familySmoothGen tinySeed109 gi := by
    unfold universalSmoothH
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro gi _
    rw [map_mul, map_packedEvalOver, map_familySmoothGen, hevX, packedEvalOver_k109]
  constructor
  · rw [hmap]
    apply IsHomogeneous.sum
    intro gi _
    have hpm := (hmeta1 gi).2.2.2.2.2
    have hbd : (buildWitnessSparse ti gi).all
        (fun t ↦ if gi.val < 5 then packedDeg t.1 == 12 else packedDeg t.1 == 6) = true := by
      rw [List.all_eq_true]
      intro t ht
      rw [buildWitnessSparse, List.mem_filter] at ht
      exact List.all_eq_true.mp hpm t.1 (List.of_mem_zip ht.1).1
    by_cases hlt : gi.val < 5
    · have hd' : (buildWitnessSparse ti gi).all (fun t ↦ packedDeg t.1 == 12) = true := by
        simpa only [hlt, ↓reduceIte] using hbd
      have hw := packedEvalOver_isHomogeneous (R := k109) 12 _ hd'
      have hg : (familySmoothGen tinySeed109 gi).IsHomogeneous 4 := by
        unfold familySmoothGen; simp only [hlt, ↓reduceDIte]; exact familyPf_isHomogeneous _ _
      exact hw.mul hg
    · have hd' : (buildWitnessSparse ti gi).all (fun t ↦ packedDeg t.1 == 6) = true := by
        simpa only [hlt, ↓reduceIte] using hbd
      have hw := packedEvalOver_isHomogeneous (R := k109) 6 _ hd'
      have hg : (familySmoothGen tinySeed109 gi).IsHomogeneous 10 := by
        unfold familySmoothGen; simp only [hlt, ↓reduceDIte]; exact familyJ4Even_isHomogeneous _ _
      exact hw.mul hg
  · have hc := seedWitKron_all ti
    unfold checkWitKron at hc
    dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hdesc_qw, hqw_all⟩, hw_le108⟩, hqpos_le⟩, hcqwit⟩, hkron⟩
    have hqw_deg0 : (witQWitData ti).all (fun t ↦ Nat.ble (t.1 % 32) 0) = true := by
      rw [List.all_eq_true] at hqw_all ⊢
      intro t ht; exact (Bool.and_eq_true _ _ |>.mp (hqw_all t ht)).1
    have hqw_deg : (witQWitData ti).all (fun t ↦ packedDeg t.1 == 14) = true := by
      rw [List.all_eq_true] at hqw_all ⊢
      intro t ht; exact (Bool.and_eq_true _ _ |>.mp (hqw_all t ht)).2
    have hw_le : ∀ gi : Fin 11, (smoothWitnessCoeffs ti gi).all (fun c ↦ Nat.ble c 108) = true :=
      fun gi ↦ List.all_eq_true.mp hw_le108 gi (List.mem_finRange gi)
    let LHS : MvPolynomial (Fin 6) ℕ :=
      (∑ gi : Fin 11, kronZipNat (smoothPivotMons gi) (smoothWitnessCoeffs ti gi) *
        kronPolyNat (smoothGenRedData gi)) + kronPolyNat (witQWitData ti) * polyQNegNat
    let RHS : MvPolynomial (Fin 6) ℕ :=
      X ti.succ ^ 16 + kronPolyNat (witQWitData ti) * polyQPosNat +
        C 109 * kronZipNat witQPosMons (witQPosCoeffs ti)
    have hLHS_hom : LHS.IsHomogeneous 16 := by
      refine IsHomogeneous.add (IsHomogeneous.sum Finset.univ _ _ fun gi _ ↦ ?_)
        ((kronPolyNat_isHomogeneous 14 _ hqw_deg).mul polyQNegNat_isHomogeneous)
      by_cases hlt : gi.val < 5
      · have hw := kronZipNat_isHomogeneous 12 (smoothPivotMons gi) (smoothWitnessCoeffs ti gi)
          (by simpa only [hlt, ↓reduceIte] using (hmeta1 gi).2.2.2.2.2)
        have hg := kronPolyNat_isHomogeneous 4 (smoothGenRedData gi)
          (by simpa only [hlt, ↓reduceIte] using (hmeta1 gi).2.2.2.1)
        exact hw.mul hg
      · have hw := kronZipNat_isHomogeneous 6 (smoothPivotMons gi) (smoothWitnessCoeffs ti gi)
          (by simpa only [hlt, ↓reduceIte] using (hmeta1 gi).2.2.2.2.2)
        have hg := kronPolyNat_isHomogeneous 10 (smoothGenRedData gi)
          (by simpa only [hlt, ↓reduceIte] using (hmeta1 gi).2.2.2.1)
        exact hw.mul hg
    have hRHS_hom : RHS.IsHomogeneous 16 := by
      have hx16 : ((X ti.succ : MvPolynomial (Fin 6) ℕ) ^ 16).IsHomogeneous 16 := by
        simpa only [one_mul] using (isHomogeneous_X ℕ ti.succ).pow 16
      have hq16 : (C 109 * kronZipNat witQPosMons (witQPosCoeffs ti)).IsHomogeneous 16 := by
        simpa only [zero_add] using (isHomogeneous_C (Fin 6) 109).mul
          (kronZipNat_isHomogeneous 16 witQPosMons (witQPosCoeffs ti) hmeta2.2.2)
      exact (hx16.add ((kronPolyNat_isHomogeneous 14 _ hqw_deg).mul polyQPosNat_isHomogeneous)).add hq16
    have hLHS_deg0 : ∀ e ∈ LHS.support, e 0 ≤ 2 := by
      apply deg0_le_add
      · apply deg0_le_sum
        intro gi _
        exact deg0_le_mul (a := 1) (b := 1)
          (deg0_le_of_kronZipNat 1 _ _ (hmeta1 gi).2.2.2.2.1)
          (deg0_le_of_kronPolyNat 1 _ (hmeta1 gi).2.2.1)
      · intro e he
        have h := deg0_le_mul (a := 0) (b := 0) (deg0_le_of_kronPolyNat 0 _ hqw_deg0) deg0_le_QNeg e he
        exact Nat.le_trans h (by decide)
    have hRHS_deg0 : ∀ e ∈ RHS.support, e 0 ≤ 2 := by
      apply deg0_le_add
      · apply deg0_le_add
        · intro e he
          rw [X_pow_eq_monomial] at he
          have hmem := MvPolynomial.support_monomial_subset he
          rw [Finset.mem_singleton] at hmem
          subst hmem
          simp [Fin.succ_ne_zero]
        · exact deg0_le_mul (a := 0) (b := 2) (deg0_le_of_kronPolyNat 0 _ hqw_deg0) deg0_le_QPos
      · intro e he
        exact deg0_le_mul (a := 0) (b := 2)
          (fun e' he' ↦ coord_le_of_isHomogeneous (isHomogeneous_C (Fin 6) 109) e' he' 0)
          (deg0_le_of_kronZipNat 2 _ _ hmeta2.2.1) e he
    have hbd16 : ∀ {P : MvPolynomial (Fin 6) ℕ}, P.IsHomogeneous 16 →
        (∀ e ∈ P.support, e 0 ≤ 2) →
        ∀ e ∈ P.support, e 0 < 3 ∧ e 1 < 17 ∧ e 2 < 17 ∧ e 3 < 17 ∧ e 4 < 17 := fun hP hd0 e he ↦
      ⟨Nat.lt_succ_of_le (hd0 e he),
       Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 1),
       Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 2),
       Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 3),
       Nat.lt_succ_of_le (coord_le_of_isHomogeneous hP e he 4)⟩
    have hslot16 : ∀ m, slot16 m = mixedSlot 3 17 (expPacked m) := fun _ ↦ rfl
    have hqw_neg_le : ∀ e, (kronPolyNat (witQWitData ti) * polyQNegNat).coeff e < 700000 := fun e ↦ by
      have h1 := coeff_le_polyCoeffSum (kronPolyNat (witQWitData ti) * polyQNegNat) e
      have h2 : polyCoeffSum (kronPolyNat (witQWitData ti) * polyQNegNat) =
          sparseCoeffSum (witQWitData ti) * 3 := by
        simp only [polyCoeffSum, map_mul]
        rw [← polyCoeffSum, ← polyCoeffSum, polyCoeffSum_kronPolyNat, polyCoeffSum_QNeg,
          ← sparseCoeffSum_eq]
      exact Nat.lt_of_le_of_lt (h2 ▸ h1) hcqwit
    have hqw_pos_le : ∀ e, (kronPolyNat (witQWitData ti) * polyQPosNat).coeff e < 700000 := fun e ↦ by
      have h1 := coeff_le_polyCoeffSum (kronPolyNat (witQWitData ti) * polyQPosNat) e
      have h2 : polyCoeffSum (kronPolyNat (witQWitData ti) * polyQPosNat) =
          sparseCoeffSum (witQWitData ti) * 3 := by
        simp only [polyCoeffSum, map_mul]
        rw [← polyCoeffSum, ← polyCoeffSum, polyCoeffSum_kronPolyNat, polyCoeffSum_QPos,
          ← sparseCoeffSum_eq]
      exact Nat.lt_of_le_of_lt (h2 ▸ h1) hcqwit
    have hLHS_coeff : ∀ e, LHS.coeff e < 2 ^ 24 := fun e ↦ by
      unfold LHS
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
      have hsum_le : (∑ gi : Fin 11, (kronZipNat (smoothPivotMons gi) (smoothWitnessCoeffs ti gi) *
          kronPolyNat (smoothGenRedData gi)).coeff e) ≤
          ∑ gi : Fin 11, 108 * polyCoeffSum (kronPolyNat (smoothGenRedData gi)) := by
        apply Finset.sum_le_sum
        intro gi _
        exact coeff_mul_le_max_mul_sum _ _ 108
          (coeff_kronZipNat_le 3 17 slot16 hslot16 _ _ 108 (hmeta1 gi).2.1 (hw_le gi)) e
      have hqn := hqw_neg_le e
      have h24 : 16000000 + 700000 < 2 ^ 24 := by decide
      exact Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hsum_le hmeta3) hqn) h24
    have hRHS_coeff : ∀ e, RHS.coeff e < 2 ^ 24 := fun e ↦ by
      unfold RHS
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_C_mul]
      have hx : ((X ti.succ : MvPolynomial (Fin 6) ℕ) ^ 16).coeff e ≤ 1 := by
        rw [X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs <;> decide
      have hqp := hqw_pos_le e
      have hqpos := coeff_kronZipNat_le 3 17 slot16 hslot16 witQPosMons (witQPosCoeffs ti) 10000
        hmeta2.1 hqpos_le e
      have h24 : 1 + 700000 + 109 * 10000 < 2 ^ 24 := by decide
      have h1 : ((X ti.succ : MvPolynomial (Fin 6) ℕ) ^ 16).coeff e +
          (kronPolyNat (witQWitData ti) * polyQPosNat).coeff e < 1 + 700000 :=
        Nat.add_lt_add_of_le_of_lt hx hqp
      have h2 : 109 * (kronZipNat witQPosMons (witQPosCoeffs ti)).coeff e ≤ 109 * 10000 :=
        Nat.mul_le_mul_left 109 hqpos
      exact Nat.lt_trans (Nat.add_lt_add_of_lt_of_le h1 h2) h24
    have hkron_eq : kronHom (2 ^ 24) 3 17 LHS = kronHom (2 ^ 24) 3 17 RHS := by
      have hl : kronHom (2 ^ 24) 3 17 LHS =
          (List.finRange 11).foldl (fun acc gi ↦
            acc + kronHornerZip 24 slot16 (smoothPivotMons gi) (smoothWitnessCoeffs ti gi) *
              kronHorner 24 slot16 (smoothGenRedData gi)) 0 +
          kronHorner 24 slot16 (witQWitData ti) * kronQNeg16 := by
        rw [foldl_finRange_eq_sum]
        unfold LHS
        simp only [map_add, map_sum, map_mul, kronHom_QNeg16,
          kronHorner_eq 24 3 17 slot16 hslot16 (witQWitData ti) hdesc_qw]
        congr 1
        apply Finset.sum_congr rfl
        intro gi _
        rw [kronHornerZip_eq 24 3 17 slot16 hslot16 _ _
          (isDescMons_of_isStrictDescMons slot16 _ (hmeta1 gi).2.1),
          kronHorner_eq 24 3 17 slot16 hslot16 _ (hmeta1 gi).1]
      have hr : kronHom (2 ^ 24) 3 17 RHS =
          fastShift 1 24 (slot16 (16 * packedX ti.succ)) +
          kronHorner 24 slot16 (witQWitData ti) * kronQPos16 +
          109 * kronHornerZip 24 slot16 witQPosMons (witQPosCoeffs ti) := by
        unfold RHS
        simp only [map_add, map_mul, kronHom_QPos16,
          kronHorner_eq 24 3 17 slot16 hslot16 (witQWitData ti) hdesc_qw,
          kronHornerZip_eq 24 3 17 slot16 hslot16 _ _
            (isDescMons_of_isStrictDescMons slot16 _ hmeta2.1)]
        have hC : kronHom (2 ^ 24) 3 17 (C 109) = 109 := by simp [kronHom]
        have hX : kronHom (2 ^ 24) 3 17 (X ti.succ ^ 16) =
            fastShift 1 24 (slot16 (16 * packedX ti.succ)) := by
          rw [X_pow_eq_monomial, kronHom_monomial, fastShift_eq, hslot16, packedEval_targetMon]
        rw [hC, hX]
      rw [hl, hr]; exact hkron
    have hpoly_eq : LHS = RHS :=
      kronHom_injective (by decide) hLHS_hom hRHS_hom
        (hbd16 hLHS_hom hLHS_deg0) (hbd16 hRHS_hom hRHS_deg0)
        hLHS_coeff hRHS_coeff hkron_eq
    have hcast := congrArg (MvPolynomial.map (Nat.castRingHom k109)) hpoly_eq
    have h109 : (Nat.castRingHom k109) 109 = 0 := by decide
    have hdiff : (∑ gi : Fin 11, packedEval (buildWitnessSparse ti gi) *
          packedEval (smoothGenRedData gi)) - (X ti.succ : MvPolynomial (Fin 6) k109) ^ 16 =
        packedEval (witQWitData ti) * familyQ tinySeed109 := by
      simp only [LHS, RHS, map_add, map_sum, map_mul, map_pow, map_X, map_C,
        h109, map_zero, zero_mul, add_zero, map_kronPolyNat_k109,
        map_kronZipNat_k109] at hcast
      rw [← map_QPos_sub_QNeg]
      unfold buildWitnessSparse
      linear_combination hcast
    have hred_target : reducePolyQ (2 : k109) ((X ti.succ : MvPolynomial (Fin 6) k109) ^ 16) =
        X ti.succ ^ 16 := by
      rw [X_pow_eq_monomial, reducePolyQ_monomial, map_one, one_mul, reduceMonQ_of_le_one]
      simp [Fin.succ_ne_zero]
    have hcomm : ∀ (s : Finset (Fin 11)) (f : Fin 11 → MvPolynomial (Fin 6) k109),
        reducePolyQ (2 : k109) (∑ x ∈ s, f x) = ∑ x ∈ s, reducePolyQ (2 : k109) (f x) := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp [reducePolyQ]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reducePolyQ_add, ih]
    have hres := congrArg (reducePolyQ (2 : k109)) hdiff
    rw [reducePolyQ_sub, reducePolyQ_mul_familyQ, sub_eq_zero, hred_target] at hres
    rw [hmap, hcomm]
    have hcongr : (∑ gi : Fin 11, reducePolyQ (2 : k109)
        (packedEval (buildWitnessSparse ti gi) * familySmoothGen tinySeed109 gi)) =
        ∑ gi : Fin 11, reducePolyQ (2 : k109)
          (packedEval (buildWitnessSparse ti gi) * packedEval (smoothGenRedData gi)) := by
      apply Finset.sum_congr rfl
      intro gi _
      rw [reducePolyQ_mul_eq, ← reducePolyQ_smoothGenRed gi, ← reducePolyQ_mul_eq]
    rw [hcongr, ← hcomm, hres]

/-- The ideal generated by the six paired-sign-invariant `4 × 4` Jacobian minors over `PfaffianField`. -/
def genericJ4EvenIdeal : Ideal (MvPolynomial (Fin 6) PfaffianField) :=
  Ideal.span (Set.range fun idx : Fin 6 ↦ familyJ4Even genericParameters idx)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem genericCurveIdeal_isHomogeneous :
    genericCurveIdeal.IsHomogeneous (homogeneousSubmodule (Fin 6) PfaffianField) := by
  unfold genericCurveIdeal incidenceIdeal curveIdeal
  refine Ideal.IsHomogeneous.sup ?_ ?_
  · apply Ideal.homogeneous_span
    rintro _ ⟨j, rfl⟩
    exact ⟨4, familyPf_isHomogeneous genericParameters j⟩
  · apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨2, familyQ_isHomogeneous genericParameters⟩

theorem genericJ4EvenIdeal_isHomogeneous :
    genericJ4EvenIdeal.IsHomogeneous (homogeneousSubmodule (Fin 6) PfaffianField) := by
  unfold genericJ4EvenIdeal
  apply Ideal.homogeneous_span
  rintro _ ⟨idx, rfl⟩
  exact ⟨10, familyJ4Even_isHomogeneous genericParameters idx⟩

/-- Generic smoothness of `C_L`: EVERY homogeneous polynomial of degree 77 over `PfaffianField`
lies in `genericCurveIdeal ⊔ genericJ4EvenIdeal`! -/
theorem genericCurve_smooth_deg77_mem (p : MvPolynomial (Fin 6) PfaffianField)
    (hp : p.IsHomogeneous 77) : p ∈ genericCurveIdeal ⊔ genericJ4EvenIdeal := by
  have : Nontrivial k109 := ⟨⟨0, 1, by decide⟩⟩
  let ev109 : MvPolynomial (Fin 42) ℤ →+* k109 := eval₂Hom (Int.castRingHom k109) tinySeed109
  have hdetZ : (macaulayModQMatrix 16 (by decide) (X 41 : MvPolynomial (Fin 42) ℤ)
      universalSmoothH).det ≠ 0 := by
    have hs41 : ev109 (X 41) = (2 : k109) := by
      simp only [ev109, MvPolynomial.eval₂Hom_X']; decide
    refine macaulayModQMatrix_det_ne_zero 16 (by decide) ev109 (X 41) universalSmoothH
      (fun ti ↦ (seedSmoothH_eval ti).1) (fun ti ↦ ?_)
    rw [hs41]
    exact (seedSmoothH_eval ti).2
  let toL : MvPolynomial (Fin 42) ℤ →+* PfaffianField :=
    (algebraMap PfaffianPoly PfaffianField).comp (MvPolynomial.map (Int.castRingHom ℂ))
  have htoL_inj : Function.Injective toL :=
    (IsFractionRing.injective PfaffianPoly PfaffianField).comp
      (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)
  let HL : Fin 5 → MvPolynomial (Fin 6) PfaffianField :=
    fun ti ↦ MvPolynomial.map toL (universalSmoothH ti)
  have hdetL : (macaulayModQMatrix 16 (by decide) (genericParameters 41) HL).det ≠ 0 := by
    have hm := map_macaulayModQMatrix 16 (by decide) toL (X 41) universalSmoothH
    have hs41 : toL (X 41) = genericParameters 41 := by
      simp [toL, genericParameters]
    rw [hs41] at hm
    rw [← hm]
    change (toL.mapMatrix (macaulayModQMatrix 16 (by decide) (X 41) universalSmoothH)).det ≠ 0
    rw [← RingHom.map_det]
    simpa only [map_zero] using htoL_inj.ne hdetZ
  have hHL_mem : ∀ ti : Fin 5, HL ti ∈ genericCurveIdeal ⊔ genericJ4EvenIdeal := by
    intro ti
    unfold HL universalSmoothH
    rw [map_sum]
    apply Ideal.sum_mem
    intro gi _
    rw [map_mul, map_familySmoothGen]
    have htoLX : (fun j : Fin 42 ↦ toL (X j)) = genericParameters := funext fun j ↦ by
      simp [toL, genericParameters]
    rw [htoLX]
    apply Ideal.mul_mem_left
    unfold familySmoothGen
    split_ifs with hlt
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨⟨gi.val, hlt⟩, rfl⟩))
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨gi.val - 5, by omega⟩, rfl⟩)
  have hq : qMap (genericParameters 41) ∈ genericCurveIdeal ⊔ genericJ4EvenIdeal :=
    Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  exact macaulayModQ_hom_mem_of_isUnit 16 (by decide) (genericParameters 41)
    (genericCurveIdeal ⊔ genericJ4EvenIdeal)
    (Ideal.IsHomogeneous.sup genericCurveIdeal_isHomogeneous genericJ4EvenIdeal_isHomogeneous)
    hq HL hHL_mem (isUnit_iff_ne_zero.mpr hdetL) p hp

end SeedSmoothnessCertificate

/-! ## Step 3C–3D: Euler–Cauchy–Binet Bridge, Smooth Charts, `Ω⁴_{C_L/K} = 0`, and `IsReduced` -/

section CurveSmoothCharts

open QcrPfaffianSeed QcrPfaffianFamily QcrSymbols HodgeComputer.CechDeRham
open scoped Matrix

/-- Euler's homogeneous function identity in six variables over any commutative ring. -/
theorem euler_identity {R : Type*} [CommRing R] {d : ℕ}
    (f : MvPolynomial (Fin 6) R) (hf : f.IsHomogeneous d) :
    ∑ u : Fin 6, X u * pderiv u f = C (d : R) * f := by
  have hmon : ∀ (e : Fin 6 →₀ ℕ) (c : R),
      ∑ u : Fin 6, (X u : MvPolynomial (Fin 6) R) * pderiv u (monomial e c) =
        C (e.degree : R) * monomial e c := by
    intro e c
    have hterm : ∀ u : Fin 6,
        (X u : MvPolynomial (Fin 6) R) * pderiv u (monomial e c) =
          C (e u : R) * monomial e c := by
      intro u
      rw [pderiv_monomial]
      cases hu : e u with
      | zero => simp
      | succ k =>
        rw [X, monomial_mul_monomial, one_mul, C_mul_monomial]
        have hsub : Finsupp.single u 1 + (e - Finsupp.single u 1) = e := by
          rw [add_comm]
          exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
        rw [hsub, mul_comm c]
    simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ← Nat.cast_sum, ← Finsupp.degree_eq_sum]
  conv_lhs => arg 2; ext u; rw [f.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [f.as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [hmon]
  have hdeg : e.degree = d :=
    (weight_one_eq_degree e).symm.trans (hf (MvPolynomial.mem_support_iff.mp he))
  rw [hdeg]

-- Preserve the original proof dictionary in the exported equation types.
section
set_option linter.auxLemma false in
attribute [local instance 2000] j4EvenRows._proof_1

/-- The three complementary Pfaffian indices for each of the seven pivot pairs `B7Pairs e`. -/
def pivotOther3 (e : Fin 7) : Fin 3 → Fin 5 :=
  match e with
  | ⟨0, _⟩ => ![2, 3, 4]
  | ⟨1, _⟩ => ![1, 3, 4]
  | ⟨2, _⟩ => ![1, 2, 4]
  | ⟨3, _⟩ => ![1, 2, 3]
  | ⟨4, _⟩ => ![0, 3, 4]
  | ⟨5, _⟩ => ![0, 2, 4]
  | ⟨6, _⟩ => ![0, 2, 3]

end

private theorem pivotOther3_injective (e : Fin 7) : Function.Injective (pivotOther3 e) := by
  intro a b h
  fin_cases e <;> fin_cases a <;> fin_cases b <;> simp_all [pivotOther3]

private theorem pivotOther3_ne_fst (e : Fin 7) (k : Fin 3) :
    pivotOther3 e k ≠ (B7Pairs e).1 := by
  fin_cases e <;> fin_cases k <;> decide

private theorem pivotOther3_ne_snd (e : Fin 7) (k : Fin 3) :
    pivotOther3 e k ≠ (B7Pairs e).2 := by
  fin_cases e <;> fin_cases k <;> decide

private theorem B7Pairs_ne (e : Fin 7) : (B7Pairs e).1 ≠ (B7Pairs e).2 := by
  fin_cases e <;> decide

theorem sum_fin5_pivot {M : Type*} [AddCommMonoid M] (e : Fin 7) (f : Fin 5 → M) :
    ∑ k : Fin 5, f k =
      f (B7Pairs e).1 + f (B7Pairs e).2 + ∑ m : Fin 3, f (pivotOther3 e m) := by
  match e with
  | ⟨0, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨1, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨2, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨3, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨4, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨5, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl
  | ⟨6, _⟩ => simp only [B7Pairs, pivotOther3, Fin.sum_univ_five, Fin.sum_univ_three]; dsimp; ac_rfl

/-- The pivot entry `B_{(B7Pairs e).1, (B7Pairs e).2}` over `PfaffianField`. -/
def pivotB (e : Fin 7) : MvPolynomial (Fin 6) PfaffianField :=
  familyB genericParameters (B7Pairs e).1 (B7Pairs e).2

-- Preserve the original proof dictionary in the exported equation types.
section
set_option linter.auxLemma false in
attribute [local instance 2000] familyJ4Block._proof_1

/-- The five defining equations of `C_L` on the chart `U_a ∩ D(B_e)`: the three complementary
Pfaffians, the quadric `Q`, and the affine normalization `projectionForms a - 1`. -/
def chartEqs (a : Fin 2) (e : Fin 7) : Fin 5 → MvPolynomial (Fin 6) PfaffianField
  | ⟨0, _⟩ => familyPf genericParameters (pivotOther3 e 0)
  | ⟨1, _⟩ => familyPf genericParameters (pivotOther3 e 1)
  | ⟨2, _⟩ => familyPf genericParameters (pivotOther3 e 2)
  | ⟨3, _⟩ => familyQ genericParameters
  | ⟨4, _⟩ => projectionForms a - 1

end

/-- The `5 × 6` Jacobian matrix of `chartEqs a e` evaluated in `curveAffineRing a`. -/
def chartJacMat (a : Fin 2) (e : Fin 7) : Matrix (Fin 5) (Fin 6) (curveAffineRing a) :=
  Matrix.of fun i u ↦ curveAffineQuotient a (pderiv u (chartEqs a e i))

/-- The `5 × 5` Jacobian minor dropping coordinate `v : Fin 6`, evaluated in `curveAffineRing a`. -/
def chartJacDet (a : Fin 2) (e : Fin 7) (v : Fin 6) : curveAffineRing a :=
  (Matrix.of fun i j : Fin 5 ↦ chartJacMat a e i (v.succAbove j)).det

theorem pivotOther3_complete (e : Fin 7) (k : Fin 5)
    (hk1 : k ≠ (B7Pairs e).1) (hk2 : k ≠ (B7Pairs e).2) :
    ∃ m : Fin 3, pivotOther3 e m = k := by
  fin_cases e <;> fin_cases k <;>
    first | exact absurd rfl hk1 | exact absurd rfl hk2 | decide

private theorem pf_deriv_pivot_elim (a : Fin 2) (e : Fin 7) (k : Fin 5) :
    ∃ coeff : Fin 3 → curveAffineRing a, ∀ u : Fin 6,
      curveAffineQuotient a (pivotB e) *
          curveAffineQuotient a (pderiv u (familyPf genericParameters k)) =
        ∑ m : Fin 3, coeff m *
          curveAffineQuotient a (pderiv u (familyPf genericParameters (pivotOther3 e m))) := by
  have hpf0 : ∀ l : Fin 5, curveAffineQuotient a (familyPf genericParameters l) = 0 := fun l ↦
    curveAffineQuotient_curve a (familyPf genericParameters l)
      (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩))
  have hsyz_deriv : ∀ (r : Fin 5) (u : Fin 6),
      ∑ l : Fin 5, curveAffineQuotient a (familyB genericParameters r l) *
          curveAffineQuotient a (pderiv u (familyPf genericParameters l)) = 0 := by
    intro r u
    have hsyz : ∑ l : Fin 5, familyB genericParameters r l * familyPf genericParameters l = 0 :=
      pf5_syzygy (familyB genericParameters) (familyB_diag genericParameters)
        (familyB_skew genericParameters) r
    have hd := congrArg (fun p ↦ curveAffineQuotient a (pderiv u p)) hsyz
    rw [map_zero, map_zero, map_sum, map_sum] at hd
    rw [← hd]
    apply Finset.sum_congr rfl
    intro l _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hpf0 l, zero_mul, add_zero]
  by_cases hkj : k = (B7Pairs e).2
  · subst hkj
    refine ⟨fun m ↦ -curveAffineQuotient a (familyB genericParameters (B7Pairs e).1 (pivotOther3 e m)),
      fun u ↦ ?_⟩
    have h1 := hsyz_deriv (B7Pairs e).1 u
    rw [sum_fin5_pivot e] at h1
    have hdiag : familyB genericParameters (B7Pairs e).1 (B7Pairs e).1 = 0 :=
      familyB_diag genericParameters (B7Pairs e).1
    rw [hdiag, map_zero, zero_mul, zero_add] at h1
    have h2 : curveAffineQuotient a (pivotB e) *
          curveAffineQuotient a (pderiv u (familyPf genericParameters (B7Pairs e).2)) =
        -(∑ m : Fin 3, curveAffineQuotient a (familyB genericParameters (B7Pairs e).1 (pivotOther3 e m)) *
          curveAffineQuotient a (pderiv u (familyPf genericParameters (pivotOther3 e m)))) :=
      eq_neg_of_add_eq_zero_left h1
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · by_cases hki : k = (B7Pairs e).1
    · subst hki
      refine ⟨fun m ↦ curveAffineQuotient a (familyB genericParameters (B7Pairs e).2 (pivotOther3 e m)),
        fun u ↦ ?_⟩
      have h1 := hsyz_deriv (B7Pairs e).2 u
      rw [sum_fin5_pivot e] at h1
      have hdiag : familyB genericParameters (B7Pairs e).2 (B7Pairs e).2 = 0 :=
        familyB_diag genericParameters (B7Pairs e).2
      have hskew : familyB genericParameters (B7Pairs e).2 (B7Pairs e).1 = -pivotB e :=
        familyB_skew genericParameters (B7Pairs e).1 (B7Pairs e).2
      rw [hdiag, hskew, map_neg, map_zero, zero_mul, add_zero] at h1
      exact eq_of_sub_eq_zero (by linear_combination -h1)
    · obtain ⟨m₀, hm₀⟩ := pivotOther3_complete e k hki hkj
      refine ⟨fun m ↦ if m = m₀ then curveAffineQuotient a (pivotB e) else 0, fun u ↦ ?_⟩
      rw [Finset.sum_eq_single m₀]
      · simp [hm₀]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ m₀) h

private theorem j4_mem_span_chartJacDet (a : Fin 2) (e : Fin 7) (idx : Fin 6) :
    (curveAffineQuotient a (pivotB e)) ^ 3 *
      curveAffineQuotient a (familyJ4Even genericParameters idx) ∈
        Ideal.span (Set.range (chartJacDet a e)) := by
  let r : Fin 2 := ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
  let c : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by decide)⟩
  let q := curveAffineQuotient a
  let B := q (pivotB e)
  -- Step 1: Express `diag(B,B,B,1) * J_even = Cmat * J_piv` over `curveAffineRing a`.
  have hc0 := pf_deriv_pivot_elim a e (j4EvenRows r 0)
  have hc1 := pf_deriv_pivot_elim a e (j4EvenRows r 1)
  have hc2 := pf_deriv_pivot_elim a e (j4EvenRows r 2)
  obtain ⟨c0, hc0⟩ := hc0
  obtain ⟨c1, hc1⟩ := hc1
  obtain ⟨c2, hc2⟩ := hc2
  let Jeven : Matrix (Fin 4) (Fin 4) (curveAffineRing a) :=
    Matrix.of fun i j ↦ q (pderiv (j4EvenCols c j) (familyJ4Block genericParameters r i))
  let Jpiv : Matrix (Fin 4) (Fin 4) (curveAffineRing a) :=
    Matrix.of fun i j ↦ chartJacMat a e (Fin.castSucc i) (j4EvenCols c j)
  let Cmat : Matrix (Fin 4) (Fin 4) (curveAffineRing a) :=
    ![![c0 0, c0 1, c0 2, 0],
      ![c1 0, c1 1, c1 2, 0],
      ![c2 0, c2 1, c2 2, 0],
      ![0, 0, 0, 1]]
  let Dmat : Matrix (Fin 4) (Fin 4) (curveAffineRing a) := Matrix.diagonal ![B, B, B, 1]
  have hmat : Dmat * Jeven = Cmat * Jpiv := by
    have hcs0 : Fin.castSucc (0 : Fin 4) = 0 := rfl
    have hcs1 : Fin.castSucc (1 : Fin 4) = 1 := rfl
    have hcs2 : Fin.castSucc (2 : Fin 4) = 2 := rfl
    have hcs3 : Fin.castSucc (3 : Fin 4) = 3 := rfl
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i
    · have h := hc0 (j4EvenCols c j)
      rw [Fin.sum_univ_three] at h
      simpa only [Dmat, Cmat, Jeven, Jpiv, chartJacMat, chartEqs, familyJ4Block,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hcs0, hcs1, hcs2, hcs3, Fin.isValue, Fin.reduceFinMk,
        zero_mul, mul_zero, add_zero, zero_add, ite_true, ite_false, B, q, Fin.reduceEq] using h
    · have h := hc1 (j4EvenCols c j)
      rw [Fin.sum_univ_three] at h
      simpa only [Dmat, Cmat, Jeven, Jpiv, chartJacMat, chartEqs, familyJ4Block,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hcs0, hcs1, hcs2, hcs3, Fin.isValue, Fin.reduceFinMk,
        zero_mul, mul_zero, add_zero, zero_add, ite_true, ite_false, B, q, Fin.reduceEq] using h
    · have h := hc2 (j4EvenCols c j)
      rw [Fin.sum_univ_three] at h
      simpa only [Dmat, Cmat, Jeven, Jpiv, chartJacMat, chartEqs, familyJ4Block,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hcs0, hcs1, hcs2, hcs3, Fin.isValue, Fin.reduceFinMk,
        zero_mul, mul_zero, add_zero, zero_add, ite_true, ite_false, B, q, Fin.reduceEq] using h
    · simp only [Dmat, Cmat, Jeven, Jpiv, chartJacMat, chartEqs, familyJ4Block,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hcs0, hcs1, hcs2, hcs3, Fin.isValue, Fin.reduceFinMk,
        zero_mul, one_mul, add_zero, zero_add, ite_true, ite_false, q, Fin.reduceEq]
  have hdet_mul := congrArg Matrix.det hmat
  have hDdet : Dmat.det = B ^ 3 := by
    rw [show Dmat = Matrix.diagonal ![B, B, B, 1] from rfl, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [mul_one, pow_succ, pow_succ, pow_one]
  have hJeven_det : Jeven.det = q (familyJ4Even genericParameters idx) := by
    have hmap : q.toRingHom.mapMatrix
        (Matrix.of fun i j : Fin 4 ↦
          pderiv (j4EvenCols c j) (familyJ4Block genericParameters r i)) = Jeven := rfl
    rw [← hmap, ← RingHom.map_det]
    rfl
  rw [Matrix.det_mul, Matrix.det_mul, hDdet, hJeven_det] at hdet_mul
  rw [hdet_mul]
  apply Ideal.mul_mem_left
  -- Step 2: Euler column identity shows `Jpiv.det ∈ Ideal.span (Set.range (chartJacDet a e))`.
  have heuler : ∀ i : Fin 5,
      ∑ u : Fin 6, q (X u) * chartJacMat a e i u = if i = 4 then 1 else 0 := by
    intro i
    have hsum : ∑ u : Fin 6, q (X u) * chartJacMat a e i u =
        q (∑ u : Fin 6, X u * pderiv u (chartEqs a e i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (map_mul q _ _).symm
    rw [hsum]
    match i with
    | ⟨0, _⟩ =>
      dsimp only [chartEqs, q]
      rw [euler_identity _ (familyPf_isHomogeneous genericParameters _), map_mul,
        curveAffineQuotient_curve a (familyPf genericParameters (pivotOther3 e 0))
          (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩)), mul_zero]
      rfl
    | ⟨1, _⟩ =>
      dsimp only [chartEqs, q]
      rw [euler_identity _ (familyPf_isHomogeneous genericParameters _), map_mul,
        curveAffineQuotient_curve a (familyPf genericParameters (pivotOther3 e 1))
          (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩)), mul_zero]
      rfl
    | ⟨2, _⟩ =>
      dsimp only [chartEqs, q]
      rw [euler_identity _ (familyPf_isHomogeneous genericParameters _), map_mul,
        curveAffineQuotient_curve a (familyPf genericParameters (pivotOther3 e 2))
          (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩)), mul_zero]
      rfl
    | ⟨3, _⟩ =>
      dsimp only [chartEqs, q]
      rw [euler_identity _ (familyQ_isHomogeneous genericParameters), map_mul,
        curveAffineQuotient_curve a _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))),
        mul_zero]
      rfl
    | ⟨4, _⟩ =>
      have hlin : (projectionForms a : MvPolynomial (Fin 6) PfaffianField).IsHomogeneous 1 := by
        fin_cases a
        · exact ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 2)).add (isHomogeneous_X _ 4)
        · exact ((isHomogeneous_X _ 1).add (isHomogeneous_X _ 3)).add (isHomogeneous_X _ 5)
      have hp : ∀ u : Fin 6, pderiv u (chartEqs a e ⟨4, by decide⟩) = pderiv u (projectionForms a) :=
        fun u ↦ by dsimp only [chartEqs]; rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
      simp_rw [hp]
      rw [euler_identity _ hlin, Nat.cast_one, map_one, one_mul, curveAffineQuotient_normalization a]
      rfl
  let M : Matrix (Fin 5) (Fin 5) (curveAffineRing a) :=
    Matrix.of fun i j ↦
      if h : j.val < 4 then chartJacMat a e i (j4EvenCols c ⟨j.val, h⟩)
      else if i = 4 then 1 else 0
  have hM_det : M.det = Jpiv.det := by
    rw [Matrix.det_succ_column M 4]
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · have hsign : (-1 : curveAffineRing a) ^ ((4 : Fin 5).val + (4 : Fin 5).val) = 1 := by
        norm_num
      have h44 : M 4 4 = 1 := by simp [M]
      have hsub : M.submatrix (Fin.succAbove 4) (Fin.succAbove 4) = Jpiv := by
        ext i j
        have h4 : (4 : Fin 5) = Fin.last 4 := rfl
        rw [Matrix.submatrix_apply, h4, Fin.succAbove_last]
        simp only [M, Jpiv, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
      rw [hsign, h44, hsub, one_mul, one_mul]
    · intro i _ hi
      have h4 : M i 4 = 0 := by simp [M, hi]
      rw [h4, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let colVec (u : Fin 6) : Fin 5 → curveAffineRing a := fun i ↦ chartJacMat a e i u
  let Mcols : Fin 5 → Fin 5 → curveAffineRing a := fun j ↦
    if h : j.val < 4 then colVec (j4EvenCols c ⟨j.val, h⟩)
    else ∑ u : Fin 6, q (X u) • colVec u
  have hMT : Mᵀ = Matrix.of Mcols := by
    ext j i
    by_cases h : j.val < 4
    · simp [M, Mcols, colVec, h]
    · simp only [Matrix.transpose_apply, M, Mcols, colVec, h, ↓reduceDIte, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (heuler i).symm
  have hJpiv_sum : Jpiv.det =
      ∑ u : Fin 6, q (X u) *
        (Matrix.of fun (j : Fin 5) (i : Fin 5) ↦
          chartJacMat a e i (if h : j.val < 4 then j4EvenCols c ⟨j.val, h⟩ else u)).det := by
    rw [← hM_det, ← Matrix.det_transpose, hMT]
    have hupd : Matrix.of Mcols =
        Matrix.updateRow (Matrix.of Mcols) 4 (∑ u : Fin 6, q (X u) • colVec u) := by
      ext j i
      by_cases hj : j = 4
      · subst hj; simp [Mcols]
      · simp [hj]
    have hsum_row : ∀ s : Finset (Fin 6),
        (Matrix.updateRow (Matrix.of Mcols) 4 (∑ u ∈ s, q (X u) • colVec u)).det =
          ∑ u ∈ s, q (X u) * (Matrix.updateRow (Matrix.of Mcols) 4 (colVec u)).det := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero 4 (fun i ↦ by simp)
      | insert u s hu ih =>
        rw [Finset.sum_insert hu, Finset.sum_insert hu, Matrix.det_updateRow_add,
          Matrix.det_updateRow_smul, ih]
    rw [hupd, hsum_row Finset.univ]
    apply Finset.sum_congr rfl
    intro u _
    congr 2
    ext j i
    by_cases hj : j = 4
    · subst hj; simp [colVec]
    · have hlt : j.val < 4 := by omega
      simp [hj, hlt, Mcols, colVec]
  rw [hJpiv_sum]
  apply Ideal.sum_mem
  intro u _
  apply Ideal.mul_mem_left
  let cols : Fin 5 → Fin 6 := fun j ↦ if h : j.val < 4 then j4EvenCols c ⟨j.val, h⟩ else u
  change (Matrix.of fun (j : Fin 5) (i : Fin 5) ↦ chartJacMat a e i (cols j)).det ∈
    Ideal.span (Set.range (chartJacDet a e))
  by_cases hinj : Function.Injective cols
  · have hcompl : ∃ v : Fin 6, ∀ j : Fin 5, cols j ≠ v := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective cols := fun v ↦ hall v
      have hcard := Fintype.card_le_of_surjective cols hsurj
      simp at hcard
    obtain ⟨v, hv⟩ := hcompl
    have hex : ∀ j : Fin 5, ∃ k : Fin 5, v.succAbove k = cols j := fun j ↦
      Fin.exists_succAbove_eq (hv j)
    choose σ hσ using hex
    have hσ_inj : Function.Injective σ := fun j₁ j₂ h ↦ by
      apply hinj
      rw [← hσ j₁, ← hσ j₂, h]
    let eσ : Equiv.Perm (Fin 5) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hmat_perm : (Matrix.of fun (j : Fin 5) (i : Fin 5) ↦ chartJacMat a e i (cols j)) =
        (Matrix.of fun (k : Fin 5) (i : Fin 5) ↦ chartJacMat a e i (v.succAbove k)).submatrix eσ id := by
      ext j i
      simp [eσ, hσ]
    rw [hmat_perm, Matrix.det_permute, ← Matrix.det_transpose]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨j₁, j₂, heq, hne⟩ := hinj
    have hzero : (Matrix.of fun (j : Fin 5) (i : Fin 5) ↦ chartJacMat a e i (cols j)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun i ↦ by simp [heq])
    rw [hzero]
    exact Ideal.zero_mem _

/-- Opaque wrapper around `curveAffineRing a` carrying a single canonical `CommRing` instance,
eliminating the `Ideal.Quotient.semiring` vs `CommRing.toCommSemiring` diamond in localizations
and ideal operations. -/
def CurveAffineBase (a : Fin 2) : Type := curveAffineRing a

instance (a : Fin 2) : CommRing (CurveAffineBase a) :=
  inferInstanceAs (CommRing (curveAffineRing a))

def commRingIdEquiv {R : Type*} [CommRing R] : R ≃+* R := RingEquiv.refl R

def curveAffineToBase (a : Fin 2) : curveAffineRing a ≃+* CurveAffineBase a :=
  commRingIdEquiv (R := curveAffineRing a)

def curveAffineBaseQuot (a : Fin 2) :
    MvPolynomial (Fin 6) PfaffianField →+* CurveAffineBase a where
  toFun p := curveAffineToBase a (curveAffineQuotient a p)
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' _ _ := by rw [map_add, map_add]

def curveAffineBasePfaffian (a : Fin 2) :
    PfaffianField →+* CurveAffineBase a where
  toFun r := curveAffineToBase a (algebraMap PfaffianField (curveAffineRing a) r)
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' _ _ := by rw [map_add, map_add]

/-- The principal localization element `B_e * J_{a,e,v}` on the `a`-th affine chart of `C_L`. -/
def chartElem (a : Fin 2) (e : Fin 7) (v : Fin 6) : curveAffineRing a :=
  curveAffineQuotient a (pivotB e) * chartJacDet a e v

def chartElemBase (a : Fin 2) (e : Fin 7) (v : Fin 6) : CurveAffineBase a :=
  curveAffineToBase a (chartElem a e v)

theorem chartElemBase_span_eq_top (a : Fin 2) :
    Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElemBase a ev.1 ev.2) = ⊤ := by
  let q := curveAffineBaseQuot a
  have hqnorm : q (projectionForms a) = 1 := by
    change curveAffineToBase a (curveAffineQuotient a (projectionForms a)) = 1
    rw [curveAffineQuotient_normalization a, map_one]
  have hlin : (projectionForms a : MvPolynomial (Fin 6) PfaffianField).IsHomogeneous 1 := by
    fin_cases a
    · exact ((isHomogeneous_X _ 0).add (isHomogeneous_X _ 2)).add (isHomogeneous_X _ 4)
    · exact ((isHomogeneous_X _ 1).add (isHomogeneous_X _ 3)).add (isHomogeneous_X _ 5)
  have h77 : (projectionForms a ^ 77) ∈ genericCurveIdeal ⊔ genericJ4EvenIdeal :=
    genericCurve_smooth_deg77_mem _ (by simpa only [one_mul, mul_one] using hlin.pow 77)
  have hJ4_top : Ideal.span (Set.range fun idx : Fin 6 ↦
      q (familyJ4Even genericParameters idx)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : q (projectionForms a ^ 77) = 1 := by
      rw [map_pow, hqnorm, one_pow]
    rw [← h1]
    rcases Submodule.mem_sup.mp h77 with ⟨x, hx, y, hy, hxy⟩
    have hxq : q x = 0 := by
      change curveAffineToBase a (curveAffineQuotient a x) = 0
      rw [curveAffineQuotient_curve a x hx, map_zero]
    rw [← hxy, map_add, hxq, zero_add]
    have hmap := Ideal.mem_map_of_mem q hy
    rw [genericJ4EvenIdeal, Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hB_top : Ideal.span (Set.range fun e : Fin 7 ↦ q (pivotB e)) = ⊤ := by
    unfold pivotB
    exact genericB7_span_eq_top_of_map_eq_one q a hqnorm
  have hB4_top : Ideal.span (Set.range fun e : Fin 7 ↦ (q (pivotB e)) ^ 4) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrad : Ideal.span (Set.range fun e : Fin 7 ↦ q (pivotB e)) ≤
        (Ideal.span (Set.range fun e : Fin 7 ↦ (q (pivotB e)) ^ 4)).radical := by
      rw [Ideal.span_le]
      rintro _ ⟨e, rfl⟩
      exact ⟨4, Ideal.subset_span ⟨e, rfl⟩⟩
    rw [hB_top, top_le_iff] at hrad
    have h1 : (1 : CurveAffineBase a) ∈
        (Ideal.span (Set.range fun e : Fin 7 ↦ (q (pivotB e)) ^ 4)).radical := by
      rw [hrad]; trivial
    rcases h1 with ⟨n, hn⟩
    simpa only [one_pow] using hn
  rw [Ideal.eq_top_iff_one] at hB4_top hJ4_top ⊢
  have hprod : Ideal.span (Set.range fun e : Fin 7 ↦ (q (pivotB e)) ^ 4) *
      Ideal.span (Set.range fun idx : Fin 6 ↦ q (familyJ4Even genericParameters idx)) ≤
      Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElemBase a ev.1 ev.2) := by
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨idx, rfl⟩, rfl⟩
    have hmem := j4_mem_span_chartJacDet a e idx
    have hmem' : (q (pivotB e)) ^ 3 * q (familyJ4Even genericParameters idx) ∈
        Ideal.span (Set.range fun v : Fin 6 ↦ curveAffineToBase a (chartJacDet a e v)) := by
      have hm := Ideal.mem_map_of_mem (curveAffineToBase a).toRingHom hmem
      rw [Ideal.map_span, ← Set.range_comp] at hm
      change (curveAffineToBase a (curveAffineQuotient a (pivotB e))) ^ 3 *
        curveAffineToBase a (curveAffineQuotient a (familyJ4Even genericParameters idx)) ∈ _
      simpa only [Function.comp_def, map_mul, map_pow, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom] using hm
    have hmul_all : ∀ z ∈ Ideal.span (Set.range fun v : Fin 6 ↦
          curveAffineToBase a (chartJacDet a e v)),
        q (pivotB e) * z ∈
          Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElemBase a ev.1 ev.2) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨v, rfl⟩
        exact Ideal.subset_span ⟨(e, v), by
          change curveAffineToBase a (curveAffineQuotient a (pivotB e)) *
            curveAffineToBase a (chartJacDet a e v) = chartElemBase a e v
          rw [← map_mul]; rfl⟩
      | zero => rw [mul_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
      | smul r x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    have hmul := hmul_all _ hmem'
    have hpow : (q (pivotB e)) ^ 4 * q (familyJ4Even genericParameters idx) =
        q (pivotB e) * ((q (pivotB e)) ^ 3 * q (familyJ4Even genericParameters idx)) := by
      rw [← mul_assoc, ← pow_succ']
    dsimp only
    rw [hpow]
    exact hmul
  exact hprod (by simpa only [one_mul] using Ideal.mul_mem_mul hB4_top hJ4_top)

/-- The 42 principal smooth opens `D(B_e * J_{a,e,v})` cover the `a`-th affine chart of `C_L`. -/
theorem chartElem_span_eq_top (a : Fin 2) :
    Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElem a ev.1 ev.2) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : CurveAffineBase a) ∈
      Ideal.span (Set.range fun ev : Fin 7 × Fin 6 ↦ chartElemBase a ev.1 ev.2) := by
    rw [chartElemBase_span_eq_top a]; trivial
  have hmap := Ideal.mem_map_of_mem (curveAffineToBase a).symm.toRingHom h1
  rw [map_one, Ideal.map_span, ← Set.range_comp] at hmap
  simpa only [Function.comp_def, chartElemBase, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] using hmap

/-- The smooth affine chart ring `curveAffineRing a [1 / (B_e * J_{a,e,v})]`. -/
def CurveSmoothChartRing (a : Fin 2) (e : Fin 7) (v : Fin 6) : Type :=
  Localization.Away (chartElemBase a e v)

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) : CommRing (CurveSmoothChartRing a e v) :=
  inferInstanceAs (CommRing (Localization.Away (chartElemBase a e v)))

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra (CurveAffineBase a) (CurveSmoothChartRing a e v) :=
  inferInstanceAs (Algebra (CurveAffineBase a) (Localization.Away (chartElemBase a e v)))

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsLocalization.Away (chartElemBase a e v) (CurveSmoothChartRing a e v) :=
  inferInstanceAs (IsLocalization.Away (chartElemBase a e v)
    (Localization.Away (chartElemBase a e v)))

/-- Canonical `L`-algebra map from `MvPolynomial (Fin 6) PfaffianField` to `CurveSmoothChartRing a e v`. -/
def curveSmoothPolyMap (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    MvPolynomial (Fin 6) PfaffianField →+* CurveSmoothChartRing a e v :=
  (algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)).comp
    (curveAffineBaseQuot a)

instance curveSmoothChartPfaffianAlgebra (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra PfaffianField (CurveSmoothChartRing a e v) :=
  ((algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)).comp
    (curveAffineBasePfaffian a)).toAlgebra

instance curveSmoothChartGenericAlgebra (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra GenericField (CurveSmoothChartRing a e v) :=
  ((algebraMap PfaffianField (CurveSmoothChartRing a e v)).comp
    (algebraMap GenericField PfaffianField)).toAlgebra

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsScalarTower GenericField PfaffianField (CurveSmoothChartRing a e v) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The parameter-line map `L[t] = CurveParameterPolynomial →+* CurveSmoothChartRing a e v`
sending `t = X 0` to the free coordinate `X v`. -/
def curveSmoothParamMap (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    CurveParameterPolynomial →+* CurveSmoothChartRing a e v :=
  MvPolynomial.eval₂Hom (algebraMap PfaffianField (CurveSmoothChartRing a e v))
    (fun _ : Fin 1 ↦ curveSmoothPolyMap a e v (X v))

instance curveSmoothParamAlgebra (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra CurveParameterPolynomial (CurveSmoothChartRing a e v) :=
  (curveSmoothParamMap a e v).toAlgebra

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsScalarTower PfaffianField CurveParameterPolynomial (CurveSmoothChartRing a e v) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap PfaffianField (CurveSmoothChartRing a e v) r =
      curveSmoothParamMap a e v (C r)
    simp [curveSmoothParamMap]

instance (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    IsScalarTower GenericField CurveParameterPolynomial (CurveSmoothChartRing a e v) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap PfaffianField (CurveSmoothChartRing a e v)
        (algebraMap GenericField PfaffianField r) =
      curveSmoothParamMap a e v (C (algebraMap GenericField PfaffianField r))
    simp [curveSmoothParamMap]

/-- Separating variable `v : Fin 6` into the base polynomial ring `CurveParameterPolynomial`
and the remaining five coordinates into `Fin 5`. -/
def splitVarTo (v : Fin 6) :
    MvPolynomial (Fin 6) PfaffianField →ₐ[PfaffianField]
      MvPolynomial (Fin 5) CurveParameterPolynomial :=
  aeval fun u : Fin 6 ↦
    if h : u = v then C (X 0)
    else X (Fin.exists_succAbove_eq h).choose

def splitVarInv (v : Fin 6) :
    MvPolynomial (Fin 5) CurveParameterPolynomial →ₐ[PfaffianField]
      MvPolynomial (Fin 6) PfaffianField where
  toRingHom :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (C : PfaffianField →+* MvPolynomial (Fin 6) PfaffianField)
        (fun _ : Fin 1 ↦ X v))
      (fun j : Fin 5 ↦ X (v.succAbove j))
  commutes' r := by
    change MvPolynomial.eval₂Hom _ _ (C (C r)) = C r
    simp

theorem splitVarTo_X_self (v : Fin 6) :
    splitVarTo v (X v) = C (X 0) := by
  simp [splitVarTo]

theorem splitVarTo_X_succAbove (v : Fin 6) (j : Fin 5) :
    splitVarTo v (X (v.succAbove j)) = X j := by
  have hne : v.succAbove j ≠ v := Fin.succAbove_ne v j
  simp only [splitVarTo, aeval_X, hne, ↓reduceDIte]
  congr 1
  exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec

theorem splitVarInv_C_X0 (v : Fin 6) :
    splitVarInv v (C (X 0)) = X v := by
  simp [splitVarInv]

theorem splitVarInv_X (v : Fin 6) (j : Fin 5) :
    splitVarInv v (X j) = X (v.succAbove j) := by
  simp [splitVarInv]

theorem splitVarTo_C (v : Fin 6) (r : PfaffianField) :
    splitVarTo v (C r) = C (C r) := by
  simp [splitVarTo]

theorem splitVarInv_CC (v : Fin 6) (r : PfaffianField) :
    splitVarInv v (C (C r)) = C r := by
  simp [splitVarInv]

theorem splitVarTo_comp_inv (v : Fin 6) (p : MvPolynomial (Fin 5) CurveParameterPolynomial) :
    splitVarTo v (splitVarInv v p) = p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    induction q using MvPolynomial.induction_on with
    | C r => rw [splitVarInv_CC, splitVarTo_C]
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X q i hq =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [map_mul, map_mul, map_mul, hq, splitVarInv_C_X0, splitVarTo_X_self]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, splitVarInv_X, splitVarTo_X_succAbove]

theorem splitVarInv_comp_to (v : Fin 6) (p : MvPolynomial (Fin 6) PfaffianField) :
    splitVarInv v (splitVarTo v p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [splitVarTo_C, splitVarInv_CC]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp]
    by_cases hu : u = v
    · subst u; rw [splitVarTo_X_self, splitVarInv_C_X0]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
      rw [splitVarTo_X_succAbove, splitVarInv_X]

theorem pderiv_splitVarTo (v : Fin 6) (j : Fin 5) (p : MvPolynomial (Fin 6) PfaffianField) :
    pderiv j (splitVarTo v p) = splitVarTo v (pderiv (v.succAbove j) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [splitVarTo_C, pderiv_C, pderiv_C, map_zero]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X p u hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    by_cases hu : u = v
    · subst u
      rw [splitVarTo_X_self, pderiv_C, pderiv_X, Pi.single_eq_of_ne (Fin.succAbove_ne v j).symm,
        map_zero, mul_zero]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hu
      rw [splitVarTo_X_succAbove, pderiv_X, pderiv_X]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : v.succAbove k ≠ v.succAbove j := (Fin.succAbove_right_injective).ne hkj
        simp [hkj, hne]

abbrev SplitQuotOf {R : Type*} [CommRing R] (v : Fin 5 → MvPolynomial (Fin 5) R) :=
  MvPolynomial (Fin 5) R ⧸ Ideal.span (Set.range v)

/-- The five-variable, five-relation quotient ring over `CurveParameterPolynomial` associated
to chart `(a, e, v)`. -/
abbrev ChartSplitQuot (a : Fin 2) (e : Fin 7) (v : Fin 6) :=
  SplitQuotOf (R := CurveParameterPolynomial) (fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i))

/-- The naive 5-generator, 5-relation pre-submersive presentation of `ChartSplitQuot a e v`
over `CurveParameterPolynomial`. -/
def chartSplitPrePres (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    Algebra.PreSubmersivePresentation CurveParameterPolynomial (ChartSplitQuot a e v)
      (Fin 5) (Fin 5) :=
  Algebra.PreSubmersivePresentation.naive
    (R := CurveParameterPolynomial)
    (v := fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i))
    id Function.injective_id

/-- The element `B_e * J_{a,e,v}` lifted to `ChartSplitQuot a e v`. -/
def chartSplitLocElem (a : Fin 2) (e : Fin 7) (v : Fin 6) : ChartSplitQuot a e v :=
  Ideal.Quotient.mk _ (splitVarTo v (pivotB e)) * (chartSplitPrePres a e v).jacobian

/-- The canonical `CurveParameterPolynomial`-algebra map from `ChartSplitQuot a e v` to
`CurveSmoothChartRing a e v`. -/
def chartSplitToSmooth (a : Fin 2) (e : Fin 7) (v : Fin 6) :
    ChartSplitQuot a e v →ₐ[CurveParameterPolynomial] CurveSmoothChartRing a e v :=
  Ideal.Quotient.liftₐ
    (Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i)))
    ({ toRingHom := (curveSmoothPolyMap a e v).comp (splitVarInv v).toRingHom
       commutes' := fun q ↦ by
         change curveSmoothPolyMap a e v (splitVarInv v (C q)) = curveSmoothParamMap a e v q
         induction q using MvPolynomial.induction_on with
         | C r =>
           rw [splitVarInv_CC, curveSmoothParamMap, MvPolynomial.eval₂Hom_C]
           change algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
               (curveAffineToBase a (curveAffineQuotient a (C r))) =
             algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
               (curveAffineToBase a (algebraMap PfaffianField (curveAffineRing a) r))
           rw [← MvPolynomial.algebraMap_eq, (curveAffineQuotient a).commutes r]
         | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
         | mul_X q i hq =>
           have hi : i = 0 := Subsingleton.elim i 0
           subst hi
           rw [map_mul, map_mul, map_mul, map_mul, hq, splitVarInv_C_X0]
           simp [curveSmoothParamMap] } :
      MvPolynomial (Fin 5) CurveParameterPolynomial →ₐ[CurveParameterPolynomial]
        CurveSmoothChartRing a e v)
    (by
      intro p hp
      have hsub : Ideal.span (Set.range fun i : Fin 5 ↦ splitVarTo v (chartEqs a e i)) ≤
          RingHom.ker ((curveSmoothPolyMap a e v).comp (splitVarInv v).toRingHom) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change curveSmoothPolyMap a e v (splitVarInv v (splitVarTo v (chartEqs a e i))) = 0
        rw [splitVarInv_comp_to]
        have hzero : curveAffineBaseQuot a (chartEqs a e i) = 0 := by
          change curveAffineToBase a (curveAffineQuotient a (chartEqs a e i)) = 0
          have hz : curveAffineQuotient a (chartEqs a e i) = 0 := by
            fin_cases i
            · exact curveAffineQuotient_curve a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
            · exact curveAffineQuotient_curve a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
            · exact curveAffineQuotient_curve a _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩))
            · exact curveAffineQuotient_curve a _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
            · change curveAffineQuotient a (projectionForms a - 1) = 0
              rw [map_sub, map_one, curveAffineQuotient_normalization a, sub_self]
          rw [hz, map_zero]
        change algebraMap (CurveAffineBase a) (CurveSmoothChartRing a e v)
          (curveAffineBaseQuot a (chartEqs a e i)) = 0
        rw [hzero, map_zero]
      exact hsub hp)

end CurveSmoothCharts

end QcrCurveSmooth
