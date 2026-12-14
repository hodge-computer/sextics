import Proposal.GeometricCanonicalCoordinateCoefficients
import Proposal.GeometricGradedLocalizationDegree
import Proposal.GeometricGradedCechDescent

/-!
# Degree-three projection in the canonical frame

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Recovering actual canonical sections from their coordinate coefficients

On each nonempty coordinate intersection of the literal surface, the local
frame identifies canonical two-forms with scalar sections. The signed
coordinate cube is a unit on that intersection. Hence the coefficient
determines the form, and every signed cube times a degree-zero homogeneous
fraction comes from a form.
-/

noncomputable section

namespace CycleQ2LiteralCanonicalCoefficientRange

open Opposite AlgebraicGeometry
open CycleQ2GeometricSurfaceCoordinates CycleQ2GeometricCartierNormalLift
  CycleQ2GeometricSeedNormalIdeals CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2SurfaceSectionCoefficients
  CycleQ2SurfaceCoordinateFrames CycleQ2SurfaceCoordinateCubicFrames
  CycleQ2CanonicalCoordinateCoefficients

/-- The coordinate cube, the local frame, and the homogeneous inclusion
are all cancellable on this intersection. -/
theorem canonicalCoefficientOn_injective (s : Finset (Fin 3)) (hs : s.Nonempty) :
    Function.Injective (canonicalCoefficientOn s hs) := by
  let i := hs.choose
  have hi : i ∈ s := hs.choose_spec
  let e := (coordinateExteriorFrame i).app (coordinateIntersection 57 1 s)
    (intersection_le_chart 57 1 i hi)
  let k := (orientation i : CoordinateLocal 57 1 s) *
    algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3)
  have ho : IsUnit (orientation i : CoordinateLocal 57 1 s) :=
    isUnit_iff_exists_inv.mpr ⟨_, orientation_local_mul_self s i⟩
  have hk : IsUnit k := by
    dsimp only [k]
    rw [map_pow]
    exact ho.mul ((coordinateElement_isUnit 57 1 i hi).pow 3)
  intro ω η h
  change k * sectionCoefficient 57 1 s hs (e ω) = k * sectionCoefficient 57 1 s hs (e η) at h
  apply e.injective
  apply (coordinateSections 57 1 s hs).symm.injective
  apply HomogeneousLocalization.val_injective
  exact hk.mul_left_cancel h

theorem canonicalCoefficientAt_injective (s : Finset (Fin 3)) (hs : s.Nonempty)
    (O : CycleQ2CanonicalCoordinateCoefficients.Surface.Opens)
    (hO : O = coordinateIntersection 57 1 s) :
    Function.Injective (canonicalCoefficientAt s hs O hO) := by
  subst O
  exact canonicalCoefficientOn_injective s hs

/-- Apply the inverse chart frame to the actual scalar section of the
specified homogeneous fraction. -/
theorem exists_canonicalCoefficientOn_eq (s : Finset (Fin 3)) (hs : s.Nonempty)
    (i : Fin 3) (hi : i ∈ s) (q : HomogeneousCoordinateLocal 57 1 s) :
    ∃ ω, canonicalCoefficientOn s hs ω =
      (orientation i : CoordinateLocal 57 1 s) *
      algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3) *
      q.val := by
  let e := (coordinateExteriorFrame i).app (coordinateIntersection 57 1 s)
    (intersection_le_chart 57 1 i hi)
  refine ⟨e.symm (coordinateSections 57 1 s hs q), ?_⟩
  rw [canonicalCoefficientOn_eq s hs i hi]
  change _ * _ * sectionCoefficient 57 1 s hs (e (e.symm (coordinateSections 57 1 s hs q))) = _
  rw [LinearEquiv.apply_symm_apply, sectionCoefficient_sections]

end CycleQ2LiteralCanonicalCoefficientRange

end

/-!
## Degree-three projection on the literal coordinate localizations

Projecting the numerator of a fraction of pole order `n` onto its component of
degree `t + n*d` extracts its degree-`t` component. On the actual coordinate
cover this gives an additive projection that commutes with restriction and
fixes the signed cubic coefficient of every canonical form.
-/

noncomputable section

namespace CycleQ2LiteralCanonicalDegreeProjection

open CycleQ2GradedLocalizationProjection

open CategoryTheory Opposite CycleQ2GeometricSurfaceCoordinates CycleQ2CartierSurfaceGrading
  CycleQ2GeometricCartierNormalLift CycleQ2ProjectiveCoordinateCohomology
  CycleQ2CanonicalCoordinateCoefficients CycleQ2SurfaceSectionCoefficients
  CycleQ2SurfaceCoordinateFrames CycleQ2SurfaceCoordinateCubicFrames

/-- Degree three in the actual coordinate localization. -/
def degreeThree (s : Finset (Fin 3)) (_hs : s.Nonempty) :
    CoordinateLocal 57 1 s →+ CoordinateLocal 57 1 s :=
  degreePlus (surfaceGrade 57 1) (coordinateProduct_mem_grade 57 1 s) 3

theorem degreeThree_restrict {s t : Finset (Fin 3)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s ⊆ t) (p : CoordinateLocal 57 1 s) :
    degreeThree t ht (coordinateRestriction 57 1 hst p) =
      coordinateRestriction 57 1 hst (degreeThree s hs p) :=
  degreePlus_restrict _ _ 3 (coordinateProduct_mem_grade 57 1 (t \ s)) _
    (coordinateProduct_factor 57 1 hst)
    (by rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hst]) _ p

theorem degreeThree_canonicalCoefficientOn (s : Finset (Fin 3)) (hs : s.Nonempty)
    (ω : CycleQ2CanonicalCoordinateCoefficients.CanonicalForms.val.obj
      (op (coordinateIntersection 57 1 s))) :
    degreeThree s hs (canonicalCoefficientOn s hs ω) = canonicalCoefficientOn s hs ω := by
  let i := hs.choose
  let hi : i ∈ s := hs.choose_spec
  let q := (coordinateSections 57 1 s hs).symm
    ((coordinateExteriorFrame i).app _ (intersection_le_chart 57 1 i hi) ω)
  let x := algebraMap (CycleQ2GeometricSeedNormalIdeals.SurfaceRing 57 1)
    (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3)
  have hf : degreeThree s hs (x * q.val) = x * q.val :=
    degreePlus_mul_homogeneous_val _ _ _ (by
      simpa using SetLike.pow_mem_graded 3 (coordinateElement_mem_grade 57 1 i)) q
  change degreeThree s hs ((orientation i : _) * x * q.val) = _
  change _ = (orientation i : _) * x * q.val
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, hf]

end CycleQ2LiteralCanonicalDegreeProjection

end

/-!
## Homogeneous cubic fractions in a canonical frame

After clearing three additional powers of the coordinate denominator,
every weight-three fraction factors as the cube of a chart coordinate
times a genuine degree-zero fraction.
-/

noncomputable section

namespace CycleQ2LiteralCanonicalDegreeProjection

open CategoryTheory Opposite CycleQ2CanonicalCoordinateCoefficients CycleQ2SurfaceCoordinateCubicFrames
open CycleQ2CartierSurfaceGrading CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricSurfaceCoordinates CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2GradedLocalizationProjection

theorem coordinateFraction_eq_cube_mul (s : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ s)
    (n : ℕ) (a : SurfaceRing 57 1) (ha : a ∈ surfaceGrade 57 1 (3 + n * s.card)) :
    ∃ q : HomogeneousCoordinateLocal 57 1 s,
      fraction (coordinateProduct 57 1 s) n a =
        algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3) *
          q.val := by
  let g := coordinateProduct 57 1 (s.erase i)
  let f := coordinateProduct 57 1 s
  let x := coordinateElement 57 1 i
  have hf : f = x * g :=
    (Finset.mul_prod_erase s (coordinateElement 57 1) hi).symm
  have hg : g ^ 3 ∈ surfaceGrade 57 1 (3 * (s.erase i).card) := by
    simpa [g, nsmul_eq_mul] using SetLike.pow_mem_graded 3 (coordinateProduct_mem_grade 57 1 (s.erase i))
  have hcard : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi
  have hd : 3 + n * s.card + 3 * (s.erase i).card = (n + 3) * s.card := by
    rw [Nat.add_mul]
    omega
  let q := HomogeneousLocalization.Away.mk (surfaceGrade 57 1) (coordinateProduct_mem_grade 57 1 s)
    (n + 3) (a * g^3) (hd ▸ SetLike.mul_mem_graded ha hg)
  refine ⟨q, ?_⟩
  dsimp only [q]
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mul_mk'_eq_mk'_of_mul]
  apply IsLocalization.eq.mpr
  refine ⟨1, ?_⟩
  change (1 : SurfaceRing 57 1) * (f ^ (n + 3) * a) = 1 * (f^n * (x^3 * (a * g^3)))
  rw [pow_add, hf]
  ring

/-- Every projected cubic coefficient is the coefficient of an actual canonical section. -/
theorem degreeThree_mem_range (s : Finset (Fin 3)) (hs : s.Nonempty) (p : CoordinateLocal 57 1 s) :
    degreeThree s hs p ∈ (canonicalCoefficientOn s hs).range := by
  obtain ⟨n, b, rfl⟩ := exists_fraction (coordinateProduct 57 1 s) p
  unfold degreeThree
  rw [degreePlus_fraction]
  let a := GradedRing.proj (surfaceGrade 57 1) (3 + n * s.card) b
  have ha : a ∈ surfaceGrade 57 1 (3 + n * s.card) :=
    (DirectSum.decompose (surfaceGrade 57 1) b (3 + n * s.card)).property
  let i := hs.choose
  have hi : i ∈ s := hs.choose_spec
  obtain ⟨q, hq⟩ := coordinateFraction_eq_cube_mul s i hi n a ha
  obtain ⟨ω, hω⟩ := CycleQ2LiteralCanonicalCoefficientRange.exists_canonicalCoefficientOn_eq
    s hs i hi ((orientation i : HomogeneousCoordinateLocal 57 1 s) * q)
  refine ⟨ω, hω.trans ?_⟩
  change _ = fraction (coordinateProduct 57 1 s) n a
  rw [hq, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_intCast]
  calc
    _ = ((orientation i : CoordinateLocal 57 1 s) * (orientation i : CoordinateLocal 57 1 s)) *
          (algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 s) ((coordinateElement 57 1 i)^3) * q.val) := by
      ring
    _ = _ := by rw [orientation_local_mul_self, one_mul]

end CycleQ2LiteralCanonicalDegreeProjection

end
