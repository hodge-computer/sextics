import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The original homogeneous-quotient grading

Exact generic declarations extracted from pinned aa6b96f sources.
Original public names and mathematical definitions are retained.
Extraction provenance is recorded in continuation-evidence/foundations.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GeometricProjectiveCurve
open scoped DirectSum
namespace HomogeneousQuotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜]

/-- The degree `n` part consists of images of homogeneous elements of
degree `n`.  This definition does not yet assert the direct-sum property. -/
def grade (I : Ideal A) (n : ℕ) : Submodule R (A ⧸ I) :=
  (𝒜 n).map (Ideal.Quotient.mkₐ R I).toLinearMap

theorem mem_grade (I : Ideal A) (n : ℕ) (q : A ⧸ I) :
    q ∈ grade 𝒜 I n ↔
      ∃ p : A, p ∈ 𝒜 n ∧ Ideal.Quotient.mk I p = q := Iff.rfl

def gradeMap (I : Ideal A) (n : ℕ) :
    𝒜 n →ₗ[R] grade 𝒜 I n where
  toFun p := ⟨Ideal.Quotient.mk I p, ⟨p, p.property, rfl⟩⟩
  map_add' p q := Subtype.ext (map_add (Ideal.Quotient.mk I) (p : A) (q : A))
  map_smul' c p := Subtype.ext ((Ideal.Quotient.mkₐ R I).toLinearMap.map_smul c (p : A))

instance grade_gradedMonoid (I : Ideal A) :
    SetLike.GradedMonoid (grade 𝒜 I) where
  one_mem := ⟨1, SetLike.one_mem_graded 𝒜, map_one (Ideal.Quotient.mk I)⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    exact ⟨p * q, SetLike.mul_mem_graded hp hq, map_mul (Ideal.Quotient.mk I) p q⟩

/-- Decompose an element and then pass every homogeneous component to
the quotient. -/
def toQuotientGrades (I : Ideal A) :
    A →ₗ[R] (⨁ n : ℕ, grade 𝒜 I n) :=
  (DirectSum.lmap (gradeMap 𝒜 I)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem toQuotientGrades_vanishes (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) :
    I.restrictScalars R ≤ LinearMap.ker (toQuotientGrades 𝒜 I) := by
  intro p hp
  apply DFinsupp.ext
  intro n
  apply Subtype.ext
  change Ideal.Quotient.mk I (DirectSum.decompose 𝒜 p n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI n hp)

/-- Homogeneity of the ideal makes componentwise decomposition descend
to the actual ring quotient. -/
def decompose (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) :
    (A ⧸ I) →ₗ[R] (⨁ n : ℕ, grade 𝒜 I n) := by
  let f : A →ₗ[R] (⨁ n : ℕ, grade 𝒜 I n) := toQuotientGrades 𝒜 I
  have hf : I.restrictScalars R ≤ LinearMap.ker f :=
    toQuotientGrades_vanishes 𝒜 I hI
  refine
    { QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom
        (fun p hp => hf hp) with
      map_smul' := ?_ }
  intro c q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact f.map_smul c p

@[simp] theorem decompose_mk (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) (p : A) :
    decompose 𝒜 I hI (Ideal.Quotient.mk I p) =
      toQuotientGrades 𝒜 I p := rfl

theorem coeLinearMap_gradeMap (I : Ideal A) :
    (DirectSum.coeLinearMap (grade 𝒜 I)).comp
        (DirectSum.lmap (gradeMap 𝒜 I)) =
      (Ideal.Quotient.mkₐ R I).toLinearMap.comp
        (DirectSum.coeLinearMap 𝒜) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof,
    DirectSum.coeLinearMap_lof] <;> rfl

theorem decompose_leftInverse (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) :
    (DirectSum.coeLinearMap (grade 𝒜 I)).comp (decompose 𝒜 I hI) =
      LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.comp_apply, decompose_mk]
  change ((DirectSum.coeLinearMap (grade 𝒜 I)).comp
    (DirectSum.lmap (gradeMap 𝒜 I)))
      (DirectSum.decomposeLinearEquiv 𝒜 p) = Ideal.Quotient.mk I p
  rw [coeLinearMap_gradeMap, LinearMap.comp_apply]
  change Ideal.Quotient.mk I
    ((DirectSum.decomposeLinearEquiv 𝒜).symm
      (DirectSum.decomposeLinearEquiv 𝒜 p)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem decompose_rightInverse (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) :
    (decompose 𝒜 I hI).comp (DirectSum.coeLinearMap (grade 𝒜 I)) =
      LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro q
  obtain ⟨p, hp, hpq⟩ := q.property
  have hq : gradeMap 𝒜 I n ⟨p, hp⟩ = q := Subtype.ext hpq
  rw [← hq]
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  change decompose 𝒜 I hI (Ideal.Quotient.mk I p) = _
  rw [decompose_mk]
  change DirectSum.lmap (gradeMap 𝒜 I)
      (DirectSum.decomposeLinearEquiv 𝒜 p) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe 𝒜 n ⟨p, hp⟩,
    DirectSum.lmap_lof]

/-- A homogeneous ideal gives a genuine internal grading of its quotient.
Both decomposition inverses have been proved above. -/
def gradedRing (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) : GradedRing (grade 𝒜 I) where
  toGradedMonoid := grade_gradedMonoid 𝒜 I
  toDecomposition := DirectSum.Decomposition.ofLinearMap _ (decompose 𝒜 I hI)
    (decompose_leftInverse 𝒜 I hI) (decompose_rightInverse 𝒜 I hI)

end HomogeneousQuotient
end CycleQ2GeometricProjectiveCurve
end
#print axioms CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.gradedRing
