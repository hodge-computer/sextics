import HodgeComputer.Constructions.EllipticPoints.ChartIso
import HodgeComputer.Constructions.EllipticPoints.AffineComparison
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The projective fourfold and its principal opens

Cofinality of positive degree hypersurface complements is proved directly
on Proj. The zero ideal supplies a generic point since the cone is integral.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeComputer.CechDeRham Forms

abbrev X := Proj grade

def base : X ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero grade ≫ Spec.map (CommRingCat.ofHom coefficient)

abbrev patch (f : Cone) : X.Opens := Proj.basicOpen grade f

theorem generates : Algebra.adjoin (grade 0) (Set.range c) = ⊤ := by
  let S := Algebra.adjoin (grade 0) (Set.range c)
  apply Algebra.eq_top_iff.mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change q p ∈ S
  induction p using MvPolynomial.induction_on with
  | C t => exact S.algebraMap_mem (coefficient t)
  | add p q' hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact S.mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)

/-- The standard finite affine cover of the sextic. -/
def standard : FinAffineCover X where
  m := 6
  open_ := fun i => patch (c i)
  isAffine i := Proj.isAffineOpen_basicOpen grade (c i) (c_mem i) (by decide)
  covers := Proj.iSup_basicOpen_eq_top' grade c (fun i => ⟨1,c_mem i⟩) generates

theorem covered : Nonempty (FinAffineCover X) := ⟨standard⟩

/-- The zero ideal of the graded coordinate ring. -/
def generic : X where
  asHomogeneousIdeal := ⊥
  isPrime := inferInstanceAs ((⊥ : Ideal Cone).IsPrime)
  not_irrelevant_le h := a_ne (h (HomogeneousIdeal.mem_irrelevant_of_mem grade
    (by decide : 0 < 1) (c_mem 0)))

theorem generic_mem (f : Cone) : generic ∈ patch f ↔ f ≠ 0 := Iff.rfl

theorem patch_nonempty (f : Cone) : patch f ≠ ⊥ ↔ f ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (Proj.basicOpen_zero grade)
  · intro h
    exact (Opens.ne_bot_iff_nonempty _).mpr ⟨generic, (generic_mem _).mpr h⟩

theorem contains_generic {V : X.Opens} (hV : V ≠ ⊥) : generic ∈ V := by
  obtain ⟨x,hx⟩ := (Opens.ne_bot_iff_nonempty V).mp hV
  obtain ⟨_,⟨f,rfl⟩,hf,hle⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens grade).exists_subset_of_mem_open hx V.isOpen
  exact hle ((generic_mem f).mpr ((patch_nonempty f).mp
    ((Opens.ne_bot_iff_nonempty _).mpr ⟨x,hf⟩)))

/-- A genuine positive-degree homogeneous polynomial whose image in
the coordinate ring is nonzero. -/
structure Section where
  degree : ℕ
  pos : 0 < degree
  poly : P
  homogeneous : poly.IsHomogeneous degree
  nonzero : q poly ≠ 0

namespace Section
variable (s : Section)

def value : Cone := q s.poly
theorem value_mem : s.value ∈ grade s.degree := ⟨_,s.homogeneous,rfl⟩
abbrev complement : X.Opens := patch s.value
theorem nonempty : s.complement ≠ ⊥ := (patch_nonempty _).mpr s.nonzero
theorem affine : IsAffineOpen s.complement :=
  Proj.isAffineOpen_basicOpen grade _ s.value_mem s.pos

end Section

/-- Remove a hypersurface containing the closed complement of V.
The chosen section is also divisible by a and v. -/
theorem refine_open {V : X.Opens} (hV : V ≠ ⊥) :
    ∃ s : Section, s.complement ≤ V ⊓ patch (c 0) ⊓ patch (c 5) := by
  obtain ⟨_,⟨f,rfl⟩,hf,hle⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens grade).exists_subset_of_mem_open
      (contains_generic hV) V.isOpen
  change generic ∈ Proj.basicOpen grade f at hf
  rw [Proj.basicOpen_eq_iSup_proj] at hf
  obtain ⟨n,hn⟩ := Opens.mem_iSup.mp hf
  let b := GradedRing.proj grade n f
  have hb : b ∈ grade n := (DirectSum.decompose grade f n).property
  have hb₀ : b ≠ 0 := (generic_mem b).mp hn
  have hu : patch b ≤ patch f := by
    unfold patch
    rw [Proj.basicOpen_eq_iSup_proj grade f]
    exact le_iSup (fun i => Proj.basicOpen grade (GradedRing.proj grade i f)) n
  have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded hb (c_mem 0)) (c_mem 5)
  obtain ⟨p,hp,he⟩ := hm
  change q p = b * c 0 * c 5 at he
  let s := Section.mk (n+1+1) (by omega) p hp
    (by rw [he]; exact mul_ne_zero (mul_ne_zero hb₀ a_ne) v_ne)
  refine ⟨s,?_⟩
  change Proj.basicOpen grade (q p) ≤ _
  rw [he, Proj.basicOpen_mul, Proj.basicOpen_mul]
  exact inf_le_inf (inf_le_inf (hu.trans hle) le_rfl) le_rfl

/-- The open immersion associated to any positive homogeneous element. -/
abbrev incl {d : ℕ} {f : Cone} (hf : f ∈ grade d) (hd : 0 < d) : space (Part f) ⟶ X :=
  Proj.awayι grade f hf hd

theorem incl_over {d : ℕ} {f : Cone} (hf : f ∈ grade d) (hd : 0 < d) :
    incl hf hd ≫ base = specBase ℂ (Part f) := by
  rw [incl, base, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

end EllipticPoints.Projective
