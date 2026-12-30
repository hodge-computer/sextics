import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Basic

/-!
# Representatives vanishing on a subcomplex

For a map of complexes surjective on cochains in the preceding degree,
the kernel on cohomology consists precisely of the classes with a
cocycle representative which maps to the zero cochain.
-/

noncomputable section
namespace EllipticPoints.Singular
open CategoryTheory CategoryTheory.ShortComplex

variable {S T : ShortComplex (ModuleCat.{0} ℂ)}

/-- A literal representative of a cohomology class. -/
def Represents (x : S.X₂) (r : S.homology) : Prop :=
  S.g x = 0 ∧ S.pOpcycles x = S.homologyι r

theorem exists_representative (r : S.homology) : ∃ x, Represents x r := by
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance r
  refine ⟨S.iCycles y,?_,?_⟩
  · exact ConcreteCategory.congr_hom S.iCycles_g y
  · exact (ConcreteCategory.congr_hom S.homology_π_ι y).symm

variable {r : S.homology} {x : S.X₂}

theorem Represents.sub (h : Represents x r) (z : S.X₁) :
    Represents (x - S.f z) r := by
  constructor
  · rw [map_sub,h.1,S.moduleCat_zero_apply,sub_zero]
  · rw [← h.2,S.moduleCat_pOpcycles_eq_iff]
    exact ⟨-z, by rw [map_neg]; abel⟩

theorem Represents.image (h : Represents x r) (φ : S ⟶ T) :
    Represents (φ.τ₂ x) (homologyMap φ r) := by
  constructor
  · have he : T.g (φ.τ₂ x) = φ.τ₃ (S.g x) := ConcreteCategory.congr_hom φ.comm₂₃ x
    rw [he,h.1,map_zero]
  · have he : T.pOpcycles (φ.τ₂ x) = opcyclesMap φ (S.pOpcycles x) :=
      (ConcreteCategory.congr_hom (p_opcyclesMap φ) x).symm
    rw [he,h.2]
    exact (ConcreteCategory.congr_hom (homologyι_naturality φ) r).symm

theorem kernel_iff_representative (φ : S ⟶ T) (hs : Function.Surjective φ.τ₁) (r : S.homology) :
    homologyMap φ r = 0 ↔ ∃ x, Represents x r ∧ φ.τ₂ x = 0 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_representative r
    have hz := (hx.image φ).2
    rw [h,map_zero,T.moduleCat_pOpcycles_eq_zero_iff] at hz
    obtain ⟨y,hy⟩ := hz
    obtain ⟨z,rfl⟩ := hs y
    have he : T.f (φ.τ₁ z) = φ.τ₂ (S.f z) := ConcreteCategory.congr_hom φ.comm₁₂ z
    refine ⟨_,hx.sub z,?_⟩
    rw [map_sub,← he]
    exact sub_eq_zero.mpr hy.symm
  · rintro ⟨x,hx,he⟩
    apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
    rw [← (hx.image φ).2,he,map_zero,map_zero]

end EllipticPoints.Singular
