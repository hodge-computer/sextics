import Mathlib.Algebra.Homology.ModelCategory.Injective
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# A common bounded injective source for coefficient comparison

A single bounded injective replacement can be mapped strictly to every
bounded injective target of the original complex. This retains the actual
coefficient map, instead of assuming that independently chosen resolutions
already form a commutative square.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2CommonInjectiveSource

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A monic quasi-isomorphism has the required strict extension property
against a bounded complex of injectives. -/
theorem extends_across_mono_quasiIso
    {J L I : CochainComplex C ℤ} (i : J ⟶ L) [Mono i] [QuasiIso i]
    (bJ bL bI : ℤ) [J.IsStrictlyGE bJ] [L.IsStrictlyGE bL]
    [I.IsStrictlyGE bI] [∀ n, Injective (I.X n)] (a : J ⟶ I) :
    ∃ g : L ⟶ I, i ≫ g = a := by
  let J' : CochainComplex.Plus C := ⟨J, bJ, inferInstance⟩
  let L' : CochainComplex.Plus C := ⟨L, bL, inferInstance⟩
  let I' : CochainComplex.Plus C := ⟨I, bI, inferInstance⟩
  let i' : J' ⟶ L' := ObjectProperty.homMk i
  let a' : J' ⟶ I' := ObjectProperty.homMk a
  have : Mono i' := (CochainComplex.Plus.mono_iff i').mpr (show Mono i from inferInstance)
  have : WeakEquivalence i' :=
    (CochainComplex.Plus.modelCategoryQuillen.weakEquivalence_iff i').mpr
      (show QuasiIso i from inferInstance)
  have : IsFibrant I' :=
    (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff I').mpr (fun n => inferInstance)
  let sq : CommSq a' i' (terminal.from I') (terminal.from L') :=
    ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift.hom, congrArg (fun f => f.hom) sq.fac_left⟩

/-- The good truncation keeps every strictly bounded target map, without
changing either of the original complexes or the specified coefficient map. -/
def truncateTarget {L I : CochainComplex C ℤ} (g : L ⟶ I) (b : ℤ)
    [I.IsStrictlyGE b] : L.truncGE b ⟶ I :=
  CochainComplex.truncGEMap g b ≫ inv (I.πTruncGE b)

@[simp] theorem π_truncateTarget {L I : CochainComplex C ℤ} (g : L ⟶ I)
    (b : ℤ) [I.IsStrictlyGE b] :
    L.πTruncGE b ≫ truncateTarget g b = g := by
  rw [truncateTarget, ← Category.assoc, CochainComplex.πTruncGE_naturality]
  simp

/-- One injective replacement, in the same lower degree bound, admits
strict maps to every complex of injectives with that lower bound. -/
theorem exists_source [EnoughInjectives C]
    (J : CochainComplex C ℤ) (b : ℤ) [J.IsStrictlyGE b] :
    ∃ (L : CochainComplex C ℤ) (i : J ⟶ L),
      QuasiIso i ∧ (∀ n, Injective (L.X n)) ∧ L.IsStrictlyGE b ∧
      ∀ (I : CochainComplex C ℤ) (_ : I.IsStrictlyGE b)
        (_ : ∀ n, Injective (I.X n)) (a : J ⟶ I),
        ∃ g : L ⟶ I, i ≫ g = a := by
  let := HasDerivedCategory.standard C
  obtain ⟨L, i, hi, hqi, hL, hbound⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective J (b - 1) b
  have : L.IsGE b := by
    have hJ : J.IsGE b := inferInstance
    rw [← DerivedCategory.isGE_Q_obj_iff] at hJ ⊢
    exact DerivedCategory.TStructure.t.isGE_of_iso (asIso (DerivedCategory.Q.map i)) b
  have : QuasiIso (L.πTruncGE b) := (L.quasiIso_πTruncGE_iff b).mpr inferInstance
  have : Injective (L.opcycles b) :=
    L.injective_opcycles (b - 1) b (L.exactAt_of_isGE b (b - 1))
  have terms (q : ℤ) : Injective ((L.truncGE b).X q) := by
    obtain h | rfl | h := lt_trichotomy q b
    · exact (isZero_of_isStrictlyGE _ b _ h).injective
    · exact Injective.of_iso (L.truncGEXIsoOpcycles q).symm inferInstance
    · exact Injective.of_iso (L.truncGEXIso b q h).symm (hL q)
  refine ⟨L.truncGE b, i ≫ L.πTruncGE b, inferInstance, terms, inferInstance, ?_⟩
  intro I hI ht a
  obtain ⟨g, hg⟩ := extends_across_mono_quasiIso i b (b - 1) b a
  refine ⟨truncateTarget g b, ?_⟩
  rw [Category.assoc, π_truncateTarget, hg]

/-- A specified coefficient map and two independently chosen injective
resolutions have a strictly commuting comparison through a common source. -/
theorem exists_comparison [EnoughInjectives C]
    {J J' I I' : CochainComplex C ℤ} (b : ℤ)
    [J.IsStrictlyGE b] [I.IsStrictlyGE b] [I'.IsStrictlyGE b]
    [∀ n, Injective (I.X n)] [∀ n, Injective (I'.X n)]
    (f : J ⟶ I) [QuasiIso f] (f' : J' ⟶ I') (a : J ⟶ J') :
    ∃ (L : CochainComplex C ℤ) (i : J ⟶ L) (g : L ⟶ I) (g' : L ⟶ I'),
      QuasiIso i ∧ QuasiIso g ∧ (∀ n, Injective (L.X n)) ∧ L.IsStrictlyGE b ∧
      i ≫ g = f ∧ i ≫ g' = a ≫ f' := by
  obtain ⟨L, i, hi, hL, hb, hext⟩ := exists_source J b
  obtain ⟨g, hg⟩ := hext I inferInstance (fun n => inferInstance) f
  obtain ⟨g', hg'⟩ := hext I' inferInstance (fun n => inferInstance) (a ≫ f')
  have : QuasiIso (i ≫ g) := hg ▸ inferInstance
  have : QuasiIso g := quasiIso_of_comp_left i g
  exact ⟨L, i, g, g', hi, inferInstance, hL, hb, hg, hg'⟩

end CycleQ2CommonInjectiveSource

#print axioms CycleQ2CommonInjectiveSource.exists_source
#print axioms CycleQ2CommonInjectiveSource.exists_comparison
