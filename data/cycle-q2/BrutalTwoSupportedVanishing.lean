import Proposal.GeometricSupportedHypercohomology
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! The genuine stupid filtration beginning in degree two.  Termwise
supported Ext concentrated in degree two forces its supported
hypercohomology to vanish below degree four.  This is the filtered
purity needed only on the smooth codimension-two locus.

Development source: elaboration and independent kernel replay are pending.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2BrutalTwoSupported

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HomologicalComplex

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{w} C] [HasDerivedCategory.{w} C] [EnoughInjectives C]

/-- The subcomplex with its original differential and original terms in
degrees at least two, and zero terms below degree two. -/
abbrev complex (K : CochainComplex C ℤ) : CochainComplex C ℤ :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE 2)

/-- The actual inclusion of the stupid filtration. -/
abbrev inclusion (K : CochainComplex C ℤ) : complex K ⟶ K :=
  K.ιStupidTrunc (ComplexShape.embeddingUpIntGE 2)

omit [HasExt.{w} C] [HasDerivedCategory.{w} C] [EnoughInjectives C] in
theorem term_zero (K : CochainComplex C ℤ) (j : ℤ) (hj : j < 2) :
    IsZero ((complex K).X j) := by
  apply K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE 2) j
  intro a ha
  change (2:ℤ) + a = j at ha
  omega

/-- Every surviving coefficient is identified with the corresponding
original coefficient.  This transport does not change the differential. -/
def termIso (K : CochainComplex C ℤ) (j : ℤ) (hj : 2 ≤ j) :
    (complex K).X j ≅ K.X j :=
  K.stupidTruncXIso (ComplexShape.embeddingUpIntGE 2)
    (i := (j-2).toNat) (by
      change (2:ℤ) + ((j-2).toNat:ℤ) = j
      rw [Int.toNat_of_nonneg (by omega)]
      omega)

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] in
/-- Transfer of an actual coefficient Ext vanishing statement to the
stupid filtration, including its zero coefficients below degree two. -/
theorem term_ext_subsingleton (P : C) (K : CochainComplex C ℤ) (n : ℕ)
    (h : ∀ j, Subsingleton (Ext P (K.X j) n)) (j : ℤ) :
    Subsingleton (Ext P ((complex K).X j) n) := by
  by_cases hj : 2 ≤ j
  · let e : Ext P ((complex K).X j) n ≃+ Ext P (K.X j) n :=
      ((extFunctorObj P n).mapIso (termIso K j hj)).addCommGroupIsoToAddEquiv
    exact ⟨fun x y => e.injective ((h j).elim (e x) (e y))⟩
  · exact AddCommGrpCat.isZero_iff_subsingleton.mp
      ((extFunctorObj P n).map_isZero (term_zero K j (by omega)))

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] in
/-- The degree-two Ext row itself starts in degree two. -/
theorem row_strictlyGE (P : C) (K : CochainComplex C ℤ) (n : ℕ) :
    (CycleQ2SupportedExtComplex.E P n (complex K)).IsStrictlyGE 2 := by
  apply ((CycleQ2SupportedExtComplex.E P n (complex K)).isStrictlyGE_iff 2).2
  intro j hj
  exact (extFunctorObj P n).map_isZero (term_zero K j hj)

/-- No differential-integration argument is used here: the form-degree
cutoff and genuine codimension-two coefficient support are sufficient. -/
theorem below_four (P : C) (K : CochainComplex C ℤ)
    (h₀ : ∀ j, Subsingleton (Ext P (K.X j) 0))
    (h₁ : ∀ j, Subsingleton (Ext P (K.X j) 1))
    (hhi : ∀ j n, Subsingleton (Ext P (K.X j) (n+3)))
    (n : ℤ) (hn : n < 4) :
    Subsingleton ((DerivedCategory.singleFunctor C 0).obj P ⟶
      (DerivedCategory.Q.obj (complex K))⟦n⟧) := by
  have : (complex K).IsStrictlyGE 2 := inferInstance
  have := row_strictlyGE P K 2
  have hrow : (CycleQ2SupportedExtComplex.E P 2 (complex K)).ExactAt (n-2) :=
    (CycleQ2SupportedExtComplex.E P 2 (complex K)).exactAt_of_isGE 2 (n-2)
      (by omega)
  have h := CycleQ2SupportedSingleRow.vanishing P (complex K) 2
    (term_ext_subsingleton P K 0 h₀)
    (term_ext_subsingleton P K 1 h₁)
    (fun j m => term_ext_subsingleton P K (m+3) (fun a => hhi a m) j)
    (n-2) hrow
  simpa only [sub_add_cancel] using h

end CycleQ2BrutalTwoSupported
end

#print axioms CycleQ2BrutalTwoSupported.below_four
