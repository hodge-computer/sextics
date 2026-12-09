import Proposal.GeometricSupportedHypercohomology

/-!
# Naturality in the coefficient complex of derived section classes

This is postcomposition naturality for the original section/derived
equivalence. It retains its original Hom-complex and shift conventions.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KInjectiveSections

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open CochainComplex HomComplex

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
    (P : C) (I : CochainComplex C ℤ)

private def coefficientRepresentative (n : ℤ) (x : (sections P I).cycles n) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj P) I n :=
  (HomComplex.leftHomologyData _ I n).cyclesIso.hom
    (cyclesMap (sectionsIso P I).hom n x)

private theorem coefficientRepresentative_coe (n : ℤ)
    (x : (sections P I).cycles n) :
    (coefficientRepresentative P I n x).1 =
      Cochain.fromSingleMk ((sections P I).iCycles n x) (zero_add n) := by
  let h := HomComplex.leftHomologyData ((CochainComplex.singleFunctor C 0).obj P) I n
  let y := cyclesMap (sectionsIso P I).hom n x
  exact (ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i y).trans
    (ConcreteCategory.congr_hom (cyclesMap_i (sectionsIso P I).hom n) x)

private theorem coefficientRepresentative_postcomp {I' : CochainComplex C ℤ}
    (g : I ⟶ I') (n : ℤ) (x : (sections P I).cycles n) :
    coefficientRepresentative P I' n
      (cyclesMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n x) =
        (coefficientRepresentative P I n x).postcomp g := by
  apply Subtype.ext
  have h : (sections P I').iCycles n
      (cyclesMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n x) =
      (sections P I).iCycles n x ≫ g.f n :=
    ConcreteCategory.congr_hom
      (cyclesMap_i ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n) x
  rw [coefficientRepresentative_coe, h]
  exact (Cochain.fromSingleMk_postcomp ((sections P I).iCycles n x) (zero_add n) g).trans
    (congrArg (fun a => a.comp (Cochain.ofHom g) (add_zero n))
      (coefficientRepresentative_coe P I n x).symm)

variable [HasDerivedCategory.{w} C] [I.IsKInjective]

/-- The original Hom-complex class maps to the actual shifted derived
map represented by that same cocycle. -/
theorem classEquiv_mk_cocycle (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I n) :
    classEquiv P I n (CohomologyClass.mk z) =
      DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app I := by
  change (DerivedCategory.quotientCompQhIso C).inv.app _ ≫
    DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      (Cocycle.equivHomShift.symm z)) ≫
    (DerivedCategory.quotientCompQhIso C).hom.app _ ≫ _ = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality_assoc,
    Iso.inv_hom_id_app_assoc]
  rfl

private theorem coefficient_derivedSectionsEquiv_π (n : ℤ)
    (x : (sections P I).cycles n) :
    derivedSectionsEquiv P I n ((sections P I).homologyπ n x) =
      classEquiv P I n (CohomologyClass.mk (coefficientRepresentative P I n x)) := by
  let h := HomComplex.leftHomologyData ((CochainComplex.singleFunctor C 0).obj P) I n
  apply (classEquiv P I n).congr_arg
  change h.homologyIso.hom
    (homologyMap (sectionsIso P I).hom n ((sections P I).homologyπ n x)) = _
  have e := ConcreteCategory.congr_hom
    (homologyπ_naturality (sectionsIso P I).hom n) x
  rw [show homologyMap (sectionsIso P I).hom n ((sections P I).homologyπ n x) = _ from e]
  exact ConcreteCategory.congr_hom h.homologyπ_comp_homologyIso_hom
    (cyclesMap (sectionsIso P I).hom n x)

variable {I' : CochainComplex C ℤ} [I'.IsKInjective]

theorem classEquiv_postcomp (g : I ⟶ I') (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I n) :
    classEquiv P I' n (CohomologyClass.mk (z.postcomp g)) =
      classEquiv P I n (CohomologyClass.mk z) ≫ (DerivedCategory.Q.map g)⟦n⟧' := by
  rw [classEquiv_mk_cocycle, classEquiv_mk_cocycle,
    Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]
  rw [Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc]

/-- The given map between coefficient complexes induces exactly
postcomposition by its image in the derived category. -/
theorem derivedSectionsEquiv_postcomp (g : I ⟶ I') (n : ℤ)
    (x : (sections P I).homology n) :
    derivedSectionsEquiv P I' n
      (homologyMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n x) =
      derivedSectionsEquiv P I n x ≫ (DerivedCategory.Q.map g)⟦n⟧' := by
  obtain ⟨y, rfl⟩ :=
    (AddCommGrpCat.epi_iff_surjective ((sections P I).homologyπ n)).mp inferInstance x
  have h : homologyMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n
      ((sections P I).homologyπ n y) =
      (sections P I').homologyπ n
        (cyclesMap ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n y) :=
    ConcreteCategory.congr_hom
      (homologyπ_naturality ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map g) n) y
  rw [h, coefficient_derivedSectionsEquiv_π, coefficient_derivedSectionsEquiv_π,
    coefficientRepresentative_postcomp, classEquiv_postcomp]

end CycleQ2KInjectiveSections

#print axioms CycleQ2KInjectiveSections.derivedSectionsEquiv_postcomp
