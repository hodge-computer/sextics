import Proposal.GeometricSupportedHypercohomology
import Proposal.GeometricCechDerivedRestriction
import Proposal.GeometricCechSectionComparison

/-!
# Ordinary classes and restriction in Čech de Rham cohomology

An affine comparison of complexes transports a derived class to the shared de Rham cohomology and carries vanishing on an open to the same restriction.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
noncomputable section

namespace CycleQ2AffineHypercohomologyComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite HomologicalComplex
open CochainComplex CycleQ2AcyclicComplexSections

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A single injective resolution starting in degree `b` computes the sections
of each object for which the terms of the original complex are acyclic. -/
theorem exists_common_injective_sections_resolution [EnoughInjectives C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), QuasiIso f ∧
      (∀ n, Injective (I.X n)) ∧ I.IsStrictlyGE b ∧
      ∀ P : C, (∀ i, AcyclicFor P (K.X i)) → QuasiIso ((sectionComplex P).map f) := by
  let := HasDerivedCategory.standard C
  obtain ⟨L, i, hi, hqi, hL, hbound⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (b - 1) b
  have : L.IsGE b := by
    have hK : K.IsGE b := inferInstance
    rw [← DerivedCategory.isGE_Q_obj_iff] at hK ⊢
    exact DerivedCategory.TStructure.t.isGE_of_iso (asIso (DerivedCategory.Q.map i)) b
  have : QuasiIso (L.πTruncGE b) := (L.quasiIso_πTruncGE_iff b).mpr inferInstance
  have : Injective (L.opcycles b) :=
    L.injective_opcycles (b - 1) b (L.exactAt_of_isGE b (b - 1))
  have terms (q : ℤ) : Injective ((L.truncGE b).X q) := by
    obtain h | rfl | h := lt_trichotomy q b
    · exact (isZero_of_isStrictlyGE _ b _ h).injective
    · exact Injective.of_iso (L.truncGEXIsoOpcycles q).symm inferInstance
    · exact Injective.of_iso (L.truncGEXIso b q h).symm (hL q)
  have : L.IsKInjective := isKInjective_of_injective L (b - 1)
  have : (L.truncGE b).IsKInjective := isKInjective_of_injective _ b
  have hπ := (IsKInjective.quasiIso_iff (L.πTruncGE b)).mp inferInstance
  refine ⟨L.truncGE b, i ≫ L.πTruncGE b, inferInstance, terms, inferInstance, ?_⟩
  intro P hP
  have : QuasiIso ((sectionComplex P).map i) := sections_quasiIso P i (b - 1) hP
    (fun n j => Ext.subsingleton_of_injective P (L.X n) j)
  have : QuasiIso ((sectionComplex P).map (L.πTruncGE b)) :=
    homotopyEquivalences_le_quasiIso _ _ _ <|
      (preadditiveCoyoneda.obj (op P)).homotopyEquivalences_mapHomologicalComplex_map _ hπ
  rw [Functor.map_comp]
  infer_instance

end CycleQ2AffineHypercohomologyComparison
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
open HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2CechModel (coveredClass coveredClass_natural represented)

namespace CycleQ2MarkedOrdinaryComparison

attribute [local instance] HasDerivedCategory.standard
variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  (s : X ⟶ Spec (CommRingCat.of K))
  {J I : CochainComplex (AbSheaf (show TopCat from X)) ℤ}
  (f : J ⟶ I) [QuasiIso f] [I.IsKInjective] [I.IsStrictlyGE 0]
  [∀ n, Injective (I.X n)] [J.IsStrictlyGE 0]
  (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
  (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
  (hf : ∀ (U : X.Opens), IsAffineOpen U → QuasiIso ((represented U).map f))
  {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens) (h : ∀ i, U i ≤ W)
  (hw : W ≤ ⨆ i, U i) (hfaces : ∀ q (α : Fin (q+1) → Fin m), IsAffineOpen (opensInter U α))

def comparison (n : ℤ) :
    ((differentialForms s).bicomplex U).tot.H n ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) :=
  ((integerEquiv _ U n).symm.trans (AddEquiv.ofBijective
      ((bicomplexMap U φ).totMap.mapH n).toAddMonoidHom
      (total_isQuasiIso U φ (fun q α => hφ _ (hfaces q α)) n))).trans
    (coveredClass I f U W h hw (fun q α => hf _ (hfaces q α)) n)

omit [X.IsSeparated] in
theorem comparison_natural {l : ℕ} (V : Fin l → X.Opens) (σ : Fin l → Fin m)
    (hs : ∀ i, V i ≤ U (σ i)) (W' : X.Opens) (h' : ∀ i, V i ≤ W')
    (hw' : W' ≤ ⨆ i, V i) (hv : ∀ q (α : Fin (q+1) → Fin l), IsAffineOpen (opensInter V α))
    (g : W' ≤ W) (n : ℤ) (x : ((differentialForms s).bicomplex U).tot.H n) :
    comparison s f φ hφ hf V W' h' hw' hv n
      ((refinement (differentialForms s) U V σ hs).totMap.mapH n x) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map (freeOpenMap g) ≫
        comparison s f φ hφ hf U W h hw hfaces n x := by
  let a := (integerEquiv (differentialForms s) U n).symm x
  have hres : (integerEquiv (differentialForms s) V n).symm
      ((refinement (differentialForms s) U V σ hs).totMap.mapH n x) =
       (refinement (differentialFormsInt s) U V σ hs).totMap.mapH n a := by
    apply (integerEquiv (differentialForms s) V n).injective
    rw [AddEquiv.apply_symm_apply, restrict_integerEquiv]
    simp [a]
  have hnat := congrArg (fun l => (KChainMap.mapH l n) a) (restrict_natural U V σ hs φ)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hnat
  change coveredClass I f V W' h' hw' (fun q α => hf _ (hv q α)) n
      ((bicomplexMap V φ).totMap.mapH n ((integerEquiv (differentialForms s) V n).symm _)) = _
  rw [hres, hnat]
  exact coveredClass_natural I f U W h hw (fun q α => hf _ (hfaces q α)) V σ hs W' h' hw'
    (fun q α => hf _ (hv q α)) g n _

variable {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X) [IsOpenImmersion j]
  (cov : Nonempty (FinAffineCover X)) (covY : Nonempty (FinAffineCover Y))

def ordinaryClass (A : FinAffineCover X) (n : ℤ)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧) : H_dR s cov n :=
  H_dR_equiv s cov A n ((comparison s f φ hφ hf A.open_ ⊤ (fun _ => le_top)
    (ge_of_eq A.covers) (fun _ α => A.inter_isAffine α) n).symm γ)

theorem ordinaryClass_restrict_zero (A : FinAffineCover X) (n : ℤ)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
       (DerivedCategory.Q.obj J)⟦n⟧)
    (hzero : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0) :
    H_dR_pullback (f := j) (sY := s) rfl covY cov n
      (ordinaryClass s f φ hφ hf cov A n γ) = 0 := by
  obtain ⟨V, σ, hs⟩ := FinAffineCover.exists_refining_preimage covY j A
  let B := fun i => j ''ᵁ V.open_ i
  have hfB (q : ℕ) (α : Fin (q+1) → Fin V.m) : IsAffineOpen (opensInter B α) :=
    IsAffineOpen.iInf fun i => (V.isAffine (α i)).image_of_isOpenImmersion j
  let e := comparison s f φ hφ hf A.open_ ⊤ (fun _ => le_top) (ge_of_eq A.covers)
    (fun _ α => A.inter_isAffine α) n
  let x := e.symm γ
  apply open_pullback_zero (j := j) rfl V A σ cov covY hs n x
  have hB : ∀ i, B i ≤ j.opensRange := fun _ _ hy => ⟨hy.choose, hy.choose_spec.2⟩
  have hc : j.opensRange ≤ ⨆ i, B i := (image_family_covers (j := j) V).ge
  let e' := comparison s f φ hφ hf B j.opensRange hB hc hfB n
  apply e'.injective
  rw [map_zero]
  have hnat := comparison_natural s f φ hφ hf A.open_ ⊤ (fun _ => le_top) (ge_of_eq A.covers)
    (fun _ α => A.inter_isAffine α) B σ (fun i => image_le_of_preimage (hs i))
    j.opensRange hB hc hfB le_top n x
  apply hnat.trans
  change _ ≫ e (e.symm γ) = 0
  rwa [AddEquiv.apply_symm_apply]

end CycleQ2MarkedOrdinaryComparison
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham HomologicalComplex
open HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap)
open CycleQ2CechModel (represented)

namespace CycleQ2MarkedOrdinaryComparison
attribute [local instance] HasExt.standard HasDerivedCategory.standard

/-- An injective resolution with the affine section quasi-isomorphisms used by
the Čech comparison. Its resolution map fixes the comparison used to evaluate
a specified derived morphism on the finite cover and its affine refinements. -/
structure SectionResolution {X : Scheme.{0}} (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) where
  complex : CochainComplex (AbSheaf (show TopCat from X)) ℤ
  map : J ⟶ complex
  quasiIso : QuasiIso map
  terms : ∀ n, Injective (complex.X n)
  bounded : complex.IsStrictlyGE 0
  sections : ∀ P : AbSheaf (show TopCat from X),
    (∀ i, CycleQ2AcyclicComplexSections.AcyclicFor P (J.X i)) →
    QuasiIso ((CycleQ2AffineHypercohomologyComparison.sectionComplex P).map map)

noncomputable def sectionResolution {X : Scheme.{0}}
    (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) [J.IsStrictlyGE 0] :
    SectionResolution (X := X) J := Classical.choice (show Nonempty (SectionResolution (X := X) J) from by
  obtain ⟨I, f, hq, hi, hb, hs⟩ :=
    CycleQ2AffineHypercohomologyComparison.exists_common_injective_sections_resolution J 0
  exact ⟨⟨I, f, hq, hi, hb, hs⟩⟩)

section
variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  (s : X ⟶ Spec (CommRingCat.of K))
  {J : CochainComplex (AbSheaf (show TopCat from X)) ℤ} [J.IsStrictlyGE 0]
  (R : SectionResolution (X := X) J)
  (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
  (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
  (hacyc : ∀ (U : X.Opens), IsAffineOpen U → ∀ i, CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen U) (J.X i))
  (cov : Nonempty (FinAffineCover X)) (n : ℤ)

local instance : QuasiIso R.map := R.quasiIso
local instance : R.complex.IsStrictlyGE 0 := R.bounded
local instance (n : ℤ) : Injective (R.complex.X n) := R.terms n

local instance : R.complex.IsKInjective := CochainComplex.isKInjective_of_injective R.complex 0

/-- The actual affine section map, resolved and evaluated on the chosen finite cover. -/
def resolvedEquiv : H_dR s cov n ≃+
    ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
      (DerivedCategory.Q.obj J)⟦n⟧) :=
  let A := Classical.choice cov
  (H_dR_equiv s cov A n).symm.toAddEquiv.trans
    (comparison s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
      A.open_ ⊤ (fun _ => le_top) A.covers.ge (fun _ α => A.inter_isAffine α) n)

/-- Intersect the chosen finite cover with an affine chart and restrict its representative. -/
def restrictToAffine (W : X.affineOpens) (x : H_dR s cov n) :
    ((differentialForms s).bicomplex (fun a => (Classical.choice cov).open_ a ⊓ W.1)).tot.H n :=
  let A := Classical.choice cov
  (refinement (differentialForms s) A.open_ (fun a => A.open_ a ⊓ W.1) id
    (fun _ => inf_le_left)).totMap.mapH n ((H_dR_equiv s cov A n).symm x)

/-- Evaluate a class on the refinement of the chosen cover by the affine chart. -/
def affineEquiv (W : X.affineOpens) :
    ((differentialForms s).bicomplex (fun a => (Classical.choice cov).open_ a ⊓ W.1)).tot.H n ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W.1) ⟶
        (DerivedCategory.Q.obj J)⟦n⟧) :=
  let A := Classical.choice cov
  comparison s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    (fun a => A.open_ a ⊓ W.1) W.1 (fun _ => inf_le_right)
    (by rw [← iSup_inf_eq, A.covers, top_inf_eq])
    (fun _ α => IsAffineOpen.iInf (fun a => (A.isAffine (α a)).inf W.2)) n

theorem affineEquiv_restrictToAffine (W : X.affineOpens) (x : H_dR s cov n) :
    affineEquiv s R φ hφ hacyc cov n W (restrictToAffine s cov n W x) =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (freeOpenMap (show W.1 ≤ ⊤ from le_top)) ≫ resolvedEquiv s R φ hφ hacyc cov n x :=
  let A := Classical.choice cov
  comparison_natural s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    A.open_ ⊤ (fun _ => le_top) A.covers.ge (fun _ α => A.inter_isAffine α)
    (fun a => A.open_ a ⊓ W.1) id (fun _ => inf_le_left) W.1 (fun _ => inf_le_right)
    (by rw [← iSup_inf_eq, A.covers, top_inf_eq])
    (fun _ α => IsAffineOpen.iInf (fun a => (A.isAffine (α a)).inf W.2)) le_top n _

theorem resolvedEquiv_restrict_zero {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X)
    [IsOpenImmersion j] (covY : Nonempty (FinAffineCover Y))
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
      (DerivedCategory.Q.obj J)⟦n⟧)
    (hzero : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
      (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0) :
    H_dR_pullback (f := j) (sY := s) rfl covY cov n
      ((resolvedEquiv s R φ hφ hacyc cov n).symm γ) = 0 :=
  ordinaryClass_restrict_zero s R.map φ hφ (fun U hU => R.sections (freeOpen U) (hacyc U hU))
    j cov covY (Classical.choice cov) n γ hzero
end

/-- Transport a derived class and its vanishing on every open along a single ordinary
comparison for the whole scheme. All acyclicity hypotheses are termwise on affine opens. -/
theorem exists_comparison_restrict_zero {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K))
    (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) [J.IsStrictlyGE 0]
    (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
    (hφ : ∀ (U : X.Opens), IsAffineOpen U → (φ.app U).IsQuasiIso)
    (hacyc : ∀ (U : X.Opens), IsAffineOpen U → ∀ i, CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen U) (J.X i))
    (cov : Nonempty (FinAffineCover X)) (n : ℤ) :
    ∃ e : H_dR s cov n ≃+
        ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen ⊤) ⟶
          (DerivedCategory.Q.obj J)⟦n⟧),
      ∀ (Y : Scheme.{0}) (_ : Y.IsSeparated) (j : Y ⟶ X) (_ : IsOpenImmersion j)
        (covY : Nonempty (FinAffineCover Y)) γ,
        (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
          (freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫ γ = 0 →
        H_dR_pullback (f := j) (sY := s) rfl covY cov n (e.symm γ) = 0 := by
  let R := sectionResolution J
  exact ⟨resolvedEquiv s R φ hφ hacyc cov n, fun _ _ j _ covY γ hzero =>
    resolvedEquiv_restrict_zero s R φ hφ hacyc cov n j covY γ hzero⟩

end CycleQ2MarkedOrdinaryComparison
end
end

#print axioms CycleQ2MarkedOrdinaryComparison.affineEquiv_restrictToAffine
#print axioms CycleQ2MarkedOrdinaryComparison.exists_comparison_restrict_zero
