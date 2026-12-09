import Proposal.CechCoefficientNaturality
import Proposal.GeometricOrdinaryCechComparison
import Proposal.BrutalTwoSupportedVanishing
import Proposal.GeometricFilteredCup

/-!
# A genuine stupid-filtration lift gives a shared filtered representative

The coefficient comparison is the original finite-cover comparison. A
degree-four derived lift through the actual stupid truncation beginning in
degree two is represented by a shared ordinary Čech cocycle whose form
degrees zero and one vanish. The chosen section comparison must be
termwise bijective on the affine intersections, as the native comparison is.
Both conclusions retain a cocycle for the prescribed filtered lift and the
actual coefficient and open-pullback equalities. They do not identify
different filtered lifts from equality of their ordinary classes.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2FilteredOrdinaryCechBinding

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open AlgebraicGeometry HodgeComputer.CechDeRham HodgeComputer.CechDeRham.SectionData
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2CechModel
open CycleQ2MarkedOrdinaryComparison

attribute [local instance] HasExt.standard HasDerivedCategory.standard

variable {k : Type} [Field k] {X : Scheme.{0}} [X.IsSeparated]
  (s : X ⟶ Spec (CommRingCat.of k))
  (J : CochainComplex (AbSheaf (show TopCat from X)) ℤ) [J.IsStrictlyGE 0]
  (R : SectionResolution (X := X) J)
  (φ : Morphism (differentialFormsInt s) (ofSheafComplex J))
  (hφ : ∀ (O : X.Opens), IsAffineOpen O → (φ.app O).IsQuasiIso)
  (hbij : ∀ (O : X.Opens), IsAffineOpen O → ∀ p : ℕ,
    Function.Bijective ((φ.app O).f (Int.ofNat p)))
  (hacyc : ∀ (O : X.Opens), IsAffineOpen O → ∀ i,
    CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen O) (J.X i))
  {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens)
  (h : ∀ i, U i ≤ W) (hw : W ≤ ⨆ i, U i)
  (hfaces : ∀ q (α : Fin (q+1) → Fin m), IsAffineOpen (opensInter U α))

omit [X.IsSeparated] [J.IsStrictlyGE 0] in
include hbij hfaces in
private theorem total_map_bijective (n : ℕ) :
    Function.Bijective ((bicomplexMap U φ).totMap.f (Int.ofNat n)) := by
  constructor
  · intro x y hxy
    funext p q hp α
    apply (hbij _ (hfaces q α) p).injective
    exact congrFun (congrFun (congrFun (congrFun hxy p) q) hp) α
  · intro x
    let y : ((differentialFormsInt s).bicomplex U).totObj n :=
      fun p q hp α => Classical.choose ((hbij _ (hfaces q α) p).surjective (x p q hp α))
    refine ⟨y, ?_⟩
    funext p q hp α
    exact Classical.choose_spec ((hbij _ (hfaces q α) p).surjective (x p q hp α))

omit [X.IsSeparated] [J.IsStrictlyGE 0] in
private theorem filtered_section_zero (p : ℕ) (hp : p < 2) (O : X.Opens)
    (z : ((CycleQ2BrutalTwoSupported.complex J).X (Int.ofNat p)).obj.obj (op O)) :
    z = 0 := by
  let E : AbSheaf (show TopCat from X) ⥤ AddCommGrpCat.{0} :=
    sheafToPresheaf (Opens.grothendieckTopology (show TopCat from X))
      AddCommGrpCat ⋙ (evaluation (X.Opens)ᵒᵖ AddCommGrpCat).obj (op O)
  have hz := E.map_isZero
    (CycleQ2BrutalTwoSupported.term_zero J (Int.ofNat p) (by
      change (p : ℤ) < 2
      exact_mod_cast hp))
  exact (AddCommGrpCat.isZero_iff_subsingleton.mp hz).elim z 0

private instance filteredBound :
    (CycleQ2BrutalTwoSupported.complex J).IsStrictlyGE 0 :=
  (CycleQ2BrutalTwoSupported.complex J).isStrictlyGE_of_ge 0 2 (by decide)

omit [X.IsSeparated] [J.IsStrictlyGE 0] in
include hacyc in
private theorem filtered_acyclic (O : X.Opens) (hO : IsAffineOpen O) (i : ℤ) :
    CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen O)
      ((CycleQ2BrutalTwoSupported.complex J).X i) := by
  intro n
  exact CycleQ2BrutalTwoSupported.term_ext_subsingleton (freeOpen O) J (n+1)
    (fun j => hacyc O hO j n) i

/-- The original finite-cover comparison for the actual stupid truncation.
Its resolution is the existing bounded section resolution. -/
def filteredClass :
    ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.H 4 ≃+
      ((DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
        (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧) := by
  let F := CycleQ2BrutalTwoSupported.complex J
  let RF := sectionResolution F
  letI : QuasiIso RF.map := RF.quasiIso
  letI : RF.complex.IsStrictlyGE 0 := RF.bounded
  letI (n : ℤ) : Injective (RF.complex.X n) := RF.terms n
  letI : RF.complex.IsKInjective := CochainComplex.isKInjective_of_injective RF.complex 0
  exact coveredClass RF.complex RF.map U W h hw
    (fun q α => RF.sections (freeOpen (opensInter U α))
      (filtered_acyclic J hacyc _ (hfaces q α))) 4

private theorem exists_filtered_cocycle
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
      (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧) :
    ∃ (w : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totObj 4)
      (hwclosed : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totD 4 w = 0),
      filteredClass J hacyc U W h hw hfaces
        (((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.mkH 4 w hwclosed) = γ := by
  let eF := filteredClass J hacyc U W h hw hfaces
  let xF : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.H 4 := eF.symm γ
  obtain ⟨⟨w, hwclosed⟩, he⟩ := Submodule.Quotient.mk_surjective _ xF
  refine ⟨w, hwclosed, ?_⟩
  change eF (((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.mkH 4 w hwclosed) = γ
  change ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.mkH 4 w hwclosed = xF at he
  rw [he]
  exact eF.apply_symm_apply γ

omit [X.IsSeparated] [J.IsStrictlyGE 0] in
include hbij hfaces in
private theorem native_cocycle_lift
    (w : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totObj 4)
    (hwclosed : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totD 4 w = 0) :
    ∃ (z : ((differentialForms s).bicomplex U).totObj 4)
      (hz : ((differentialForms s).bicomplex U).totD 4 z = 0),
      (∀ p q hp, p < 2 → z p q hp = 0) ∧
        (bicomplexMap U φ).totMap.f 4 z =
          (bicomplexMap U (coefficientRows (CycleQ2BrutalTwoSupported.inclusion J))).totMap.f 4 w := by
  let F := CycleQ2BrutalTwoSupported.complex J
  let ι : F ⟶ J := CycleQ2BrutalTwoSupported.inclusion J
  let into := (bicomplexMap U (coefficientRows ι)).totMap
  let native := (bicomplexMap U φ).totMap
  obtain ⟨z, hzmap⟩ := (total_map_bijective s J φ hbij U hfaces 4).surjective (into.f 4 w)
  have hz : ((differentialFormsInt s).bicomplex U).tot.d 4 z = 0 := by
    apply (total_map_bijective s J φ hbij U hfaces 5).injective
    change native.f 5 (((differentialFormsInt s).bicomplex U).tot.d 4 z) = native.f 5 0
    rw [map_zero]
    calc
      native.f 5 (((differentialFormsInt s).bicomplex U).tot.d 4 z) =
          ((ofSheafComplex J).bicomplex U).tot.d 4 (native.f 4 z) :=
        (native.comm_apply 4 z).symm
      _ = ((ofSheafComplex J).bicomplex U).tot.d 4 (into.f 4 w) := congrArg _ hzmap
      _ = into.f 5 (((ofSheafComplex F).bicomplex U).tot.d 4 w) :=
        into.comm_apply 4 w
      _ = 0 :=
        (congrArg (into.f 5)
          (show ((ofSheafComplex F).bicomplex U).tot.d 4 w = 0 from hwclosed)).trans
            (map_zero _)
  refine ⟨z, hz, ?_, hzmap⟩
  intro p q hp hlt
  funext α
  apply (hbij _ (hfaces q α) p).injective
  have hc := congrFun (congrFun (congrFun (congrFun hzmap p) q) hp) α
  change (φ.app (opensInter U α)).f (Int.ofNat p) (z p q hp α) =
    ((ι.f (Int.ofNat p)).hom.app (op (opensInter U α))) (w p q hp α) at hc
  change (φ.app (opensInter U α)).f (Int.ofNat p) (z p q hp α) =
    (φ.app (opensInter U α)).f (Int.ofNat p) 0
  rw [map_zero]
  refine hc.trans ?_
  exact (congrArg (((ι.f (Int.ofNat p)).hom.app (op (opensInter U α))))
    (filtered_section_zero J p hlt (opensInter U α) (w p q hp α))).trans (map_zero _)

/-- Retain the specified filtered derived class and the actual coefficient
cocycle from which the ordinary representative was constructed. -/
def RepresentsLift
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
      (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧)
    (z : ((differentialForms s).bicomplex U).totObj 4) : Prop :=
  ∃ (w : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totObj 4)
    (hwclosed : ((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).totD 4 w = 0),
    filteredClass J hacyc U W h hw hfaces
      (((ofSheafComplex (CycleQ2BrutalTwoSupported.complex J)).bicomplex U).tot.mkH 4 w hwclosed) = γ ∧
      (bicomplexMap U φ).totMap.f 4 z =
        (bicomplexMap U (coefficientRows (CycleQ2BrutalTwoSupported.inclusion J))).totMap.f 4 w

local instance : QuasiIso R.map := R.quasiIso
local instance : R.complex.IsStrictlyGE 0 := R.bounded
local instance (n : ℤ) : Injective (R.complex.X n) := R.terms n
local instance : R.complex.IsKInjective :=
  CochainComplex.isKInjective_of_injective R.complex 0

include hbij in
/-- The original ordinary comparison recognizes a genuine derived F²
lift as a cocycle representative in F² of the same shared cohomology class.
The prescribed comparison and class are unchanged. -/
theorem exists_filtered_representative
    (x : ((differentialForms s).bicomplex U).tot.H 4)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj (freeOpen W) ⟶
      (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧)
    (hγ : γ ≫ (DerivedCategory.Q.map (CycleQ2BrutalTwoSupported.inclusion J))⟦(4 : ℤ)⟧' =
      comparison s R.map φ hφ
        (fun O hO => R.sections (freeOpen O) (hacyc O hO)) U W h hw hfaces 4 x) :
    ∃ (z : ((differentialForms s).bicomplex U).totObj 4)
      (hz : ((differentialForms s).bicomplex U).totD 4 z = 0),
      (∀ p q hp, p < 2 → z p q hp = 0) ∧
        ((differentialForms s).bicomplex U).tot.mkH 4 z hz = x ∧
          RepresentsLift s J φ hacyc U W h hw hfaces γ z := by
  let F := CycleQ2BrutalTwoSupported.complex J
  let ι : F ⟶ J := CycleQ2BrutalTwoSupported.inclusion J
  have : F.IsStrictlyGE 0 := F.isStrictlyGE_of_ge 0 2 (by decide)
  let RF := sectionResolution F
  have : QuasiIso RF.map := RF.quasiIso
  have : RF.complex.IsStrictlyGE 0 := RF.bounded
  have (n : ℤ) : Injective (RF.complex.X n) := RF.terms n
  have : RF.complex.IsKInjective := CochainComplex.isKInjective_of_injective RF.complex 0
  have acyclicF (O : X.Opens) (hO : IsAffineOpen O) (i : ℤ) :
      CycleQ2AcyclicComplexSections.AcyclicFor (freeOpen O) (F.X i) := by
    intro n
    exact CycleQ2BrutalTwoSupported.term_ext_subsingleton (freeOpen O) J (n+1)
      (fun j => hacyc O hO j n) i
  let hRF := fun q (α : Fin (q+1) → Fin m) =>
    RF.sections (freeOpen (opensInter U α)) (acyclicF _ (hfaces q α))
  let hR := fun q (α : Fin (q+1) → Fin m) =>
    R.sections (freeOpen (opensInter U α)) (hacyc _ (hfaces q α))
  obtain ⟨w, hwclosed, hwderived⟩ :=
    exists_filtered_cocycle J hacyc U W h hw hfaces γ
  obtain ⟨z, hzK, hfil, hzmap⟩ := native_cocycle_lift s J φ hbij U hfaces w hwclosed
  let into := (bicomplexMap U (coefficientRows ι)).totMap
  let native := (bicomplexMap U φ).totMap
  have hz : ((differentialFormsInt s).bicomplex U).tot.d 4 z = 0 := hzK
  refine ⟨z, hzK, hfil, ?_, ?_⟩
  · apply (comparison s R.map φ hφ
      (fun O hO => R.sections (freeOpen O) (hacyc O hO)) U W h hw hfaces 4).injective
    have hInt : (integerEquiv (differentialForms s) U 4).symm
        (((differentialForms s).bicomplex U).tot.mkH 4 z hzK) =
      ((differentialFormsInt s).bicomplex U).tot.mkH 4 z hz := by
      apply (integerEquiv (differentialForms s) U 4).injective
      rw [AddEquiv.apply_symm_apply]
      rfl
    have hclass : native.mapH 4
        (((differentialFormsInt s).bicomplex U).tot.mkH 4 z hz) =
      into.mapH 4 (((ofSheafComplex F).bicomplex U).tot.mkH 4 w hwclosed) := by
      rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
      apply (((ofSheafComplex J).bicomplex U).tot.mkH_eq_mkH_iff _ _ _ _ _).mpr
      rw [hzmap, sub_self]
      exact Submodule.zero_mem _
    change coveredClass R.complex R.map U W h hw hR 4
      (native.mapH 4 ((integerEquiv (differentialForms s) U 4).symm _)) = _
    rw [hInt, hclass, coveredClass_coefficient RF.map R.map ι U W h hw hRF hR 4]
    change filteredClass J hacyc U W h hw hfaces
      (((ofSheafComplex F).bicomplex U).tot.mkH 4 w hwclosed) ≫
        (DerivedCategory.Q.map ι)⟦(4 : ℤ)⟧' = _
    rw [hwderived]
    exact hγ
  · exact ⟨w, hwclosed, hwderived, hzmap⟩

/-- The image-cover cocycle retains the original F² lift before the actual
open-immersion pullback. The equality records the representative itself. -/
def RepresentsPullbackLift
    {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X) [IsOpenImmersion j]
    (V : FinAffineCover Y)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (freeOpen j.opensRange) ⟶
      (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧)
    (z : (cechDeRhamBicomplex (j ≫ s) V).totObj 4) : Prop :=
  let B : Fin V.m → X.Opens := fun i => j ''ᵁ V.open_ i
  let hB : ∀ i, B i ≤ j.opensRange := fun _ _ hy => ⟨hy.choose, hy.choose_spec.2⟩
  let hcover : j.opensRange ≤ ⨆ i, B i := (image_family_covers (j := j) V).ge
  let haff : ∀ q (α : Fin (q+1) → Fin V.m), IsAffineOpen (opensInter B α) :=
    fun _ α => IsAffineOpen.iInf fun i => (V.isAffine (α i)).image_of_isOpenImmersion j
  let hpre : ∀ i, V.open_ i ≤ j ⁻¹ᵁ B i :=
    fun i => (j.preimage_image_eq (V.open_ i)).ge
  ∃ (a : ((differentialForms s).bicomplex B).totObj 4)
    (_ : ((differentialForms s).bicomplex B).totD 4 a = 0),
    RepresentsLift s J φ hacyc B j.opensRange hB hcover haff γ a ∧
      (coverPullback (s := s) (j := j) rfl V B hpre).totMap.f 4 a = z

include hbij in
/-- Apply the same comparison on the image cover of an actual open
immersion. The result represents the original shared pullback, and has
the filtration needed by the existing graph-cup calculation. -/
theorem exists_filtered_pullback
    {Y : Scheme.{0}} [Y.IsSeparated] (j : Y ⟶ X) [IsOpenImmersion j]
    (covX : Nonempty (FinAffineCover X)) (covY : Nonempty (FinAffineCover Y))
    (ξ : H_dR s covX 4)
    (γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (freeOpen j.opensRange) ⟶
      (DerivedCategory.Q.obj (CycleQ2BrutalTwoSupported.complex J))⟦(4 : ℤ)⟧)
    (hγ : γ ≫ (DerivedCategory.Q.map (CycleQ2BrutalTwoSupported.inclusion J))⟦(4 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).map
        (CycleQ2InjectiveCech.freeOpenMap (show j.opensRange ≤ ⊤ from le_top)) ≫
        resolvedEquiv s R φ hφ hacyc covX 4 ξ) :
    ∃ (V : FinAffineCover Y) (z : (cechDeRhamBicomplex (j ≫ s) V).totObj 4)
      (hz : (cechDeRhamBicomplex (j ≫ s) V).totD 4 z = 0),
      CycleQ2FilteredCup.FiltrationTwo (j ≫ s) V z ∧
      H_dR_equiv (j ≫ s) covY V 4 ((cechDeRhamComplex (j ≫ s) V).mkH 4 z hz) =
        H_dR_pullback (f := j) (sY := s) rfl covY covX 4 ξ ∧
      RepresentsPullbackLift s J φ hacyc j V γ z := by
  let A := Classical.choice covX
  let xA := (H_dR_equiv s covX A 4).symm ξ
  obtain ⟨V, σ, hσ⟩ := FinAffineCover.exists_refining_preimage covY j A
  let B : Fin V.m → X.Opens := fun i => j ''ᵁ V.open_ i
  have hB : ∀ i, B i ≤ j.opensRange := fun _ _ hy => ⟨hy.choose, hy.choose_spec.2⟩
  have hcover : j.opensRange ≤ ⨆ i, B i := (image_family_covers (j := j) V).ge
  have haff (q : ℕ) (α : Fin (q+1) → Fin V.m) : IsAffineOpen (opensInter B α) :=
    IsAffineOpen.iInf fun i => (V.isAffine (α i)).image_of_isOpenImmersion j
  have hrefine : ∀ i, B i ≤ A.open_ (σ i) := fun i => image_le_of_preimage (hσ i)
  let xB := (refinement (differentialForms s) A.open_ B σ hrefine).totMap.mapH 4 xA
  have hγB : γ ≫ (DerivedCategory.Q.map (CycleQ2BrutalTwoSupported.inclusion J))⟦(4 : ℤ)⟧' =
      comparison s R.map φ hφ
        (fun O hO => R.sections (freeOpen O) (hacyc O hO)) B j.opensRange
        hB hcover haff 4 xB := by
    have hn := comparison_natural s R.map φ hφ
      (fun O hO => R.sections (freeOpen O) (hacyc O hO))
      A.open_ ⊤ (fun _ => le_top) A.covers.ge (fun _ α => A.inter_isAffine α)
      B σ hrefine j.opensRange hB hcover haff le_top 4 xA
    exact hγ.trans hn.symm
  obtain ⟨z, hz, hfil, hx, hrep⟩ := exists_filtered_representative s J R φ hφ hbij hacyc
    B j.opensRange hB hcover haff xB γ hγB
  let hpre : ∀ i, V.open_ i ≤ j ⁻¹ᵁ B i :=
    fun i => (j.preimage_image_eq (V.open_ i)).ge
  let PB := coverPullback (s := s) (j := j) rfl V B hpre
  let w := PB.totMap.f 4 z
  have hwz : (cechDeRhamBicomplex (j ≫ s) V).totD 4 w = 0 := by
    change (cechDeRhamComplex (j ≫ s) V).d 4 (PB.totMap.f 4 z) = 0
    rw [PB.totMap.comm_apply, hz, map_zero]
  refine ⟨V, w, hwz, ?_, ?_, ?_⟩
  · intro p q hp hlt
    funext α
    change (PB.f p q (z p q hp)) α = 0
    rw [hfil p q hp hlt, map_zero]
    rfl
  · have hpull : H_dR_pullback (f := j) (sY := s) rfl covY covX 4 ξ =
        H_dR_equiv (j ≫ s) covY V 4 (PB.totMap.mapH 4 xB) := by
      rw [H_dR_pullback_eq_pullbackChainMap (f := j) (sY := s) rfl covY covX V A σ
        (fun i => (hpre i).trans (j.preimage_mono (hrefine i))) 4]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      apply congrArg (H_dR_equiv (j ≫ s) covY V 4)
      rw [← pullback_factors (s := s) (j := j) rfl V B hpre A σ hrefine,
        KChainMap.mapH_comp]
      rfl
    have hwclass : (cechDeRhamComplex (j ≫ s) V).mkH 4 w hwz = PB.totMap.mapH 4 xB := by
      rw [← hx, KChainMap.mapH_mkH]
      rfl
    exact (congrArg (H_dR_equiv (j ≫ s) covY V 4) hwclass).trans hpull.symm
  · exact ⟨z, hz, hrep, rfl⟩

end CycleQ2FilteredOrdinaryCechBinding

#print axioms CycleQ2FilteredOrdinaryCechBinding.exists_filtered_representative
#print axioms CycleQ2FilteredOrdinaryCechBinding.exists_filtered_pullback
