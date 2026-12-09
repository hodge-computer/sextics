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
set_option profiler true
set_option Elab.async false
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

end CycleQ2FilteredOrdinaryCechBinding
