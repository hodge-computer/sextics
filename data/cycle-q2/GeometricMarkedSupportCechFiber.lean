import Proposal.GeometricCechDerivedRestriction
import Proposal.GeometricLogarithmicGraphRestriction
import HodgeComputer.Constructions.CechDeRham.Support

/-!
# The graph class in the ordered Čech mapping fibre of a resolution

The native support quotient on `W` represents the kernel of restriction from `W`
to its intersection with the graph complement. For a termwise injective resolution,
this kernel computes the mapping fibre. Augmenting its two entries on ordered
families sends a specified derived graph class to the relative Čech complex.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open HodgeComputer.CechDeRham HodgeComputer.CechDeRham.SectionData
open CycleQ2CechModel CycleQ2KInjectiveSections
open CycleQ2InjectiveCech (AbSheaf freeOpen freeOpenMap freeOpenSections freeOpenSections_naturality)

set_option quotPrecheck false
namespace CycleQ2ResolvedSupport
variable {X : Scheme.{0}} (I : CochainComplex (AbSheaf (show TopCat from X)) ℤ)
variable {W O : X.Opens} (h : O ≤ W)

local notation "j" => freeOpenMap h
local notation "π" => cokernel.π j
local notation "Ps" => padded (sections (cokernel j) I)
local notation "inc" => (paddedMap (rowEvaluate I W).hom).comp (paddedMap (precompSections I π))
local notation "r" => restrictSections (ofSheafComplex I) h

private def factorToKernel {k : Type} [CommRing k] {A B C : KComplex k}
    (a : KChainMap A B) (b : KChainMap B C) (ha : ∀ n x, b.f n (a.f n x) = 0) :
    KChainMap A (KComplex.ker b) where
  f n := (a.f n).codRestrict _ (ha n)
  comm n := LinearMap.ext fun x => Subtype.ext (a.comm_apply n x)

private theorem forget_factorToKernel {k : Type} [CommRing k] {A B C : KComplex k}
    (a : KChainMap A B) (b : KChainMap B C) (ha : ∀ n x, b.f n (a.f n x) = 0) :
    (KComplex.fibProj b).comp ((KComplex.kerToFib b).comp (factorToKernel a b ha)) = a := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

private theorem restrict_composite (n : ℤ) (x : (Ps).obj n) :
    (r).f n ((inc).f n x) = 0 := by
  cases n with
  | ofNat n =>
    change cokernel j ⟶ I.X (Int.ofNat n) at x
    change CycleQ2GeometricSheafLocalIso.res (I.X n) h (freeOpenSections (I.X n) W (π ≫ x)) = 0
    rw [← freeOpenSections_naturality, ← Category.assoc, cokernel.condition, zero_comp, map_zero]
  | negSucc n => exact @Subsingleton.elim PUnit _ _ _

/-- A section represented by the actual support quotient has zero restriction
on the complement in each degree of the same injective resolution. -/
def quotientToKernel : KChainMap Ps (KComplex.ker r) :=
  factorToKernel inc r (restrict_composite I h)

theorem quotientToKernel_bijective (n : ℤ) : Function.Bijective ((quotientToKernel I h).f n) := by
  cases n with
  | negSucc n => exact ⟨fun _ _ _ => @Subsingleton.elim PUnit _ _ _, fun y => ⟨0, Subtype.ext (@Subsingleton.elim PUnit _ _ _)⟩⟩
  | ofNat n =>
    constructor
    · intro x y e
      apply (cancel_epi π).mp
      apply (freeOpenSections (I.X n) W).injective
      exact congrArg Subtype.val e
    · rintro ⟨y, hy⟩
      let t := (freeOpenSections (I.X n) W).symm y
      have ht : j ≫ t = 0 := by
        apply (freeOpenSections (I.X n) O).injective
        rw [freeOpenSections_naturality, map_zero]
        change (I.X n).obj.map (homOfLE h).op (freeOpenSections (I.X n) W t) = 0
        rw [show freeOpenSections (I.X n) W t = y from (freeOpenSections _ _).apply_symm_apply y]
        exact hy
      refine ⟨cokernel.desc j t ht, Subtype.ext ?_⟩
      change freeOpenSections (I.X n) W (π ≫ cokernel.desc j t ht) = y
      rw [cokernel.π_desc]
      exact (freeOpenSections (I.X n) W).apply_symm_apply y

/-- Under termwise injectivity, every section on the complement extends on
the ambient open at the same cochain degree. -/
theorem restrict_surjective [∀ n, Injective (I.X n)] (n : ℤ) : Function.Surjective ((r).f n) := by
  cases n with
  | negSucc n => exact fun y => ⟨0, @Subsingleton.elim PUnit _ _ _⟩
  | ofNat n =>
    intro y
    let t := (freeOpenSections (I.X n) O).symm y
    refine ⟨freeOpenSections (I.X n) W (Injective.factorThru t j), ?_⟩
    change CycleQ2GeometricSheafLocalIso.res (I.X n) h _ = _
    rw [← freeOpenSections_naturality, Injective.comp_factorThru]
    exact (freeOpenSections (I.X n) O).apply_symm_apply y

def quotientToFibre : KChainMap Ps (KComplex.fib r) :=
  (KComplex.kerToFib r).comp (quotientToKernel I h)

theorem quotientToFibre_qis [∀ n, Injective (I.X n)] : (quotientToFibre I h).IsQuasiIso :=
  (KComplex.kerToFib_isQuasiIso r (restrict_surjective I h)).comp
    (kChainMap_isQuasiIso_of_bijective _ (quotientToKernel_bijective I h))

theorem quotientToFibre_forget :
    (KComplex.fibProj r).comp (quotientToFibre I h) = inc :=
  forget_factorToKernel inc r (restrict_composite I h)

end CycleQ2ResolvedSupport
end
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open HodgeComputer.CechDeRham.SectionData CycleQ2CechModel CycleQ2KInjectiveSections
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2ClosedGraphSupport (complement support)
set_option quotPrecheck false
namespace CycleQ2ResolvedSupport
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{0}} (i : S ⟶ X) [IsClosedImmersion i]
  {J I : CochainComplex (AbSheaf (show TopCat from X)) ℤ}
  (f : J ⟶ I) [QuasiIso f] [I.IsKInjective] [I.IsStrictlyGE 0]
  (W : X.Opens) {m l : ℕ} (U : Fin m → X.Opens) (V : Fin l → X.Opens)
  (σ : Fin l → Fin m) (hσ : ∀ k, V k ≤ U (σ k))
  (hU : ∀ k, U k ≤ W) (hV : ∀ k, V k ≤ W ⊓ complement i)
local notation "h" => (show W ⊓ complement i ≤ W from inf_le_left)
local notation "Z" => ofSheafComplex I
local notation "q" => quotientToFibre I h

/-- Apply the actual support quotient, then augment both entries on the two
ordered families. The complement homotopy is the zero cochain in the resolution. -/
def toOrderedResolution : KChainMap (padded (sections (support i W) I))
    (KComplex.fib (refinement Z U V σ hσ).totMap) :=
  (KComplex.fibMap (augment Z U W hU) (augment Z V (W ⊓ complement i) hV)
    (restrict_augment Z U hU V σ hσ h hV)).comp q

/-- Transport the given graph morphism, with its original support quotient, to
an ordered relative Čech class for this resolution. -/
def orderedGraphClass (n : ℤ) (Γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
    (support i W) ⟶ (DerivedCategory.Q.obj J)⟦n⟧) :
    (KComplex.fib (refinement Z U V σ hσ).totMap).H n :=
  (toOrderedResolution (I := I) i W U V σ hσ hU hV).mapH n
    ((paddedH _ n).symm ((resolvedClassEquiv I f (support i W) n).symm Γ))

omit [I.IsKInjective] [I.IsStrictlyGE 0] in
theorem orderedGraphClass_qis [∀ n, Injective (I.X n)]
    (hu : W ≤ ⨆ k, U k) (hv : W ⊓ complement i ≤ ⨆ k, V k) :
    (toOrderedResolution (I := I) i W U V σ hσ hU hV).IsQuasiIso :=
  (KComplex.fibMap_isQuasiIso _ _ _ (injective_augmentation_at I U W hU hu)
    (injective_augmentation_at I V (W ⊓ complement i) hV hv)).comp (quotientToFibre_qis I h)

/-- If the two finite families cover their respective opens, the relative Čech class
of a nonzero derived graph morphism is nonzero in the same degree. -/
theorem orderedGraphClass_ne_zero [∀ n, Injective (I.X n)]
    (hu : W ≤ ⨆ k, U k) (hv : W ⊓ complement i ≤ ⨆ k, V k)
    (n : ℤ) (Γ : (DerivedCategory.singleFunctor (AbSheaf (show TopCat from X)) 0).obj
      (support i W) ⟶ (DerivedCategory.Q.obj J)⟦n⟧) (hΓ : Γ ≠ 0) :
    orderedGraphClass i f W U V σ hσ hU hV n Γ ≠ 0 := by
  let t := (resolvedClassEquiv I f (support i W) n).symm
  let p := (paddedH (sections (support i W) I) n).symm
  let b := (toOrderedResolution (I := I) i W U V σ hσ hU hV).mapH n
  have hb : Function.Injective b := (orderedGraphClass_qis (I := I) i W U V σ hσ hU hV hu hv n).injective
  intro hz
  have hpt : p (t Γ) = 0 := hb (hz.trans (map_zero b).symm)
  exact hΓ (t.injective ((p.injective (hpt.trans p.map_zero.symm)).trans t.map_zero.symm))

end CycleQ2ResolvedSupport
end

#print axioms CycleQ2ResolvedSupport.quotientToFibre_qis
#print axioms CycleQ2ResolvedSupport.quotientToFibre_forget
#print axioms CycleQ2ResolvedSupport.orderedGraphClass
#print axioms CycleQ2ResolvedSupport.orderedGraphClass_ne_zero
