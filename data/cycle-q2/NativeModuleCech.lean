import Proposal.GeometricCechSectionComparison
import Proposal.GenericRelativeSectionAlgebra
import Proposal.GeometricHodgeThreefold
import Proposal.GeometricModuleSectionLimits

/-!
# Structural-field-linear ordered Čech rows of the original module sheaves

SOURCE-ONLY: elaboration and independent kernel replay are pending.

These are the original section modules and original module restrictions on
all ordered tuples. The shared SectionData differential proves d² = 0.
Original sheaf morphisms induce the displayed coefficient-linear chain maps.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SharedNativeConormalFaces

open AlgebraicGeometry
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

@[instance_reducible] def structuralModule (M : (threefold φ).Modules)
    (W : (threefold φ).Opens) : Module K Γ(M,W) :=
  Module.compHom _ (sectionCoefficients (toBase φ) W)

end CycleQ2SharedNativeConormalFaces

namespace CycleQ2NativeConormalCech

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_refl moduleRes_comp moduleRes_app)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

/-- Original module restriction with its genuine structural-field linearity. -/
def moduleRestriction (M : (threefold φ).Modules)
    {V W : (threefold φ).Opens} (h : W ≤ V) : Γ(M,V) →ₗ[K] Γ(M,W) where
  toFun := moduleRes M h
  map_add' := (moduleRes M h).map_add
  map_smul' a x := by
    change moduleRes M h (sectionCoefficients (toBase φ) V a • x) =
      sectionCoefficients (toBase φ) W a • moduleRes M h x
    letI : Algebra K Γ(threefold φ,V) := (sectionCoefficients (toBase φ) V).toAlgebra
    letI : Algebra K Γ(threefold φ,W) := (sectionCoefficients (toBase φ) W).toAlgebra
    have hc := (CycleQ2RelativeAffineOverlap.restrict (toBase φ) h).commutes a
    change (threefold φ).presheaf.map (homOfLE h).op
      (sectionCoefficients (toBase φ) V a) = sectionCoefficients (toBase φ) W a at hc
    exact (Scheme.Modules.map_smul M (homOfLE h)
      (sectionCoefficients (toBase φ) V a) x).trans
        (congrArg (fun r : Γ(threefold φ,W) => r • moduleRes M h x) hc)

/-- The published general SectionData construction, applied to the actual
module sheaf with zero internal differential. Its Čech differential remains
the original alternating sum of module restrictions. -/
def moduleData (M : (threefold φ).Modules) : SectionData K (threefold φ) where
  obj W _ := Γ(M,W)
  d _ _ := 0
  dd _ _ := by simp
  res h _ := moduleRestriction φ M h
  identity W _ x := moduleRes_refl M W x
  comp h g _ x := moduleRes_comp M g h x
  natural _ _ _ := by simp

abbrev moduleCochains (M : (threefold φ).Modules) (q : ℕ) :=
  (moduleData φ M).cochains (coordinateOpen φ) 0 q

def moduleDiff (M : (threefold φ).Modules) (q : ℕ) :
    moduleCochains φ M q →ₗ[K] moduleCochains φ M (q + 1) :=
  (moduleData φ M).faceDiff (coordinateOpen φ) 0 q

def moduleComplex (M : (threefold φ).Modules) : KComplex K :=
  KComplex.ofNat (moduleCochains φ M) (moduleDiff φ M)
    ((moduleData φ M).faceDiff_comp_faceDiff (coordinateOpen φ) 0)

theorem moduleDiff_comp (M : (threefold φ).Modules) (q : ℕ)
    (c : moduleCochains φ M q) :
    moduleDiff φ M (q + 1) (moduleDiff φ M q c) = 0 :=
  LinearMap.congr_fun
    ((moduleData φ M).faceDiff_comp_faceDiff (coordinateOpen φ) 0 q) c

def moduleHomLinear {M N : (threefold φ).Modules} (f : M ⟶ N)
    (W : (threefold φ).Opens) : Γ(M,W) →ₗ[K] Γ(N,W) where
  toFun := f.app W
  map_add' := (f.app W).hom.map_add
  map_smul' a x := by
    change f.app W (sectionCoefficients (toBase φ) W a • x) =
      sectionCoefficients (toBase φ) W a • f.app W x
    exact Scheme.Modules.Hom.app_smul f _ _

def moduleHomCochain {M N : (threefold φ).Modules} (f : M ⟶ N) (q : ℕ) :
    moduleCochains φ M q →ₗ[K] moduleCochains φ N q :=
  LinearMap.pi fun α =>
    (moduleHomLinear φ f (opensInter (coordinateOpen φ) α)).comp (LinearMap.proj α)

theorem moduleHomCochain_comm {M N : (threefold φ).Modules} (f : M ⟶ N)
    (q : ℕ) (c : moduleCochains φ M q) :
    moduleDiff φ N q (moduleHomCochain φ f q c) =
      moduleHomCochain φ f (q + 1) (moduleDiff φ M q c) := by
  funext α
  change (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes N (opensInter_le_face (coordinateOpen φ) α j)
        (f.app _ (c (α ∘ j.succAbove)))) =
    f.app _ (∑ j : Fin (q + 2), (-1 : ℤ)^j.val •
      moduleRes M (opensInter_le_face (coordinateOpen φ) α j) (c (α ∘ j.succAbove)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun z => (-1 : ℤ)^j.val • z)
    (moduleRes_app f (opensInter_le_face (coordinateOpen φ) α j)
      (c (α ∘ j.succAbove)))

/-- A genuine module-sheaf morphism induces a map on the actual ordered
Čech rows, with the same scalar field and restrictions. -/
def moduleHomChain {M N : (threefold φ).Modules} (f : M ⟶ N) :
    KChainMap (moduleComplex φ M) (moduleComplex φ N) where
  f n := match n with
    | .ofNat q => moduleHomCochain φ f q
    | .negSucc _ => 0
  comm n := match n with
    | .ofNat q => LinearMap.ext (moduleHomCochain_comm φ f q)
    | .negSucc 0 => LinearMap.ext fun _ => (moduleHomCochain φ f 0).map_zero.symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ => rfl

theorem moduleHomChain_comp {L M N : (threefold φ).Modules} (f : L ⟶ M) (g : M ⟶ N) :
    moduleHomChain φ (f ≫ g) = (moduleHomChain φ g).comp (moduleHomChain φ f) := by
  ext n x
  cases n with
  | ofNat q => rfl
  | negSucc q => rfl

end CycleQ2NativeConormalCech

#print axioms CycleQ2NativeConormalCech.moduleComplex
#print axioms CycleQ2NativeConormalCech.moduleHomChain
#print axioms CycleQ2NativeConormalCech.moduleHomChain_comp
