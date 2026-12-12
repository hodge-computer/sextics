import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Proposal.GeometricLiteralNativeCotangent
import Proposal.GeometricLiteralProjectiveDualFamily
import Proposal.GeometricSurfaceNormalCharts
import Proposal.GeometricAffineKahlerSheaf
import Proposal.GeometricOpenDifferentialSheaf

/-!
# The restricted cotangent sheaf on affine charts

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Actual scheme pullback of an affine tilde module

The genuine global sections of affine scheme-module pushforward are
restriction of scalars through the original ring homomorphism. Taking
the mates of this natural isomorphism identifies the genuine scheme
pullback of a tilde module with the tilde of its actual tensor product.
-/

noncomputable section

namespace CycleQ2GeometricAffineModulePullback

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

variable {B C : CommRingCat.{0}} (ρ : B ⟶ C)

def pushforwardGlobalIso :
    Scheme.Modules.pushforward (Spec.map ρ) ⋙ moduleSpecΓFunctor (R := B) ≅
      moduleSpecΓFunctor (R := C) ⋙ ModuleCat.restrictScalars ρ.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine LinearEquiv.toModuleIso
      (X₁ := (moduleSpecΓFunctor (R := B)).obj
        ((Scheme.Modules.pushforward (Spec.map ρ)).obj M))
      (X₂ := (ModuleCat.restrictScalars ρ.hom).obj ((moduleSpecΓFunctor (R := C)).obj M))
      { toFun := fun m => m
        invFun := fun m => m
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun b m => ?_ }
    change (Spec.map ρ).appTop ((Scheme.ΓSpecIso B).inv b) • (show Γ(M, ⊤) from m) =
      (Scheme.ΓSpecIso C).inv (ρ b) • (show Γ(M, ⊤) from m)
    exact congrArg (fun c : Γ(Spec C, ⊤) => c • (show Γ(M, ⊤) from m))
      (congrArg (fun f => f b) (Scheme.ΓSpecIso_inv_naturality ρ)).symm
  · intro M N f
    ext m
    rfl

def pullbackTildeIso :
    tilde.functor B ⋙ Scheme.Modules.pullback (Spec.map ρ) ≅
      ModuleCat.extendScalars ρ.hom ⋙ tilde.functor C :=
  ((conjugateIsoEquiv
    ((tilde.adjunction (R := B)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ρ)))
    ((ModuleCat.extendRestrictScalarsAdj ρ.hom).comp (tilde.adjunction (R := C)))).symm
      (pushforwardGlobalIso ρ)).symm

/-- The isomorphism respects the units of the genuine scheme pullback
and tensor-product adjunctions, fixing its original-element normalization. -/
theorem pullbackTilde_unit (M : ModuleCat B) :
    ((ModuleCat.extendRestrictScalarsAdj ρ.hom).comp (tilde.adjunction (R := C))).unit.app M ≫
        (pushforwardGlobalIso ρ).inv.app
          ((tilde.functor C).obj ((ModuleCat.extendScalars ρ.hom).obj M)) =
      ((tilde.adjunction (R := B)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ρ))).unit.app M ≫
        (Scheme.Modules.pushforward (Spec.map ρ) ⋙ moduleSpecΓFunctor (R := B)).map
          ((pullbackTildeIso ρ).hom.app M) :=
  unit_conjugateEquiv_symm
    ((ModuleCat.extendRestrictScalarsAdj ρ.hom).comp (tilde.adjunction (R := C)))
    ((tilde.adjunction (R := B)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ρ)))
    (pushforwardGlobalIso ρ).inv M

/-- On an original global module element, the actual pullback unit is
carried to the literal tensor-product unit and the original tilde map. -/
theorem pullbackTilde_unit_apply (M : ModuleCat B) (m : M) :
    ((pullbackTildeIso ρ).hom.app M).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ρ)).unit.app
          (tilde (R := B) M)).val.app (op ⊤) (tilde.toOpen (R := B) M ⊤ m)) =
      tilde.toOpen (R := C) ((ModuleCat.extendScalars ρ.hom).obj M) ⊤
        ((ModuleCat.extendRestrictScalarsAdj ρ.hom).unit.app M m) := by
  have h := congrArg (fun f => f m) (pullbackTilde_unit ρ M)
  exact h.symm

end CycleQ2GeometricAffineModulePullback

end

/-!
## The canonical restricted cotangent sheaf of the original deformation

The total differential sheaf is formed from the actual complex structure
of the original Proj deformation. Its genuine scheme-module pullback to
the original closed surface is the restricted cotangent sheaf. The
canonical differential morphism and the actual pullback/pushforward
adjunction construct its reduction map to the original differential
sheaf. No global cotangent exactness or comparison is assumed here.
-/

noncomputable section

namespace CycleQ2LiteralProjectiveCotangent

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2CartierProjectiveCover CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveComplexSplittings CycleQ2LiteralProjectiveDeformationCover
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineChartSections
  CycleQ2GeometricSchemeDifferentialMap

abbrev ClosedSurface := projectiveSurface 57 1

def totalGlobalCoefficient : ℂ →+* Γ(projectiveDeformation,⊤) :=
  schemeCoefficient deformationToComplex

def totalDifferentialSheaf : projectiveDeformation.Modules :=
  differentialSheaf projectiveDeformation.sheaf totalGlobalCoefficient

def restrictedCotangentSheaf : ClosedSurface.Modules :=
  (Scheme.Modules.pullback closedFiber).obj totalDifferentialSheaf

abbrev originalDifferentialSheaf : ClosedSurface.Modules :=
  CycleQ2GeometricSurfaceCoefficients.projectiveDifferentialSheaf 57 1

theorem closedFiber_coefficient (U : projectiveDeformation.Opens) (c : ℂ) :
    closedFiber.app U (coefficientOn projectiveDeformation.sheaf totalGlobalCoefficient U c) =
      coefficientOn ClosedSurface.sheaf
        (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) (closedFiber ⁻¹ᵁ U) c := by
  have he : schemeCoefficient (closedFiber ≫ deformationToComplex) =
      CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1 :=
    congrArg (fun f : ClosedSurface ⟶ Spec (CommRingCat.of ℂ) => schemeCoefficient f)
      closedFiber_overComplex
  exact (coefficientOn_app closedFiber deformationToComplex U c).trans
    (congrArg (fun cX : ℂ →+* Γ(ClosedSurface,⊤) =>
      coefficientOn ClosedSurface.sheaf cX (closedFiber ⁻¹ᵁ U) c) he)

def pushedCotangentReduction :
    totalDifferentialSheaf ⟶ (Scheme.Modules.pushforward closedFiber).obj originalDifferentialSheaf :=
  schemeDifferentialMap closedFiber
    (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1)
    totalGlobalCoefficient closedFiber_coefficient

def cotangentReduction : restrictedCotangentSheaf ⟶ originalDifferentialSheaf :=
  ((Scheme.Modules.pullbackPushforwardAdjunction closedFiber).homEquiv
    totalDifferentialSheaf originalDifferentialSheaf).symm pushedCotangentReduction

theorem cotangentReduction_adjunct :
    (Scheme.Modules.pullbackPushforwardAdjunction closedFiber).homEquiv
        totalDifferentialSheaf originalDifferentialSheaf cotangentReduction =
      pushedCotangentReduction :=
  ((Scheme.Modules.pullbackPushforwardAdjunction closedFiber).homEquiv
    totalDifferentialSheaf originalDifferentialSheaf).apply_symm_apply _

theorem pushedCotangentReduction_D (U : projectiveDeformation.Opens)
    (a : Γ(projectiveDeformation,U)) :
    pushedCotangentReduction.val.app (op U)
        ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d a) =
      (universalDifferential ClosedSurface.sheaf
        (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1)).d (closedFiber.app U a) :=
  schemeDifferentialMap_D closedFiber
    (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1)
    totalGlobalCoefficient closedFiber_coefficient U a

theorem pushedCotangentReduction_ideal (U : projectiveDeformation.Opens)
    (a : RingHom.ker (closedFiber.app U).hom) :
    pushedCotangentReduction.val.app (op U)
      ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d (a : Γ(projectiveDeformation,U))) = 0 :=
  schemeDifferentialMap_ideal closedFiber
    (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1)
    totalGlobalCoefficient closedFiber_coefficient U a

end CycleQ2LiteralProjectiveCotangent

end

/-!
## The canonical restricted cotangent sheaf on the original native charts

The actual affine Proj maps and original reduction square identify the
canonical scheme-module pullback with the tilde of the literal tensor
module ClosedRing tensor_ThickRing Omega(ThickRing/C). Both differential
sheaf comparisons are universal and use the original complex coefficients.
-/

noncomputable section

namespace CycleQ2LiteralAffineCotangent

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2CartierSurfaceGrading CycleQ2LiteralGradedDeformation
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveComplexSplittings
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralProjectiveCotangent CycleQ2LiteralNativeCotangent
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineChartSections
  CycleQ2GeometricAffineDifferentialSheaf CycleQ2GeometricAffineKahlerSheaf
  CycleQ2GeometricAffineModulePullback CycleQ2GeometricOpenDifferentialSheaf

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

abbrev thickAffineMap (s : Finset Vertex) (hs : s.Nonempty) :
    Spec (CommRingCat.of (ThickRing s)) ⟶ projectiveDeformation :=
  Proj.awayι deformationGrade (thickProduct s) (thickProduct_homogeneous s) (productDegree_pos hs)

abbrev closedAffineMap (s : Finset Vertex) (hs : s.Nonempty) :
    Spec (CommRingCat.of (ClosedRing s)) ⟶ ClosedSurface :=
  Proj.awayι (surfaceGrade 57 1) (closedProduct s)
    (closedProduct_homogeneous s) (productDegree_pos hs)

theorem affineCoefficient_square {Y : Scheme.{0}} {A : Type} [CommRing A] [Algebra ℂ A]
    (j : Spec (CommRingCat.of A) ⟶ Y) (f : Y ⟶ Spec (CommRingCat.of ℂ))
    (h : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (U : Y.Opens) (c : ℂ) :
    j.app U (coefficientOn Y.sheaf (schemeCoefficient f) U c) =
      coefficientOn (Spec.structureSheaf A) (affineCoefficient A) (j ⁻¹ᵁ U) c := by
  have he : schemeCoefficient (j ≫ f) = affineCoefficient A :=
    (congrArg (fun g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) =>
      schemeCoefficient g) h).trans
      (congrArg CommRingCat.Hom.hom (affineCoefficient_structureMorphism A).symm)
  exact (coefficientOn_app j f U c).trans
    (congrArg (fun cX : ℂ →+* Γ(Spec (CommRingCat.of A), ⊤) =>
      coefficientOn (Spec.structureSheaf A) cX (j ⁻¹ᵁ U) c) he)

theorem thickAffine_coefficient (s : Finset Vertex) (hs : s.Nonempty)
    (U : projectiveDeformation.Opens) (c : ℂ) :
    (thickAffineMap s hs).app U (coefficientOn projectiveDeformation.sheaf totalGlobalCoefficient U c) =
      coefficientOn (Spec.structureSheaf (ThickRing s)) (affineCoefficient (ThickRing s))
        (thickAffineMap s hs ⁻¹ᵁ U) c :=
  affineCoefficient_square (thickAffineMap s hs) deformationToComplex (thickCoefficient_scheme s hs) U c

theorem closedAffine_coefficient (s : Finset Vertex) (hs : s.Nonempty)
    (U : ClosedSurface.Opens) (c : ℂ) :
    (closedAffineMap s hs).app U
        (coefficientOn ClosedSurface.sheaf
          (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) U c) =
      coefficientOn (Spec.structureSheaf (ClosedRing s)) (affineCoefficient (ClosedRing s))
        (closedAffineMap s hs ⁻¹ᵁ U) c :=
  affineCoefficient_square (closedAffineMap s hs)
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1)
    (closedCoefficient_scheme s hs) U c

def thickDifferentialIso (s : Finset Vertex) (hs : s.Nonempty) :
    (Scheme.Modules.pullback (thickAffineMap s hs)).obj totalDifferentialSheaf ≅
      kahlerTilde (A := ThickRing s) :=
  pullbackOpenDifferentialIso (thickAffineMap s hs)
      (affineCoefficient (ThickRing s)) totalGlobalCoefficient (thickAffine_coefficient s hs) ≪≫
    affineKahlerIso

def closedDifferentialIso (s : Finset Vertex) (hs : s.Nonempty) :
    (Scheme.Modules.pullback (closedAffineMap s hs)).obj originalDifferentialSheaf ≅
      kahlerTilde (A := ClosedRing s) :=
  pullbackOpenDifferentialIso (closedAffineMap s hs)
      (affineCoefficient (ClosedRing s))
      (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1)
      (closedAffine_coefficient s hs) ≪≫ affineKahlerIso

def nativeTensorModuleIso (s : Finset Vertex) :
    (ModuleCat.extendScalars (nativeReduction s)).obj
        (ModuleCat.of (ThickRing s) (KaehlerDifferential ℂ (ThickRing s))) ≅
      ModuleCat.of (ClosedRing s) (NativeCotangent s) := Iso.refl _

abbrev nativeCotangentTilde (s : Finset Vertex) :=
  tilde (R := CommRingCat.of (ClosedRing s)) (ModuleCat.of (ClosedRing s) (NativeCotangent s))

/-- This identifies the original canonical global sheaf with the original
native tensor module on every actual nonempty finite intersection chart. -/
def nativeCotangentIso (s : Finset Vertex) (hs : s.Nonempty) :
    (Scheme.Modules.pullback (closedAffineMap s hs)).obj restrictedCotangentSheaf ≅
      nativeCotangentTilde s :=
  (Scheme.Modules.pullbackComp (closedAffineMap s hs) closedFiber).app totalDifferentialSheaf ≪≫
    (Scheme.Modules.pullbackCongr (nativeReduction_scheme_square s hs)).app totalDifferentialSheaf ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (nativeReduction s)))
      (thickAffineMap s hs)).app totalDifferentialSheaf).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (nativeReduction s)))).mapIso
      (thickDifferentialIso s hs) ≪≫
    (pullbackTildeIso (CommRingCat.ofHom (nativeReduction s))).app
      (ModuleCat.of (ThickRing s) (KaehlerDifferential ℂ (ThickRing s))) ≪≫
    (tilde.functor (CommRingCat.of (ClosedRing s))).mapIso (nativeTensorModuleIso s)

end CycleQ2LiteralAffineCotangent

end
