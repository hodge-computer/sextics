import Proposal.GenericRelativeSectionAlgebra
import Proposal.GeometricAffineChartSections
import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# Actual affine-chart functions over their coefficient field

Exact dependency extraction from the pinned aa6b96f proposal.
The original public declarations and mathematical normalizations are retained.
Verification and any ordinary-option elaboration repairs are recorded separately
in recovery/actual-volume-extraction.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2RelativeSectionPullback

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CycleQ2SmoothRelativeFrames CycleQ2RelativeAffineOverlap

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K))
  (q : Y ⟶ X) (hq : q ≫ f = g)

def sectionPull (U : X.Opens) (V : Y.Opens) (h : V ≤ q ⁻¹ᵁ U) :
    letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
    letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
    Γ(X, U) →ₐ[K] Γ(Y, V) := by
  letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
  letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
  refine { toRingHom := (q.appLE U V h).hom, commutes' := ?_ }
  intro a
  unfold sectionCoefficients
  change (((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ U _) ≫ q.appLE U V h) a =
    ((Scheme.ΓSpecIso _).inv ≫ g.appLE ⊤ V _) a
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, hq]

theorem sectionPull_restrict_source {U : X.Opens} {V W : Y.Opens}
    (h : V ≤ q ⁻¹ᵁ U) (j : W ≤ V) :
    letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
    letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
    letI : Algebra K Γ(Y, W) := (sectionCoefficients g W).toAlgebra
    (restrict g j).comp (sectionPull f g q hq U V h) =
      sectionPull f g q hq U W (j.trans h) := by
  letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
  letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
  letI : Algebra K Γ(Y, W) := (sectionCoefficients g W).toAlgebra
  apply AlgHom.ext
  intro a
  exact congrArg (fun z : Γ(X,U) ⟶ Γ(Y,W) => z a) (q.appLE_map h (homOfLE j).op)

theorem sectionPull_restrict_target {U U' : X.Opens} {V : Y.Opens}
    (h : V ≤ q ⁻¹ᵁ U') (j : U' ≤ U) :
    letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
    letI : Algebra K Γ(X, U') := (sectionCoefficients f U').toAlgebra
    letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
    (sectionPull f g q hq U' V h).comp (restrict f j) =
      sectionPull f g q hq U V (h.trans ((Opens.map q.base).map (homOfLE j)).le) := by
  letI : Algebra K Γ(X, U) := (sectionCoefficients f U).toAlgebra
  letI : Algebra K Γ(X, U') := (sectionCoefficients f U').toAlgebra
  letI : Algebra K Γ(Y, V) := (sectionCoefficients g V).toAlgebra
  apply AlgHom.ext
  intro a
  exact congrArg (fun z : Γ(X,U) ⟶ Γ(Y,V) => z a) (q.map_appLE h (homOfLE j).op)

end CycleQ2RelativeSectionPullback


namespace CycleQ2GenericAffineKahlerLocalization
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

abbrev X := Spec (CommRingCat.of A)

abbrev p : X A ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

abbrev basic (f : A) : (X A).Opens := PrimeSpectrum.basicOpen f

abbrev B (U : (X A).Opens) := Γ(X A,U)

local instance sectionsAlgebra (U : (X A).Opens) : Algebra A (B A U) :=
  StructureSheaf.openAlgebra A (op U)

local instance coefficientsAlgebra (U : (X A).Opens) : Algebra k (B A U) :=
  (sectionCoefficients (p k A) U).toAlgebra

theorem sectionCoefficients_affine (U : (X A).Opens) (c : k) :
    sectionCoefficients (p k A) U c = algebraMap A (B A U) (algebraMap k A c) := by
  have e := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
  let j := (X A).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  change (((Scheme.ΓSpecIso _).inv ≫ (p k A).appTop) ≫ j) c = _
  rw [← e,Category.assoc]
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ j =
      CommRingCat.ofHom (algebraMap A (B A U)) :=
    StructureSheaf.algebraMap_self_map A (op U) (op ⊤) (homOfLE (show U ≤ ⊤ from le_top)).op
  exact ConcreteCategory.congr_hom h (algebraMap k A c)


end CycleQ2GenericAffineKahlerLocalization

namespace CycleQ2RelativeAffineChartSections
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CycleQ2GeometricAffineChartSections
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2GenericAffineKahlerLocalization (p)
open CycleQ2RelativeSectionPullback (sectionPull)
attribute [local instance] CycleQ2GenericAffineKahlerLocalization.sectionsAlgebra
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {X : Scheme.{0}} {U : X.Opens}
  (e : U.toScheme ≅ Spec (CommRingCat.of A))
  (f : X ⟶ Spec (CommRingCat.of k))
  (h : e.inv ≫ U.ι ≫ f = p k A)

include h in
theorem chartSectionIso_coefficients (V : Over U) (c : k) :
    (chartSectionIso e V).hom (sectionCoefficients f V.left c) =
      algebraMap A Γ(Spec (CommRingCat.of A),(chartOpensEquiv e).functor.obj V)
        (algebraMap k A c) := by
  let j := e.inv ≫ U.ι
  let W : (Spec (CommRingCat.of A)).Opens := j ⁻¹ᵁ V.left
  letI : Algebra k Γ(X,V.left) := (sectionCoefficients f V.left).toAlgebra
  letI : Algebra k Γ(Spec (CommRingCat.of A),W) :=
    (sectionCoefficients (p k A) W).toAlgebra
  have hj : j ≫ f = p k A := by simpa only [j,Category.assoc] using h
  have hc := (sectionPull f (p k A) j hj V.left W le_rfl).commutes c
  change j.appLE V.left W le_rfl (sectionCoefficients f V.left c) =
    sectionCoefficients (p k A) W c at hc
  rw [Scheme.Hom.appLE_eq_app] at hc
  exact hc.trans (CycleQ2GenericAffineKahlerLocalization.sectionCoefficients_affine k A W c)

include h in
/-- Actual affine chart functions preserve the relative coefficient
field on every subopen, over an arbitrary field. -/
theorem chartSection_coefficients (V : Over U) (c : k) :
    chartSection e V (algebraMap k A c) = sectionCoefficients f V.left c := by
  apply (ConcreteCategory.bijective_of_isIso (chartSectionIso e V).hom).injective
  change (chartSectionIso e V).hom ((chartSectionIso e V).inv
    (algebraMap A Γ(Spec (CommRingCat.of A),(chartOpensEquiv e).functor.obj V)
      (algebraMap k A c))) = _
  rw [Iso.inv_hom_id_apply,chartSectionIso_coefficients e f h]

def chartAlgHom (V : Over U) :
    letI : Algebra k Γ(X,V.left) := (sectionCoefficients f V.left).toAlgebra
    A →ₐ[k] Γ(X,V.left) := by
  letI : Algebra k Γ(X,V.left) := (sectionCoefficients f V.left).toAlgebra
  exact { toRingHom := chartSection e V
          commutes' := chartSection_coefficients e f h V }


end CycleQ2RelativeAffineChartSections
end
#print axioms CycleQ2RelativeAffineChartSections.chartAlgHom
#print axioms CycleQ2GenericAffineKahlerLocalization.sectionCoefficients_affine
