import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Proposal.GeometricLiteralAffineCotangent
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Proposal.GeometricAffineCotangentReduction
import Proposal.GeometricLiteralCotangentEpsilon
import Proposal.GeometricOpenCoverAdditiveExactness
import Proposal.GeometricLiteralCotangentEpsilonMap

/-!
# The cotangent exact sequence of the first-order deformation

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Descent of module exactness along an open cover

A covering family of open immersions jointly detects equality of scheme
module morphisms. This detects epimorphisms and monomorphisms. Pullback
preserves cokernels, so the monomorphism criterion for the map out of
the cokernel also detects exactness of a short complex.
-/

noncomputable section

namespace CycleQ2GeometricOpenCoverModuleExactness

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

variable {ι : Type} {X : Scheme.{0}} {V : ι → Scheme.{0}}
  (j : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (cover : (⨆ i, (j i).opensRange) = ⊤)

include cover

/-- Pullbacks along a jointly covering family of open immersions
jointly detect equality of module maps. -/
theorem hom_ext_of_open_pullbacks {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback (j i)).map f =
      (Scheme.Modules.pullback (j i)).map g) : f = g := by
  have hr (i : ι) : (Scheme.Modules.restrictFunctor (j i)).map f =
      (Scheme.Modules.restrictFunctor (j i)).map g := by
    let e := Scheme.Modules.restrictFunctorIsoPullback (j i)
    apply (cancel_mono (e.hom.app N)).mp
    exact (e.hom.naturality f).trans
      ((congrArg (e.hom.app M ≫ ·) (h i)).trans (e.hom.naturality g).symm)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  have hx' : x ∈ (⨆ i, (j i).opensRange) := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  let W := (j i) ⁻¹ᵁ U.unop
  have hw : (j i) ''ᵁ W ≤ U.unop := (j i).image_preimage_le U.unop
  refine ⟨(j i) ''ᵁ W, hw, ?_, ?_⟩
  · change x ∈ (j i) ''ᵁ (j i) ⁻¹ᵁ U.unop
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact ⟨hi, hx⟩
  · change N.val.map (homOfLE hw).op (f.val.app U s) =
      N.val.map (homOfLE hw).op (g.val.app U s)
    rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
    exact congrArg (fun k : (Scheme.Modules.restrictFunctor (j i)).obj M ⟶
      (Scheme.Modules.restrictFunctor (j i)).obj N =>
        k.val.app (op W) (M.val.map (homOfLE hw).op s)) (hr i)

theorem epi_of_open_pullbacks {M N : X.Modules} (q : M ⟶ N)
    (hq : ∀ i, Epi ((Scheme.Modules.pullback (j i)).map q)) : Epi q := by
  constructor
  intro Z f g h
  apply hom_ext_of_open_pullbacks j cover
  intro i
  let F := Scheme.Modules.pullback (j i)
  let := hq i
  apply (cancel_epi (F.map q)).mp
  exact (F.map_comp q f).symm.trans ((congrArg F.map h).trans (F.map_comp q g))

theorem mono_of_open_pullbacks {M N : X.Modules} (q : M ⟶ N)
    (hq : ∀ i, Mono ((Scheme.Modules.pullback (j i)).map q)) : Mono q := by
  constructor
  intro Z f g h
  apply hom_ext_of_open_pullbacks j cover
  intro i
  let F := Scheme.Modules.pullback (j i)
  let := hq i
  apply (cancel_mono (F.map q)).mp
  exact (F.map_comp f q).symm.trans ((congrArg F.map h).trans (F.map_comp g q))

theorem exact_of_open_pullbacks (S : ShortComplex X.Modules)
    (h : ∀ i, (S.map (Scheme.Modules.pullback (j i))).Exact) : S.Exact := by
  apply S.exact_iff_mono_cokernel_desc.mpr
  apply mono_of_open_pullbacks j cover
  intro i
  let F := Scheme.Modules.pullback (j i)
  apply (mono_comp_iff_of_isIso (cokernelComparison S.f F) _).mp
  rw [cokernelComparison_map_desc]
  exact (h i).mono_cokernelDesc

theorem shortExact_of_open_pullbacks (S : ShortComplex X.Modules)
    (h : ∀ i, (S.map (Scheme.Modules.pullback (j i))).ShortExact) : S.ShortExact :=
  ShortComplex.ShortExact.mk'
    (exact_of_open_pullbacks j cover S fun i => (h i).exact)
    (mono_of_open_pullbacks j cover S.f fun i => (h i).mono_f)
    (epi_of_open_pullbacks j cover S.g fun i => (h i).epi_g)

end CycleQ2GeometricOpenCoverModuleExactness

end

/-!
## Split exactness of the native affine cotangent sheaf sequence

The two arrows are induced by the original epsilon inclusion and cotangent
reduction. Each admissible splitting gives an explicit retraction and section
of these arrows. Applying the additive tilde functor preserves that splitting
on the spectrum of the native closed ring.
-/

noncomputable section

namespace CycleQ2LiteralCotangentAffineExact

open CategoryTheory AlgebraicGeometry CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionKernel CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralNativeCotangent
  CycleQ2GeometricSquareZeroReducedCotangent

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def nativeComplex (s : Finset Vertex) : ShortComplex (ModuleCat.{0} (ClosedRing s)) :=
  ShortComplex.mk
    (X₁ := ModuleCat.of (ClosedRing s) (ClosedRing s))
    (X₂ := ModuleCat.of (ClosedRing s) (NativeCotangent s))
    (X₃ := ModuleCat.of (ClosedRing s) (KaehlerDifferential ℂ (ClosedRing s)))
    (ModuleCat.ofHom (nativeEpsilonInclusion s)) (ModuleCat.ofHom (nativeCotangentReduction s))
    (ModuleCat.hom_ext (LinearMap.ext (fun x =>
      reductionMap_epsilonInclusion (K := ℂ) (epsilonKernelEquiv s) x)))

def nativeSplitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    (nativeComplex s).Splitting where
  r := ModuleCat.ofHom (nativeCotangentRetraction s a ha)
  s := ModuleCat.ofHom (nativeCotangentSplitting s a ha)
  f_r := ModuleCat.hom_ext (LinearMap.ext (nativeEpsilonInclusion_retraction s a ha))
  s_g := ModuleCat.hom_ext (nativeCotangentReduction_splitting s a ha)
  id := by
    apply ModuleCat.hom_ext
    change (nativeEpsilonInclusion s).comp (nativeCotangentRetraction s a ha) +
      (nativeCotangentSplitting s a ha).comp (nativeCotangentReduction s) = LinearMap.id
    rw [add_comm]
    exact split_reconstruction (epsilonKernelEquiv s) (projectiveSplittingAlgHom s a ha)
      (projectiveSplittingAlgHom_reduction s a ha)

private def tildeComplex (R : CommRingCat.{0}) (S : ShortComplex (ModuleCat.{0} R)) :
    ShortComplex (Spec R).Modules := by
  letI : (tilde.functor R).PreservesZeroMorphisms := ⟨fun _ _ => tilde.map_zero⟩
  exact S.map (tilde.functor R)

private def tildeSplitting (R : CommRingCat.{0}) {S : ShortComplex (ModuleCat.{0} R)}
    (t : S.Splitting) : (tildeComplex R S).Splitting := t.map (tilde.functor R)

def nativeTildeComplex (s : Finset Vertex) :
    ShortComplex (Scheme.Modules.{0} (Spec (CommRingCat.of (ClosedRing s)))) :=
  tildeComplex (CommRingCat.of (ClosedRing s)) (nativeComplex s)

theorem nativeTildeComplex_f (s : Finset Vertex) :
    (nativeTildeComplex s).f = tilde.map (R := CommRingCat.of (ClosedRing s))
      (show ModuleCat.of (ClosedRing s) (ClosedRing s) ⟶ ModuleCat.of (ClosedRing s) (NativeCotangent s)
        from ModuleCat.ofHom (nativeEpsilonInclusion s)) := rfl

theorem nativeTildeComplex_g (s : Finset Vertex) :
    (nativeTildeComplex s).g = tilde.map (R := CommRingCat.of (ClosedRing s))
      (show ModuleCat.of (ClosedRing s) (NativeCotangent s) ⟶
        ModuleCat.of (ClosedRing s) (KaehlerDifferential ℂ (ClosedRing s))
        from ModuleCat.ofHom (nativeCotangentReduction s)) := rfl

def nativeTildeSplitting (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    (nativeTildeComplex s).Splitting :=
  tildeSplitting (CommRingCat.of (ClosedRing s)) (S := nativeComplex s) (nativeSplitting s a ha)

theorem nativeTildeShortExact (s : Finset Vertex) (hs : s.Nonempty) :
    (nativeTildeComplex s).ShortExact := by
  obtain ⟨⟨a, i⟩, h⟩ := hs
  exact (nativeTildeSplitting s a ⟨i, h⟩).shortExact

end CycleQ2LiteralCotangentAffineExact

end

/-!
## The original canonical cotangent reduction on every native chart

The original global cotangent reduction, restricted through the actual
closed affine Proj chart, is identified with the tilde of the original
native tensor reduction. The proof uses the actual commuting scheme
square, canonical differential-map composition, and the fixed affine
pullback normalization.
-/

noncomputable section

namespace CycleQ2LiteralCotangentReduction

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralProjectiveIntersectionComplex
  CycleQ2LiteralProjectiveDeformation CycleQ2LiteralProjectiveCotangent
  CycleQ2LiteralNativeCotangent CycleQ2LiteralAffineCotangent
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineDifferentialSheaf
  CycleQ2GeometricAffineKahlerSheaf CycleQ2GeometricAffineModulePullback
  CycleQ2GeometricSchemeCotangentMaps CycleQ2GeometricAffineCotangentReduction

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def nativeTensorReductionTilde (s : Finset Vertex) :
    nativeCotangentTilde s ⟶ kahlerTilde (A := ClosedRing s) :=
  tilde.map (ModuleCat.ofHom (nativeCotangentReduction s))

theorem tensorReductionTilde_eq_native (s : Finset Vertex) :
    ((tilde.functor (CommRingCat.of (ClosedRing s))).mapIso (nativeTensorModuleIso s)).hom ≫
        nativeTensorReductionTilde s = tensorReductionTilde (nativeReductionAlgHom s) := by
  simp only [nativeTensorModuleIso, Functor.mapIso_refl, Iso.refl_hom, Category.id_comp]
  rfl

private theorem compareChartMaps {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {B B' B'' : C} {X U V T N P Q Y : D}
    (e₁ : X ≅ U) (e₂ : U ≅ V) (e₃ : F.obj B ≅ V)
    (e : B ≅ B'') (j : B ⟶ B') (d : B' ≅ B'') (he : e.hom = j ≫ d.hom)
    (t : F.obj B'' ≅ T) (v : T ≅ N) (n : N ⟶ Q) (u : T ⟶ Q) (hv : v.hom ≫ n = u)
    (r : F.obj B' ⟶ P) (δ : P ≅ Q) (hr : F.map d.hom ≫ t.hom ≫ u = r ≫ δ.hom)
    (q : X ⟶ Y) (g : Y ⟶ P) (e' : Y ≅ Q) (hg : e'.hom = g ≫ δ.hom)
    (h : e₁.hom ≫ e₂.hom ≫ e₃.inv ≫ F.map j ≫ r = q ≫ g) :
    (e₁ ≪≫ e₂ ≪≫ e₃.symm ≪≫ F.mapIso e ≪≫ t ≪≫ v).hom ≫ n = q ≫ e'.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, he, Functor.map_comp,
    Category.assoc, hv, hr, hg]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ δ.hom) h

section AffineSquare

variable {X Y : Scheme.{0}} {B A : Type} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    (ρ : B →ₐ[ℂ] A) (j : X ⟶ Y) (g : Spec (CommRingCat.of A) ⟶ X)
    (k : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion k]
    (cx : ℂ →+* Γ(X, ⊤)) (cy : ℂ →+* Γ(Y, ⊤))
    (hj : ∀ U c, j.app U (coefficientOn Y.sheaf cy U c) = coefficientOn X.sheaf cx (j ⁻¹ᵁ U) c)
    (hg : ∀ U c, g.app U (coefficientOn X.sheaf cx U c) =
      coefficientOn (Spec.structureSheaf A) (affineCoefficient A) (g ⁻¹ᵁ U) c)
    (hk : ∀ U c, k.app U (coefficientOn Y.sheaf cy U c) =
      coefficientOn (Spec.structureSheaf B) (affineCoefficient B) (k ⁻¹ᵁ U) c)
    (h : g ≫ j = affineMap ρ ≫ k)

open CycleQ2GeometricOpenDifferentialSheaf

private theorem affineChartComparison {N : (Spec (CommRingCat.of A)).Modules}
    (v : tensorTilde ρ ≅ N) (n : N ⟶ kahlerTilde (A := A))
    (hv : v.hom ≫ n = tensorReductionTilde ρ) :
    (((Scheme.Modules.pullbackComp g j).app (differentialSheaf Y.sheaf cy) ≪≫
      (Scheme.Modules.pullbackCongr h).app (differentialSheaf Y.sheaf cy) ≪≫
      ((Scheme.Modules.pullbackComp (affineMap ρ) k).app (differentialSheaf Y.sheaf cy)).symm ≪≫
      (Scheme.Modules.pullback (affineMap ρ)).mapIso
        (pullbackOpenDifferentialIso k (affineCoefficient B) cy hk ≪≫ affineKahlerIso) ≪≫
      (pullbackTildeIso (CommRingCat.ofHom ρ.toRingHom)).app
        (ModuleCat.of B (KaehlerDifferential ℂ B)) ≪≫ v).hom ≫ n) =
      (Scheme.Modules.pullback g).map (cotangentMap j cx cy hj) ≫
        (pullbackOpenDifferentialIso g (affineCoefficient A) cx hg ≪≫ affineKahlerIso).hom := by
  let d := differentialSheaf Y.sheaf cy
  let eB := pullbackOpenDifferentialIso k (affineCoefficient B) cy hk
  let eA := pullbackOpenDifferentialIso g (affineCoefficient A) cx hg
  let aB := affineKahlerIso (A := B)
  let aA := affineKahlerIso (A := A)
  let jB := cotangentMap k (affineCoefficient B) cy hk
  let jA := cotangentMap g (affineCoefficient A) cx hg
  have heB : (eB ≪≫ aB).hom = jB ≫ aB.hom :=
    congrArg (fun m => m ≫ aB.hom) (cotangentMap_eq_open k (affineCoefficient B) cy hk).symm
  have heA : (eA ≪≫ aA).hom = jA ≫ aA.hom :=
    congrArg (fun m => m ≫ aA.hom) (cotangentMap_eq_open g (affineCoefficient A) cx hg).symm
  exact compareChartMaps
    (C := (Spec (CommRingCat.of B)).Modules) (D := (Spec (CommRingCat.of A)).Modules)
    (B := (Scheme.Modules.pullback k).obj d) (B' := affineDifferentialSheaf B)
    (B'' := kahlerTilde (A := B)) (P := affineDifferentialSheaf A) (Q := kahlerTilde (A := A))
    (N := N) (T := tensorTilde ρ) (Scheme.Modules.pullback (affineMap ρ))
    ((Scheme.Modules.pullbackComp g j).app d) ((Scheme.Modules.pullbackCongr h).app d)
    ((Scheme.Modules.pullbackComp (affineMap ρ) k).app d)
    (eB ≪≫ aB) jB aB heB
    ((pullbackTildeIso (CommRingCat.ofHom ρ.toRingHom)).app (ModuleCat.of B (KaehlerDifferential ℂ B)))
    v n (tensorReductionTilde ρ) hv (canonicalAffineCotangentMap ρ) aA
    (affineCotangentReduction_comm ρ) ((Scheme.Modules.pullback g).map (cotangentMap j cx cy hj))
    jA (eA ≪≫ aA) heA
    (cotangentMap_square j cx cy hj g (affineCoefficient A) hg k (affineMap ρ)
      (affineCoefficient B) hk (affineMap_coefficient ρ) h)

/-- Keep the chart isomorphisms bundled while transporting their comparison. -/
private theorem bundledChartComparison {N : (Spec (CommRingCat.of A)).Modules}
    (n : N ⟶ kahlerTilde (A := A)) (v : tensorTilde ρ ≅ N)
    (hv : v.hom ≫ n = tensorReductionTilde ρ)
    (q : (Scheme.Modules.pullback j).obj (differentialSheaf Y.sheaf cy) ⟶ differentialSheaf X.sheaf cx)
    (hq : q = cotangentMap j cx cy hj)
    (e : (Scheme.Modules.pullback k).obj (differentialSheaf Y.sheaf cy) ≅ kahlerTilde (A := B))
    (he : e = pullbackOpenDifferentialIso k (affineCoefficient B) cy hk ≪≫ affineKahlerIso)
    (d : (Scheme.Modules.pullback g).obj (differentialSheaf X.sheaf cx) ≅ kahlerTilde (A := A))
    (hd : d = pullbackOpenDifferentialIso g (affineCoefficient A) cx hg ≪≫ affineKahlerIso)
    (t : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback j).obj (differentialSheaf Y.sheaf cy)) ≅ N)
    (ht : t = (Scheme.Modules.pullbackComp g j).app (differentialSheaf Y.sheaf cy) ≪≫
      (Scheme.Modules.pullbackCongr h).app (differentialSheaf Y.sheaf cy) ≪≫
      ((Scheme.Modules.pullbackComp (affineMap ρ) k).app (differentialSheaf Y.sheaf cy)).symm ≪≫
      (Scheme.Modules.pullback (affineMap ρ)).mapIso e ≪≫
      (pullbackTildeIso (CommRingCat.ofHom ρ.toRingHom)).app
        (ModuleCat.of B (KaehlerDifferential ℂ B)) ≪≫ v) :
    t.hom ≫ n = (Scheme.Modules.pullback g).map q ≫ d.hom := by
  subst q e d t
  exact affineChartComparison ρ j g k cx cy hj hg hk h v n hv

end AffineSquare

/-- The canonical global reduction is the original native tensor map
under the already fixed canonical affine sheaf identifications. -/
theorem nativeCotangentReduction_comm (s : Finset Vertex) (hs : s.Nonempty) :
    (nativeCotangentIso s hs).hom ≫ nativeTensorReductionTilde s =
      (Scheme.Modules.pullback (closedAffineMap s hs)).map cotangentReduction ≫
        (closedDifferentialIso s hs).hom :=
  bundledChartComparison (X := ClosedSurface) (Y := projectiveDeformation)
    (B := ThickRing s) (A := ClosedRing s) (N := nativeCotangentTilde s) (nativeReductionAlgHom s)
    closedFiber (closedAffineMap s hs) (thickAffineMap s hs)
    (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) totalGlobalCoefficient
    closedFiber_coefficient (closedAffine_coefficient s hs) (thickAffine_coefficient s hs)
    (nativeReduction_scheme_square s hs) (nativeTensorReductionTilde s)
    ((tilde.functor (CommRingCat.of (ClosedRing s))).mapIso (nativeTensorModuleIso s))
    (tensorReductionTilde_eq_native s) cotangentReduction rfl
    (thickDifferentialIso s hs) rfl (closedDifferentialIso s hs) rfl (nativeCotangentIso s hs) rfl

end CycleQ2LiteralCotangentReduction

end

/-!
## Reduction of the original global epsilon differential

On the twelve Cartier charts the dual-number structure morphism restricts
on the closed surface to the augmentation. Its epsilon parameter therefore
vanishes there. The pullback adjunction then computes the reduction of
the global differential and shows that the two cotangent arrows compose
to zero.
-/

noncomputable section

namespace CycleQ2LiteralCotangentEpsilonKernel

open scoped DualNumber
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry HomogeneousLocalization
  CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralGradedDeformation CycleQ2LiteralProjectiveDeformation
  CycleQ2LiteralProjectiveComplexSplittings CycleQ2LiteralProjectiveKernel
  CycleQ2LiteralProjectiveDualFamily CycleQ2LiteralProjectiveCotangent
  CycleQ2LiteralCotangentEpsilon CycleQ2GeometricDifferentialSheaf

def augmentation : ℂ[ε] →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

theorem chartReduction_dualCoefficient (a : Fin 4) (l : Fin 3) (z : ℂ[ε]) :
    chartReduction a l (chartDualCoefficient a l z) = closedCoefficient a l (augmentation z) := by
  change chartReduction a l (fromZeroRingHom deformationGrade _ (dualCoefficient z)) = _
  rw [dualCoefficient_apply]
  simp only [RingHom.map_add, RingHom.map_mul]
  change chartReduction a l (thickCoefficient a l z.fst) +
    chartReduction a l (chartEpsilon a l) * chartReduction a l (thickCoefficient a l z.snd) = _
  rw [chartReduction_epsilon, zero_mul, add_zero, chartReduction_complex]
  rfl

theorem closedFiber_firstOrderStructure :
    closedFiber ≫ firstOrderStructure =
      CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 ≫
        Spec.map (CommRingCat.ofHom augmentation) := by
  have hc : IsOpenCover (fun i : Fin 4 × Fin 3 => refinedOpen 57 1 i.1 i.2) :=
    .mk (by simpa only [iSup_prod] using literal_refinedOpen_cover)
  refine Scheme.Cover.hom_ext (ClosedSurface.openCoverOfIsOpenCover _ hc) _ _ ?_
  intro i
  apply (cancel_epi (Proj.basicOpenIsoSpec (surfaceGrade 57 1)
    (refinedDenominator 57 1 i.1 i.2) (refinedDenominator_homogeneous 57 1 i.1 i.2)
    (by omega)).inv).mp
  change Proj.awayι (surfaceGrade 57 1) (refinedDenominator 57 1 i.1 i.2)
      (refinedDenominator_homogeneous 57 1 i.1 i.2) (by omega) ≫
        closedFiber ≫ firstOrderStructure =
    Proj.awayι (surfaceGrade 57 1) (refinedDenominator 57 1 i.1 i.2)
      (refinedDenominator_homogeneous 57 1 i.1 i.2) (by omega) ≫
        CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 ≫
          Spec.map (CommRingCat.ofHom augmentation)
  rw [chartReduction_scheme_square_assoc, chart_firstOrderStructure,
    ← Category.assoc, CycleQ2GeometricSurfaceCoefficients.awayι_projectiveToComplex,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (chartReduction_dualCoefficient i.1 i.2)

theorem closedFiber_totalEpsilon : closedFiber.appTop totalEpsilon = 0 := by
  have h := congrArg
    (fun f : ClosedSurface ⟶ Spec (CommRingCat.of ℂ[ε]) =>
      f.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ[ε])).inv ε))
    closedFiber_firstOrderStructure
  have hn := ConcreteCategory.congr_hom (C := CommRingCat)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom augmentation)).symm
    (ε : ℂ[ε])
  change (Spec.map (CommRingCat.ofHom augmentation)).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ[ε])).inv ε) =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv 0 at hn
  rw [map_zero] at hn
  change closedFiber.appTop totalEpsilon =
    (CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1).appTop
      ((Spec.map (CommRingCat.ofHom augmentation)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ[ε])).inv ε)) at h
  rw [hn, map_zero] at h
  exact h

theorem cotangentReduction_epsilon :
    cotangentReduction.val.app (op ⊤) restrictedEpsilonDifferential = 0 := by
  have h := congrArg (fun f => f.val.app (op ⊤)
    ((universalDifferential projectiveDeformation.sheaf totalGlobalCoefficient).d totalEpsilon))
    cotangentReduction_adjunct
  exact h.trans (pushedCotangentReduction_ideal ⊤ ⟨totalEpsilon, closedFiber_totalEpsilon⟩)

theorem epsilonInclusion_cotangentReduction :
    epsilonInclusion ≫ cotangentReduction = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change cotangentReduction.val.app U (epsilonInclusion.val.app U a) = 0
  rw [epsilonInclusion_apply, map_smul, PresheafOfModules.naturality_apply,
    cotangentReduction_epsilon, map_zero, smul_zero]

end CycleQ2LiteralCotangentEpsilonKernel

end

/-!
## Local sections of the original cotangent reduction

Each admissible projective chart splitting gives a section of the pullback
of the original cotangent reduction. The section is the sheafification
of the native Kähler splitting transported along the two affine comparisons.
-/

noncomputable section

namespace CycleQ2LiteralCotangentLocalSplitting

open CategoryTheory AlgebraicGeometry CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveIntersectionSplittings CycleQ2LiteralProjectiveCotangent
  CycleQ2LiteralNativeCotangent CycleQ2LiteralAffineCotangent
  CycleQ2LiteralCotangentReduction CycleQ2GeometricAffineKahlerSheaf

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def nativeTensorSplittingTilde (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    kahlerTilde (A := ClosedRing s) ⟶ nativeCotangentTilde s :=
  tilde.map (ModuleCat.ofHom (nativeCotangentSplitting s a ha))

private theorem tildeSection_fac {R : CommRingCat} {D N : ModuleCat R}
    (t : D ⟶ N) (q : N ⟶ D) (h : t ≫ q = 𝟙 D) :
    tilde.map (R := R) t ≫ tilde.map q = 𝟙 _ := by
  rw [← tilde.map_comp, h, tilde.map_id]

theorem nativeTensorSplittingTilde_fac (s : Finset Vertex) (a : Fin 4) (ha : Admissible s a) :
    nativeTensorSplittingTilde s a ha ≫ nativeTensorReductionTilde s = 𝟙 _ := by
  let N := ModuleCat.of (ClosedRing s) (NativeCotangent s)
  let D := ModuleCat.of (ClosedRing s) (KaehlerDifferential ℂ (ClosedRing s))
  let t : D ⟶ N := ModuleCat.ofHom (nativeCotangentSplitting s a ha)
  let q : N ⟶ D := ModuleCat.ofHom (nativeCotangentReduction s)
  have h : t ≫ q = 𝟙 D :=
    ModuleCat.hom_ext (nativeCotangentReduction_splitting s a ha)
  exact tildeSection_fac (R := CommRingCat.of (ClosedRing s)) (D := D) (N := N) t q h

private theorem transportedSection_fac {C : Type*} [Category* C] {X Y X' Y' : C}
    (q : X ⟶ Y) (q' : X' ⟶ Y') (e : X ≅ X') (d : Y ≅ Y') (t : Y' ⟶ X')
    (hq : e.hom ≫ q' = q ≫ d.hom) (ht : t ≫ q' = 𝟙 _) :
    (d.hom ≫ t ≫ e.inv) ≫ q = 𝟙 Y := by
  apply (cancel_mono d.hom).mp
  simp only [Category.assoc, Category.id_comp, ← hq, e.inv_hom_id_assoc, ht, Category.comp_id]

/-- The section in the actual scheme-module category on the intersection chart. -/
def chartCotangentSection (s : Finset Vertex) (hs : s.Nonempty) (a : Fin 4)
    (ha : Admissible s a) :
    (Scheme.Modules.pullback (closedAffineMap s hs)).obj originalDifferentialSheaf ⟶
      (Scheme.Modules.pullback (closedAffineMap s hs)).obj restrictedCotangentSheaf :=
  (closedDifferentialIso s hs).hom ≫ nativeTensorSplittingTilde s a ha ≫
    (nativeCotangentIso s hs).inv

theorem chartCotangentSection_fac (s : Finset Vertex) (hs : s.Nonempty) (a : Fin 4)
    (ha : Admissible s a) :
    chartCotangentSection s hs a ha ≫
      (Scheme.Modules.pullback (closedAffineMap s hs)).map cotangentReduction = 𝟙 _ :=
  transportedSection_fac _ _ (nativeCotangentIso s hs) (closedDifferentialIso s hs)
    (nativeTensorSplittingTilde s a ha) (nativeCotangentReduction_comm s hs)
    (nativeTensorSplittingTilde_fac s a ha)

/-- Every nonempty native intersection has a split-epimorphic reduction. -/
theorem chartCotangentReduction_isSplitEpi (s : Finset Vertex) (hs : s.Nonempty) :
    IsSplitEpi ((Scheme.Modules.pullback (closedAffineMap s hs)).map cotangentReduction) := by
  obtain ⟨⟨a, l⟩, hv⟩ := hs
  exact ⟨⟨⟨chartCotangentSection s _ a ⟨l, hv⟩, chartCotangentSection_fac s _ a ⟨l, hv⟩⟩⟩⟩

end CycleQ2LiteralCotangentLocalSplitting

end

/-!
## Epimorphy of the original global cotangent reduction

Morphism equality for scheme modules can be checked after pullback to
an open cover. Applied to the twelve native charts, the local sections
of the cotangent reduction give the global epimorphism.
-/

noncomputable section

namespace CycleQ2LiteralCotangentEpi

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2CartierSurfaceGrading CycleQ2ProjectiveCartierIdeal
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralAffineCotangent
  CycleQ2LiteralProjectiveCotangent CycleQ2GeometricOpenCoverModuleExactness

theorem closedAffineMap_cover :
    (⨆ i : Vertex, (closedAffineMap {i} (Finset.singleton_nonempty i)).opensRange) = ⊤ := by
  have h (i : Vertex) : (closedAffineMap {i} (Finset.singleton_nonempty i)).opensRange =
      refinedOpen 57 1 i.1 i.2 := by
    change (Proj.awayι _ _ _ _).opensRange = _
    rw [Proj.opensRange_awayι]
    change closedOpen {i} = _
    simp [closedOpen_eq]
  simpa only [h, iSup_prod] using
    (show (⨆ a : Fin 4, ⨆ l : Fin 3, refinedOpen 57 1 a l) = ⊤ from literal_refinedOpen_cover)

theorem cotangentReduction_epi : Epi cotangentReduction := by
  apply epi_of_open_pullbacks (fun i : Vertex => closedAffineMap {i} (Finset.singleton_nonempty i))
    closedAffineMap_cover
  intro i
  let := CycleQ2LiteralCotangentLocalSplitting.chartCotangentReduction_isSplitEpi {i}
    (Finset.singleton_nonempty i)
  infer_instance

end CycleQ2LiteralCotangentEpi

end

/-!
## The global cotangent short exact sequence of the original deformation

On each native chart the pullback of the global cotangent complex is
isomorphic to the tilde of the split tensor complex. Both squares use
the canonical isomorphisms on the individual terms. The twelve singleton
charts cover the original closed surface, so exactness descends.
-/

noncomputable section

namespace CycleQ2LiteralCotangentShortExact

open CategoryTheory AlgebraicGeometry CycleQ2LiteralProjectiveIntersections
  CycleQ2LiteralProjectiveCotangent CycleQ2LiteralAffineCotangent
  CycleQ2LiteralCotangentEpsilon CycleQ2LiteralCotangentEpsilonKernel
  CycleQ2LiteralCotangentAffineExact CycleQ2LiteralCotangentEpi
  CycleQ2LiteralCotangentEpsilonMap CycleQ2LiteralCotangentReduction
  CycleQ2GeometricOpenCoverModuleExactness CycleQ2GeometricOpenCoverAdditiveExactness

attribute [local instance] CycleQ2LiteralProjectiveIntersectionKernel.nativeReductionAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexAlgebra
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexSMul
  CycleQ2LiteralProjectiveIntersectionComplex.thickComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.closedComplexModule
  CycleQ2LiteralProjectiveIntersectionComplex.complexReductionTower

def cotangentComplex : ShortComplex ClosedSurface.Modules :=
  ShortComplex.mk epsilonInclusion cotangentReduction epsilonInclusion_cotangentReduction

def cotangentAdditiveComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} ClosedSurface) :=
  additiveComplex cotangentComplex

def chartCotangentComplexIso (s : Finset Vertex) (hs : s.Nonempty) :
    cotangentComplex.map (Scheme.Modules.pullback (closedAffineMap s hs)) ≅
      nativeTildeComplex s :=
  ShortComplex.isoMk (nativeUnitIso s hs) (nativeCotangentIso s hs) (closedDifferentialIso s hs)
    (nativeCotangentEpsilon_comm s hs) (nativeCotangentReduction_comm s hs)

theorem cotangentShortExact : cotangentComplex.ShortExact := by
  apply shortExact_of_open_pullbacks
    (fun i : Vertex => closedAffineMap {i} (Finset.singleton_nonempty i)) closedAffineMap_cover
  intro i
  exact ShortComplex.shortExact_of_iso
    (chartCotangentComplexIso {i} (Finset.singleton_nonempty i)).symm
    (nativeTildeShortExact {i} (Finset.singleton_nonempty i))

theorem cotangentAdditiveShortExact : cotangentAdditiveComplex.ShortExact := by
  apply additiveShortExact_of_open_splittings
    (fun i : Vertex => closedAffineMap {i} (Finset.singleton_nonempty i)) closedAffineMap_cover
  intro i
  exact (nativeTildeSplitting {i} i.1 ⟨i.2, Finset.mem_singleton_self i⟩).ofIso
    (chartCotangentComplexIso {i} (Finset.singleton_nonempty i)).symm

end CycleQ2LiteralCotangentShortExact

end
