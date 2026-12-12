import Mathlib.RingTheory.Smooth.Basic
import Proposal.GeometricLiteralMovingResidueAffineCurve
import Proposal.GeometricLiteralMovingResidueBasis
import Proposal.GeometricLiteralAbelJacobiEvaluationFiberSectionsContraction
import Proposal.GeometricMarkedChartDifferentials
import Proposal.GeometricCartierAffineTime
import Proposal.ActualSurfaceOrdinaryFrames
import Proposal.GeometricLiteralNativeDifferentialSections
import HodgeComputer.Constructions.CechDeRham.CechHodge
import Proposal.GeometricCechBoundaryRealization
import Proposal.GeometricFiniteCechOneBoundaryLifts
import Proposal.GeometricClosedEmbeddingCohomology
import Proposal.GeometricAffineOpenOrdinaryDifferentials
import Proposal.GeometricSheafCohomologyScalar
import Proposal.NativeOneCarrierPullback
import Proposal.IncidenceMarkedInjectivity
import Proposal.GeometricLiteralMovingResidueCurve
import Proposal.GeometricMovingConormalQuotient
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Proposal.PencilMarkedResidueSections
import Proposal.GeometricIncidenceSurfaceProper

section

/-!
# A normalized normal direction along a smooth divisor

A lift of the identity to the first infinitesimal neighborhood splits
the conormal map. Division by the regular equation identifies the normal
coordinate on the conormal module and normalizes the resulting functional.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceConormalSplit

open KaehlerDifferential

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

/-- A regular generator of the kernel determines the functional on the
conormal module taking the class of that generator to one. -/
private theorem normal_coordinate [Algebra A B] (r : A) (hr : IsRegular r)
    (hk : RingHom.ker (algebraMap A B) = Ideal.span {r}) :
    let I := RingHom.ker (algebraMap A B)
    ∃ ν : I.Cotangent →ₗ[A] B, ∀ x : I, (x : A) = r → ν (I.toCotangent x) = 1 := by
  let I := RingHom.ker (algebraMap A B)
  let u : I := ⟨r, hk.ge (Ideal.subset_span (Set.mem_singleton r))⟩
  let m := LinearMap.toSpanSingleton A I u
  have hm : Function.Bijective m := by
    refine ⟨fun x y h ↦ hr.right (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hk.le x.prop)
    exact ⟨a, Subtype.ext ((mul_comm a r).trans ha.symm)⟩
  let e := LinearEquiv.ofBijective m hm
  let p := (Algebra.linearMap A B).comp e.symm.toLinearMap
  have hp : (I • ⊤ : Submodule A I) ≤ LinearMap.ker p := by
    refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, RingHom.mem_ker.mp ha, zero_mul]
  refine ⟨Submodule.liftQ _ p hp, fun x hx ↦ ?_⟩
  have he : x = e 1 := Subtype.ext (hx.trans (one_mul r).symm)
  change algebraMap A B (e.symm x) = 1
  rw [he, LinearEquiv.symm_apply_apply, map_one]

variable (K : Type u) [CommRing K] [Algebra K A]

/-- A smooth quotient by a regular equation admits an ambient cotangent
functional with value one on the differential of the equation. -/
theorem exists_dual [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallySmooth K B] (r : A) (hr : IsRegular r)
    (hs : Function.Surjective (algebraMap A B))
    (hk : RingHom.ker (algebraMap A B) = Ideal.span {r}) :
    ∃ d : Ω[A⁄K] →ₗ[A] B, d (D K A r) = 1 := by
  let f := IsScalarTower.toAlgHom K A B
  have hsurj : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hs
  have hnil : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [AlgHom.ker_kerSquareLift]
    exact Ideal.cotangentIdeal_square _
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K B) f.kerSquareLift hsurj hnil
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := K) hs).symm
    ⟨g, Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  obtain ⟨ν, hν⟩ := normal_coordinate r hr hk
  let I := RingHom.ker (algebraMap A B)
  let x : I := ⟨r, hk.ge (Ideal.subset_span (Set.mem_singleton r))⟩
  refine ⟨ν ∘ₗ l ∘ₗ TensorProduct.mk A B Ω[A⁄K] 1, ?_⟩
  exact (congrArg ν (LinearMap.congr_fun hl (I.toCotangent x))).trans (hν x rfl)

/-- The normalized functional for the literal principal quotient. -/
theorem exists_dual_quotient (r : A) (hr : IsRegular r)
    [Algebra.FormallySmooth K (A ⧸ Ideal.span {r})] :
    ∃ d : Ω[A⁄K] →ₗ[A] (A ⧸ Ideal.span {r}), d (D K A r) = 1 :=
  exists_dual K r hr Ideal.Quotient.mk_surjective Ideal.mk_ker

end CycleQ2IncidenceConormalSplit
end

#print axioms CycleQ2IncidenceConormalSplit.exists_dual
#print axioms CycleQ2IncidenceConormalSplit.exists_dual_quotient

end

section

/-!
## Smooth affine rings for the marked adjunction

The chart quotient defining the marked divisor is the section ring of
the smooth seed curve. Its ambient affine ring belongs to the original
marked surface, identified with the closed fiber of the time family.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMarkedCurveSmooth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralMovingResidueBasis
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralMovingResidueFaces
  CycleQ2SeedSectionSheafCurveBinding CycleQ2SeedSectionAffineInjective
  CycleQ2GeometricSurfaceCoefficients CycleQ2LiteralAbelJacobiEvaluationSeedForms
  CycleQ2CartierMarkedSurfaceFiber CycleQ2FirstOrderSurface CycleQ2IncidenceFirstOrder
  CycleQ2CartierAffineTime CycleQ2ProjectiveCartierSpecialization

attribute [local instance] surfaceAlgebra curveAlgebra

theorem curve_smooth (t : Fin 3 → ℂ) (hind : AlgebraicIndependent ℚ t) :
    SmoothOfRelativeDimension 1 (curveToSurface t ≫ projectiveToComplex 57 1) := by
  rw [curve_structure]
  exact CycleQ2LiteralAbelJacobiSeedLiftDimension.smooth_seed_of_seedMinorCover t
    (CycleQ2LiteralAbelJacobiBertiniMinor.prime_minor_of_independent t hind)

theorem curve_ring_smooth (t : Fin 3 → ℂ) (hind : AlgebraicIndependent ℚ t)
    {U : Surface.Opens} (hU : IsAffineOpen U) : Algebra.Smooth ℂ (CurveRing t U) := by
  let p := curveToSurface t ≫ projectiveToComplex 57 1
  let : SmoothOfRelativeDimension 1 p := curve_smooth t hind
  let : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have h : RingHom.Smooth (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)
  exact h.comp (p.smooth_appLE (isAffineOpen_top _) (hU.preimage (curveToSurface t))
    (HodgeComputer.CechDeRham.le_preimage_top _ _))

theorem quotient_formally_smooth (t : Fin 3 → ℂ) (hind : AlgebraicIndependent ℚ t)
    (ht : ∀ i, ChartRegular t i) (W : FramedAffine) :
    Algebra.FormallySmooth ℂ (Γ(Surface,W.carrier) ⧸ Ideal.span {frameEquation t W.frame}) := by
  let := curve_ring_smooth t hind W.affine
  exact Algebra.FormallySmooth.of_equiv (curveQuotientAlgEquiv W.affine t ht W.frame).symm

theorem surface_smooth : SmoothOfRelativeDimension 2 (projectiveToComplex 57 1) := by
  have he : signedSurfaceIso.hom ≫ pullback.fst firstOrderClosedPoint firstOrderSurfaceToBase =
      projectiveToComplex 57 1 := by
    rw [← signed_structure]
    unfold signedBase signedInclusion markedBase
    rw [Category.assoc, ← Category.assoc _ firstOrderSurfaceToBase, ← pullback.condition, Category.assoc]
    change _ = _ ≫ _ ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = 𝟙 _ := by ext c; rfl
    rw [h, Spec.map_id, Category.comp_id]
  rw [← he]
  have : SmoothOfRelativeDimension 2 (pullback.fst firstOrderClosedPoint firstOrderSurfaceToBase) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 2).of_isPullback
      (IsPullback.of_hasPullback firstOrderClosedPoint firstOrderSurfaceToBase).flip
      firstOrderSurfaceToBase_smoothOfRelativeDimension
  exact smoothOfRelativeDimension_comp 0 2 signedSurfaceIso.hom _

theorem surface_exterior_three {U : Surface.Opens} (hU : IsAffineOpen U) :
    Subsingleton (⋀[Γ(Surface,U)]^3 (KaehlerDifferential ℂ Γ(Surface,U))) := by
  let := surface_smooth
  exact CycleQ2FilteredCup.affine_forms_vanish (projectiveToComplex 57 1) (n := 2)
    (by decide : 2 < 3) hU

end CycleQ2IncidenceMarkedCurveSmooth
end

#print axioms CycleQ2IncidenceMarkedCurveSmooth.quotient_formally_smooth
#print axioms CycleQ2IncidenceMarkedCurveSmooth.surface_exterior_three

end

section

/-!
## Exterior powers on framed opens of the marked surface

Intersect the Cartier frame basis with the augmented Jacobian atlas.
On this common basis the surface has two ordinary cotangent generators,
and the exterior section map agrees with the residue coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMarkedExterior

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CycleQ2GeometricExteriorSheaf
open CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralMovingResidueBasis
open CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2GeometricSurfaceCoefficients
open CycleQ2SurfaceCommonOpen CycleQ2ThirdSurfaceChart CycleQ2SurfaceResidueSheafOverlap
open CycleQ2FullSurfaceResidueCover (PatchIndex patchOpen patchOpen_cover)
open CycleQ2ActualSurfaceOrdinaryFrames (chartExteriorSection_bijective)

abbrev FramedPatch := {W : FramedAffine // ∃ a : PatchIndex, W.carrier ≤ patchOpen a}

theorem isBasis_framedPatch : Opens.IsBasis (Set.range fun W : FramedPatch => W.val.carrier) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ a : PatchIndex, patchOpen a by rw [patchOpen_cover]; trivial)
  obtain ⟨_, ⟨W, rfl⟩, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp isBasis_framedAffine
    (show x ∈ U ⊓ patchOpen a from ⟨hx, ha⟩)
  exact ⟨W.carrier, ⟨⟨W, a, hWU.trans inf_le_right⟩, rfl⟩, hxW, hWU.trans inf_le_left⟩

theorem isIso_of_bijective_on_framedPatch
    {F G : TopCat.Sheaf AddCommGrpCat.{0} (show TopCat from Surface)} (φ : F ⟶ G)
    (h : ∀ W : FramedPatch, Function.Bijective (φ.hom.app (op W.val.carrier))) :
    IsIso φ :=
  TopCat.Sheaf.isIso_iff_isIso_basis isBasis_framedPatch
    (fun W => (ConcreteCategory.isIso_iff_bijective _).mpr (h W))

variable (W : FramedAffine) (a : PatchIndex) (h : W.carrier ≤ patchOpen a)

include h in
theorem exteriorSection_bijective :
    Function.Bijective (exteriorSection Surface.sheaf DifferentialSheaf.val 2 W.carrier) := by
  rcases a with ⟨i, n, t⟩
  fin_cases i
  · exact chartExteriorSection_bijective (projectiveToComplex 57 1) (firstEquations 57 1) n t
      (firstPatchChart 57 1 n t) (firstPatchChart_overComplex 57 1 n t) W.carrier h
  · exact chartExteriorSection_bijective (projectiveToComplex 57 1) (secondEquations 57 1) n t
      (secondPatchChart 57 1 n t) (secondPatchChart_overComplex 57 1 n t) W.carrier h
  · exact chartExteriorSection_bijective (projectiveToComplex 57 1) (thirdEquations 57 1) n t
      (thirdPatchChart 57 1 n t) (thirdPatchChart_overComplex 57 1 n t) W.carrier h

end CycleQ2IncidenceMarkedExterior
end

#print axioms CycleQ2IncidenceMarkedExterior.isIso_of_bijective_on_framedPatch
#print axioms CycleQ2IncidenceMarkedExterior.exteriorSection_bijective

end

section

/-!
## Faithfulness of the degree-one Čech comparison

For a compatible realization of differential forms which is bijective
on affine opens, a sheaf primitive lifts back to the original cover.
This gives injectivity of the Čech comparison, with its scalar action
described by the corresponding sheaf endomorphisms.
-/

noncomputable section
namespace CycleQ2IncidenceMarkedCohomology

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham
open CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
open CycleQ2FiniteCechHOne CycleQ2FiniteCechOneAdditivity CycleQ2FiniteCechDescent
open CycleQ2CechTwoToDerived (app app_res)
open CycleQ2RelativeColumn (realizedRow realized_boundary_primitive)
open CycleQ2FiniteCechOneBoundaryLifts (primitive_of_class_zero)

local instance (T : TopCat.{0}) : HasExt.{1} (AbSheaf T) := HasExt.standard _

section Comparison

variable {K : Type} [CommRing K] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of K))
  (V : FinAffineCover X) (p : ℕ) (F : AbSheaf X)
  (r : ∀ W : X.Opens, deRhamSec s W p →+ Sections F W)
  (hn : ∀ {U W : X.Opens} (h : W ≤ U) (x : deRhamSec s U p),
    res F h (r U x) = r W (deRhamSecRes s h p x))

local notation "T" => cechFormComplex s V p
local notation "row" => realizedRow s V.open_ p F r

include hn in
private theorem edge (z : cechObj s V.open_ p 1) (i j : Fin V.m) {W : X.Opens}
    (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j)
    (h : W ≤ V.inter ![i,j]) :
    edgeValue F V.open_ ((row) z) i j W hi hj =
      r W (deRhamSecRes s h p (z ![i,j])) := by
  unfold edgeValue realizedRow
  rw [res_comp, hn]
  rfl

include hn in
theorem realized_closed (z : cechObj s V.open_ p 1) (hz : cechDiff s V.open_ p 1 z = 0) :
    IsOneCocycle F V.open_ ((row) z) := by
  intro i j k W hi hj hk
  let α : Fin 3 → Fin V.m := ![i,j,k]
  have h : W ≤ V.inter α := le_iInf fun a => by fin_cases a <;> [exact hi; exact hj; exact hk]
  have e := congrFun hz α
  change (∑ a : Fin 3, (-1 : ℤ) ^ a.val • deRhamSecRes s
    (opensInter_le_face V.open_ α a) p (z (α ∘ a.succAbove))) = 0 at e
  rw [Fin.sum_univ_three] at e
  have e' := congrArg ((r W).comp (deRhamSecRes s h p).toAddMonoidHom) e
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_add, map_zsmul, map_zero,
    deRhamSecRes_comp_apply] at e'
  have h₀ : α ∘ (0 : Fin 3).succAbove = ![j,k] := by funext a; fin_cases a <;> rfl
  have h₁ : α ∘ (1 : Fin 3).succAbove = ![i,k] := by funext a; fin_cases a <;> rfl
  have h₂ : α ∘ (2 : Fin 3).succAbove = ![i,j] := by funext a; fin_cases a <;> rfl
  have l₀ : W ≤ V.inter ![j,k] := le_iInf fun a => by fin_cases a <;> [exact hj; exact hk]
  have l₁ : W ≤ V.inter ![i,k] := le_iInf fun a => by fin_cases a <;> [exact hi; exact hk]
  have l₂ : W ≤ V.inter ![i,j] := le_iInf fun a => by fin_cases a <;> [exact hi; exact hj]
  rw [deRhamSecRes_cech_congr s _ z h₀ _ l₀, deRhamSecRes_cech_congr s _ z h₁ _ l₁,
    deRhamSecRes_cech_congr s _ z h₂ _ l₂] at e'
  change edgeValue F V.open_ ((row) z) i k W hi hk =
    edgeValue F V.open_ ((row) z) i j W hi hj + edgeValue F V.open_ ((row) z) j k W hj hk
  rw [edge s V p F r hn z i k hi hk l₁, edge s V p F r hn z i j hi hj l₂,
    edge s V p F r hn z j k hj hk l₀]
  norm_num at e'
  linear_combination (norm := abel) -e'

private def onCycles : (T).cycles 1 →+ oneCocycles (F := F) V.open_ where
  toFun z := ⟨(row) z.1, realized_closed s V p F r hn z.1 z.2⟩
  map_zero' := by
    apply Subtype.ext
    funext i j
    let h : V.open_ i ⊓ V.open_ j ≤ V.inter ![i,j] :=
      le_iInf fun a => by fin_cases a <;> [exact inf_le_left; exact inf_le_right]
    exact map_zero ((res F h).comp (r _))
  map_add' x y := by
    apply Subtype.ext
    funext i j
    let h : V.open_ i ⊓ V.open_ j ≤ V.inter ![i,j] :=
      le_iInf fun a => by fin_cases a <;> [exact inf_le_left; exact inf_le_right]
    exact map_add ((res F h).comp (r _)) (x.val ![i,j]) (y.val ![i,j])

private def cyclesClass : (T).cycles 1 →+ F.H' 1 ⊤ :=
  (cechOneClassHom V.open_ V.covers).comp (onCycles s V p F r hn)

/-- The comparison is formed on this cover without any choice of refinement. -/
def toCohomology : H_cech s V p 1 →+ F.H' 1 ⊤ :=
  QuotientAddGroup.lift ((T).boundariesInCycles 1).toAddSubgroup (cyclesClass s V p F r hn) (by
    intro z hz
    obtain ⟨a, ha⟩ := ((T).mem_boundaries_succ_iff 0 z.val).mp hz
    obtain ⟨b, hb⟩ := realized_boundary_primitive s V.open_ p F r hn a
    apply cechOneClass_eq_zero_of_primitive V.open_ V.covers ((row) z.val)
      (realized_closed s V p F r hn z.val z.2) b
    change cechDiff s V.open_ p 0 a = z.val at ha
    rw [← ha]
    exact hb)

theorem toCohomology_mkH (z : cechObj s V.open_ p 1) (hz : cechDiff s V.open_ p 1 z = 0) :
    toCohomology s V p F r hn ((T).mkH 1 z hz) =
      cechOneClass V.open_ V.covers ((row) z) (realized_closed s V p F r hn z hz) := rfl

variable (hb : ∀ W : X.Opens, IsAffineOpen W → Function.Bijective (r W))

include hn hb in
private theorem primitive [X.IsSeparated] (z : cechObj s V.open_ p 1)
    (b : CycleQ2FiniteCechDescent.Zero F V.open_)
    (he : ∀ i j W hi hj, res F hj (b j) - res F hi (b i) =
      edgeValue F V.open_ ((row) z) i j W hi hj) :
    ∃ x, cechDiff s V.open_ p 0 x = z := by
  choose a ha using fun i => (hb _ (V.isAffine i)).surjective (b i)
  refine ⟨fun α => deRhamSecRes s (opensInter_le V.open_ α 0) p (a (α 0)), ?_⟩
  funext α
  have eq : ![α 0, α 1] = α := by funext k; fin_cases k <;> rfl
  have hl : V.inter α ≤ V.inter ![α 0, α 1] := eq.symm ▸ le_rfl
  have h₀ := opensInter_le V.open_ α 0
  have h₁ := opensInter_le V.open_ α 1
  have h := he (α 0) (α 1) _ h₀ h₁
  rw [edge s V p F r hn _ _ _ _ _ hl, deRhamSecRes_cech_congr s _ z eq _ le_rfl,
    deRhamSecRes_id, ← ha, ← ha, hn, hn, ← map_sub] at h
  change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • deRhamSecRes s
    (opensInter_le_face V.open_ α j) p
    (deRhamSecRes s (opensInter_le V.open_ (α ∘ j.succAbove) 0) p (a ((α ∘ j.succAbove) 0)))) =
    z α
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, deRhamSecRes_comp_apply]
  exact (hb _ (V.inter_isAffine α)).injective h

include hb in
theorem toCohomology_injective [X.IsSeparated] : Function.Injective (toCohomology s V p F r hn) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨z, hz⟩ := x
  obtain ⟨b, he⟩ := primitive_of_class_zero V.open_ V.covers ((row) z)
    (realized_closed s V p F r hn z hz) hx
  exact ((T).mkH_eq_zero_iff 1 z hz).mpr
    (((T).mem_boundaries_succ_iff 0 z).mpr (primitive s V p F r hn hb z b he))

theorem toCohomology_smul (c : K) (f : F ⟶ F)
    (hr : ∀ W (x : deRhamSec s W p), r W (c • x) = app f W (r W x))
    (x : H_cech s V p 1) :
    toCohomology s V p F r hn (c • x) =
      (toCohomology s V p F r hn x).comp (Ext.mk₀ f) (add_zero 1) := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  change cechOneClass V.open_ V.covers ((row) (c • x).val)
    (realized_closed s V p F r hn _ (c • x).property) =
    (cechOneClass V.open_ V.covers ((row) x.val)
      (realized_closed s V p F r hn _ x.property)).comp (Ext.mk₀ f) (add_zero 1)
  rw [cechOneClass_naturality]
  congr 1
  funext i j
  have h : V.open_ i ⊓ V.open_ j ≤ V.inter ![i,j] :=
    le_iInf fun a => by fin_cases a <;> [exact inf_le_left; exact inf_le_right]
  exact (congrArg (res F h) (hr _ (x.val ![i,j]))).trans (app_res f h _).symm

end Comparison

section DirectImage

universe u v u₁ v₁

private theorem exact_natural {C : Type u} {D : Type v} [Category.{u₁} C] [Category.{v₁} D]
    [Abelian C] [Abelian D] [HasExt.{1} C] [HasExt.{1} D]
    (G : C ⥤ D) [G.Additive] [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    {A Y Z : C} {B : D} (i : B ⟶ G.obj A) (x : Ext A Y 1) (a : Y ⟶ Z) :
    (Ext.mk₀ i).comp ((x.comp (Ext.mk₀ a) (add_zero 1)).mapExactFunctor G) (zero_add 1) =
      ((Ext.mk₀ i).comp (x.mapExactFunctor G) (zero_add 1)).comp (Ext.mk₀ (G.map a)) (add_zero 1) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

open Topology CycleQ2CechTwoToDerived
open CycleQ2ClosedEmbeddingSheafExact CycleQ2ClosedEmbeddingCohomology

local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedEmbedding f)
  {F G : AbSheaf X}

/-- The closed-embedding equivalence is natural for coefficient morphisms. -/
theorem push_natural (a : F ⟶ G) (x : F.H' 1 ⊤) :
    pushHEquiv f hf G 1 (x.comp (Ext.mk₀ a) (add_zero 1)) =
      (pushHEquiv f hf F 1 x).comp (Ext.mk₀ ((push f).map a)) (add_zero 1) := by
  let := push_preservesFiniteColimits f hf
  let := push_preservesInjectiveObjects f
  let i : freeOpen (⊤ : Opens Y) ⟶ (push f).obj (freeOpen (⊤ : Opens X)) :=
    (freeOpenSections _ ⊤).symm (freeOpenSections (freeOpen (⊤ : Opens X)) ⊤ (𝟙 _))
  exact exact_natural (push f) i x a

end DirectImage

end CycleQ2IncidenceMarkedCohomology
end

end

section

/-!
## Realizing one-forms on the marked curve

For a scheme over the complex numbers the degree-one part of the shared
de Rham model maps naturally to the sheaf of Kähler differentials. On
each affine open it identifies ordinary one-forms with all sections. The
scalar action is multiplication by the structural complex coefficients.
-/

noncomputable section

namespace CycleQ2IncidenceMarkedCohomology

open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricDifferentialSheaf (differentialSheaf)
open CycleQ2GeometricSectionDifferentials (toSheaf toSheaf_restrict)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2InjectiveCech (Sections)
open CycleQ2CechTwoToDerived (app)
open CycleQ2GeometricSheafCohomologyScalar (scalarEnd)
open CycleQ2AffineOpenOrdinaryDifferentials (toSheaf_bijective_of_isAffineOpen)
open CycleQ2NativeOneCarrierPullback (oneEquiv_deRhamMap)

variable {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))

/-- The additive sheaf of ordinary one-forms. -/
abbrev oneForms := addSheaf (differentialSheaf X.sheaf (schemeCoefficient s))

/-- Evaluate the first exterior power and then apply the sheafification map. -/
def realize (W : X.Opens) : deRhamSec s W 1 →+ Sections (oneForms s) W :=
  (toSheaf X.sheaf (schemeCoefficient s) W).toAddMonoidHom.comp
    (exteriorPower.oneEquiv (Sec s W) (KaehlerDifferential ℂ (Sec s W))).toLinearMap.toAddMonoidHom

section Change

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] B) (x : KaehlerDifferential ℂ A)

private def pull : KaehlerDifferential ℂ B := CycleQ2GeometricAffineOverlap.differentialMap f x

private theorem pullback_eq : CycleQ2ExactFrameThreeDeRham.onePullback f x = pull f x := rfl

private theorem pull_eq : pull f x = CycleQ2GeometricAffineOverlap.differentialMap f x := rfl

end Change

private theorem onePullback_eq {V W : X.Opens} (h : W ≤ V)
    (x : KaehlerDifferential ℂ (Sec s V)) :
    letI := CycleQ2GeometricSectionDifferentials.sectionAlgebra X.sheaf (schemeCoefficient s) V
    letI := CycleQ2GeometricSectionDifferentials.sectionAlgebra X.sheaf (schemeCoefficient s) W
    CycleQ2ExactFrameThreeDeRham.onePullback (secRes s h) x =
      CycleQ2GeometricAffineOverlap.differentialMap
        (CycleQ2GeometricSectionDifferentials.sectionRestriction X.sheaf (schemeCoefficient s) h) x := by
  let a := CycleQ2GeometricSectionDifferentials.sectionAlgebra X.sheaf (schemeCoefficient s) V
  let b := CycleQ2GeometricSectionDifferentials.sectionAlgebra X.sheaf (schemeCoefficient s) W
  exact (pullback_eq (secRes s h) x).trans
    (pull_eq (CycleQ2GeometricSectionDifferentials.sectionRestriction X.sheaf (schemeCoefficient s) h) x)

theorem realize_res {V W : X.Opens} (h : W ≤ V) (x : deRhamSec s V 1) :
    res (oneForms s) h (realize s V x) = realize s W (deRhamSecRes s h 1 x) := by
  change _ = toSheaf X.sheaf (schemeCoefficient s) W
    (exteriorPower.oneEquiv (Sec s W) (KaehlerDifferential ℂ (Sec s W)) (deRhamMap (secRes s h) 1 x))
  rw [oneEquiv_deRhamMap, onePullback_eq s h]
  exact toSheaf_restrict X.sheaf (schemeCoefficient s) h
    (exteriorPower.oneEquiv (Sec s V) (KaehlerDifferential ℂ (Sec s V)) x)

theorem realize_bijective (W : X.Opens) (hW : IsAffineOpen W) :
    Function.Bijective (realize s W) :=
  (toSheaf_bijective_of_isAffineOpen (schemeCoefficient s) W hW).comp
    (exteriorPower.oneEquiv (Sec s W) (KaehlerDifferential ℂ (Sec s W))).bijective

theorem realize_smul (W : X.Opens) (c : ℂ) (x : deRhamSec s W 1) :
    realize s W (c • x) = app
      (scalarEnd X.sheaf (schemeCoefficient s) (differentialSheaf X.sheaf (schemeCoefficient s)) c)
      W (realize s W x) := by
  rw [← algebraMap_smul (Sec s W) c]
  change toSheaf X.sheaf (schemeCoefficient s) W
    (exteriorPower.oneEquiv (Sec s W) (KaehlerDifferential ℂ (Sec s W)) (algebraMap ℂ (Sec s W) c • x)) = _
  rw [map_smul]
  let : Module (CycleQ2GeometricSectionDifferentials.SectionRing X.sheaf W)
      ((differentialSheaf X.sheaf (schemeCoefficient s)).val.obj (op W)) :=
    ((differentialSheaf X.sheaf (schemeCoefficient s)).val.obj (op W)).isModule
  exact (toSheaf X.sheaf (schemeCoefficient s) W).map_smul (algebraMap ℂ (Sec s W) c)
    (exteriorPower.oneEquiv (Sec s W) (KaehlerDifferential ℂ (Sec s W)) x)

end CycleQ2IncidenceMarkedCohomology
end

end

section

/-!
## Scalar compatibility of marked adjunction

A differential on the moving curve lifts on framed affine opens to a
differential on the surface. Wedging with the differential of the Cartier
equation and taking the pole are linear over the ring of local functions.
The cokernel projection therefore intertwines the complex coefficient
actions on the two additive sheaves.
-/

noncomputable section

namespace CycleQ2IncidenceMarkedScalars

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve curveCoefficient curveMap_constants)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralNativeDifferentialSections (Surface globalCoefficient DifferentialSheaf)
open CycleQ2LiteralMovingResiduePole (PoleForms poleOfNumerator poleOfNumerator_app_frame pole_ext)
open CycleQ2LiteralMovingResidueFaces (OneForms)
open CycleQ2LiteralMovingResidueAdjunction (numeratorLinear)
open CycleQ2LiteralMovingResidueBoundary (lift)
open CycleQ2LiteralMovingResidueGluing (surfaceResidue surfaceResidue_basis framedResidue_apply)
open CycleQ2LiteralMovingResidueExact (regularInclusion residueQuotient)
open CycleQ2LiteralMovingResidueBasis (isBasis_framedAffine)
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricSheafCohomologyScalar (scalarEnd)
open CycleQ2LocalHomFrame (idealRegularInclusion)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2GeometricSectionDifferentials (SectionRing)
open CycleQ2SurfaceCechTwoScalar (surfaceGlobalCoefficient)

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

local instance canonicalModule (W : Surface.Opens) :
    Module Γ(Surface,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

local instance poleModule (W : Surface.Opens) :
    Module Γ(Surface,W) ((PoleForms t).val.obj (op W)) :=
  ((PoleForms t).val.obj (op W)).isModule

local instance formModule (W : Surface.Opens) :
    Module Γ(Surface,W) (OneForms W) := (DifferentialSheaf.val.obj (op W)).isModule

local instance formSectionModule (W : Surface.Opens) :
    Module (SectionRing Surface.sheaf W) (OneForms W) :=
  (DifferentialSheaf.val.obj (op W)).isModule

local instance canonicalSectionModule (W : Surface.Opens) :
    Module (SectionRing Surface.sheaf W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

private theorem pole_smul {W : Surface.Opens} (j : FrameData W)
    (r : Γ(Surface,W)) (σ : CanonicalForms.val.obj (op W)) :
    poleOfNumerator t ht j (r • σ) = r • poleOfNumerator t ht j σ := by
  apply pole_ext t ht j
  intro V
  change (poleOfNumerator t ht j (r • σ)).val.app (op V) _ =
    (show Γ(Surface,V.left) from Surface.presheaf.map V.hom.op r) •
      (show CanonicalForms.val.obj (op V.left) from (poleOfNumerator t ht j σ).val.app (op V)
      (CycleQ2LiteralMovingResiduePole.frame t ht (j.restrict V.hom.le) 1))
  rw [poleOfNumerator_app_frame, poleOfNumerator_app_frame, one_smul, one_smul]
  exact CanonicalForms.val.map_smul V.hom.op r σ

private theorem lift_smul {W : Surface.Opens} (j : FrameData W)
    (r : Γ(Surface,W)) (β : OneForms W) : lift t ht j (r • β) = r • lift t ht j β :=
  (congrArg (poleOfNumerator t ht j) ((numeratorLinear t j).map_smul r β)).trans
    (pole_smul t ht j r _)

private abbrev quotientScalar (c : ℂ) : residueQuotient t ⟶ residueQuotient t :=
  CycleQ2ModuleCokernelScalars.scalarEnd Surface.sheaf
    (surfaceGlobalCoefficient 57 1) (idealRegularInclusion (curveToSurface t) CanonicalForms) c

private abbrev pushedScalar (c : ℂ) : imageCurveForms t ⟶ imageCurveForms t :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (curveToSurface t).base).map
    (scalarEnd (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) c)

private theorem surface_scalar (c : ℂ) :
    scalarEnd Surface.sheaf globalCoefficient DifferentialSheaf c ≫ surfaceResidue t ht =
      surfaceResidue t ht ≫ quotientScalar t c := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ isBasis_framedAffine
  intro W
  apply ConcreteCategory.hom_ext
  intro β
  let r : Γ(Surface,W.carrier) := coefficientOn Surface.sheaf globalCoefficient W.carrier c
  change (surfaceResidue t ht).hom.app (op W.carrier) (r • (show OneForms W.carrier from β)) =
    (quotientScalar t c).hom.app (op W.carrier) ((surfaceResidue t ht).hom.app (op W.carrier) β)
  erw [surfaceResidue_basis, surfaceResidue_basis, framedResidue_apply, framedResidue_apply,
    lift_smul]
  exact congrArg (fun f => f.hom.app (op W.carrier) (lift t ht W.frame β))
    (CycleQ2ModuleCokernelScalars.projection_scalar Surface.sheaf (surfaceGlobalCoefficient 57 1)
      (idealRegularInclusion (curveToSurface t) CanonicalForms) c).symm

private theorem pullback_scalar (c : ℂ) :
    scalarEnd Surface.sheaf globalCoefficient DifferentialSheaf c ≫ pullbackForms t =
      pullbackForms t ≫ pushedScalar t c := by
  let f := CycleQ2GeometricSchemeDifferentialMap.schemeDifferentialMap
    (curveToSurface t) (curveCoefficient t) globalCoefficient (fun _ z => curveMap_constants t z)
  ext W β
  let V := (curveToSurface t) ⁻¹ᵁ W.unop
  let r : Γ(Surface,W.unop) := coefficientOn Surface.sheaf globalCoefficient W.unop c
  let s : Γ(Curve t,V) := coefficientOn (Curve t).sheaf (curveCoefficient t) V c
  let : Module Γ(Curve t,V) ((curveDifferentials t).val.obj (op V)) :=
    ((curveDifferentials t).val.obj (op V)).isModule
  have h : (curveToSurface t).app W.unop r = s := curveMap_constants t c
  refine ((f.val.app W).hom.map_smul r β).trans ?_
  exact congrArg (fun a : Γ(Curve t,V) => a •
    (show (curveDifferentials t).val.obj (op V) from f.val.app W β)) h

/-- Adjunction intertwines multiplication by the actual complex scalars on the
curve and the induced cokernel action on the moving residue quotient. -/
theorem curveResidue_scalar (c : ℂ) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (curveToSurface t).base).map
      (scalarEnd (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) c)) ≫ curveResidue t ht =
    curveResidue t ht ≫ CycleQ2ModuleCokernelScalars.scalarEnd Surface.sheaf
      (surfaceGlobalCoefficient 57 1) (idealRegularInclusion (curveToSurface t) CanonicalForms) c := by
  have h : pullbackForms t ≫ pushedScalar t c ≫ curveResidue t ht =
      pullbackForms t ≫ curveResidue t ht ≫ quotientScalar t c := by
    rw [← Category.assoc, ← pullback_scalar, Category.assoc, pullbackForms_curveResidue,
      ← Category.assoc, pullbackForms_curveResidue, surface_scalar]
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ isBasis_framedAffine
  intro W
  apply ConcreteCategory.hom_ext
  intro β
  obtain ⟨α, rfl⟩ := pullbackForms_surjective t W β
  exact congrArg (fun f => f.hom.app (op W.carrier) α) h

end CycleQ2IncidenceMarkedScalars
end

#print axioms CycleQ2IncidenceMarkedScalars.curveResidue_scalar

end

section

/-!
## Conormal adjunction by contraction

On a smooth Cartier curve the differential of a local equation has a dual
with value one modulo the equation. Contraction by this dual is inverse to
wedging by the conormal. The identity in degree three proves surjectivity
without any choice of local coordinates on the curve.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMarkedAdjunction

open CycleQ2LiteralMovingResidueAdjunction

section Contraction

variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N] (d : M →ₗ[R] S)

private def contract {n : ℕ} (F : M [⋀^Fin n]→ₗ[R] N) : (⋀[R]^(n+1) M) →ₗ[R] N :=
  exteriorPower.alternatingMapLinearEquiv <|
    AlternatingMap.alternatizeUncurryFin
      { toFun := fun x => d x • F
        map_add' := by intro x y; rw [map_add, add_smul]
        map_smul' := by
          intro c x
          ext v
          rw [map_smul, RingHom.id_apply, smul_apply, smul_apply,
            smul_apply, smul_assoc] }

private theorem contract_spec {n : ℕ} (F : M [⋀^Fin n]→ₗ[R] N) (v : Fin (n+1) → M) :
    contract d F (exteriorPower.ιMulti R (n+1) v) =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • (d (v i) • F (i.removeNth v)) := by
  rw [contract, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  rfl

private theorem contract_first (F : M →ₗ[R] N) (u : M) (hd : d u = 1) (hu : F u = 0)
    (x : M) :
    contract d (AlternatingMap.ofSubsingleton R M N (0 : Fin 1) F)
      (exteriorPower.ιMulti R 2 ![u,x]) = F x := by
  rw [contract_spec, Fin.sum_univ_two]
  change (-1 : ℤ)^0 • (d u • F x) + (-1 : ℤ)^1 • (d x • F u) = F x
  simp [hd, hu]

private theorem contract_second [Subsingleton (⋀[R]^3 M)] (F : M [⋀^Fin 2]→ₗ[R] N)
    (u : M) (hd : d u = 1) (x y : M) :
    F ![x,y] = d x • F ![u,y] - d y • F ![u,x] := by
  let v := ![u,x,y]
  have h := (contract_spec d F v).symm.trans
    ((congrArg (contract d F) (Subsingleton.elim _ 0)).trans (map_zero _))
  have e₀ : (0 : Fin 3).removeNth v = ![x,y] := by funext i; fin_cases i <;> rfl
  have e₁ : (1 : Fin 3).removeNth v = ![u,y] := by funext i; fin_cases i <;> rfl
  have e₂ : (2 : Fin 3).removeNth v = ![u,x] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, e₀, e₁, e₂] at h
  change (-1 : ℤ)^0 • (d u • F ![x,y]) + (-1 : ℤ)^1 • (d x • F ![u,y]) +
      (-1 : ℤ)^2 • (d y • F ![u,x]) = 0 at h
  simp only [hd, pow_zero, one_smul, pow_one, neg_smul, neg_sq] at h
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub]; abel_nf at h ⊢; exact h)

end Contraction

variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (r : R)
    [Module (R ⧸ eqIdeal r) N] [IsScalarTower R (R ⧸ eqIdeal r) N]

/-- The conormal wedge identifies the quotient differentials with numerators
modulo the equation. Only the ambient exterior comparison needs to be supplied. -/
theorem conormal_bijective [Subsingleton (⋀[R]^3 M)]
    (u : M) (d : M →ₗ[R] (R ⧸ eqIdeal r)) (hd : d u = 1)
    (p : M →ₗ[R] N) (hp : Function.Surjective p) (hu : p u = 0)
    (E : (⋀[R]^2 M) ≃ₗ[R] P)
    (g : N →ₗ[R ⧸ eqIdeal r] Numerators (M := P) r)
    (hg : ∀ x : M, g (p x) =
      (eqModule (M := P) r).mkQ (E (exteriorPower.ιMulti R 2 ![u,x]))) :
    Function.Bijective g := by
  let q := (eqModule (M := P) r).mkQ
  let L := q.comp E.toLinearMap
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := hp x
    rw [hg] at hx
    have hy : E (exteriorPower.ιMulti R 2 ![u,y]) ∈ eqModule (M := P) r := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hx
    rw [eqModule, eqIdeal, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨a, -, ha⟩ := hy
    let C := contract d (AlternatingMap.ofSubsingleton R M N (0 : Fin 1) p)
    have h : C (E.symm (r • a)) = p y := by
      rw [ha, LinearEquiv.symm_apply_apply]
      exact contract_first d p u hd hu y
    rw [← h, map_smul, map_smul, ← IsScalarTower.algebraMap_smul (R ⧸ eqIdeal r)]
    have hz : algebraMap R (R ⧸ eqIdeal r) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r))
    rw [hz, zero_smul]
  · intro y
    obtain ⟨a, rfl⟩ := (eqModule (M := P) r).mkQ_surjective y
    obtain ⟨w, rfl⟩ := E.surjective a
    change L w ∈ Set.range g
    have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2)) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      have ev : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      refine ⟨d (v 0) • p (v 1) - d (v 1) • p (v 0), ?_⟩
      rw [map_sub, map_smul, map_smul, hg, hg]
      exact ((congrArg (L.compAlternatingMap (exteriorPower.ιMulti R 2)) ev).trans
        (contract_second d _ u hd (v 0) (v 1))).symm
    | zero => exact ⟨0, (map_zero g).trans (map_zero L).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha', hb', map_add]⟩
    | smul c a _ ha =>
      obtain ⟨a', ha'⟩ := ha
      exact ⟨algebraMap R (R ⧸ eqIdeal r) c • a', by
        rw [map_smul, ha', map_smul, IsScalarTower.algebraMap_smul]⟩

/-- For a smooth hypersurface in a surface this applies to the ordinary
Kähler map of the quotient and the intrinsic conormal wedge. -/
theorem smooth_conormal_bijective (K : Type) [CommRing K] [Algebra K R]
    [Algebra.FormallySmooth K (R ⧸ eqIdeal r)] [Subsingleton (⋀[R]^3 Ω[R⁄K])]
    (hr : IsRegular r) (E : (⋀[R]^2 Ω[R⁄K]) ≃ₗ[R] P)
    (g : Ω[(R ⧸ eqIdeal r)⁄K] →ₗ[R ⧸ eqIdeal r] Numerators (M := P) r)
    (hg : ∀ x : Ω[R⁄K], g (KaehlerDifferential.map K K R (R ⧸ eqIdeal r) x) =
      (eqModule (M := P) r).mkQ (E (exteriorPower.ιMulti R 2 ![KaehlerDifferential.D K R r,x]))) :
    Function.Bijective g := by
  obtain ⟨d, hd⟩ := CycleQ2IncidenceConormalSplit.exists_dual_quotient K r hr
  refine conormal_bijective r (KaehlerDifferential.D K R r) d hd
    (KaehlerDifferential.map K K R (R ⧸ eqIdeal r))
    (KaehlerDifferential.map_surjective_of_surjective K K R _ Ideal.Quotient.mk_surjective)
    ?_ E g hg
  have hz : algebraMap R (R ⧸ eqIdeal r) r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r))
  rw [KaehlerDifferential.map_D, hz, map_zero]

end CycleQ2IncidenceMarkedAdjunction
end

#print axioms CycleQ2IncidenceMarkedAdjunction.conormal_bijective
#print axioms CycleQ2IncidenceMarkedAdjunction.smooth_conormal_bijective

end

section

/-!
## Adjunction for the actual smooth marked divisor

The conormal wedge on each framed affine is the original quotient
differential. The Cartier pole frame identifies its numerator space with
the sections of the sheaf cokernel. This proves that the original global
residue morphism is an isomorphism.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceMarkedAdjunction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  CycleQ2GeometricIntrinsicNormal CycleQ2GeometricSectionDifferentials
  CycleQ2GeometricExteriorSheaf CycleQ2GeometricAffineOverlap CycleQ2LiteralNativeDifferentialSections
  CycleQ2SeedSectionAffineInjective CycleQ2SeedSectionSheafKernel
  CycleQ2SeedSectionSheafCurveBinding CycleQ2SeedSectionDivisorFrames CycleQ2SeedSectionDivisorTransitions
  CycleQ2LiteralMovingResiduePole CycleQ2LiteralMovingResidueExact
  CycleQ2LiteralMovingResidueBasis CycleQ2LiteralMovingResidueFaces
  CycleQ2LiteralMovingResidueAdjunction CycleQ2LiteralMovingResidueAdjunction.AffineFrame
  CycleQ2LiteralMovingResidueCurve CycleQ2IncidenceMarkedExterior CycleQ2IncidenceMarkedCurveSmooth

open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2OrdinaryExteriorSections (toExterior toExterior_wedge)
open CycleQ2ActualSurfaceOrdinaryFrames (ordinarySurfaceExterior_bijective)
open CycleQ2AffineOpenOrdinaryDifferentials (toSheaf_bijective_of_isAffineOpen)

attribute [local instance] surfaceAlgebra curveAlgebra sectionComplexAlgebra

local instance canonicalModule (V : Surface.Opens) :
    Module Γ(Surface,V) (CanonicalForms.val.obj (op V)) := (CanonicalForms.val.obj (op V)).isModule

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i)

private theorem restrict_self {V : Surface.Opens} (f : FrameData V) :
    f.restrict le_rfl = f := by
  suffices ∀ a b : FrameData V, a.chart = b.chart → a.pivot = b.pivot → a = b from
    this _ _ rfl rfl
  rintro ⟨i,hi,p,u,hu⟩ ⟨j,hj,q,v,hv⟩ hc hp
  dsimp only at hc hp
  subst j
  subst q
  have huv : u = v := Units.ext (hu.trans hv.symm)
  subst v
  rfl

private theorem poleMap_surjective {V : Surface.Opens} (f : FrameData V) :
    Function.Surjective (poleMap t ht f) := by
  intro H
  let σ := localLinearHomEvaluate Surface.sheaf (curveIdeal t) CanonicalForms V H (frame t ht f 1)
  refine ⟨σ, ?_⟩
  apply pole_ext_generator t ht f
  change (poleOfNumerator t ht f σ).val.app (op (Over.mk (𝟙 V))) (frame t ht f 1) = σ
  have h := poleOfNumerator_app_frame t ht f σ (Over.mk (𝟙 V)) 1
  rw [show f.restrict (Over.mk (𝟙 V)).hom.le = f from restrict_self f] at h
  let z : CanonicalForms.val.obj (op V) := CanonicalForms.val.map (𝟙 (op V)) σ
  have hz : (1 : Γ(Surface,V)) • z = σ :=
    (one_smul Γ(Surface,V) z).trans
      (ConcreteCategory.congr_hom (CanonicalForms.val.presheaf.map_id (op V)) σ)
  exact h.trans hz

/-- In a Cartier frame every cokernel section comes from one actual numerator. -/
theorem numerator_bijective (W : FramedAffine) :
    Function.Bijective (numeratorToResidue t ht W.frame) := by
  refine ⟨numeratorToResidue_injective t ht W.frame, fun y => ?_⟩
  let := regular_mono t ht
  obtain ⟨H, rfl⟩ := CycleQ2PencilMarkedResidueSections.lift_section
    (regularInclusion t) W.frame.chart W.carrier W.affine W.frame.within y
  obtain ⟨σ, rfl⟩ := poleMap_surjective t ht W.frame H
  exact ⟨_, numeratorToResidue_mk t ht W.frame σ⟩

private def exteriorComparison (W : FramedAffine)
    (he : Function.Bijective (toExterior Surface.sheaf globalCoefficient W.carrier 2)) :
    (⋀[Γ(Surface,W.carrier)]^2 Ω[Γ(Surface,W.carrier)⁄ℂ]) ≃ₗ[Γ(Surface,W.carrier)]
      (CanonicalForms.val.obj (op W.carrier)) :=
  LinearEquiv.ofBijective (toExterior Surface.sheaf globalCoefficient W.carrier 2) he

private theorem exteriorComparison_wedge (W : FramedAffine)
    (he : Function.Bijective (toExterior Surface.sheaf globalCoefficient W.carrier 2))
    (x : Ω[Γ(Surface,W.carrier)⁄ℂ]) :
    exteriorComparison W he (exteriorPower.ιMulti Γ(Surface,W.carrier) 2
        ![KaehlerDifferential.D ℂ _ (frameEquation t W.frame), x]) =
      poleNumerator t W.frame (toSheaf Surface.sheaf globalCoefficient W.carrier x) := by
  refine (toExterior_wedge Surface.sheaf globalCoefficient W.carrier 2
    ![KaehlerDifferential.D ℂ _ (frameEquation t W.frame), x]).trans ?_
  apply congrArg (wedgeSection Surface.sheaf DifferentialSheaf.val 2 W.carrier)
  funext i
  fin_cases i <;> rfl

variable (hind : AlgebraicIndependent ℚ t)
include hind ht

/-- The local residue morphism on the equation quotient is an isomorphism. -/
theorem chartAdjunction_bijective (W : FramedAffine)
    (he : Function.Bijective (toExterior Surface.sheaf globalCoefficient W.carrier 2)) :
    Function.Bijective (chartAdjunction t W.frame) := by
  let := quotient_formally_smooth t hind ht W
  let := surface_exterior_three W.affine
  have hr : IsRegular (frameEquation t W.frame) :=
    (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
      (curveEquation_regular_on_pivot t ht W.frame.chart W.carrier W.frame.within
        W.frame.pivot W.frame.pivotUnit W.frame.pivot_eq)
  apply smooth_conormal_bijective (frameEquation t W.frame) ℂ hr (exteriorComparison W he)
  intro x
  exact (chartAdjunction_map t W.frame x).trans
    (congrArg (eqModule (M := CanonicalForms.val.obj (op W.carrier))
      (frameEquation t W.frame)).mkQ (exteriorComparison_wedge t W he x).symm)

/-- The sheaf morphism agrees with the local conormal isomorphism on the common basis. -/
theorem curveResidue_bijective (W : FramedAffine)
    (he : Function.Bijective (toExterior Surface.sheaf globalCoefficient W.carrier 2)) :
    Function.Bijective ((curveResidue t ht).hom.app (op W.carrier)) := by
  have h : Function.Bijective (curveAdjunction W.affine t ht W.frame) :=
    (numerator_bijective t ht W).comp ((chartAdjunction_bijective t ht hind W he).comp
      (differentialEquiv (curveQuotientAlgEquiv W.affine t ht W.frame)).symm.bijective)
  let e := toSheaf (Curve t).sheaf (curveCoefficient t) ((curveToSurface t) ⁻¹ᵁ W.carrier)
  have he' : Function.Bijective e :=
    toSheaf_bijective_of_isAffineOpen (curveCoefficient t) _ (W.affine.preimage (curveToSurface t))
  have hc : (fun ω => (curveResidue t ht).hom.app (op W.carrier) (e ω)) =
      curveAdjunction W.affine t ht W.frame := funext (curveResidue_basis t ht W)
  exact (Function.Bijective.of_comp_iff _ he').mp ((congrArg Function.Bijective hc).mpr h)

/-- Adjunction on the smooth marked curve, for the original residue map. -/
theorem curveResidue_isIso : IsIso (curveResidue t ht) := by
  apply isIso_of_bijective_on_framedPatch
  rintro ⟨W, ⟨i,n,s⟩, ha⟩
  exact curveResidue_bijective t ht hind W
    (ordinarySurfaceExterior_bijective i n s W.carrier ha W.affine)

end CycleQ2IncidenceMarkedAdjunction
end

#print axioms CycleQ2IncidenceMarkedAdjunction.curveResidue_isIso

end

section

/-!
## The ordinary Čech line on the marked curve

Compare the first Čech cohomology of ordinary one-forms on the marked
curve with the first cohomology of its residue quotient on the surface.
The original quotient trace detects every class in this image.
-/

noncomputable section

namespace CycleQ2IncidenceMarkedCohomology

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open CycleQ2InjectiveCech CycleQ2ClosedEmbeddingCohomology CycleQ2ClosedEmbeddingSheafExact
open CycleQ2GeometricSheafCohomologyScalar (scalarEnd)
open CycleQ2LiteralMovingResidueAdjunction.AffineFrame (Curve curveCoefficient)
open CycleQ2SeedSectionSheafCurveBinding (curveToSurface)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralMovingResidueCurve
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2LiteralMovingResidueExact (residueQuotient)
open CycleQ2GeometricSurfaceCoefficients (projectiveToComplex)
open CycleQ2SeedSectionCurveRows (seed)
open CycleQ2SpecializedProjectiveCurve (specializedCurveToBase)
open CycleQ2LiteralAbelJacobiEvaluationSeedForms (curve_structure)
open CycleQ2IncidenceMarkedScalars (curveResidue_scalar)
open CycleQ2IncidenceMarkedInjectivity (traceEquiv)
open CycleQ2LocalHomFrame (idealRegularInclusion)
open CycleQ2CanonicalResidueSheaf (CanonicalForms)
open CycleQ2SurfaceCechTwoScalar (surfaceGlobalCoefficient)

local instance (T : TopCat.{0}) : HasExt.{1} (AbSheaf T) := HasExt.standard _
local instance (T : TopCat.{0}) : HasExt.{1} (T.Sheaf AddCommGrpCat.{0}) := HasExt.standard _
local instance (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

section DirectImage

universe u v

private theorem post_injective {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{1} C]
    {A B D : C} (a : B ⟶ D) [IsIso a] :
    Function.Injective (fun x : Ext A B 1 => x.comp (Ext.mk₀ a) (add_zero 1)) := by
  intro x y h
  have e (z : Ext A B 1) :
      (z.comp (Ext.mk₀ a) (add_zero 1)).comp (Ext.mk₀ (inv a)) (add_zero 1) = z := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  exact (e x).symm.trans ((congrArg (fun z : Ext A D 1 =>
    z.comp (Ext.mk₀ (inv a)) (add_zero 1)) h).trans (e y))

private theorem square {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{1} C]
    {A B D : C} (a : B ⟶ D) (b : B ⟶ B) (c : D ⟶ D)
    (h : b ≫ a = a ≫ c) (z : Ext A B 1) :
    (z.comp (Ext.mk₀ b) (add_zero 1)).comp (Ext.mk₀ a) (add_zero 1) =
      (z.comp (Ext.mk₀ a) (add_zero 1)).comp (Ext.mk₀ c) (add_zero 1) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
  (F : AbSheaf X) (Q : AbSheaf Y) (a : (push f).obj F ⟶ Q)

private def direct : F.H' 1 ⊤ →+ Q.H' 1 ⊤ :=
  ((Ext.mk₀ a).postcomp _ (add_zero 1)).comp (pushHEquiv f hf F 1).toAddMonoidHom

private theorem direct_injective [IsIso a] : Function.Injective (direct f hf F Q a) := by
  intro x y h
  apply (pushHEquiv f hf F 1).injective
  exact post_injective a h

private theorem direct_natural (b : F ⟶ F) (c : Q ⟶ Q)
    (h : (push f).map b ≫ a = a ≫ c) (z : F.H' 1 ⊤) :
    direct f hf F Q a (z.comp (Ext.mk₀ b) (add_zero 1)) =
      (direct f hf F Q a z).comp (Ext.mk₀ c) (add_zero 1) := by
  change (pushHEquiv f hf F 1 (z.comp (Ext.mk₀ b) (add_zero 1))).comp
      (Ext.mk₀ a) (add_zero 1) =
    ((pushHEquiv f hf F 1 z).comp (Ext.mk₀ a) (add_zero 1)).comp (Ext.mk₀ c) (add_zero 1)
  rw [push_natural]
  exact square a ((push f).map b) c h (pushHEquiv f hf F 1 z)

end DirectImage

variable (t : Fin 3 → ℂ) (ht : ∀ i, ChartRegular t i) (V : FinAffineCover (Curve t))
local notation "s" => curveToSurface t ≫ projectiveToComplex 57 1
local notation "T" => H_cech (s) V 1 1

private def ordinary : (T) →+ (curveForms t).H' 1 ⊤ :=
  toCohomology (s) V 1 (oneForms (s)) (realize (s)) (realize_res (s))

private theorem ordinary_smul (c : ℂ) (x : (T)) :
    ordinary t V (c • x) = (ordinary t V x).comp
      (Ext.mk₀ (scalarEnd (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) c))
      (add_zero 1) :=
  toCohomology_smul (s) V 1 (oneForms (s)) (realize (s)) (realize_res (s)) c _
    (fun W => realize_smul (s) W c) x

/-- The structural scalar action on the original residue quotient agrees with
the action on the Čech classes of the curve. -/
def comparison : (T) →ₗ[ℂ] (residueQuotient t).H' 1 ⊤ where
  toFun x := direct (curveToSurface t).base (curveToSurface t).isClosedEmbedding
      (curveForms t) (residueQuotient t) (curveResidue t ht) (ordinary t V x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [ordinary_smul]
    exact direct_natural (curveToSurface t).base (curveToSurface t).isClosedEmbedding
      (curveForms t) (residueQuotient t) (curveResidue t ht)
      (scalarEnd (Curve t).sheaf (curveCoefficient t) (curveDifferentials t) c)
      (CycleQ2ModuleCokernelScalars.scalarEnd Surface.sheaf (surfaceGlobalCoefficient 57 1)
        (idealRegularInclusion (curveToSurface t) CanonicalForms) c)
      (curveResidue_scalar t ht c) (ordinary t V x)

theorem curve_separated : (Curve t).IsSeparated := by
  let q := Limits.terminal.from (Spec (CommRingCat.of ℂ))
  have : IsSeparated q := inferInstanceAs (IsSeparated (Limits.terminal.from (Spec (CommRingCat.of ℂ))))
  have := CycleQ2IncidenceSurfaceProper.specializedCurveToBase_proper seed t
  have h : IsSeparated (specializedCurveToBase seed t ≫ q) := inferInstance
  refine ⟨?_⟩
  rw [← Limits.terminal.comp_from (specializedCurveToBase seed t)]
  exact h

variable [IsIso (curveResidue t ht)]

theorem comparison_injective : Function.Injective (comparison t ht V) := by
  let := curve_separated t
  exact (direct_injective (curveToSurface t).base (curveToSurface t).isClosedEmbedding
      (curveForms t) (residueQuotient t) (curveResidue t ht)).comp
    (toCohomology_injective (s) V 1 (oneForms (s)) (realize (s))
      (realize_res (s)) (realize_bijective (s)))

private theorem spans {P : Type} [AddCommGroup P] [Module ℂ P]
    (f : P →ₗ[ℂ] ℂ) (hf : Function.Injective f) : ∃ x : P, ∀ y, ∃ c : ℂ, c • x = y := by
  by_cases h : ∃ x, f x ≠ 0
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, fun y => ⟨f y / f x, hf (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx])⟩⟩
  · push Not at h
    exact ⟨0, fun y => ⟨0, hf ((h _).trans (h y).symm)⟩⟩

include ht in
/-- A single class spans ordinary degree-one Čech cohomology on every affine
cover of the marked curve. -/
theorem exists_generator :
    ∃ x : H_cech (specializedCurveToBase seed t) V 1 1, ∀ y, ∃ c : ℂ, c • x = y := by
  rw [← curve_structure]
  exact spans ((traceEquiv t ht).toLinearMap.comp (comparison t ht V))
    ((traceEquiv t ht).injective.comp (comparison_injective t ht V))

/-- For an algebraically independent time point the original conormal
adjunction supplies the required sheaf isomorphism. -/
theorem exists_generator_of_independent (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i)
    (hind : AlgebraicIndependent ℚ t) (V : FinAffineCover (Curve t)) :
    ∃ x : H_cech (specializedCurveToBase seed t) V 1 1, ∀ y, ∃ c : ℂ, c • x = y := by
  let := CycleQ2IncidenceMarkedAdjunction.curveResidue_isIso t reg hind
  exact exists_generator t reg V

end CycleQ2IncidenceMarkedCohomology
end

end
