import Proposal.GeometricHodgeCotangentEulerExact
import Proposal.GeometricOpenCoverAdditiveExactness
import Proposal.GeometricHodgeTwistTorusChart
import Proposal.GeometricCanonicalCechBoundary
import Proposal.GeometricCartierDeformation
import Proposal.GeometricHodgeCotangentConormalComplex
import Proposal.GeometricAffineOpenOrdinaryDifferentials
import Proposal.GeometricHodgeCotangentLocalization
import Proposal.GeometricHodgeCotangentSectionFrames
import Proposal.GeometricHodgeThreefoldLiteralGradient
import Proposal.GeometricHodgeTwistConstantSections
import Proposal.GeometricHodgeCotangentEulerDlog
import Proposal.GeometricAutomorphismCohomology
import Proposal.GeometricHodgeZeroTwistScalars
import Proposal.GeometricFiniteCechOneBoundaryLifts

/-!
# The conormal sequence and the hyperplane generator of cotangent cohomology

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The actual Euler connecting map generates ambient cotangent H-one

The five negative twists have vanishing ordinary H-one, as proved by
their actual Laurent charts. Finite products preserve this vanishing.
The genuine Euler short exact sequence therefore makes its connecting
map from global O(0) sections onto H-one of the actual Euler kernel.
This concerns the ambient kernel; comparison with intrinsic cotangent
cohomology still requires exactness of the conormal complex.
-/

noncomputable section
namespace CycleQ2HodgeCotangentEulerCohomology

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace CategoryTheory.Abelian
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeCotangentEulerSheaf
open CycleQ2HodgeCotangentEulerExact
open CycleQ2HodgeThreefoldTwist
open CycleQ2GeometricOpenCoverAdditiveExactness (additiveComplex)
open CycleQ2GeometricConeCech.HZero (sectionsEquiv)
open CycleQ2InjectiveCech (AbSheaf freeOpen)
open CycleQ2GenericSexticGradient (CoeffRing)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
  HasExt.standard _

variable {R : Type} [CommRing R] [Nontrivial R] (φ : CoeffRing →+* R)

abbrev Add (M : (threefold φ).Modules) :=
  (SheafOfModules.toSheaf (threefold φ).ringCatSheaf).obj M
abbrev H (M : (threefold φ).Modules) (n : ℕ) := Sheaf.H'.{1} (Add φ M) n ⊤
abbrev addEuler := additiveComplex (eulerSequence φ)

theorem addEuler_shortExact (h : IsUnit (φ vertexCoefficient)) : (addEuler φ).ShortExact := by
  let F := SheafOfModules.toSheaf.{0} (threefold φ).ringCatSheaf
  letI : F.PreservesZeroMorphisms :=
    CycleQ2GeometricSheafLocalExactness.moduleSheaf_toSheaf_preservesZeroMorphisms
      (X := (threefold φ : TopCat)) (threefold φ).ringCatSheaf
  letI : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} (threefold φ).ringCatSheaf))
  have hs := euler_shortExact φ h
  have he := hs.exact.map_of_mono_of_preservesKernel F hs.mono_f inferInstance
  refine { exact := he, mono_f := ?_, epi_g := ?_ }
  · change Mono (F.map (kernel.ι (eulerMap φ)))
    infer_instance
  · exact euler_additive_epi φ h

def connecting (h : IsUnit (φ vertexCoefficient)) : Γ(twist φ 0,⊤) →+ H φ (ambient φ) 1 :=
  (CycleQ2GeometricIntrinsicCartierCohomology.openConnecting (addEuler_shortExact φ h) 0 ⊤).comp
    (sectionsEquiv (addEuler φ).X₃ ⊤).symm.toAddMonoidHom

def rawHEquiv (n : ℕ) : H φ (raw φ) n ≃+ (∀ j, H φ (pieces φ j) n) := by
  let F := SheafOfModules.toSheaf (threefold φ).ringCatSheaf
  let Z := fun j => F.obj (pieces φ j)
  let A := freeOpen (⊤ : (threefold φ).Opens)
  let e := PreservesProduct.iso F (pieces φ) ≪≫ (biproduct.isoProduct Z).symm
  exact (((extFunctorObj A n).mapIso e).addCommGroupIsoToAddEquiv).trans
    (Ext.addEquivBiproduct A (biproduct.isBilimit Z) n)

theorem piece_hOne (h : IsUnit (φ vertexCoefficient)) (j : Fin 5) :
    Subsingleton (H φ (pieces φ j) 1) := by
  letI := (CycleQ2HodgeTwistTorusChart.ordinary_vanishing φ h (-(CycleQ2GeometricIncidenceProj.geometricWeight j : ℤ))).1
  exact (CycleQ2GeometricSheafCohomologyRestriction.terminalCohomologyEquiv _
    (Add φ (pieces φ j)) ⊤ isTerminalTop 1).injective.subsingleton

theorem raw_hOne (h : IsUnit (φ vertexCoefficient)) : Subsingleton (H φ (raw φ) 1) := by
  letI (j : Fin 5) : Subsingleton (H φ (pieces φ j) 1) := piece_hOne φ h j
  exact (rawHEquiv φ 1).injective.subsingleton

/-- Every genuine ambient-kernel H-one class is the Euler boundary of a global section. -/
theorem connecting_surjective (h : IsUnit (φ vertexCoefficient)) : Function.Surjective (connecting φ h) := by
  intro c
  have hr := raw_hOne φ h
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₁ (freeOpen (⊤ : (threefold φ).Opens))
    (addEuler_shortExact φ h) c (hr.elim _ _) rfl
  refine ⟨sectionsEquiv (addEuler φ).X₃ ⊤ b, ?_⟩
  change CycleQ2GeometricIntrinsicCartierCohomology.openConnecting (addEuler_shortExact φ h) 0 ⊤
    ((sectionsEquiv (addEuler φ).X₃ ⊤).symm ((sectionsEquiv (addEuler φ).X₃ ⊤) b)) = c
  rw [AddEquiv.symm_apply_apply]
  exact hb

end CycleQ2HodgeCotangentEulerCohomology
end

/-!
## The original chart maps are localization maps on principal subopens

The homogeneous-localization chart is identified with the actual full
chart section ring. On each principal subopen its original coefficient
map is a localization of the native hypersurface quotient.
-/
noncomputable section
namespace CycleQ2HodgeCotangentAffineSections
open AlgebraicGeometry CategoryTheory Opposite
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeCotangentAtlasForms (complexOn)
open CycleQ2HodgeCotangentConormalComplex (affineMap)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_self)
attribute [local instance] complexOn
variable (φ : CoeffRing →+* ℂ) (i : Fin 4)

def functions : CycleQ2HodgeEuler.chart φ i ≃+* Γ(threefold φ,coordinateOpen φ i) :=
  (CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway (grade φ) (coord φ i.castSucc) (weightOne_mem_grade φ i) (by decide)).commRingCatIsoToRingEquiv

theorem functions_apply (a : CycleQ2HodgeEuler.chart φ i) :
    functions φ i a = affineMap φ i (coordinateOpen φ i) le_rfl a := by
  change (Proj.awayToSection (grade φ) (coord φ i.castSucc)) _ = res _ le_rfl _
  rw [res_self]
  rfl

theorem chart_isAffine : IsAffineOpen (coordinateOpen φ i) :=
  IsAffine.of_isIso (coordinateChart φ i).hom

@[instance_reducible] def sectionAlgebra (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    Algebra (CycleQ2HodgeEuler.chart φ i) Γ(threefold φ,V) :=
  (affineMap φ i V hi).toRingHom.toAlgebra

theorem sectionTower (V : (threefold φ).Opens) (hi : V ≤ coordinateOpen φ i) :
    letI := sectionAlgebra φ i V hi
    IsScalarTower ℂ (CycleQ2HodgeEuler.chart φ i) Γ(threefold φ,V) :=
  IsScalarTower.of_algHom (affineMap φ i V hi)

abbrev principal (r : Γ(threefold φ,coordinateOpen φ i)) : (threefold φ).Opens :=
  (threefold φ).basicOpen r

theorem principal_le (r : Γ(threefold φ,coordinateOpen φ i)) :
    principal φ i r ≤ coordinateOpen φ i := (threefold φ).basicOpen_le r

theorem principal_isAffine (r : Γ(threefold φ,coordinateOpen φ i)) :
    IsAffineOpen (principal φ i r) := (chart_isAffine φ i).basicOpen r

theorem principal_localization (r : Γ(threefold φ,coordinateOpen φ i)) :
    letI := sectionAlgebra φ i (principal φ i r) (principal_le φ i r)
    IsLocalization.Away ((functions φ i).symm r) Γ(threefold φ,principal φ i r) := by
  letI := sectionAlgebra φ i (principal φ i r) (principal_le φ i r)
  letI := (chart_isAffine φ i).isLocalization_basicOpen r
  apply IsLocalization.of_ringEquiv_left (functions φ i)
    (M₁ := Submonoid.powers r) (M₂ := Submonoid.powers ((functions φ i).symm r))
  · rw [Submonoid.map_powers,RingEquiv.apply_symm_apply]
  · intro a
    change affineMap φ i (principal φ i r) (principal_le φ i r) a =
      res _ (principal_le φ i r) (functions φ i a)
    rw [functions_apply]
    change res (threefold φ).sheaf (principal_le φ i r)
      ((Proj.awayToSection (grade φ) (coord φ i.castSucc))
        ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm a)) =
      res (threefold φ).sheaf (principal_le φ i r)
        (res (threefold φ).sheaf le_rfl ((Proj.awayToSection (grade φ) (coord φ i.castSucc))
          ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm a)))
    rw [res_self]

end CycleQ2HodgeCotangentAffineSections
end

/-!
## Exactness of the actual conormal maps on principal affine opens

The localized hypersurface presentation is realized by the original
coefficient frames and by the actual ordinary-to-sheaf differential map.
This proves section exactness and cotangent surjectivity on every
principal subopen of each original chart.
-/
noncomputable section
namespace CycleQ2HodgeCotangentConormalLocal
open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap coefficient)
open CycleQ2HodgeCotangentAtlasForms (complexOn Form nativeForm localForm coordinate Cotangent)
open CycleQ2HodgeCotangentConormalComplex (affineMap)
open CycleQ2HodgeCotangentSectionFrames (drop drop_apply drop_conormal)
open CycleQ2HodgeCotangentGlobalMap (toCotangent toCotangent_on_subopen)
open CycleQ2HodgeCotangentAffineSections (sectionAlgebra sectionTower principal principal_le principal_isAffine principal_localization functions)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricSectionDifferentials (toSheaf)
attribute [local instance] complexOn
variable (φ : CoeffRing →+* ℂ) (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)

def ordinaryMap : (Fin 4 → Γ(threefold φ,V)) →ₗ[Γ(threefold φ,V)] Form φ V :=
  ∑ j : Fin 4, (LinearMap.proj j).smulRight
    (KaehlerDifferential.D ℂ Γ(threefold φ,V)
      (affineMap φ i V hi (CycleQ2HodgeEuler.chartMap φ i (X j))))

theorem ordinaryMap_apply (v : Fin 4 → Γ(threefold φ,V)) :
    ordinaryMap φ i V hi v = ∑ j : Fin 4, v j •
      KaehlerDifferential.D ℂ Γ(threefold φ,V)
        (affineMap φ i V hi (CycleQ2HodgeEuler.chartMap φ i (X j))) := by
  simp [ordinaryMap]

theorem nativeForm_eq (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi a = ordinaryMap φ i V hi (drop φ i V hi a) := by
  have hp : coordinate φ i V hi i.castSucc = 1 := by
    rw [← CycleQ2HodgeCotangentConormalComplex.affineMap_coordinate]
    simp [CycleQ2HodgeEuler.coordinate]
  unfold nativeForm
  rw [Fin.sum_univ_succAbove _ i.castSucc,hp,Derivation.map_one_eq_zero,smul_zero,zero_add,
    ordinaryMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [drop_apply,← CycleQ2HodgeCotangentConormalComplex.affineMap_coordinate,
    CycleQ2HodgeEuler.coordinate,CycleQ2HodgeEuler.dehom_X_succAbove]

theorem globalMap_eq (h : IsUnit (φ vertexCoefficient)) (a : Γ(ambient φ,V)) :
    (toCotangent φ h).app V a = toSheaf (threefold φ).sheaf
      (schemeCoefficient (toBase φ)) V (ordinaryMap φ i V hi (drop φ i V hi a)) := by
  rw [toCotangent_on_subopen φ h i V hi,
    CycleQ2HodgeCotangentAtlasForms.localForm_eq_toSheaf,nativeForm_eq]

theorem ordinaryMap_exact (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := sectionAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) (v : Fin 4 → Γ(threefold φ,V)) :
    ordinaryMap φ i V hi v = 0 ↔ ∃ c : Γ(threefold φ,V), ∀ j : Fin 4,
      c * affineMap φ i V hi (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) = v j := by
  letI := sectionAlgebra φ i V hi
  letI := sectionTower φ i V hi
  letI := hS
  have he := CycleQ2HodgeCotangentLocalization.exact (CycleQ2HodgeEuler.F φ i) Γ(threefold φ,V) S v
  change ordinaryMap φ i V hi v = 0 ↔ ∃ c : Γ(threefold φ,V),
    (fun j => c * affineMap φ i V hi
      (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = v at he
  simpa only [funext_iff] using he

theorem ordinaryMap_surjective (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := sectionAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) : Function.Surjective (ordinaryMap φ i V hi) := by
  letI := sectionAlgebra φ i V hi
  letI := sectionTower φ i V hi
  letI := hS
  exact CycleQ2HodgeCotangentLocalization.surjective (CycleQ2HodgeEuler.F φ i) Γ(threefold φ,V) S

theorem section_exact (h : IsUnit (φ vertexCoefficient)) (hV : IsAffineOpen V)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := sectionAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) :
    Function.Exact ((conormalMap φ).app V) ((toCotangent φ h).app V) := by
  intro a
  constructor
  · intro ha
    rw [globalMap_eq φ i V hi h] at ha
    have hb := (CycleQ2AffineOpenOrdinaryDifferentials.toSheaf_bijective_of_isAffineOpen
      (schemeCoefficient (toBase φ)) V hV).injective
    have hz : ordinaryMap φ i V hi (drop φ i V hi a) = 0 := hb (ha.trans (map_zero _).symm)
    obtain ⟨c,hc⟩ := (ordinaryMap_exact φ i V hi S hS _).mp hz
    refine ⟨(chartFrame φ (-6) i V hi).symm c,(drop φ i V hi).injective ?_⟩
    funext j
    rw [drop_conormal,LinearEquiv.apply_symm_apply,mul_comm]
    exact hc j
  · rintro ⟨s,rfl⟩
    exact congrArg (fun f : twist φ (-6) ⟶ Cotangent φ => f.app V s)
      (CycleQ2HodgeCotangentConormalComplex.conormal_differential φ h)

theorem section_surjective (h : IsUnit (φ vertexCoefficient)) (hV : IsAffineOpen V)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := sectionAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) : Function.Surjective ((toCotangent φ h).app V) := by
  intro ω
  obtain ⟨w,hw⟩ := (CycleQ2AffineOpenOrdinaryDifferentials.toSheaf_bijective_of_isAffineOpen
    (schemeCoefficient (toBase φ)) V hV).surjective ω
  obtain ⟨v,hv⟩ := ordinaryMap_surjective φ i V hi S hS w
  refine ⟨(drop φ i V hi).symm v,?_⟩
  rw [globalMap_eq φ i V hi h,LinearEquiv.apply_symm_apply,hv,hw]

theorem principal_exact (h : IsUnit (φ vertexCoefficient)) (r : Γ(threefold φ,coordinateOpen φ i)) :
    Function.Exact ((conormalMap φ).app (principal φ i r))
      ((toCotangent φ h).app (principal φ i r)) :=
  section_exact φ i _ (principal_le φ i r) h (principal_isAffine φ i r)
    (Submonoid.powers ((functions φ i).symm r)) (principal_localization φ i r)

theorem principal_surjective (h : IsUnit (φ vertexCoefficient)) (r : Γ(threefold φ,coordinateOpen φ i)) :
    Function.Surjective ((toCotangent φ h).app (principal φ i r)) :=
  section_surjective φ i _ (principal_le φ i r) h (principal_isAffine φ i r)
    (Submonoid.powers ((functions φ i).symm r)) (principal_localization φ i r)

end CycleQ2HodgeCotangentConormalLocal
end

/-!
## The genuine conormal short exact sequence on the fixed smooth fiber

The original fixed-sextic Jacobian certificate makes the conormal map
injective in every chart frame. The principal affine section calculation
then proves short exactness of the actual global sheaf complex.
-/
noncomputable section
namespace CycleQ2HodgeCotangentConormalExact
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap)
open CycleQ2HodgeCotangentSectionFrames (drop drop_conormal)
open CycleQ2HodgeCotangentConormalComplex (affineMap conormalSequence)
open CycleQ2HodgeCotangentGlobalMap (toCotangent)
open CycleQ2HodgeCotangentAffineSections (principal principal_le chart_isAffine)
open CycleQ2HodgeCotangentConormalLocal (principal_exact principal_surjective)

private theorem gradient_scalar_injective {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (g : Fin 4 → A) (hg : Ideal.span (Set.range g) = ⊤) :
    Function.Injective (fun c : B => c • (fun j : Fin 4 => f (g j))) := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range g) := by rw [hg]; trivial
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hf : (∑ j : Fin 4, f (u j) * f (g j)) = 1 := by
    simpa only [map_sum,map_mul,map_one] using congrArg f hu
  have hc (c : B) : (∑ j : Fin 4, f (u j) * (c * f (g j))) = c := by
    calc
      _ = c * (∑ j : Fin 4, f (u j) * f (g j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = c := by rw [hf,mul_one]
  intro c d h
  have he := congrArg (fun v : Fin 4 → B => ∑ j : Fin 4, f (u j) * v j) h
  change (∑ j : Fin 4, f (u j) * (c * f (g j))) =
    (∑ j : Fin 4, f (u j) * (d * f (g j))) at he
  rwa [hc,hc] at he

attribute [local instance] CycleQ2HodgeCotangentAtlasForms.complexOn

variable (φ : CoeffRing →+* ℂ)

theorem conormal_section_injective (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (hg : Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤) :
    Function.Injective ((conormalMap φ).app V) := by
  intro s t hst
  apply (chartFrame φ (-6) i V hi).injective
  apply gradient_scalar_injective (affineMap φ i V hi).toRingHom _ hg
  funext j
  have he := congrFun (congrArg (drop φ i V hi) hst) j
  rw [drop_conormal,drop_conormal] at he
  change chartFrame φ (-6) i V hi s * affineMap φ i V hi _ =
    chartFrame φ (-6) i V hi t * affineMap φ i V hi _
  simpa only [mul_comm] using he

/-- The actual cotangent map is locally surjective on the original monic locus. -/
theorem cotangent_additive_epi (h : IsUnit (φ vertexCoefficient)) :
    Epi ((SheafOfModules.toSheaf (threefold φ).ringCatSheaf).map (toCotangent φ h)) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro V s x hx
  have hxc : x ∈ ⨆ i : Fin 4, U φ i := by rw [coordinateOpens_cover φ h]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxc
  obtain ⟨r,hr,hxr⟩ := (chart_isAffine φ i).exists_basicOpen_le ⟨x,hx⟩ hi
  exact ⟨principal φ i r,hr,principal_surjective φ i h r _,hxr⟩

/-- The global sheaf complex is short exact whenever its original chart
Jacobian ideals are the unit ideal. -/
theorem conormal_shortExact_of_gradient (h : IsUnit (φ vertexCoefficient))
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤) :
    (conormalSequence φ h).ShortExact := by
  apply CycleQ2GeometricSheafLocalExactness.moduleSheaf_shortExact_of_neighborhoods
    (threefold φ).ringCatSheaf (conormalSequence φ h)
  intro V x hx
  have hxc : x ∈ ⨆ i : Fin 4, U φ i := by rw [coordinateOpens_cover φ h]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxc
  obtain ⟨r,hr,hxr⟩ := (chart_isAffine φ i).exists_basicOpen_le ⟨x,hx⟩ hi
  exact ⟨principal φ i r,hr,hxr,
    conormal_section_injective φ i _ (principal_le φ i r) (hg i),
    principal_exact φ i h r,principal_surjective φ i h r⟩

/-- No smoothness or exactness premise remains: the original fixed-fiber
Jacobian certificate supplies every hypothesis of the actual sequence. -/
theorem literal_conormal_shortExact :
    (conormalSequence literalEval literal_vertex_unit).ShortExact :=
  conormal_shortExact_of_gradient literalEval literal_vertex_unit literal_chartGradient_span

end CycleQ2HodgeCotangentConormalExact
end

/-!
## Global Euler boundaries surject onto intrinsic cotangent H-one

For the actual fixed smooth fiber the conormal sequence is short exact.
Vanishing of H-two of O(-6) makes ambient-kernel H-one surject onto
intrinsic cotangent H-one. Composing with the genuine Euler connecting
map gives a surjective map from global O(0) sections. The previously
checked Laurent calculation identifies its source with the base field.
Identifying its image of one with the hyperplane dlog class is separate.
-/

section

set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace CycleQ2HodgeCotangentCohomology
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace CategoryTheory.Abelian
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2HodgeThreefoldTwist
open CycleQ2HodgeCotangentEulerSheaf (ambient)
open CycleQ2HodgeCotangentAtlasForms (Cotangent)
open CycleQ2HodgeCotangentConormalComplex (conormalSequence)
open CycleQ2HodgeCotangentConormalExact (literal_conormal_shortExact cotangent_additive_epi)
open CycleQ2HodgeCotangentEulerCohomology (Add H connecting connecting_surjective)
open CycleQ2GeometricOpenCoverAdditiveExactness (additiveComplex)
open CycleQ2InjectiveCech (AbSheaf freeOpen)
local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance (X : TopCat.{0}) : HasExt.{1}
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
  HasExt.standard _

local instance : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} (threefold literalEval)) :=
  HasExt.standard _

abbrev addConormal := additiveComplex (conormalSequence literalEval literal_vertex_unit)

theorem addConormal_shortExact : addConormal.ShortExact := by
  let F := SheafOfModules.toSheaf.{0} (threefold literalEval).ringCatSheaf
  letI : F.PreservesZeroMorphisms :=
    CycleQ2GeometricSheafLocalExactness.moduleSheaf_toSheaf_preservesZeroMorphisms
      (X := (threefold literalEval : TopCat)) (threefold literalEval).ringCatSheaf
  letI : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} (threefold literalEval).ringCatSheaf))
  let hs := literal_conormal_shortExact
  letI := hs.mono_f
  have he := hs.exact.map_of_mono_of_preservesKernel F hs.mono_f inferInstance
  refine { exact := he, mono_f := ?_, epi_g := ?_ }
  · change Mono (F.map (conormalSequence literalEval literal_vertex_unit).f)
    infer_instance
  · exact cotangent_additive_epi literalEval literal_vertex_unit

theorem conormal_hTwo : Subsingleton (H literalEval (twist literalEval (-6)) 2) := by
  letI := (CycleQ2HodgeTwistTorusChart.ordinary_vanishing literalEval literal_vertex_unit (-6)).2
  exact (CycleQ2GeometricSheafCohomologyRestriction.terminalCohomologyEquiv _
    (Add literalEval (twist literalEval (-6))) ⊤ isTerminalTop 2).injective.subsingleton

/-- The cohomology map is induced by the original global cotangent morphism. -/
def ambientToCotangent : H literalEval (ambient literalEval) 1 →+
    H literalEval (Cotangent literalEval) 1 :=
  (Ext.mk₀ addConormal.g : Ext.{1} addConormal.X₂ addConormal.X₃ 0).postcomp (freeOpen (⊤ : (threefold literalEval).Opens)) (add_zero 1)

theorem ambientToCotangent_surjective : Function.Surjective ambientToCotangent := by
  intro c
  have hz := conormal_hTwo
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ (freeOpen (⊤ : (threefold literalEval).Opens))
    addConormal_shortExact c (n₁ := 2) rfl (hz.elim _ _)
  exact ⟨b,hb⟩

/-- Every intrinsic cotangent H-one class is the image of an actual Euler boundary. -/
def eulerToCotangent : Γ(twist literalEval 0,⊤) →+ H literalEval (Cotangent literalEval) 1 :=
  ambientToCotangent.comp (connecting literalEval literal_vertex_unit)

theorem eulerToCotangent_surjective : Function.Surjective eulerToCotangent :=
  ambientToCotangent_surjective.comp (connecting_surjective literalEval literal_vertex_unit)

def constants : Γ(twist literalEval 0,⊤) ≃+ ℂ :=
  (CycleQ2HodgeTwistTorusChart.globalSections literalEval literal_vertex_unit 0).trans
    CycleQ2HodgeTwistConstantSections.degreeZeroEquiv

/-- The base-field parametrization includes the checked global-section comparison. -/
def scalarToCotangent : ℂ →+ H literalEval (Cotangent literalEval) 1 :=
  eulerToCotangent.comp constants.symm.toAddMonoidHom

theorem scalarToCotangent_surjective : Function.Surjective scalarToCotangent :=
  eulerToCotangent_surjective.comp constants.symm.surjective

end CycleQ2HodgeCotangentCohomology
end

end

/-!
## The Euler connecting class is represented by actual hyperplane dlog edges

The local Euler lifts restrict in the original sheaves. Their differences
are a genuine one-cocycle in the Euler kernel, representing the actual
connecting class. Applying the global cotangent morphism gives the
ordinary scalar-times-dlog formula on every common subopen, and the
same derived class in intrinsic cotangent cohomology.
-/

section

set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace CycleQ2HodgeCotangentEulerCech
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace CategoryTheory.Abelian
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient raw eulerMap)
open CycleQ2HodgeCotangentAtlasForms (complexOn Cotangent)
open CycleQ2HodgeCotangentEulerDlog (lift lift_euler lift_restrict edge edge_ι edge_restrict logarithmic)
open CycleQ2HodgeCotangentGlobalMap (toCotangent)
open CycleQ2HodgeCotangentEulerCohomology (Add H addEuler addEuler_shortExact connecting)
open CycleQ2SeedSectionSheafLimits (sectionKernelEquiv sectionKernelEquiv_val)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp moduleRes_app)
open CycleQ2InjectiveCech (AbSheaf Sections freeOpen freeOpenSections)
open CycleQ2FiniteInjectiveCech (One IsOneCocycle)
open CycleQ2FiniteCechDescent (mapOne mapOne_closed edgeValue_mapOne)
open CycleQ2FiniteCechHOne (cechOneClass cechOneClass_naturality)
open CycleQ2CechTwoToDerived (sectionExtZero)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricSectionDifferentials (toSheaf)
attribute [local instance] complexOn
local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance (X : TopCat.{0}) : HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  HasExt.standard _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
  HasExt.standard _
variable (φ : CoeffRing →+* ℂ)

def cocycle (s : Γ(twist φ 0,⊤)) : One (Add φ (ambient φ)) (U φ) := fun i k =>
  edge φ i k (U φ i ⊓ U φ k) inf_le_left inf_le_right (moduleRes (twist φ 0) le_top s)

theorem cocycle_value (s : Γ(twist φ 0,⊤)) (i k : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ U φ i) (hk : W ≤ U φ k) :
    moduleRes (ambient φ) (le_inf hi hk) (cocycle φ s i k) =
      edge φ i k W hi hk (moduleRes (twist φ 0) le_top s) := by
  rw [cocycle,edge_restrict,moduleRes_comp]

theorem cocycle_closed (s : Γ(twist φ 0,⊤)) : IsOneCocycle (Add φ (ambient φ)) (U φ) (cocycle φ s) := by
  intro i j k W hi hj hk
  change moduleRes (ambient φ) (le_inf hi hk) (cocycle φ s i k) =
    moduleRes (ambient φ) (le_inf hi hj) (cocycle φ s i j) +
      moduleRes (ambient φ) (le_inf hj hk) (cocycle φ s j k)
  rw [cocycle_value φ s i k W hi hk,cocycle_value φ s i j W hi hj,cocycle_value φ s j k W hj hk]
  apply (sectionKernelEquiv (eulerMap φ) W).injective
  apply Subtype.ext
  rw [sectionKernelEquiv_val,sectionKernelEquiv_val,map_add,edge_ι,edge_ι,edge_ι]
  abel

def lifts (s : Γ(twist φ 0,⊤)) : CycleQ2FiniteCechDescent.Zero (Add φ (raw φ)) (U φ) :=
  fun i => lift φ i (U φ i) le_rfl (moduleRes (twist φ 0) le_top s)

private theorem section_zero {X : TopCat.{0}} {F : AbSheaf X} (V : Opens X) (s : Sections F V) :
    sectionExtZero V s = (CycleQ2GeometricConeCech.HZero.sectionsEquiv F V).symm s := by
  apply (CycleQ2GeometricConeCech.HZero.sectionsEquiv F V).injective
  rw [AddEquiv.apply_symm_apply,sectionExtZero,CycleQ2GeometricConeCech.HZero.sectionsEquiv_mk₀]
  exact (freeOpenSections F V).apply_symm_apply s

theorem cocycle_class (h : IsUnit (φ vertexCoefficient)) (s : Γ(twist φ 0,⊤)) :
    cechOneClass (U φ) (coordinateOpens_cover φ h) (cocycle φ s) (cocycle_closed φ s) = connecting φ h s := by
  have he := CycleQ2AutomorphismCohomology.cechOneClass_of_lifts (U φ) (coordinateOpens_cover φ h)
    (addEuler_shortExact φ h) (cocycle φ s) (cocycle_closed φ s) (lifts φ s) s (by
      intro i j W hi hj
      change moduleRes (raw φ) hj (lifts φ s j) - moduleRes (raw φ) hi (lifts φ s i) =
        (kernel.ι (eulerMap φ)).app W (moduleRes (ambient φ) (le_inf hi hj) (cocycle φ s i j))
      rw [cocycle_value φ s i j W hi hj,
        edge_ι φ i j W hi hj (moduleRes (twist φ 0) le_top s)]
      change moduleRes (raw φ) hj (lift φ j (U φ j) le_rfl (moduleRes (twist φ 0) le_top s)) -
        moduleRes (raw φ) hi (lift φ i (U φ i) le_rfl (moduleRes (twist φ 0) le_top s)) = _
      rw [lift_restrict,lift_restrict,moduleRes_comp,moduleRes_comp]) (by
      funext i
      change moduleRes (twist φ 0) le_top s = (eulerMap φ).app (U φ i) (lifts φ s i)
      rw [lifts,lift_euler])
  rw [section_zero] at he
  exact he

def cotangentCocycle (h : IsUnit (φ vertexCoefficient)) (s : Γ(twist φ 0,⊤)) :
    One (Add φ (Cotangent φ)) (U φ) :=
  mapOne (U φ) ((SheafOfModules.toSheaf (threefold φ).ringCatSheaf).map (toCotangent φ h)) (cocycle φ s)

theorem cotangentCocycle_closed (h : IsUnit (φ vertexCoefficient)) (s : Γ(twist φ 0,⊤)) :
    IsOneCocycle (Add φ (Cotangent φ)) (U φ) (cotangentCocycle φ h s) :=
  mapOne_closed (U φ) _ _ (cocycle_closed φ s)

/-- On every common subopen these are the actual hyperplane logarithmic edges. -/
theorem cotangentCocycle_value (h : IsUnit (φ vertexCoefficient)) (s : Γ(twist φ 0,⊤))
    (i k : Fin 4) (W : (threefold φ).Opens) (hi : W ≤ U φ i) (hk : W ≤ U φ k) :
    CycleQ2FiniteInjectiveCech.edgeValue (Add φ (Cotangent φ)) (U φ) (cotangentCocycle φ h s) i k W hi hk =
      toSheaf (threefold φ).sheaf (schemeCoefficient (toBase φ)) W
        (chartFrame φ 0 i W hi (moduleRes (twist φ 0) le_top s) • logarithmic φ i k W hi hk) := by
  rw [cotangentCocycle,edgeValue_mapOne]
  change (toCotangent φ h).app W (moduleRes (ambient φ) (le_inf hi hk) (cocycle φ s i k)) = _
  rw [cocycle_value φ s i k W hi hk,CycleQ2HodgeCotangentEulerDlog.globalMap_edge]

/-- The derived class is precisely the image of the original Euler boundary. -/
theorem cotangentCocycle_class (h : IsUnit (φ vertexCoefficient)) (s : Γ(twist φ 0,⊤)) :
    cechOneClass (U φ) (coordinateOpens_cover φ h) (cotangentCocycle φ h s) (cotangentCocycle_closed φ h s) =
      (connecting φ h s).comp (Ext.mk₀ ((SheafOfModules.toSheaf (threefold φ).ringCatSheaf).map
        (toCotangent φ h))) (add_zero 1) := by
  rw [← cocycle_class φ h s]
  exact (cechOneClass_naturality (U φ) (coordinateOpens_cover φ h) _ (cocycle φ s) (cocycle_closed φ s)).symm

/-- Every intrinsic degree-one class on the original fixed fiber has one
of the actual logarithmic representatives displayed above. -/
theorem literal_cotangentCocycle_surjective (c : H literalEval (Cotangent literalEval) 1) :
    ∃ s : Γ(twist literalEval 0,⊤),
      cechOneClass (U literalEval) (coordinateOpens_cover literalEval literal_vertex_unit)
        (cotangentCocycle literalEval literal_vertex_unit s)
        (cotangentCocycle_closed literalEval literal_vertex_unit s) = c := by
  obtain ⟨s,hs⟩ := CycleQ2HodgeCotangentCohomology.eulerToCotangent_surjective c
  exact ⟨s,(cotangentCocycle_class literalEval literal_vertex_unit s).trans hs⟩

end CycleQ2HodgeCotangentEulerCech
end

end

/-!
## Actual one-form primitives modulo the canonical hyperplane cocycle

Every closed intrinsic one-form cochain on the original four weight-one
opens of the fixed fiber differs from a canonically constant multiple of
the hyperplane logarithmic cocycle by the boundary of actual one-form
sections on those same opens. No new cohomology premise is assumed.
-/

section

set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace CycleQ2HodgeCotangentOneFormPrimitives
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CycleQ2GeometricHodgeThreefold CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2HodgeTwistRatios (U)
open CycleQ2HodgeCotangentAtlasForms (Cotangent complexOn)
open CycleQ2HodgeCotangentEulerCohomology (Add)
open CycleQ2HodgeCotangentEulerDlog (logarithmic)
open CycleQ2HodgeCotangentEulerCech
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2FiniteInjectiveCech (One IsOneCocycle edgeValue)
open CycleQ2FiniteCechHOne (cechOneClass)
open CycleQ2FiniteCechDescent (Zero)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricSectionDifferentials (toSheaf)
attribute [local instance] complexOn
local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance (X : TopCat.{0}) : HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  HasExt.standard _
local instance : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} (threefold literalEval)) :=
  HasExt.standard _

abbrev Forms := Add literalEval (Cotangent literalEval)
abbrev cover := U literalEval

def scaledLog (φ : CoeffRing →+* ℂ) (i k : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ U φ i) (hk : W ≤ U φ k) (a : Γ(threefold φ,W)) :
    Sections (Add φ (Cotangent φ)) W :=
  toSheaf (threefold φ).sheaf (schemeCoefficient (toBase φ)) W
    (a • logarithmic φ i k W hi hk)

def scalarLog (φ : CoeffRing →+* ℂ) (c : ℂ) (i k : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ U φ i) (hk : W ≤ U φ k) : Sections (Add φ (Cotangent φ)) W :=
  scaledLog φ i k W hi hk (coefficientOn (threefold φ).sheaf (schemeCoefficient (toBase φ)) W c)

/-- The scalar is the canonical structure-map constant, and the primitive
uses actual sections on the same four original opens. -/
theorem one_primitive (u : One Forms cover) (hu : IsOneCocycle Forms cover u) :
    ∃ c : ℂ, ∃ p : Zero Forms cover,
      ∀ (i k : Fin 4) (W : (threefold literalEval).Opens) (hi : W ≤ cover i) (hk : W ≤ cover k),
        res Forms hk (p k) - res Forms hi (p i) = edgeValue Forms cover u i k W hi hk -
          scalarLog literalEval c i k W hi hk := by
  obtain ⟨s,hs⟩ := literal_cotangentCocycle_surjective
    (cechOneClass cover (coordinateOpens_cover literalEval literal_vertex_unit) u hu)
  obtain ⟨c,hc⟩ := CycleQ2HodgeZeroTwistScalars.exists_canonical_scalar literalEval literal_vertex_unit s
  obtain ⟨p,hp⟩ := CycleQ2FiniteCechOneBoundaryLifts.difference_primitive cover
    (coordinateOpens_cover literalEval literal_vertex_unit) u
    (cotangentCocycle literalEval literal_vertex_unit s) hu
    (cotangentCocycle_closed literalEval literal_vertex_unit s) hs.symm
  refine ⟨c,p,fun i k W hi hk => ?_⟩
  have he := hp i k W hi hk
  rw [cotangentCocycle_value literalEval literal_vertex_unit s i k W hi hk,hc i W hi] at he
  exact he

end CycleQ2HodgeCotangentOneFormPrimitives
end

end
