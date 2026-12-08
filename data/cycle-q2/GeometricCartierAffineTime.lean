import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricColumnCartierContraction
import Proposal.GeometricDualFiberSections
import Proposal.GeometricFilteredCup
import Proposal.GeometricCechThreeForms
import Proposal.GeometricSurfaceProjectiveCoefficients
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! Normalized time insertion on affine opens of the projective marked surface.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierAffineTime
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential HodgeComputer.CechDeRham
open CycleQ2ProjectiveCartierSpecialization CycleQ2CartierMarkedSurfaceFiber CycleQ2FirstOrderSurface
open scoped DualNumber

section Lift
variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    [Algebra ℂ[ε] B] [Algebra.FormallySmooth ℂ[ε] B]
    (hconst : algebraMap ℂ B = (algebraMap ℂ[ε] B).comp (algebraMap ℂ ℂ[ε]))
    (f : B →ₐ[ℂ] C)
    (hf : ∀ c : ℂ[ε], f (algebraMap ℂ[ε] B c) = algebraMap ℂ C c.fst)

include hf hconst in
/-- Lift the given reduction itself to dual numbers by formal smoothness.
Its epsilon coefficient has unit time speed with values in the given closed ring. -/
theorem exists_covector :
    ∃ v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] C, v (D ℂ B (algebraMap ℂ[ε] B ε)) = 1 := by
  let ψ := CycleQ2GeometricSurfaceFirstOrder.dualMap (algebraMap ℂ C)
  let : Algebra ℂ[ε] (DualNumber C) := ψ.toAlgebra
  let : Algebra ℂ[ε] C := ((algebraMap ℂ C).comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom).toAlgebra
  let π : DualNumber C →ₐ[ℂ[ε]] C :=
    { toRingHom := (TrivSqZeroExt.fstHom C C C).toRingHom, commutes' := fun _ => rfl }
  let f₀ : B →ₐ[ℂ[ε]] C := { toRingHom := f.toRingHom, commutes' := hf }
  have sur : Function.Surjective π := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq C C⟩
  let l := Algebra.FormallySmooth.liftOfSurjective f₀ π sur nil
  have hl (b : B) : (l b).fst = f b := Algebra.FormallySmooth.liftOfSurjective_apply f₀ π sur nil b
  have hc (x : ℂ) : l (algebraMap ℂ B x) = ψ (algebraMap ℂ ℂ[ε] x) := by
    rw [RingHom.congr_fun hconst x]; exact l.commutes _
  let : Algebra B C := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ B C := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let d : Derivation ℂ B C := {
    toFun := fun b => (l b).snd
    map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add l x y)
    map_smul' := fun s b => by
      rw [Algebra.smul_def, map_mul, hc]
      change algebraMap ℂ C s * (l b).snd + algebraMap ℂ C 0 * (l b).fst = _
      simp [Algebra.smul_def]
    map_one_eq_zero' := by change (l 1).snd = 0; rw [map_one]; rfl
    leibniz' := fun x y => by
      change (l (x * y)).snd = _
      rw [map_mul]
      change (l x).fst * (l y).snd + (l x).snd * (l y).fst = f x * (l y).snd + f y * (l x).snd
      rw [hl, hl, mul_comm (l x).snd] }
  refine ⟨CycleQ2ThreefoldContractionAlongMap.alongCovector d, ?_⟩
  rw [CycleQ2ThreefoldContractionAlongMap.alongCovector_D]
  change (l (algebraMap ℂ[ε] B ε)).snd = 1
  rw [l.commutes]
  exact map_one (algebraMap ℂ C)
end Lift

abbrev signedBase := signedInclusion ≫ markedBase
private abbrev fixedBase := signedSurfaceIso.hom ≫ pullback.fst
  CycleQ2IncidenceFirstOrder.firstOrderClosedPoint firstOrderSurfaceToBase

private theorem over_point : signedInclusion ≫ firstOrderSurfaceToBase =
    fixedBase ≫ CycleQ2IncidenceFirstOrder.firstOrderClosedPoint := by
  simp only [signedInclusion, fixedBase, Category.assoc, pullback.condition]

private theorem fixed_structure : signedBase = fixedBase := by
  unfold signedBase markedBase
  rw [← Category.assoc, over_point, Category.assoc]
  change _ ≫ Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  have e : (CommRingCat.ofHom (algebraMap ℂ ℂ[ε])) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = 𝟙 _ := by ext c; rfl
  rw [e, Spec.map_id, Category.comp_id]

open CycleQ2GeometricSurfaceAdjunction
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf CycleQ2ExteriorSectionNaturality

/-- Reduction induces exactly the complex structure used by the original canonical sheaf. -/
theorem signed_structure : signedBase = CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 := by
  have e : literalCartierProjectiveIso.hom ≫ CycleQ2GeometricSurfaceCoefficients.projectiveToComplex 57 1 =
      CycleQ2GeometricIncidenceProj.surfaceToBase _ := by
    apply CycleQ2IncidenceFamilyContainment.projectiveMap_coefficientBase literalFromCartierGraded literalOriginal_irrelevant_le_map
    ext c
    exact literalFromCartierGraded_polynomial (MvPolynomial.C c)
  rw [fixed_structure]
  simp only [fixedBase, signedSurfaceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, seedIso_base]
  rw [← e, Iso.inv_hom_id_assoc]

private abbrev Surface := CycleQ2CartierProjectiveCover.projectiveSurface 57 1

private theorem closed_coeff (W : Surface.Opens) (z : ℂ) : algebraMap ℂ (Sec signedBase W) z =
    coefficientOn Surface.sheaf (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) W z := by
  rw [signed_structure]
  rfl

/-- Realize a contracted two-form in the marked surface's original canonical sheaf. -/
def nativeRealize (W : Surface.Opens) : deRhamSec signedBase W 2 →ₛₗ[RingHom.id (Sec signedBase W)]
    (CycleQ2SurfaceResidueSheafOverlap.surfaceExteriorSheaf 57 1).val.obj (Opposite.op W) :=
  exteriorSectionLift Surface.sheaf (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) _
    (universalDifferential Surface.sheaf _) W (RingHom.id (Sec signedBase W)) (closed_coeff W) 2

theorem nativeRealize_restrict {U W : Surface.Opens} (h : W ≤ U) (x : deRhamSec signedBase U 2) :
    (CycleQ2SurfaceResidueSheafOverlap.surfaceExteriorSheaf 57 1).val.map (homOfLE h).op (nativeRealize U x) =
      nativeRealize W (exteriorDifferentialMap (secRes signedBase h) 2 x) :=
  exteriorSectionLift_restriction Surface.sheaf (CycleQ2GeometricSurfaceCoefficients.projectiveGlobalCoefficient 57 1) _ (universalDifferential Surface.sheaf _)
    U (RingHom.id (Sec signedBase U)) (closed_coeff U) W h (RingHom.id (Sec signedBase W)) (closed_coeff W)
    (secRes signedBase h) (fun _ => rfl) 2 x

def reduction (O : firstOrderSurface.Opens) : Sec markedBase O →ₐ[ℂ]
    Sec signedBase (signedInclusion ⁻¹ᵁ O) := secPullback (f := signedInclusion) rfl le_rfl

abbrev timeSection (O : firstOrderSurface.Opens) : Sec markedBase O :=
  secStrHom firstOrderSurfaceToBase O ε

private theorem closed_scalar (O : firstOrderSurface.Opens) (c : ℂ[ε]) :
    reduction O (secStrHom firstOrderSurfaceToBase O c) =
      secStrHom signedBase (signedInclusion ⁻¹ᵁ O) c.fst := by
  let f := secPullback (sX := signedInclusion ≫ firstOrderSurfaceToBase)
    (sY := firstOrderSurfaceToBase) (f := signedInclusion) rfl (U := O) le_rfl
  have h := f.commutes c
  change _ = secStrHom (signedInclusion ≫ firstOrderSurfaceToBase) (signedInclusion ⁻¹ᵁ O) c at h
  refine h.trans ?_
  rw [over_point, fixed_structure]
  exact RingHom.congr_fun (CycleQ2RelativeCoefficientQuotient.section_scalars
    (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom fixedBase _) c

/-- Every affine subopen of the actual thickening admits a normalized tangent
along its actual closed immersion. -/
theorem affine_velocity (O : firstOrderSurface.Opens) (hO : IsAffineOpen O) :
    ∃ v : Ω[Sec markedBase O⁄ℂ] →ₛₗ[(reduction O).toRingHom] Sec signedBase (signedInclusion ⁻¹ᵁ O),
      v (D ℂ _ (timeSection O)) = 1 := by
  let B := Sec markedBase O
  let : Algebra ℂ[ε] B := Sec.algebra firstOrderSurfaceToBase O
  let := firstOrderSurfaceToBase_smooth
  let : Algebra.Smooth ℂ[ε] B := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (firstOrderSurfaceToBase.smooth_appLE (isAffineOpen_top _) hO _)
  exact exists_covector (B := B)
    (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap ℂ ℂ[ε]) firstOrderSurfaceToBase O)
    (reduction O) (closed_scalar O)

private theorem affine_structure {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R))
    {O : X.Opens} (hO : IsAffineOpen O) :
    Spec.map (CommRingCat.ofHom (secStrHom p O)) = hO.fromSpec ≫ p := by
  change Spec.map ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ O _) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hO _

private theorem signed_square : IsPullback signedInclusion fixedBase firstOrderSurfaceToBase
    CycleQ2IncidenceFirstOrder.firstOrderClosedPoint :=
  (IsPullback.of_iso_pullback ⟨over_point.symm⟩ signedSurfaceIso rfl rfl).flip

/-- Reduction on an affine subopen is the quotient by its own time section. -/
theorem affine_kernel (O : firstOrderSurface.Opens) (hO : IsAffineOpen O) :
    RingHom.ker (reduction O).toRingHom = Ideal.span {timeSection O} := by
  let hC := hO.preimage signedInclusion
  have square : IsPullback (Spec.map (signedInclusion.app O)) hC.fromSpec hO.fromSpec signedInclusion := by
    apply IsOpenImmersion.isPullback
    · simpa only [Scheme.Hom.appLE_eq_app] using
        (IsAffineOpen.SpecMap_appLE_fromSpec signedInclusion hO hC le_rfl).symm
    · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  apply CycleQ2DualFiberSections.kernel_of_dual_fiber (secStrHom firstOrderSurfaceToBase O)
    (secStrHom fixedBase (signedInclusion ⁻¹ᵁ O)) ((signedInclusion.app O).hom)
  rw [affine_structure fixedBase hC, affine_structure firstOrderSurfaceToBase hO]
  exact square.paste_vert signed_square

private theorem closed_three (O : firstOrderSurface.Opens) (hO : IsAffineOpen O) :
    Subsingleton (deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 3) := by
  rw [fixed_structure]
  let := smoothOfRelativeDimension_isStableUnderBaseChange 2
  let _ : SmoothOfRelativeDimension 2 (pullback.fst CycleQ2IncidenceFirstOrder.firstOrderClosedPoint firstOrderSurfaceToBase) :=
    MorphismProperty.pullback_fst _ _ firstOrderSurfaceToBase_smoothOfRelativeDimension
  let _ : SmoothOfRelativeDimension 2 fixedBase :=
    smoothOfRelativeDimension_comp 0 2 signedSurfaceIso.hom _
  exact CycleQ2FilteredCup.affine_forms_vanish fixedBase (n := 2) (by decide) (hO.preimage signedInclusion)

private def slotDerivation {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (f : B →ₐ[ℂ] C) (v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] C) :
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    Derivation ℂ B C := by
  letI := f.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  let m : Ω[B⁄ℂ] →ₗ[B] C := { toFun := v, map_add' := map_add v, map_smul' := v.map_smulₛₗ }
  exact m.compDer (D ℂ B)

private theorem slotDerivation_D {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (f : B →ₐ[ℂ] C) (v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] C) (r : B) :
    slotDerivation f v r = v (D ℂ B r) := rfl

private theorem along_slot {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (f : B →ₐ[ℂ] C) (v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] C) (ω : deRhamModule ℂ B 3) :
    letI := f.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    CycleQ2ThreefoldContractionAlongMap.ofDerivation 2 (slotDerivation f v) ω =
      CycleQ2ThreefoldContractionAlongMap.along 2 f v ω := by
  let := f.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom f
  apply congrArg (fun z => CycleQ2ThreefoldContractionAlongMap.along 2 f z ω)
  ext x
  have h : x ∈ Submodule.span B (Set.range (D ℂ B)) := by rw [span_range_derivation]; trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,rfl⟩ := hx
    exact CycleQ2ThreefoldContractionAlongMap.alongCovector_D _ _
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smulₛₗ, hx]

/-- Normalized affine time insertion in a surface three-form is independent of
the tangent lift, over the actual projective reduction. -/
theorem affine_unique (O : firstOrderSurface.Opens) (hO : IsAffineOpen O)
    (v w : Ω[Sec markedBase O⁄ℂ] →ₛₗ[(reduction O).toRingHom] Sec signedBase (signedInclusion ⁻¹ᵁ O))
    (he : v (D ℂ _ (timeSection O)) = w (D ℂ _ (timeSection O))) (ω : deRhamSec markedBase O 3) :
    CycleQ2ThreefoldContractionAlongMap.along 2 (reduction O) v ω =
      CycleQ2ThreefoldContractionAlongMap.along 2 (reduction O) w ω := by
  let := (reduction O).toRingHom.toAlgebra
  let := IsScalarTower.of_algHom (reduction O)
  let := closed_three O hO
  have e := CycleQ2ColumnCartierContraction.time_unique (timeSection O)
    (signedInclusion.app_surjective O hO) (affine_kernel O hO)
    (slotDerivation (reduction O) v) (slotDerivation (reduction O) w) he
  exact (along_slot (reduction O) v ω).symm.trans
    ((DFunLike.congr_fun e ω).trans (along_slot (reduction O) w ω))

variable {P O : firstOrderSurface.Opens} (h : O ≤ P) (hO : IsAffineOpen O)
private abbrev preLE := signedInclusion.preimage_mono h

abbrev fromOpen : Sec markedBase P →ₐ[ℂ] Sec signedBase (signedInclusion ⁻¹ᵁ O) :=
  secPullback (f := signedInclusion) rfl (preLE h)

private theorem reduce_res (s : Sec markedBase P) :
    reduction O (secRes markedBase h s) = fromOpen h s := by
  change (firstOrderSurface.presheaf.map (homOfLE h).op ≫ signedInclusion.appLE O _ le_rfl).hom s = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- The normalized covector from an ambient projective overlap into the functions
on any closed affine subopen beneath it. -/
def affineSlot : Ω[Sec markedBase P⁄ℂ] →ₛₗ[(fromOpen h).toRingHom] Sec signedBase (signedInclusion ⁻¹ᵁ O) where
  toFun x := (affine_velocity O hO).choose
    (CycleQ2GeometricAffineOverlap.differentialMap (secRes markedBase h) x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' s x := by
    rw [CycleQ2GeometricAffineOverlap.differentialMap_smul, LinearMap.map_smulₛₗ]
    exact congrArg (fun a : Sec signedBase (signedInclusion ⁻¹ᵁ O) => a • _) (reduce_res h s)

theorem affineSlot_time : affineSlot h hO (D ℂ _ (timeSection P)) = 1 := by
  change (affine_velocity O hO).choose (CycleQ2GeometricAffineOverlap.differentialMap _ _) = _
  rw [CycleQ2GeometricAffineOverlap.differentialMap_D]
  have hs : secRes markedBase h (timeSection P) = timeSection O :=
    (secRes firstOrderSurfaceToBase h).commutes ε
  rw [hs]
  exact (affine_velocity O hO).choose_spec

private theorem restrict_reduce (s : Sec markedBase P) :
    fromOpen h s = secRes signedBase (preLE h) (reduction P s) := by
  change _ = (signedInclusion.appLE P _ le_rfl ≫
    (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).presheaf.map (homOfLE (preLE h)).op).hom s
  rw [Scheme.Hom.appLE_map]
  rfl

/-- On nested affine opens the actual normalized surface contractions agree after
restriction, even when their velocities were chosen independently. -/
theorem affine_restrict (hP : IsAffineOpen P) (ω : deRhamSec markedBase P 3) :
    CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap (secRes signedBase (preLE h)) 2
      (CycleQ2ThreefoldContractionAlongMap.along 2 (reduction P) (affine_velocity P hP).choose ω) =
    CycleQ2ThreefoldContractionAlongMap.along 2 (fromOpen h) (affineSlot h hO) ω := by
  let B := Sec markedBase P
  let S := Sec signedBase (signedInclusion ⁻¹ᵁ P)
  let C := Sec signedBase (signedInclusion ⁻¹ᵁ O)
  let : Algebra B S := (reduction P).toRingHom.toAlgebra
  let : Algebra S C := (secRes signedBase (preLE h)).toRingHom.toAlgebra
  let : Algebra B C := (fromOpen h).toRingHom.toAlgebra
  let := IsScalarTower.of_algHom (reduction P)
  let := IsScalarTower.of_algHom (secRes signedBase (preLE h))
  let := IsScalarTower.of_algHom (fromOpen h)
  let : IsScalarTower B S C := IsScalarTower.of_algebraMap_eq' (RingHom.ext (restrict_reduce h))
  let := closed_three P hP
  let v := (affine_velocity P hP).choose
  let w := affineSlot h hO
  have he : w (D ℂ B (timeSection P)) = (secRes signedBase (preLE h)) (v (D ℂ B (timeSection P))) := by
    rw [affineSlot_time, (affine_velocity P hP).choose_spec, map_one]
  have e := CycleQ2ColumnCartierContraction.restrict_time (timeSection P)
    (signedInclusion.app_surjective P hP) (affine_kernel P hP)
    (slotDerivation (reduction P) v) (slotDerivation (fromOpen h) w) he ω
  exact (congrArg (CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap (secRes signedBase (preLE h)) 2)
    (along_slot (reduction P) v ω).symm).trans (e.trans (along_slot (fromOpen h) w ω))

end CycleQ2CartierAffineTime
end
#print axioms CycleQ2CartierAffineTime.affine_velocity
#print axioms CycleQ2CartierAffineTime.nativeRealize_restrict
#print axioms CycleQ2CartierAffineTime.affine_kernel
#print axioms CycleQ2CartierAffineTime.affine_unique
#print axioms CycleQ2CartierAffineTime.affineSlot_time
#print axioms CycleQ2CartierAffineTime.affine_restrict
