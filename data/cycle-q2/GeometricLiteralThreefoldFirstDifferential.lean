import Proposal.GeometricLiteralThreefoldExteriorDerivative
import Proposal.GeometricLiteralThreefoldDifferentialFrame
import Proposal.GeometricAffineOpenOrdinaryDifferentials
import Proposal.GeometricOrdinaryExteriorSections
import Proposal.GeometricLiteralThreefoldGradientAtlas
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Exterior differentiation of one-forms on the fixed threefold

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Exterior differentiation of one-forms in an exact threefold frame

The actual Kähler basis defines an additive differential by differentiating
its coefficients. Commutation of the three coordinate derivations proves
that exact one-forms and logarithmic differentials are closed. The formula
on arbitrary a db also proves independence of the chosen exact frame.
-/
noncomputable section
namespace CycleQ2ThreefoldExteriorOneFrame
open Module CycleQ2LiteralThreefoldCartan
open CycleQ2LiteralThreefoldExteriorDerivative (partials_commute)
open CycleQ2ExteriorSectionNaturality CycleQ2GeometricAffineOverlap
variable {A : Type} [CommRing A] [Algebra ℂ A]

def wedge (α β : OneForms A) : Forms A 2 := exteriorPower.ιMulti A 2 ![α,β]

def wedgeLeft (β : OneForms A) : OneForms A →ₗ[A] Forms A 2 where
  toFun α := wedge α β
  map_add' α γ := (exteriorPower.ιMulti A 2).map_vecCons_add ![β] α γ
  map_smul' a α := (exteriorPower.ιMulti A 2).map_vecCons_smul ![β] a α

def wedgeRight (α : OneForms A) : OneForms A →ₗ[A] Forms A 2 where
  toFun β := wedge α β
  map_add' β γ := ((exteriorPower.ιMulti A 2).curryLeft α).map_vecCons_add ![] β γ
  map_smul' a β := ((exteriorPower.ιMulti A 2).curryLeft α).map_vecCons_smul ![] a β

theorem wedge_self (α : OneForms A) : wedge α α = 0 :=
  (exteriorPower.ιMulti A 2).map_eq_zero_of_eq ![α,α] (by rfl : ![α,α] (0 : Fin 2) = ![α,α] 1) (by decide)

theorem wedge_swap (α β : OneForms A) : wedge β α = -wedge α β := by
  have he : ![β,α] = ![α,β] ∘ Equiv.swap (0 : Fin 2) 1 := by funext i; fin_cases i <;> rfl
  unfold wedge
  rw [he,AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)]

variable (b : Basis (Fin 3) A (OneForms A))

def differential : OneForms A →+ Forms A 2 :=
  ∑ i : Fin 3, (wedgeLeft (b i)).toAddMonoidHom.comp
    ((KaehlerDifferential.D ℂ A).toLinearMap.toAddMonoidHom.comp (b.coord i).toAddMonoidHom)

theorem differential_apply (ω : OneForms A) :
    differential b ω = ∑ i : Fin 3, wedge (KaehlerDifferential.D ℂ A (b.coord i ω)) (b i) := by
  simp [differential,wedgeLeft]

private theorem derivative_expansion (f : A) :
    KaehlerDifferential.D ℂ A f = ∑ i : Fin 3, coordinateDerivation b i f • b i :=
  (b.sum_repr _).symm

theorem differential_D (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i)) (f : A) :
    differential b (KaehlerDifferential.D ℂ A f) = 0 := by
  rw [differential_apply]
  change (∑ i : Fin 3, wedge (KaehlerDifferential.D ℂ A (coordinateDerivation b i f)) (b i)) = 0
  simp_rw [derivative_expansion b]
  change (∑ i : Fin 3, wedgeLeft (b i) (∑ j : Fin 3,
    coordinateDerivation b j (coordinateDerivation b i f) • b j)) = 0
  simp only [map_sum,map_smul]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    coordinateDerivation b j (coordinateDerivation b i f) • wedge (b j) (b i)) = 0
  simp only [Fin.sum_univ_three,wedge_self,smul_zero,zero_add,add_zero]
  rw [wedge_swap (b 1) (b 0),wedge_swap (b 2) (b 0),wedge_swap (b 2) (b 1),
    partials_commute b u hu 1 0,partials_commute b u hu 2 0,partials_commute b u hu 2 1]
  simp only [smul_neg]
  abel

theorem differential_smul (a : A) (ω : OneForms A) :
    differential b (a • ω) = a • differential b ω + wedge (KaehlerDifferential.D ℂ A a) ω := by
  rw [differential_apply]
  simp only [map_smul,smul_eq_mul,Derivation.leibniz]
  change (∑ i : Fin 3, wedgeLeft (b i)
    (a • KaehlerDifferential.D ℂ A (b.coord i ω) + b.coord i ω • KaehlerDifferential.D ℂ A a)) = _
  simp only [map_add,map_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  change a • differential b ω + (∑ i : Fin 3, b.coord i ω • wedgeRight (KaehlerDifferential.D ℂ A a) (b i)) = _
  simp only [← map_smul,← map_sum]
  have he : (∑ i : Fin 3, b.coord i ω • b i) = ω := b.sum_repr ω
  rw [he]
  rfl

theorem differential_symbol (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i)) (a f : A) :
    differential b (a • KaehlerDifferential.D ℂ A f) =
      wedge (KaehlerDifferential.D ℂ A a) (KaehlerDifferential.D ℂ A f) := by
  rw [differential_smul,differential_D b u hu,smul_zero,zero_add]

theorem differential_log (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i)) (v : Aˣ) :
    differential b ((v⁻¹ : Aˣ).val • KaehlerDifferential.D ℂ A (v : A)) = 0 := by
  rw [differential_symbol b u hu]
  have hv : KaehlerDifferential.D ℂ A ((v⁻¹ : Aˣ).val) =
      -((v⁻¹ : Aˣ).val ^ 2) • KaehlerDifferential.D ℂ A (v : A) :=
    (KaehlerDifferential.D ℂ A).leibniz_of_mul_eq_one (by simp)
  rw [hv]
  change wedgeLeft (KaehlerDifferential.D ℂ A (v : A))
    (-((v⁻¹ : Aˣ).val ^ 2) • KaehlerDifferential.D ℂ A (v : A)) = 0
  rw [map_smul]
  change -((v⁻¹ : Aˣ).val ^ 2) • wedge (KaehlerDifferential.D ℂ A (v : A)) (KaehlerDifferential.D ℂ A (v : A)) = 0
  rw [wedge_self,smul_zero]

theorem differential_scalar_log (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (c : ℂ) (v : Aˣ) :
    differential b (algebraMap ℂ A c • ((v⁻¹ : Aˣ).val • KaehlerDifferential.D ℂ A (v : A))) = 0 := by
  rw [differential_smul,differential_log b u hu,smul_zero,zero_add,Derivation.map_algebraMap]
  exact map_zero (wedgeLeft _)

/-- Pullback of one-forms commutes with the actual differential for any
pair of exact coordinate frames. -/
theorem differential_natural {B : Type} [CommRing B] [Algebra ℂ B]
    (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (f : A →ₐ[ℂ] B) (c : Basis (Fin 3) B (OneForms B))
    (v : Fin 3 → B) (hv : ∀ i, c i = KaehlerDifferential.D ℂ B (v i)) (ω : OneForms A) :
    exteriorDifferentialMap f 2 (differential b ω) = differential c (differentialMap f ω) := by
  rw [← b.sum_repr ω]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hu,differential_symbol b u hu,differentialMap_smul,differentialMap_D,
    differential_symbol c v hv]
  unfold wedge
  rw [exteriorDifferentialMap_wedge]
  congr 1
  funext j
  fin_cases j <;> exact differentialMap_D f _

/-- The next exterior differential kills the derivative of every one-form. -/
theorem differential_two_one (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (ω : OneForms A) :
    CycleQ2LiteralThreefoldExteriorDerivative.additive b (differential b ω) = 0 := by
  rw [← b.sum_repr ω,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hu,differential_symbol b u hu]
  have he := CycleQ2LiteralThreefoldExteriorDerivative.exteriorD2_exact_wedge b u hu
    1 (b.coord i ω) (u i)
  rw [one_smul,Derivation.map_one_eq_zero] at he
  have hz : exteriorPower.ιMulti A 3 ![0,KaehlerDifferential.D ℂ A (b.coord i ω),
      KaehlerDifferential.D ℂ A (u i)] = 0 := by
    exact (exteriorPower.ιMulti A 3).map_coord_zero 0 (by rfl)
  exact he.trans hz

end CycleQ2ThreefoldExteriorOneFrame
end

/-!
## Actual Kähler frames and their one-form differential on affine subopens

A chart with an exact three-element Kähler basis gives such a basis on
every affine subopen. The ordinary-to-sheaf map is bijective there, and
the existing actual section frame transports the basis back to ordinary
Kähler differentials of that subopen's original function ring.
-/
noncomputable section
namespace CycleQ2AffineExactCotangentFrames
open AlgebraicGeometry CategoryTheory Opposite Module
open CycleQ2GeometricAffineChartSections
open CycleQ2GeometricSectionDifferentials
open CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricDifferentialChartTransport
open CycleQ2GeometricSheafKaehlerMap
open CycleQ2LiteralThreefoldDifferentialFrame (sectionBasis sectionBasis_apply)
variable {X : Scheme.{0}} {U : X.Opens} {A : Type} [CommRing A] [Algebra ℂ A]
  (e : U.toScheme ≅ Spec (CommRingCat.of A)) (f : X ⟶ Spec (CommRingCat.of ℂ))
  (h : e.inv ≫ U.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
  (b : Basis (Fin 3) A (KaehlerDifferential ℂ A))

def nativeEquiv (V : Over U) (hV : IsAffineOpen V.left) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    SectionForms X.sheaf (schemeCoefficient f) V.left ≃ₗ[SectionRing X.sheaf V.left]
      (ChartDifferentialModule f).val.obj (op V) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  exact LinearEquiv.ofBijective (toSheaf X.sheaf (schemeCoefficient f) V.left)
    (CycleQ2AffineOpenOrdinaryDifferentials.toSheaf_bijective_of_isAffineOpen
      (schemeCoefficient f) V.left hV)

def nativeFrame (V : Over U) (hV : IsAffineOpen V.left) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    Basis (Fin 3) (SectionRing X.sheaf V.left) (SectionForms X.sheaf (schemeCoefficient f) V.left) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  let B : Basis (Fin 3) (SectionRing X.sheaf V.left) ((ChartDifferentialModule f).val.obj (op V)) :=
    sectionBasis e f h b V
  exact B.map (nativeEquiv f V hV).symm

theorem nativeFrame_apply (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (V : Over U) (hV : IsAffineOpen V.left) (i : Fin 3) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    nativeFrame e f h b V hV i =
      KaehlerDifferential.D ℂ (SectionRing X.sheaf V.left) (chartSection e V (u i)) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  apply (nativeEquiv f V hV).injective
  rw [nativeFrame,Basis.map_apply,LinearEquiv.apply_symm_apply,sectionBasis_apply,hu]
  change sectionLift X.sheaf (schemeCoefficient f)
    (differentialSheaf X.sheaf (schemeCoefficient f)) (universalDifferential X.sheaf (schemeCoefficient f))
    V.left (chartSection e V) (chartSection_complex e f h V) (KaehlerDifferential.D ℂ A (u i)) = _
  rw [sectionLift_D]
  rfl

def differential (V : Over U) (hV : IsAffineOpen V.left) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    SectionForms X.sheaf (schemeCoefficient f) V.left →+
      ⋀[SectionRing X.sheaf V.left]^2 (SectionForms X.sheaf (schemeCoefficient f) V.left) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  exact CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame e f h b V hV)

theorem differential_D (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (V : Over U) (hV : IsAffineOpen V.left) (a : SectionRing X.sheaf V.left) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    differential e f h b V hV (KaehlerDifferential.D ℂ (SectionRing X.sheaf V.left) a) = 0 := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  exact CycleQ2ThreefoldExteriorOneFrame.differential_D (nativeFrame e f h b V hV)
    (fun i => chartSection e V (u i)) (nativeFrame_apply e f h b u hu V hV) a

/-- The operator commutes with the actual section-ring restriction map. -/
theorem differential_restrict (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    {V W : Over U} (a : V ⟶ W) (hV : IsAffineOpen V.left) (hW : IsAffineOpen W.left)
    (ω : SectionForms X.sheaf (schemeCoefficient f) W.left) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) W.left
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap
        (sectionRestriction X.sheaf (schemeCoefficient f) a.left.le) 2 (differential e f h b W hW ω) =
      differential e f h b V hV (CycleQ2GeometricAffineOverlap.differentialMap
        (sectionRestriction X.sheaf (schemeCoefficient f) a.left.le) ω) := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) W.left
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  exact CycleQ2ThreefoldExteriorOneFrame.differential_natural (nativeFrame e f h b W hW)
    (fun i => chartSection e W (u i)) (nativeFrame_apply e f h b u hu W hW)
    (sectionRestriction X.sheaf (schemeCoefficient f) a.left.le) (nativeFrame e f h b V hV)
    (fun i => chartSection e V (u i)) (nativeFrame_apply e f h b u hu V hV) ω

/-- Canonical scalar multiples of unit dlogs are closed in the actual
ordinary Kähler module of each affine subopen. -/
theorem differential_scalar_log (u : Fin 3 → A) (hu : ∀ i, b i = KaehlerDifferential.D ℂ A (u i))
    (V : Over U) (hV : IsAffineOpen V.left) (c : ℂ) (v : (SectionRing X.sheaf V.left)ˣ) :
    letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
    differential e f h b V hV ((coefficientOn X.sheaf (schemeCoefficient f) V.left c) •
      ((v⁻¹ : (SectionRing X.sheaf V.left)ˣ).val • KaehlerDifferential.D ℂ (SectionRing X.sheaf V.left) (v : SectionRing X.sheaf V.left))) = 0 := by
  letI := sectionAlgebra X.sheaf (schemeCoefficient f) V.left
  exact CycleQ2ThreefoldExteriorOneFrame.differential_scalar_log (nativeFrame e f h b V hV)
    (fun i => chartSection e V (u i)) (nativeFrame_apply e f h b u hu V hV) c v

end CycleQ2AffineExactCotangentFrames
end

/-!
## The actual first exterior differential on the original fixed threefold

Affine subopens of the sixteen original gradient charts form a basis.
On each such open the ordinary exact-frame differential is transported
through the actual ordinary-to-sheaf isomorphism, then mapped to the
actual exterior-square sheaf. Naturality for any two exact frames makes
these operators agree under every restriction, so they extend to one
genuine morphism of additive sheaves on the original fixed fiber.
-/
noncomputable section
namespace CycleQ2LiteralThreefoldFirstDifferential
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Module
open CycleQ2LiteralAmbientSmooth CycleQ2LiteralAmbientCharts CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralThreefoldGradientAtlas CycleQ2LiteralThreefoldResidueFrame
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricSectionDifferentials
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf)
open CycleQ2OrdinaryExteriorSections (toExterior toExterior_restrict)
open CycleQ2ThreefoldExteriorOneFrame (differential_natural differential_scalar_log)

abbrev X := IncidenceFiber 57
abbrev structural := incidenceFiberToComplex 57
abbrev coeff := schemeCoefficient structural
abbrev OneModule : X.Modules := differentialSheaf X.sheaf coeff
abbrev TwoModule : X.Modules := CycleQ2OrdinaryExteriorSections.Exterior X.sheaf coeff 2
abbrev One := addSheaf OneModule
abbrev Two := addSheaf TwoModule

structure FramedAffine where
  carrier : X.Opens
  affine : IsAffineOpen carrier
  i : Fin 4
  j : Fin 4
  within : carrier ≤ gOpen i j

theorem framed_isBasis : Opens.IsBasis (Set.range FramedAffine.carrier) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hx
  have hc : x ∈ ⨆ i, ⨆ j, gOpen i j := by rw [gOpen_cover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hc
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hi
  obtain ⟨W,hW,hxW,hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ V ⊓ gOpen i j from ⟨hx,hj⟩)
  exact ⟨W,⟨⟨W,hW,i,j,hWV.trans inf_le_right⟩,rfl⟩,hxW,hWV.trans inf_le_left⟩

theorem gradient_overComplex (i j : Fin 4) :
    (gradientIso i j).inv ≫ (gOpen i j).ι ≫ structural =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Patch i j))) := by
  rw [← Category.assoc,gradientIso_inv_ι,Category.assoc]
  change _ ≫ chartInclusion i ≫ incidenceFiberToComplex 57 = _
  rw [chartInclusion_overComplex,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (IsScalarTower.toAlgHom ℂ (T i) (Patch i j)).commutes)

abbrev chartObject (V : FramedAffine) := Over.mk (homOfLE V.within)

def coordinates (V : FramedAffine) (r : Fin 3) : SectionRing X.sheaf V.carrier :=
  chartSection (gradientIso V.i V.j) (chartObject V)
    (algebraMap (T V.i) (Patch V.i V.j)
      (Ideal.Quotient.mk _ (MvPolynomial.X ((_root_.finSuccEquiv 3) (V.j.succAbove r)))))

def nativeFrame (V : FramedAffine) :
    letI := sectionAlgebra X.sheaf coeff V.carrier
    Basis (Fin 3) (SectionRing X.sheaf V.carrier) (SectionForms X.sheaf coeff V.carrier) :=
  CycleQ2AffineExactCotangentFrames.nativeFrame (gradientIso V.i V.j) structural
    (gradient_overComplex V.i V.j) (basis V.i V.j) (chartObject V) V.affine

theorem nativeFrame_apply (V : FramedAffine) (r : Fin 3) :
    letI := sectionAlgebra X.sheaf coeff V.carrier
    nativeFrame V r = KaehlerDifferential.D ℂ (SectionRing X.sheaf V.carrier) (coordinates V r) :=
  CycleQ2AffineExactCotangentFrames.nativeFrame_apply (gradientIso V.i V.j) structural
    (gradient_overComplex V.i V.j) (basis V.i V.j) _ (basis_apply V.i V.j) (chartObject V) V.affine r

def ordinaryIso (V : FramedAffine) :
    letI := sectionAlgebra X.sheaf coeff V.carrier
    SectionForms X.sheaf coeff V.carrier ≃ₗ[SectionRing X.sheaf V.carrier] OneModule.val.obj (op V.carrier) := by
  letI := sectionAlgebra X.sheaf coeff V.carrier
  exact LinearEquiv.ofBijective (toSheaf X.sheaf coeff V.carrier)
    (CycleQ2AffineOpenOrdinaryDifferentials.toSheaf_bijective_of_isAffineOpen coeff V.carrier V.affine)

theorem ordinaryIso_restrict (V W : FramedAffine) (h : V.carrier ≤ W.carrier)
    (s : OneModule.val.obj (op W.carrier)) :
    letI := sectionAlgebra X.sheaf coeff W.carrier
    letI := sectionAlgebra X.sheaf coeff V.carrier
    (ordinaryIso V).symm (OneModule.val.map (homOfLE h).op s) =
      CycleQ2GeometricAffineOverlap.differentialMap (sectionRestriction X.sheaf coeff h) ((ordinaryIso W).symm s) := by
  letI := sectionAlgebra X.sheaf coeff W.carrier
  letI := sectionAlgebra X.sheaf coeff V.carrier
  apply (ordinaryIso V).injective
  rw [LinearEquiv.apply_symm_apply]
  change OneModule.val.map (homOfLE h).op s = toSheaf X.sheaf coeff V.carrier
    (CycleQ2GeometricAffineOverlap.differentialMap (sectionRestriction X.sheaf coeff h) ((ordinaryIso W).symm s))
  rw [← toSheaf_restrict]
  change OneModule.val.map (homOfLE h).op s = OneModule.val.map (homOfLE h).op
    ((ordinaryIso W) ((ordinaryIso W).symm s))
  rw [LinearEquiv.apply_symm_apply]

def on (V : FramedAffine) : One.obj.obj (op V.carrier) →+ Two.obj.obj (op V.carrier) := by
  letI := sectionAlgebra X.sheaf coeff V.carrier
  exact (toExterior X.sheaf coeff V.carrier 2).toAddMonoidHom.comp
    ((CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame V)).comp (ordinaryIso V).symm.toAddMonoidHom)

theorem on_restrict (W V : FramedAffine) (h : V.carrier ≤ W.carrier)
    (s : One.obj.obj (op W.carrier)) :
    on V (One.obj.map (homOfLE h).op s) = Two.obj.map (homOfLE h).op (on W s) := by
  letI := sectionAlgebra X.sheaf coeff W.carrier
  letI := sectionAlgebra X.sheaf coeff V.carrier
  change toExterior X.sheaf coeff V.carrier 2
    (CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame V)
      ((ordinaryIso V).symm (OneModule.val.map (homOfLE h).op s))) =
    TwoModule.val.map (homOfLE h).op (toExterior X.sheaf coeff W.carrier 2
      (CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame W) ((ordinaryIso W).symm s)))
  rw [ordinaryIso_restrict]
  rw [← differential_natural (nativeFrame W) (coordinates W) (nativeFrame_apply W)
    (sectionRestriction X.sheaf coeff h) (nativeFrame V) (coordinates V) (nativeFrame_apply V)]
  exact (toExterior_restrict X.sheaf coeff h 2 _).symm

private def onBasis : (inducedFunctor FramedAffine.carrier).op ⋙ One.obj ⟶
    (inducedFunctor FramedAffine.carrier).op ⋙ Two.obj where
  app V := AddCommGrpCat.ofHom (on V.unop)
  naturality W V j := by
    apply ConcreteCategory.hom_ext
    exact on_restrict W.unop V.unop j.unop.hom.le

/-- The actual global exterior differential from one-forms to two-forms. -/
def differential : One ⟶ Two where
  hom := TopCat.Sheaf.restrictHomEquivHom One.obj Two framed_isBasis onBasis

theorem differential_on (V : FramedAffine) (s : One.obj.obj (op V.carrier)) :
    differential.hom.app (op V.carrier) s = on V s :=
  ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app (F := One.obj) (F' := Two)
    framed_isBasis onBasis V) s

/-- The original universal differential of functions as an additive sheaf morphism. -/
def functionDifferential : structureAdditiveSheaf X ⟶ One where
  hom.app V := AddCommGrpCat.ofHom ((universalDifferential X.sheaf coeff).d (X := V))
  hom.naturality {V W} h := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (universalDifferential X.sheaf coeff).d_map h a

theorem on_exact (V : FramedAffine) (a : SectionRing X.sheaf V.carrier) :
    on V ((universalDifferential X.sheaf coeff).d (X := op V.carrier) a) = 0 := by
  letI := sectionAlgebra X.sheaf coeff V.carrier
  have he : (ordinaryIso V).symm ((universalDifferential X.sheaf coeff).d (X := op V.carrier) a) =
      KaehlerDifferential.D ℂ (SectionRing X.sheaf V.carrier) a := by
    apply (ordinaryIso V).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change toExterior X.sheaf coeff V.carrier 2
    (CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame V)
      ((ordinaryIso V).symm ((universalDifferential X.sheaf coeff).d (X := op V.carrier) a))) = 0
  rw [he,CycleQ2ThreefoldExteriorOneFrame.differential_D (nativeFrame V) (coordinates V) (nativeFrame_apply V),map_zero]

/-- The first two arrows of the actual global de Rham sequence compose to zero. -/
theorem function_differential_zero : functionDifferential ≫ differential = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ Two framed_isBasis
  intro V
  apply ConcreteCategory.hom_ext
  intro a
  change differential.hom.app (op V.carrier) ((universalDifferential X.sheaf coeff).d a) = 0
  rw [differential_on]
  exact on_exact V a

def scaledLog (W : X.Opens) (a : Γ(X,W)) (v : Γ(X,W)ˣ) : One.obj.obj (op W) :=
  a • ((v⁻¹ : Γ(X,W)ˣ).val • (universalDifferential X.sheaf coeff).d (X := op W) (v : Γ(X,W)))

def scalarLog (W : X.Opens) (c : ℂ) (v : Γ(X,W)ˣ) : One.obj.obj (op W) :=
  scaledLog W (coefficientOn X.sheaf coeff W c) v

theorem scaledLog_restrict {W V : X.Opens} (h : V ≤ W) (a : Γ(X,W)) (v : Γ(X,W)ˣ) :
    One.obj.map (homOfLE h).op (scaledLog W a v) =
      scaledLog V (X.presheaf.map (homOfLE h).op a)
        (Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom v) := by
  unfold scaledLog
  change OneModule.val.map (homOfLE h).op _ = _
  rw [OneModule.val.map_smul,OneModule.val.map_smul]
  have hd := ((universalDifferential X.sheaf coeff).d_map (homOfLE h).op (v : Γ(X,W))).symm
  change OneModule.val.map (homOfLE h).op ((universalDifferential X.sheaf coeff).d (X := op W) (v : Γ(X,W))) =
    (universalDifferential X.sheaf coeff).d (X := op V) (X.presheaf.map (homOfLE h).op (v : Γ(X,W))) at hd
  change (X.presheaf.map (homOfLE h).op a) •
    (X.presheaf.map (homOfLE h).op ((v⁻¹ : Γ(X,W)ˣ).val)) •
      (show OneModule.val.obj (op V) from
        OneModule.val.map (homOfLE h).op ((universalDifferential X.sheaf coeff).d (X := op W) (v : Γ(X,W)))) = _
  rw [hd]
  rfl

theorem scalarLog_restrict {W V : X.Opens} (h : V ≤ W) (c : ℂ) (v : Γ(X,W)ˣ) :
    One.obj.map (homOfLE h).op (scalarLog W c v) =
      scalarLog V c (Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom v) := by
  have hc := ConcreteCategory.congr_hom ((coefficientMap X.sheaf coeff).naturality (homOfLE h).op) c
  change coefficientOn X.sheaf coeff V c =
    X.presheaf.map (homOfLE h).op (coefficientOn X.sheaf coeff W c) at hc
  unfold scalarLog
  rw [scaledLog_restrict,← hc]

theorem on_scalar_log (V : FramedAffine) (c : ℂ) (v : Γ(X,V.carrier)ˣ) :
    on V (scalarLog V.carrier c v) = 0 := by
  letI := sectionAlgebra X.sheaf coeff V.carrier
  let w : (SectionRing X.sheaf V.carrier)ˣ := v
  have he : scalarLog V.carrier c v = toSheaf X.sheaf coeff V.carrier
      ((algebraMap ℂ (SectionRing X.sheaf V.carrier) c) •
        ((w⁻¹ : (SectionRing X.sheaf V.carrier)ˣ).val • KaehlerDifferential.D ℂ (SectionRing X.sheaf V.carrier) (w : SectionRing X.sheaf V.carrier))) := by
    rw [map_smul,map_smul,toSheaf_D]
    rfl
  rw [he]
  change toExterior X.sheaf coeff V.carrier 2
    (CycleQ2ThreefoldExteriorOneFrame.differential (nativeFrame V)
      ((ordinaryIso V).symm ((ordinaryIso V) _))) = 0
  rw [LinearEquiv.symm_apply_apply,differential_scalar_log (nativeFrame V) (coordinates V) (nativeFrame_apply V),map_zero]

/-- Every canonical constant multiple of a logarithmic unit differential
is closed in the actual global one-to-two-form sheaf differential. -/
theorem scalar_log_closed (W : X.Opens) (c : ℂ) (v : Γ(X,W)ˣ) :
    differential.hom.app (op W) (scalarLog W c v) = 0 := by
  let I := {V : FramedAffine // V.carrier ≤ W}
  let C : I → X.Opens := fun V => V.val.carrier
  have hc : W ≤ ⨆ V : I, C V := by
    intro x hx
    obtain ⟨V,⟨A,rfl⟩,hxV,hVW⟩ := Opens.isBasis_iff_nbhd.mp framed_isBasis hx
    exact Opens.mem_iSup.mpr ⟨⟨A,hVW⟩,hxV⟩
  apply Two.eq_of_locally_eq' C W (fun V => homOfLE V.property) hc
  intro V
  change Two.obj.map (homOfLE V.property).op (differential.hom.app (op W) (scalarLog W c v)) =
    Two.obj.map (homOfLE V.property).op 0
  rw [map_zero,← differential.hom.naturality_apply,differential_on,scalarLog_restrict]
  exact on_scalar_log V.val c _

end CycleQ2LiteralThreefoldFirstDifferential
end
