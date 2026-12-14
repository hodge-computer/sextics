import Proposal.GeometricLiteralAbelJacobiQPullback
import Proposal.GeometricChartSectionPullback
import Proposal.GeometricAutomorphismCohomology
import Proposal.GeometricFiniteCechHOneRefinement

/-!
# Cyclic pullback of the threefold Hodge cocycle

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Pullback of a native Kähler exterior form on compatible subopens

The exterior power of the scheme differential carries the exterior section
of an affine form through the same map of chart rings as the underlying
scheme morphism. The formula includes restriction to a subopen of the
inverse image.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldOrbitHodgePullback
open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricExteriorSheaf
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSchemeDifferentialMap
  CycleQ2GeometricSectionDifferentials CycleQ2ExteriorSectionNaturality CycleQ2ChartExteriorBinding
  CycleQ2LiteralAbelJacobiQPullback CycleQ2FiniteCechOrbitPullback

variable {X Y : Scheme.{0}} (j : X ⟶ Y) (cX : ℂ →+* Γ(X,⊤)) (cY : ℂ →+* Γ(Y,⊤))
  (hc : ∀ (U : Y.Opens) (c : ℂ), j.app U (coefficientOn Y.sheaf cY U c) =
    coefficientOn X.sheaf cX (j ⁻¹ᵁ U) c) (n : ℕ)

def formsMap := exteriorPull j (schemeDifferentialMap j cX cY hc) n

def formsAdd := (SheafOfModules.toSheaf Y.ringCatSheaf).map (formsMap j cX cY hc n)

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (U : Y.Opens) (f : A →+* Γ(Y,U)) (hf : ∀ c : ℂ, f (algebraMap ℂ A c) = coefficientOn Y.sheaf cY U c)

/-- Naturality on the full inverse image, before restriction. -/
theorem formsMap_sectionLift (ω : ⋀[A]^n (KaehlerDifferential ℂ A)) :
    (formsMap j cX cY hc n).val.app (op U)
      (exteriorSectionLift Y.sheaf cY _ (universalDifferential Y.sheaf cY) U f hf n ω) =
    exteriorSectionLift X.sheaf cX _ (universalDifferential X.sheaf cX) (j ⁻¹ᵁ U)
      ((j.app U).hom.comp f) (pulledSection_complex j cX cY hc U f hf) n ω := by
  unfold formsMap exteriorSectionLift
  change (exteriorPull j _ n).val.app (op U) (exteriorSection _ _ n U _) = exteriorSection _ _ n _ _
  rw [exteriorPull_section]
  apply congrArg (exteriorSection X.sheaf (differentialSheaf X.sheaf cX).val n (j ⁻¹ᵁ U))
  exact (exteriorMap_composition f (j.app U).hom ((j.app U).hom.comp f)
    (sectionLiftSemilinear Y.sheaf cY _ (universalDifferential Y.sheaf cY) U f hf)
    (onSections j (schemeDifferentialMap j cX cY hc) U)
    (sectionLiftSemilinear X.sheaf cX _ (universalDifferential X.sheaf cX) (j ⁻¹ᵁ U)
      ((j.app U).hom.comp f) (pulledSection_complex j cX cY hc U f hf))
    (fun _ => rfl) (fun η => (schemeDifferentialMap_sectionLift j cX cY hc U f hf η).symm) n ω).symm

/-- The pullback of an affine section on a subopen realizes the differential of
the chart ring map from the commuting chart square. -/
theorem formsMap_sectionLift_restrict (V : X.Opens) (hV : V ≤ j ⁻¹ᵁ U)
    (g : B →+* Γ(X,V)) (hg : ∀ c : ℂ, g (algebraMap ℂ B c) = coefficientOn X.sheaf cX V c)
    (φ : A →ₐ[ℂ] B) (hfg : ∀ a : A, j.appLE U V hV (f a) = g (φ a))
    (ω : ⋀[A]^n (KaehlerDifferential ℂ A)) :
    (exteriorSheaf X.sheaf (differentialSheaf X.sheaf cX).val n).val.map (homOfLE hV).op
      ((formsMap j cX cY hc n).val.app (op U)
        (exteriorSectionLift Y.sheaf cY _ (universalDifferential Y.sheaf cY) U f hf n ω)) =
    exteriorSectionLift X.sheaf cX _ (universalDifferential X.sheaf cX) V g hg n
      (exteriorDifferentialMap φ n ω) := by
  rw [formsMap_sectionLift]
  exact exteriorSectionLift_restriction X.sheaf cX _ (universalDifferential X.sheaf cX)
    (j ⁻¹ᵁ U) ((j.app U).hom.comp f) (pulledSection_complex j cX cY hc U f hf) V hV g hg φ hfg n ω

end CycleQ2LiteralThreefoldOrbitHodgePullback
end

/-!
## Action on the four-chart Hodge cocycle of the fixed threefold

The automorphism acts by the exterior square of its scheme differential.
The derived pullback is evaluated on the four original affine charts by
restricting the true inverse-image cocycle to these charts.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldOrbitHodgePullback
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace CycleQ2GeometricDifferentialSheaf
  CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2AutomorphismCohomology CycleQ2FiniteCechOrbitPullback CycleQ2FiniteCechHOne
  CycleQ2FiniteCechRefinement CycleQ2GeometricAffineChartSections
  CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
  CycleQ2GeometricSectionDifferentials CycleQ2ExteriorSectionNaturality

local instance : HasExt.{1} (AbSheaf (show TopCat from Threefold)) := HasExt.standard _

variable (e : Threefold ≅ Threefold) (hbase : e.hom ≫ structureMap = structureMap)
  (hU : ∀ i, fixedOpen i ≤ e.hom ⁻¹ᵁ fixedOpen i)

include hbase in
theorem compatible (U : Threefold.Opens) (c : ℂ) :
    e.hom.app U (coefficientOn Threefold.sheaf coefficients U c) =
      coefficientOn Threefold.sheaf coefficients (e.hom ⁻¹ᵁ U) c := by
  rw [coefficientOn_app, hbase]

def hodgeAdd : HodgeSheaf ⟶ push e.hom.base HodgeSheaf :=
  formsAdd e.hom coefficients coefficients (compatible e hbase) 2

def hodgePull : Hodge21 →+ Hodge21 :=
  pullH (B := HodgeSheaf) (D := HodgeSheaf) (Scheme.forgetToTop.mapIso e) (hodgeAdd e hbase) 1

variable (ω : NativeEdges) (hω : ∀ (i j k : Fin 4) (hij : i < j) (hjk : j < k), Face ω i j k hij hjk)

private theorem closedCocycle : IsOneCocycle HodgeSheaf fixedOpen (hodgeCocycle ω hω).val :=
  fun i j k W hi hj hk => ((hodgeCocycle ω hω).condition i j k W hi hj hk).symm

def actedCocycle : One HodgeSheaf fixedOpen :=
  restrictOne (cover e.hom.base fixedOpen) fixedOpen id hU
    (pullOne e.hom.base (hodgeAdd e hbase) fixedOpen (hodgeCocycle ω hω).val)

theorem actedCocycle_closed : IsOneCocycle HodgeSheaf fixedOpen (actedCocycle e hbase hU ω hω) :=
  restrictOne_closed (cover e.hom.base fixedOpen) fixedOpen id hU _
    (pullOne_closed e.hom.base (hodgeAdd e hbase) fixedOpen _ (closedCocycle ω hω))

theorem hodgePull_class :
    hodgePull e hbase (hodgeClass ω hω) =
      cechOneClass fixedOpen fixedOpen_cover (actedCocycle e hbase hU ω hω)
        (actedCocycle_closed e hbase hU ω hω) :=
  (pullH_cechOneClass (Scheme.forgetToTop.mapIso e) fixedOpen fixedOpen_cover
    (cover_top e.hom.base fixedOpen fixedOpen_cover) (hodgeAdd e hbase) _
    (closedCocycle ω hω)).trans
      (cechOneClass_refinement (cover e.hom.base fixedOpen) fixedOpen id hU
        (cover_top e.hom.base fixedOpen fixedOpen_cover) fixedOpen_cover _
        (pullOne_closed e.hom.base (hodgeAdd e hbase) fixedOpen _ (closedCocycle ω hω))).symm

theorem actedCocycle_edgeValue (i j : Fin 4)
    (W : Threefold.Opens) (hi : W ≤ fixedOpen i) (hj : W ≤ fixedOpen j) :
    edgeValue HodgeSheaf fixedOpen (actedCocycle e hbase hU ω hω) i j W hi hj =
    pullTo (F := HodgeSheaf) (G := HodgeSheaf) e.hom.base (hodgeAdd e hbase)
      (show W ≤ e.hom ⁻¹ᵁ (fixedOpen i ⊓ fixedOpen j) from le_inf (hi.trans (hU i)) (hj.trans (hU j)))
      (edgeValue HodgeSheaf fixedOpen (hodgeCocycle ω hω).val i j _ inf_le_left inf_le_right) := by
  unfold actedCocycle
  rw [edgeValue_restrictOne]
  exact edgeValue_pullOne e.hom.base (hodgeAdd e hbase) fixedOpen (hodgeCocycle ω hω).val
    i j (show W ≤ e.hom ⁻¹ᵁ (fixedOpen i ⊓ fixedOpen j) from le_inf (hi.trans (hU i)) (hj.trans (hU j)))
      inf_le_left inf_le_right

end CycleQ2LiteralThreefoldOrbitHodgePullback
end
