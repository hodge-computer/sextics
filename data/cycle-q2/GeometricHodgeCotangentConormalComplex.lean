import Proposal.GeometricHodgeCotangentEulerSheaf
import Proposal.GeometricHodgeCotangentEulerTransition
import Proposal.GeometricTwistedDifferential
import Proposal.GeometricAffineChartSections
import Proposal.GeometricModuleLocalIso
import Proposal.GeometricHodgeCotangentEulerExact
import Proposal.GeometricHodgeGlobalConstants

/-!
# From the Euler kernel to the cotangent conormal complex

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Ordinary cotangent forms from the actual Euler kernel

On every subopen of a weight-one chart, a section of the actual negative
twist kernel gives a sum of ordinary coordinate differentials. On common
subopens these Kähler forms agree before sheafification. The formulas
commute with the original restriction maps.
-/

noncomputable section
namespace CycleQ2HodgeCotangentAtlasForms

open AlgebraicGeometry CategoryTheory Opposite
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient coefficient pieceMap coefficient_radial_zero)
open CycleQ2GeometricSectionDifferentials
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricAffineOverlap (differentialMap differentialMap_D differentialMap_smul)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)

variable (φ : CoeffRing →+* ℂ)

@[instance_reducible] def complexOn (V : (threefold φ).Opens) :
    Algebra ℂ Γ(threefold φ,V) :=
  sectionAlgebra (threefold φ).sheaf (schemeCoefficient (toBase φ)) V

attribute [local instance] complexOn

abbrev Form (V : (threefold φ).Opens) :=
  KaehlerDifferential ℂ Γ(threefold φ,V)

abbrev coordinate (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) (j : Fin 5) :=
  normalized φ i (coord φ j) (coord_mem_grade φ j) V hi

def nativeForm (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) : Form φ V := by
  letI : Algebra ℂ Γ(threefold φ,V) :=
    sectionAlgebra (threefold φ).sheaf (schemeCoefficient (toBase φ)) V
  exact ∑ j : Fin 5, coefficient φ i V hi a j • KaehlerDifferential.D ℂ Γ(threefold φ,V)
    (coordinate φ i V hi j)

theorem transition_reverse (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) :
    transition φ i k V hi hk = (transition φ k i V hk hi)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((transition_comp φ i k i V hi hk hi).trans (transition_self φ i V hi))

theorem coordinate_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (j : Fin 5) :
    coordinate φ i V hi j =
      ((↑((transition φ k i V hk hi)⁻¹) : Γ(threefold φ,V)) ^ geometricWeight j) *
        coordinate φ k V hk j := by
  have hc := normalized_change φ i k (coord φ j) (coord_mem_grade φ j) V hi hk
  change coordinate φ i V hi j =
    ((transition φ i k V hi hk : Γ(threefold φ,V)) ^ geometricWeight j) * coordinate φ k V hk j at hc
  rw [transition_reverse] at hc
  exact hc

theorem coefficient_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi a j = (transition φ k i V hk hi : Γ(threefold φ,V)) ^ geometricWeight j *
      coefficient φ k V hk a j := by
  have hc := chartFrame_transition φ (-(geometricWeight j : ℤ)) i k V hi hk ((pieceMap φ j).app V a)
  change coefficient φ i V hi a j =
    (transition φ i k V hi hk ^ (-(geometricWeight j : ℤ)) : Γ(threefold φ,V)ˣ).val *
      coefficient φ k V hk a j at hc
  rw [transition_reverse] at hc
  simpa only [inv_zpow,zpow_neg,zpow_natCast,inv_pow,inv_inv,Units.val_pow_eq_pow_val] using hc

/-- The actual ordinary Kähler form is anchor-independent on each common open. -/
theorem nativeForm_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi a = nativeForm φ k V hk a := by
  letI : Algebra ℂ Γ(threefold φ,V) :=
    sectionAlgebra (threefold φ).sheaf (schemeCoefficient (toBase φ)) V
  have hz : (∑ j : Fin 5, (geometricWeight j : Γ(threefold φ,V)) *
      coefficient φ k V hk a j * coordinate φ k V hk j) = 0 := by
    calc
      _ = ∑ j : Fin 5, (geometricWeight j : Γ(threefold φ,V)) *
          coordinate φ k V hk j * coefficient φ k V hk a j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := coefficient_radial_zero φ k V hk a
  have he := CycleQ2HodgeCotangentEulerTransition.original_weights
    (KaehlerDifferential.D ℂ Γ(threefold φ,V)) (transition φ k i V hk hi)
    (coordinate φ k V hk) (coefficient φ k V hk a) hz
  unfold nativeForm
  simp_rw [coordinate_change φ i k V hi hk,coefficient_change φ i k V hi hk]
  exact he

theorem coefficient_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i W (hW.trans hi) (moduleRes (ambient φ) hW a) j =
      (threefold φ).presheaf.map (homOfLE hW).op (coefficient φ i V hi a j) := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [← moduleRes_app]
  exact CycleQ2HodgeAtlasLine.coordinate_restrict (cocycle φ (-(geometricWeight j : ℤ))) i hi hW _

theorem coefficient_add (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a b : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi (a+b) j = coefficient φ i V hi a j + coefficient φ i V hi b j := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [map_add,map_add]

theorem coefficient_smul (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi (c • a) j = c * coefficient φ i V hi a j := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [Scheme.Modules.Hom.app_smul,map_smul]
  rfl

theorem nativeForm_add (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a b : Γ(ambient φ,V)) :
    nativeForm φ i V hi (a+b) = nativeForm φ i V hi a + nativeForm φ i V hi b := by
  unfold nativeForm
  exact (Finset.sum_congr rfl (fun j _ => by rw [coefficient_add]; exact add_smul _ _ _)).trans
    Finset.sum_add_distrib

theorem nativeForm_smul (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi (c • a) = c • nativeForm φ i V hi a := by
  unfold nativeForm
  simp only [coefficient_smul,mul_smul,Finset.smul_sum]

abbrev Cotangent : (threefold φ).Modules := CycleQ2GeometricDifferentialSheaf.differentialSheaf
  (threefold φ).sheaf (schemeCoefficient (toBase φ))

abbrev D := CycleQ2GeometricDifferentialSheaf.universalDifferential
  (threefold φ).sheaf (schemeCoefficient (toBase φ))

def localForm (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) : Γ(Cotangent φ,V) :=
  ∑ j : Fin 5, coefficient φ i V hi a j • (D φ).d (X := op V) (coordinate φ i V hi j)

theorem localForm_eq_toSheaf (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) :
    localForm φ i V hi a = toSheaf (threefold φ).sheaf (schemeCoefficient (toBase φ)) V
      (nativeForm φ i V hi a) := by
  unfold localForm nativeForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact ((toSheaf (threefold φ).sheaf (schemeCoefficient (toBase φ)) V).map_smul
    (coefficient φ i V hi a j) (KaehlerDifferential.D ℂ Γ(threefold φ,V)
      (coordinate φ i V hi j))).symm

/-- The ordinary anchor identity gives equality in the actual differential sheaf. -/
theorem localForm_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (a : Γ(ambient φ,V)) :
    localForm φ i V hi a = localForm φ k V hk a := by
  rw [localForm_eq_toSheaf,localForm_eq_toSheaf,nativeForm_change φ i k V hi hk]

theorem localForm_add (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a b : Γ(ambient φ,V)) :
    localForm φ i V hi (a+b) = localForm φ i V hi a + localForm φ i V hi b := by
  unfold localForm
  simp only [coefficient_add,add_smul,Finset.sum_add_distrib]

theorem localForm_smul (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) :
    localForm φ i V hi (c • a) = c • localForm φ i V hi a := by
  unfold localForm
  simp only [coefficient_smul,mul_smul,Finset.smul_sum]

/-- Actual sheaf restriction agrees with the local differential formula. -/
theorem localForm_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V) (a : Γ(ambient φ,V)) :
    moduleRes (Cotangent φ) hW (localForm φ i V hi a) =
      localForm φ i W (hW.trans hi) (moduleRes (ambient φ) hW a) := by
  unfold localForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (Cotangent φ).val.map (homOfLE hW).op
    (coefficient φ i V hi a j • (D φ).d (coordinate φ i V hi j)) = _
  rw [PresheafOfModules.map_smul]
  have hc := normalized_restrict φ i (coord φ j) (coord_mem_grade φ j) hi hW
  have hd := (D φ).d_map (homOfLE hW).op (coordinate φ i V hi j)
  rw [coefficient_restrict φ i hi hW a j]
  exact congrArg (fun x : Γ(Cotangent φ,W) =>
      (threefold φ).presheaf.map (homOfLE hW).op (coefficient φ i V hi a j) • x)
    (hd.symm.trans (congrArg ((D φ).d (X := op W)) hc))

end CycleQ2HodgeCotangentAtlasForms
end

/-!
## Gluing the actual cotangent Euler map

The local differential formulas agree on every pair intersection and
commute with restriction. The ordinary sheaf gluing axiom therefore gives
one morphism from the actual negative-twist Euler kernel to the original
sheaf of complex differentials. Its restriction to every chart subopen
is the original coordinate formula.
-/

noncomputable section
namespace CycleQ2HodgeCotangentGlobalMap

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeTwistRatios (U)
open CycleQ2HodgeCotangentEulerSheaf (ambient)
open CycleQ2HodgeCotangentAtlasForms (Cotangent localForm localForm_change
  localForm_restrict localForm_add localForm_smul)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp)
open CycleQ2GeometricModuleLocalIso (addSheaf)

variable (φ : CoeffRing →+* ℂ) (h : IsUnit (φ vertexCoefficient))

include h in
private theorem chart_cover (V : (threefold φ).Opens) :
    (⨆ i : Fin 4, V ⊓ U φ i) = V := by
  rw [← inf_iSup_eq,coordinateOpens_cover φ h,inf_top_eq]

include h in
private theorem section_ext (V : (threefold φ).Opens) (s t : Γ(Cotangent φ,V))
    (hs : ∀ i : Fin 4, moduleRes (Cotangent φ) (show V ⊓ U φ i ≤ V from inf_le_left) s =
      moduleRes (Cotangent φ) inf_le_left t) : s = t :=
  (addSheaf (Cotangent φ)).eq_of_locally_eq' (fun i : Fin 4 => V ⊓ U φ i) V
    (fun _ => homOfLE inf_le_left) (chart_cover φ h V).ge s t hs

include h in
private theorem exists_globalForm (V : (threefold φ).Opens) (a : Γ(ambient φ,V)) :
    ∃ s : Γ(Cotangent φ,V), ∀ i : Fin 4,
      moduleRes (Cotangent φ) (show V ⊓ U φ i ≤ V from inf_le_left) s =
        localForm φ i (V ⊓ U φ i) inf_le_right (moduleRes (ambient φ) inf_le_left a) := by
  let VU : Fin 4 → (threefold φ).Opens := fun i => V ⊓ U φ i
  let sf : ∀ i : Fin 4, Γ(Cotangent φ,VU i) :=
    fun i => localForm φ i (VU i) inf_le_right (moduleRes (ambient φ) inf_le_left a)
  have hc : TopCat.Presheaf.IsCompatible (addSheaf (Cotangent φ)).obj VU sf := by
    intro i j
    change moduleRes (Cotangent φ) (inf_le_left : VU i ⊓ VU j ≤ VU i) (sf i) =
      moduleRes (Cotangent φ) inf_le_right (sf j)
    rw [localForm_restrict,localForm_restrict,moduleRes_comp,moduleRes_comp]
    exact localForm_change φ i j (VU i ⊓ VU j) _ _ _
  obtain ⟨s,hs,_⟩ := (addSheaf (Cotangent φ)).existsUnique_gluing' VU V
    (fun _ => homOfLE inf_le_left) (chart_cover φ h V).ge sf hc
  exact ⟨s,hs⟩

def globalForm (V : (threefold φ).Opens) (a : Γ(ambient φ,V)) : Γ(Cotangent φ,V) :=
  Classical.choose (exists_globalForm φ h V a)

theorem globalForm_restrict_chart (V : (threefold φ).Opens) (a : Γ(ambient φ,V)) (i : Fin 4) :
    moduleRes (Cotangent φ) (show V ⊓ U φ i ≤ V from inf_le_left) (globalForm φ h V a) =
      localForm φ i (V ⊓ U φ i) inf_le_right (moduleRes (ambient φ) inf_le_left a) :=
  Classical.choose_spec (exists_globalForm φ h V a) i

/-- The glued map is the coordinate formula on every subopen, not just on vertices. -/
theorem globalForm_on_subopen (i : Fin 4) {V W : (threefold φ).Opens}
    (hWV : W ≤ V) (hi : W ≤ U φ i) (a : Γ(ambient φ,V)) :
    moduleRes (Cotangent φ) hWV (globalForm φ h V a) =
      localForm φ i W hi (moduleRes (ambient φ) hWV a) := by
  calc
    _ = moduleRes (Cotangent φ) (le_inf hWV hi)
        (moduleRes (Cotangent φ) (inf_le_left : V ⊓ U φ i ≤ V) (globalForm φ h V a)) :=
      (moduleRes_comp (Cotangent φ) inf_le_left (le_inf hWV hi) _).symm
    _ = moduleRes (Cotangent φ) (le_inf hWV hi)
        (localForm φ i (V ⊓ U φ i) inf_le_right (moduleRes (ambient φ) inf_le_left a)) := by
      rw [globalForm_restrict_chart]
    _ = localForm φ i W hi (moduleRes (ambient φ) (le_inf hWV hi)
        (moduleRes (ambient φ) inf_le_left a)) := localForm_restrict φ i inf_le_right _ _
    _ = _ := congrArg (localForm φ i W hi) (moduleRes_comp (ambient φ) inf_le_left (le_inf hWV hi) a)

private theorem res_smul {X : Scheme.{0}} (M : X.Modules) {V W : X.Opens} (hWV : W ≤ V)
    (c : Γ(X,V)) (a : Γ(M,V)) :
    moduleRes M hWV (c • a) = X.presheaf.map (homOfLE hWV).op c • moduleRes M hWV a :=
  M.val.map_smul (homOfLE hWV).op c a

theorem globalForm_add (V : (threefold φ).Opens) (a b : Γ(ambient φ,V)) :
    globalForm φ h V (a+b) = globalForm φ h V a + globalForm φ h V b := by
  apply section_ext φ h V
  intro i
  rw [map_add,globalForm_restrict_chart,globalForm_restrict_chart,globalForm_restrict_chart,
    map_add,localForm_add]

theorem globalForm_smul (V : (threefold φ).Opens) (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) :
    globalForm φ h V (c • a) = c • globalForm φ h V a := by
  apply section_ext φ h V
  intro i
  rw [res_smul,globalForm_restrict_chart,globalForm_restrict_chart,res_smul,localForm_smul]

theorem globalForm_restrict {V W : (threefold φ).Opens} (hWV : W ≤ V) (a : Γ(ambient φ,V)) :
    moduleRes (Cotangent φ) hWV (globalForm φ h V a) =
      globalForm φ h W (moduleRes (ambient φ) hWV a) := by
  apply section_ext φ h W
  intro i
  rw [moduleRes_comp]
  rw [globalForm_on_subopen φ h i (inf_le_left.trans hWV) inf_le_right,
    globalForm_restrict_chart,moduleRes_comp]

def globalLinear (V : (threefold φ).Opens) :
    Γ(ambient φ,V) →ₗ[Γ(threefold φ,V)] Γ(Cotangent φ,V) where
  toFun := globalForm φ h V
  map_add' := globalForm_add φ h V
  map_smul' := globalForm_smul φ h V

def additiveGlobal : addSheaf (ambient φ) ⟶ addSheaf (Cotangent φ) where
  hom.app O := AddCommGrpCat.ofHom (globalLinear φ h O.unop).toAddMonoidHom
  hom.naturality {O P} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact (globalForm_restrict φ h (leOfHom f.unop) a).symm

/-- A genuine morphism into the original sheafified Kähler differentials. -/
def toCotangent : ambient φ ⟶ Cotangent φ where
  val := PresheafOfModules.homMk (additiveGlobal φ h).hom
    (fun O c a => globalForm_smul φ h O.unop c a)

theorem toCotangent_on_subopen (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) : (toCotangent φ h).app V a = localForm φ i V hi a := by
  have he := globalForm_on_subopen φ h i (V := V) le_rfl hi a
  rw [CycleQ2SeedSectionSheafLocal.moduleRes_refl,CycleQ2SeedSectionSheafLocal.moduleRes_refl] at he
  exact he

end CycleQ2HodgeCotangentGlobalMap
end

/-!
## The original gradient is killed by the global cotangent map

The genuine chart algebra map carries the equation to zero and the
homogeneous gradient to its normalized section coefficients. Applying
the ordinary polynomial chain rule proves the conormal relation before
sheafification. Thus the actual global conormal and cotangent maps form
a complex. Exactness at the intrinsic cotangent sheaf is a further step.
-/

noncomputable section
namespace CycleQ2HodgeCotangentConormalComplex

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap conormalMap_ι pieceMap normalRaw normalComponent)
open CycleQ2HodgeEulerSheaf (partialValue partial_mem sectionMap sectionMap_coordinate sectionMap_gradient)
open CycleQ2HodgeCotangentAtlasForms (Cotangent Form nativeForm localForm localForm_eq_toSheaf coordinate complexOn)
open CycleQ2HodgeCotangentGlobalMap (globalForm globalForm_on_subopen toCotangent)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricDifferentialSheaf (coefficientOn)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_comp)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)
open CycleQ2GeometricModuleLocalIso (addSheaf)

attribute [local instance] complexOn

variable (φ : CoeffRing →+* ℂ)

private theorem sectionMap_complex (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) (c : ℂ) :
    sectionMap φ i V hi (chartCoefficient φ i c) =
      coefficientOn (threefold φ).sheaf (schemeCoefficient (toBase φ)) V c := by
  have he := congrArg (res (threefold φ).sheaf hi) (CycleQ2HodgeGlobalConstants.chartScalar φ i c)
  change res _ hi (res _ le_top (schemeCoefficient (toBase φ) c)) =
    sectionMap φ i V hi (chartCoefficient φ i c) at he
  rw [res_comp] at he
  exact he.symm

def affineMap (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    CycleQ2HodgeEuler.chart φ i →ₐ[ℂ] Γ(threefold φ,V) where
  toRingHom := (sectionMap φ i V hi).comp (CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm.toRingHom
  commutes' c := by
    change sectionMap φ i V hi
      ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm (algebraMap ℂ _ c)) = _
    rw [AlgEquiv.commutes]
    exact sectionMap_complex φ i V hi c

theorem affineMap_coordinate (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) (j : Fin 5) :
    affineMap φ i V hi (CycleQ2HodgeEuler.coordinate φ i j) = coordinate φ i V hi j := by
  change sectionMap φ i V hi ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm _) = _
  unfold CycleQ2HodgeEuler.coordinate
  rw [← CycleQ2HodgeEulerChartBinding.chartEquiv_ratio,AlgEquiv.symm_apply_apply]
  exact sectionMap_coordinate φ i V hi j

theorem affineMap_partial (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) (j : Fin 5) :
    affineMap φ i V hi (CycleQ2HodgeEuler.conePartial φ i j) =
      normalized φ i (partialValue φ j) (partial_mem φ j) V hi := by
  change sectionMap φ i V hi ((CycleQ2HodgeEulerChartBinding.chartEquiv φ i).symm _) = _
  rw [← CycleQ2HodgeEulerChartBinding.chartEquiv_gradientRatio,AlgEquiv.symm_apply_apply]
  exact sectionMap_gradient φ i V hi j

/-- The conormal relation holds in the ordinary Kähler module on every chart subopen. -/
theorem gradient_relation (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    (∑ j : Fin 5, normalized φ i (partialValue φ j) (partial_mem φ j) V hi •
      KaehlerDifferential.D ℂ Γ(threefold φ,V) (coordinate φ i V hi j)) = 0 := by
  let f := affineMap φ i V hi
  let d := KaehlerDifferential.D ℂ Γ(threefold φ,V)
  have hc := CycleQ2PolynomialChainRule.apply (f.comp (CycleQ2HodgeEuler.chartMap φ i)) d
    (CycleQ2HodgeEuler.F φ i)
  change d (f (CycleQ2HodgeEuler.chartMap φ i (CycleQ2HodgeEuler.F φ i))) = _ at hc
  rw [CycleQ2HodgeEuler.chartMap_F,map_zero,map_zero] at hc
  have hp : coordinate φ i V hi i.castSucc = 1 := by
    rw [← affineMap_coordinate]
    simp [CycleQ2HodgeEuler.coordinate]
  rw [Fin.sum_univ_succAbove _ i.castSucc,hp,Derivation.map_one_eq_zero,smul_zero,zero_add]
  calc
    _ = ∑ j : Fin 4, f (CycleQ2HodgeEuler.chartMap φ i (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i))) •
        d (f (CycleQ2HodgeEuler.chartMap φ i (MvPolynomial.X j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← affineMap_partial,← affineMap_coordinate,CycleQ2HodgeEuler.partial_succAbove,
        CycleQ2HodgeEuler.coordinate,CycleQ2HodgeEuler.dehom_X_succAbove]
    _ = 0 := hc.symm

theorem coefficient_conormal (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ (-6),V)) (j : Fin 5) :
    CycleQ2HodgeCotangentEulerSheaf.coefficient φ i V hi ((conormalMap φ).app V s) j =
      normalized φ i (partialValue φ j) (partial_mem φ j) V hi * chartFrame φ (-6) i V hi s := by
  have hm : conormalMap φ ≫ pieceMap φ j = normalComponent φ j := by
    rw [pieceMap,← Category.assoc,conormalMap_ι,normalRaw,Pi.lift_comp_π]
  change chartFrame φ _ i V hi ((conormalMap φ ≫ pieceMap φ j).app V s) = _
  rw [hm]
  exact multiply_frame φ (partialValue φ j) (partial_mem φ j) _ _ _ i V hi s

theorem nativeForm_conormal_zero (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ (-6),V)) : nativeForm φ i V hi ((conormalMap φ).app V s) = 0 := by
  unfold nativeForm
  simp_rw [coefficient_conormal]
  calc
    _ = chartFrame φ (-6) i V hi s • (∑ j : Fin 5,
        normalized φ i (partialValue φ j) (partial_mem φ j) V hi •
          KaehlerDifferential.D ℂ Γ(threefold φ,V) (coordinate φ i V hi j)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_smul,mul_comm]
    _ = 0 := by rw [gradient_relation,smul_zero]

theorem localForm_conormal_zero (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ (-6),V)) : localForm φ i V hi ((conormalMap φ).app V s) = 0 := by
  rw [localForm_eq_toSheaf,nativeForm_conormal_zero,map_zero]

/-- The two actual sheaf morphisms compose to zero on the original monic locus. -/
theorem conormal_differential (h : IsUnit (φ vertexCoefficient)) :
    conormalMap φ ≫ toCotangent φ h = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let V := O.unop
  change globalForm φ h V ((conormalMap φ).app V s) = 0
  have hcov : (⨆ i : Fin 4, V ⊓ U φ i) = V := by
    rw [← inf_iSup_eq,coordinateOpens_cover φ h,inf_top_eq]
  apply (addSheaf (Cotangent φ)).eq_of_locally_eq' (fun i : Fin 4 => V ⊓ U φ i) V
    (fun _ => homOfLE inf_le_left) hcov.ge
  intro i
  change moduleRes (Cotangent φ) inf_le_left (globalForm φ h V ((conormalMap φ).app V s)) =
    moduleRes (Cotangent φ) inf_le_left 0
  rw [globalForm_on_subopen φ h i inf_le_left inf_le_right,moduleRes_app,
    localForm_conormal_zero,map_zero]

def conormalSequence (h : IsUnit (φ vertexCoefficient)) : ShortComplex (threefold φ).Modules :=
  ShortComplex.mk (conormalMap φ) (toCotangent φ h) (conormal_differential φ h)

end CycleQ2HodgeCotangentConormalComplex
end
