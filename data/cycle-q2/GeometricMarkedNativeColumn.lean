import Proposal.GeometricNativeTwoRealization
import Proposal.GeometricCechBoundaryRealization
import Proposal.GeometricMarkedPivotComparison
import Proposal.GeometricLiteralAbelJacobiQPullbackSections
import Proposal.GeometricExteriorPullComposition
import Proposal.GeometricFiberColumnPullback
import Proposal.GeometricMarkedProjectiveChartPullback
import Proposal.GeometricMarkedProjectiveTest
import Proposal.GeometricMarkedUpperFamily
import Proposal.GeometricLiteralIncidenceNormalizedSlice

/-!
# The projective two-form column on the marked fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! Realization of a specialized two-form row on a refined cover commutes with pullback.
-/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso CycleQ2ExteriorSectionNaturality
open CycleQ2GeometricExteriorSheaf CycleQ2ExteriorPullComposition
open CycleQ2LiteralAbelJacobiQPullbackSections CycleQ2ChartExteriorBinding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem realize_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (s : X ⟶ Spec (CommRingCat.of ℂ))
    (t : Y ⟶ Spec (CommRingCat.of ℂ)) (hf : f ≫ t = s) (O : Y.Opens) (x : deRhamSec t O 2) :
    (schemeExteriorPull f _ _ (compatible_over f s t hf) 2).val.app (op O) (nativeTwoRealization t O x) =
      nativeTwoRealization s (f ⁻¹ᵁ O) (deRhamMap (secPullback hf le_rfl) 2 x) := by
  let c := schemeCoefficient s
  let d := schemeCoefficient t
  let h := compatible_over f s t hf
  let A := Sec t O
  let B := Sec s (f ⁻¹ᵁ O)
  let a : A →ₐ[ℂ] B := secPullback hf le_rfl
  have hy (z : ℂ) : (RingHom.id A) (algebraMap ℂ A z) = coefficientOn Y.sheaf d O z := rfl
  have hx (z : ℂ) : (RingHom.id B) (algebraMap ℂ B z) = coefficientOn X.sheaf c (f ⁻¹ᵁ O) z := rfl
  have re := exteriorPull_sectionLift f c d h O (RingHom.id A) hy 2 x
  refine re.trans ?_
  change _ = nativeTwoRealization s (f ⁻¹ᵁ O) (deRhamMap a 2 x)
  rw [CycleQ2MarkedHomogeneousLifts.map_two]
  exact (exteriorSectionLift_differentialMap X.sheaf c _ (universalDifferential X.sheaf c)
    (f ⁻¹ᵁ O) ((f.app O).hom.comp (RingHom.id A)) _ (RingHom.id B) hx a (fun z => congrArg (fun k : Γ(Y,O) ⟶ Γ(X,f ⁻¹ᵁ O) => k.hom z) f.appLE_eq_app) 2 x).symm

end CycleQ2RelativeColumn

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2GeometricSheafLocalIso
open CycleQ2LiteralAbelJacobiQPullbackDerived CycleQ2FiniteCechOrbitPullback
open CycleQ2GeometricAffineChartSections CycleQ2GeometricModuleLocalIso
open CycleQ2ExteriorPullComposition CycleQ2LiteralAbelJacobiQPullbackSections
open CycleQ2GeometricSchemeDifferentialMap CycleQ2ChartExteriorBinding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev nativeForms {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ)) := addSheaf (forms X (schemeCoefficient s) 2)
abbrev nativePull {X Y : Scheme} {s : X ⟶ Spec (CommRingCat.of ℂ)} {t : Y ⟶ Spec (CommRingCat.of ℂ)}
    (j : X ⟶ Y) (hj : j ≫ t = s) :=
  (SheafOfModules.toSheaf Y.ringCatSheaf).map (schemeExteriorPull j _ _ (compatible_over j s t hj) 2)
variable {X Y : Scheme} {s : X ⟶ Spec (CommRingCat.of ℂ)} {t : Y ⟶ Spec (CommRingCat.of ℂ)}
  {j : X ⟶ Y} (hj : j ≫ t = s)
private theorem app_triangle (O P : Y.Opens) (Q : X.Opens) (hp : P ≤ O)
    (hq : Q ≤ j ⁻¹ᵁ O) (hw : j ⁻¹ᵁ P ≤ Q) (x : deRhamSec t O 2) :
    CycleQ2CechTwoToDerived.app (nativePull j hj) P
      (res (nativeForms t) hp (nativeTwoRealization t O x)) =
    res (nativeForms s) hw (nativeTwoRealization s Q (deRhamMap (secPullback hj hq) 2 x)) := by
  have re := CycleQ2CechTwoToDerived.app_res (nativePull j hj) hp (nativeTwoRealization t O x)
  refine re.trans ?_
  change res (nativeForms s) (j.preimage_mono hp)
    ((schemeExteriorPull j _ _ (compatible_over j s t hj) 2).val.app (op O) _) = _
  rw [realize_pull j s t hj, nativeTwoRealization_restrict, nativeTwoRealization_restrict]
  apply congrArg (nativeTwoRealization s (j ⁻¹ᵁ P))
  change ((deRhamMap _ 2).comp (deRhamMap _ 2)) x = ((deRhamMap _ 2).comp (deRhamMap _ 2)) x
  rw [← deRhamMap_comp, ← deRhamMap_comp]
  apply congrArg (fun g => deRhamMap g 2 x)
  ext y
  change (j.appLE _ _ _ ≫ X.presheaf.map _).hom y = (j.appLE _ _ _ ≫ X.presheaf.map _).hom y
  rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

abbrev pairOpenOn {Z : Scheme} {ι : Type} (U : ι → Z.Opens) (i j : ι) : Z.Opens := U i ⊓ U j

abbrev refined {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ)) {m : ℕ} (U : Fin m → X.Opens)
    {ι : Type} (V : ι → X.Opens) (ρ : ι → Fin m) (hρ : ∀ i, V i ≤ U (ρ i)) (z : cechObj s U 2 1) :
    One (nativeForms s) V := fun i k => edgeValue (nativeForms s) U
    (realizedRow s U 2 (nativeForms s) (nativeTwoRealization s) z) (ρ i) (ρ k) (pairOpenOn V i k)
    (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ k))

theorem refined_pull {m : ℕ} (U : Fin m → Y.Opens) {ι : Type} (V : ι → Y.Opens)
    (ρ : ι → Fin m) (hρ : ∀ i, V i ≤ U (ρ i)) (z : cechObj t U 2 1) :
    pullOne j.base (nativePull j hj) V (refined t U V ρ hρ z) =
    refined s (fun i => j ⁻¹ᵁ U i) (fun i => j ⁻¹ᵁ V i) ρ (fun i => j.preimage_mono (hρ i))
      (CycleQ2RelativeHodgePullback.pull hj _ U id (fun _ => le_rfl) 2 1 z) := by
  funext i k
  unfold pullOne refined edgeValue realizedRow
  simp only [res_comp]
  exact app_triangle hj _ _ _ _ _ _ (z (![ρ i, ρ k] : Fin 2 → Fin m))

end CycleQ2RelativeColumn

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GenericDoublePoleAtlas (chartIndex normalIndex)
open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2GeometricSheafLocalIso

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (a : R →+* ℂ)
  {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ)) (f : X ⟶ threefold φ)
  (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
private abbrev pairIndex (i j : Fin 16) : Fin 2 → Fin 16 := ![i,j]
abbrev nativePairOpen (i j : Fin 16) := opensInter (patch φ) (pairIndex i j)

theorem nativePair_frame (i j : Fin 16) (k : Fin 2) (b : Fin 4) (eb : chartIndex (pairIndex i j k) = b) :
    nativePairOpen φ i j ≤ coordinateOpen φ b := by
  subst b
  exact (opensInter_le (patch φ) (pairIndex i j) k).trans (CycleQ2WeightedChartTransition.gradientOpen_le φ _ _)

private theorem pairSubopen {Y : Scheme} (U : Fin 16 → Y.Opens) (i j : Fin 16) (W : Y.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) : W ≤ opensInter U (pairIndex i j) := by
  apply le_iInf
  intro k
  fin_cases k
  · exact hi
  · exact hj

theorem in_nativePairOpen (i j : Fin 16) (W : X.Opens) (hi : W ≤ f ⁻¹ᵁ patch φ i) (hj : W ≤ f ⁻¹ᵁ patch φ j) :
    W ≤ f ⁻¹ᵁ nativePairOpen φ i j := by
  intro x hx
  exact (mem_opensInter _ _ _).mpr (fun k => (mem_opensInter _ _ _).mp
    (pairSubopen (fun i => f ⁻¹ᵁ patch φ i) i j W hi hj hx) k)

/-- Five normalized coordinates pulled to an open along a map to the projective family. -/
def mappedCoords (b : Fin 4) (O : (threefold φ).Opens) (hb : O ≤ coordinateOpen φ b)
    (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ O) : Fin 5 → Γ(X, W) :=
  fun l => f.appLE O W hW (CycleQ2WeightedChartTransition.evaluate φ b O hb (MvPolynomial.X l))

theorem mappedCoords_apply (b : Fin 4) (O : (threefold φ).Opens) (hb : O ≤ coordinateOpen φ b)
    (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ O) (l : Fin 5) :
    mappedCoords φ f b O hb W hW l = f.appLE O W hW
      (CycleQ2WeightedChartTransition.evaluate φ b O hb (MvPolynomial.X l)) := rfl

theorem fiberEdge_value (n : Fin 33) (i j : Fin 16) (b : Fin 4)
    (hb : nativePairOpen φ i j ≤ coordinateOpen φ b) (W : X.Opens)
    (hi : W ≤ f ⁻¹ᵁ patch φ i) (hj : W ≤ f ⁻¹ᵁ patch φ j) :
    edgeValue _ (fun i => f ⁻¹ᵁ patch φ i)
      (realizedRow s _ 2 (nativeForms s) (nativeTwoRealization s) (fiberRow φ a s f hf n)) i j W hi hj =
    nativeTwoRealization s W (chartEdge (B := Sec s W) (a.comp φ)
      (mappedCoords φ f b _ hb W (in_nativePairOpen φ f i j W hi hj)) n (normalIndex i) (normalIndex j)) := by
  unfold edgeValue realizedRow
  rw [res_comp, nativeTwoRealization_restrict]
  apply congrArg (nativeTwoRealization s W)
  exact fiberRow_appLE φ a s f hf n (pairIndex i j) b hb W _ _

/-- Restrict the native pair through opens identified with the actual
gradient preimages. -/
theorem nativePairOnCharts (i j : Fin 16) (W U V : X.Opens)
    (eU : f ⁻¹ᵁ patch φ i = U) (eV : f ⁻¹ᵁ patch φ j = V) (hi : W ≤ U) (hj : W ≤ V) :
    W ≤ f ⁻¹ᵁ nativePairOpen φ i j :=
  in_nativePairOpen φ f i j W (hi.trans eU.ge) (hj.trans eV.ge)

abbrev fiberEdgeOnCharts (n : Fin 33) (i j : Fin 16) (b : Fin 4)
    (hb : nativePairOpen φ i j ≤ coordinateOpen φ b) (W U V : X.Opens)
    (eU : f ⁻¹ᵁ patch φ i = U) (eV : f ⁻¹ᵁ patch φ j = V) (hi : W ≤ U) (hj : W ≤ V) :=
  fiberEdge_value φ a s f hf n i j b hb W (hi.trans eU.ge) (hj.trans eV.ge)

/-- The native fiber row restricted to a pair, in its specified additive sheaf. -/
def fiberEdgeOnOpen (n : Fin 33) (i j : Fin 16) (W : X.Opens)
    (hi : W ≤ f ⁻¹ᵁ patch φ i) (hj : W ≤ f ⁻¹ᵁ patch φ j) :=
  edgeValue (nativeForms s) (fun v => f ⁻¹ᵁ patch φ v)
    (realizedRow s _ 2 (nativeForms s) (nativeTwoRealization s) (fiberRow φ a s f hf n)) i j W hi hj

/-- The same edge in a prescribed set of pulled coordinates. -/
theorem fiberEdgeOnChartCoords (n : Fin 33) (i j : Fin 16) (b : Fin 4)
    (hb : nativePairOpen φ i j ≤ coordinateOpen φ b) (W U V : X.Opens)
    (eU : f ⁻¹ᵁ patch φ i = U) (eV : f ⁻¹ᵁ patch φ j = V) (hi : W ≤ U) (hj : W ≤ V)
    (z : Fin 5 → Sec s W)
    (hz : mappedCoords φ f b _ hb W (nativePairOnCharts φ f i j W U V eU eV hi hj) = z) :
    fiberEdgeOnOpen φ a s f hf n i j W (hi.trans eU.ge) (hj.trans eV.ge) =
      nativeTwoRealization s W (chartEdge (a.comp φ) z n (normalIndex i) (normalIndex j)) :=
  (fiberEdgeOnCharts φ a s f hf n i j b hb W U V eU eV hi hj).trans
    (congrArg (fun y => nativeTwoRealization s W (chartEdge (a.comp φ) y n (normalIndex i) (normalIndex j))) hz)

end CycleQ2RelativeColumn

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2FiniteCechOrbitPullback (pullOne)
section Transport
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (a : R →+* ℂ)
 {X Y : Scheme} {s : X ⟶ Spec (CommRingCat.of ℂ)} {t : Y ⟶ Spec (CommRingCat.of ℂ)}
 {g : Y ⟶ threefold φ} (hg : g ≫ toBase φ = t ≫ Spec.map (CommRingCat.ofHom a))

abbrev refinedColumn {ι : Type} (V : ι → Y.Opens) (ρ : ι → Fin 16)
    (hρ : ∀ i, V i ≤ g ⁻¹ᵁ patch φ (ρ i)) (n : Fin 33) :=
  fun i k => fiberEdgeOnOpen φ a t g hg n (ρ i) (ρ k) (pairOpenOn V i k)
    (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ k))

/-- The refined cochain entry computed in normalized coordinates on its full ordered pair. -/
theorem refinedColumn_coords {ι : Type} (V : ι → Y.Opens) (ρ : ι → Fin 16)
    (e : ∀ i, g ⁻¹ᵁ patch φ (ρ i) = V i) (n : Fin 33) (u v : ι) (b : Fin 4)
    (hb : nativePairOpen φ (ρ u) (ρ v) ≤ CycleQ2GeometricHodgeThreefold.coordinateOpen φ b)
    (z : Fin 5 → Sec t (pairOpenOn V u v))
    (hz : mappedCoords φ g b _ hb (pairOpenOn V u v)
      (nativePairOnCharts φ g (ρ u) (ρ v) (pairOpenOn V u v) (V u) (V v) (e u) (e v) inf_le_left inf_le_right) = z) :
    refinedColumn φ a hg V ρ (fun i => (e i).ge) n u v =
      nativeTwoRealization t (pairOpenOn V u v) (chartEdge (a.comp φ) z n
        (CycleQ2GenericDoublePoleAtlas.normalIndex (ρ u)) (CycleQ2GenericDoublePoleAtlas.normalIndex (ρ v))) :=
  fiberEdgeOnChartCoords φ a t g hg n (ρ u) (ρ v) b hb (pairOpenOn V u v) (V u) (V v)
    (e u) (e v) inf_le_left inf_le_right z hz

theorem refinedColumn_pull {j : X ⟶ Y} (hj : j ≫ t = s) {f : X ⟶ threefold φ}
    (e : j ≫ g = f) (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
    {ι : Type} (V : ι → Y.Opens) (ρ : ι → Fin 16) (hρ : ∀ i, V i ≤ g ⁻¹ᵁ patch φ (ρ i))
    (hρ' : ∀ i, j ⁻¹ᵁ V i ≤ f ⁻¹ᵁ patch φ (ρ i)) (n : Fin 33) :
    pullOne j.base (nativePull j hj) V (refinedColumn φ a hg V ρ hρ n) =
      refinedColumn φ a hf (fun i => j ⁻¹ᵁ V i) ρ hρ' n := by
  subst f
  unfold refinedColumn
  refine (refined_pull hj _ V ρ hρ (fiberRow φ a t g hg n)).trans ?_
  exact congrArg (refined s (fun i => (j ≫ g) ⁻¹ᵁ patch φ i) (fun i => j ⁻¹ᵁ V i) ρ hρ')
    (fiberRow_pull a hj φ hg n)
end Transport

end CycleQ2RelativeColumn
end

end
end
end

/-! The native projective column on the marked fiber, computed from the
homogeneous coordinates and the original gradient gauges.
-/

section

noncomputable section
namespace CycleQ2RelativeColumn
open MvPolynomial AlgebraicGeometry
open CycleQ2LiteralIncidenceNormalizedSlice
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2GenericDoublePoleAtlas (indices)
open CycleQ2MarkedGradientCover (Vertex idx)
open CycleQ2IncidenceChartDerivatives (chartIndex_ne_self)
/-- The marked coefficient map on the raw sextic ring. -/
abbrev incidenceSeed := monicSeedEval.comp rawToMonic

private theorem eval_coefficients {ι : Type} (f : MvPolynomial ι ℂ →+* ℂ) (y : ι → ℂ)
    (hc : ∀ c, f (C c) = c) (hx : ∀ i, f (X i) = y i) :
    f.comp (aeval (R := ℂ) (X : ι → MvPolynomial ι ℂ)).toRingHom = (aeval (R := ℂ) y).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, MvPolynomial.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply] using hc c
  · intro i
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using hx i

/-- Every coefficient of the moving projective column takes its original marked value. -/
theorem marked_coefficients :
    (monicSeedEval.comp rawToMonic).comp coefficients = seedCoefficients.toRingHom :=
  (congrArg (fun g => RingHom.comp g coefficients) monicSeedEval_comp).trans
    (eval_coefficients rawSeedEval _ rawSeedEval_C rawSeedEval_X)

/-- The projective gradient index associated to an original marked pivot. -/
def markedIndex (v : Vertex) : Fin 16 := indices.symm (v.1, v.1.predAbove (idx v))

theorem markedIndex_patch (v : Vertex) :
    markedToProjective ⁻¹ᵁ patch coefficients (markedIndex v) = CycleQ2MarkedGradientCover.patch v := by
  change markedToProjective ⁻¹ᵁ CycleQ2WeightedChartTransition.gradientOpen coefficients
    (indices (markedIndex v)).1 (indices (markedIndex v)).2 = _
  simp only [markedIndex, Equiv.apply_symm_apply]
  exact marked_gradient_preimage _ _ _ (Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2))

end CycleQ2RelativeColumn
end

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2GeometricHodgeThreefold (coordinateOpen threefold)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2IncidenceChartDerivatives (chartIndex chartIndex_ne_self)
open CycleQ2GenericDoublePoleAtlas (indices normalIndex)
open CycleQ2MarkedHomogeneousLifts (physical)
open CycleQ2MarkedGradientCover (point idx)
open CycleQ2MarkedGradientCover (Vertex)
open CycleQ2LiteralAmbientCharts (fixedOpen)
open CycleQ2LiteralThreefoldHodgeCech (Threefold realize HodgeSheaf)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2LiteralThreefoldResidueChartMaps CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CycleQ2LiteralThreefoldHodgeCech (RingOn)

/-- The five normalized coordinates pulled through the actual marked chart map. -/
def projectiveCoords (v : Vertex) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) : Fin 5 → RingOn W :=
  fun l => markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients v.1 O hO (X l))

open CycleQ2LiteralThreefoldHodgeCech (chartAlgebraMap)
open CycleQ2LiteralAbelJacobiContraction (fixedIdeal)
open CycleQ2IncidenceDehomogenizedChart (dehomogenize)
open CycleQ2LiteralAbelJacobiQCoordinates (fixedCoefficient)

private abbrev K := CycleQ2IncidenceTimeCurve.SexticRing
private def rawVar (l : Fin 5) : MvPolynomial (Fin 5) K := @MvPolynomial.X K (Fin 5) AddMonoidAlgebra.commSemiring l
private def complexVar (l : Fin 5) : MvPolynomial (Fin 5) ℂ := @MvPolynomial.X ℂ (Fin 5) Complex.instCommSemiring l

private theorem rawVar_eq (l : Fin 5) :
    @MvPolynomial.X K (Fin 5) (@CommRing.toCommSemiring K AddMonoidAlgebra.commRing) l = rawVar l := rfl

private theorem complexVar_eq (l : Fin 5) :
    complexVar l = @MvPolynomial.X ℂ (Fin 5) Complex.commRing.toCommSemiring l := rfl

private theorem scalar_var (l : Fin 5) : MvPolynomial.map fixedCoefficient (rawVar l) = complexVar l :=
  MvPolynomial.map_X fixedCoefficient l

private theorem variable_homogeneous (l : Fin 5) : (rawVar l).IsWeightedHomogeneous geometricWeight (geometricWeight l) :=
  isWeightedHomogeneous_X K geometricWeight l

private abbrev evalRaw (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (p : MvPolynomial (Fin 5) K) : RingOn W :=
  markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients i O hO p)

private abbrev evalFixed (i : Fin 4) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (p : MvPolynomial (Fin 5) ℂ) : RingOn W :=
  chartAlgebraMap i W hw (Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i p))

private theorem eval_pair (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    evalRaw i O hO W hWO (rawVar l) = evalFixed i W hw (complexVar l) :=
  (marked_polynomial_section i O hO W hw hWO (geometricWeight l) (rawVar l) (variable_homogeneous l)).trans
    (congrArg (evalFixed i W hw) (scalar_var l))

private theorem rawSection_x (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (l : Fin 5) :
    CycleQ2WeightedChartTransition.evaluate coefficients i O hO (X l) =
      CycleQ2WeightedChartTransition.evaluate coefficients i O hO (rawVar l) :=
  congrArg (CycleQ2WeightedChartTransition.evaluate coefficients i O hO) (rawVar_eq l)

private theorem markedDehom_x (i : Fin 4) (l : Fin 5) :
    dehomogenize i (complexVar l) = dehomogenize i (X l) :=
  congrArg (dehomogenize (S := ℂ) i) (complexVar_eq l)

private theorem coord_single (i : Fin 4) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients i) (W : Threefold.Opens) (hw : W ≤ fixedOpen i)
    (hWO : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    markedToProjective.appLE O W hWO (CycleQ2WeightedChartTransition.evaluate coefficients i O hO (X l)) =
      chartAlgebraMap i W hw (Ideal.Quotient.mk (fixedIdeal i) (dehomogenize i (X l))) :=
  (congrArg (markedToProjective.appLE O W hWO) (rawSection_x i O hO l)).trans
    ((eval_pair i O hO W hw hWO l).trans (congrArg (chartAlgebraMap i W hw)
      (congrArg (Ideal.Quotient.mk (fixedIdeal i)) (markedDehom_x i l))))

private theorem coord_physical (v : Vertex) (W : Threefold.Opens) (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (l : Fin 5) :
    chartAlgebraMap v.1 W (hv.trans (CycleQ2MarkedGradientCover.patch_le v))
      (Ideal.Quotient.mk (fixedIdeal v.1) (dehomogenize v.1 (X l))) =
    physical (S := RingOn W) v.1 (point v W hv) (X l) := rfl

theorem pulled_coordinates (v : Vertex) (O : (threefold coefficients).Opens)
    (hO : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (hWO : W ≤ markedToProjective ⁻¹ᵁ O) :
    projectiveCoords v O hO W hWO =
      (fun l => physical (S := RingOn W) v.1 (point v W hv) (X l)) :=
  funext fun l => (coord_single v.1 O hO W (hv.trans (CycleQ2MarkedGradientCover.patch_le v)) hWO l).trans
    (coord_physical v W hv l)

@[simp] theorem markedIndex_chart (v : Vertex) :
    CycleQ2GenericDoublePoleAtlas.chartIndex (markedIndex v) = v.1 := by
  simp only [CycleQ2GenericDoublePoleAtlas.chartIndex, markedIndex, Equiv.apply_symm_apply]

@[simp] theorem markedIndex_normal (v : Vertex) : normalIndex (markedIndex v) = idx v := by
  simp only [normalIndex, CycleQ2GenericDoublePoleAtlas.chartIndex, markedIndex, Equiv.apply_symm_apply]
  exact Fin.succAbove_predAbove (chartIndex_ne_self v.1 v.2)

private theorem gradient_chart_value {S : Type} [CommRing S] [Algebra ℂ S]
    (i : Fin 4) (f : CycleQ2LiteralAbelJacobiContraction.T i →ₐ[ℂ] S) (a b : Fin 5) :
    CycleQ2MarkedHomogeneousLifts.residueEdge i f (fun l => Ring.inverse (CycleQ2MarkedHomogeneousLifts.physicalPartial i f l)) a b =
      chartEdge seedCoefficients.toRingHom (fun l => physical i f (X l)) 0 a b := by
  let x := fun l => physical i f (X l)
  have h (l : Fin 5) : inverseNormal seedCoefficients.toRingHom x l =
      Ring.inverse (CycleQ2MarkedHomogeneousLifts.physicalPartial i f l) := by
    unfold inverseNormal
    rw [← pderiv_map, CycleQ2MarkedColumnSpread.seed_equation, CycleQ2MarkedHomogeneousLifts.physical_aeval i f]
  change _ = CycleQ2WeightedCechEdges.OverRing.edgeForm ℂ _ x (inverseNormal seedCoefficients.toRingHom x)
    (aeval x (MvPolynomial.map seedCoefficients.toRingHom (CycleQ2MarkedColumnSpread.upperNumerator 0))) a b
  rw [funext h, CycleQ2MarkedColumnSpread.upper_zero, CycleQ2MarkedColumnSpread.seed_numerator,
    CycleQ2MarkedHomogeneousLifts.physical_aeval i f]
  rfl

theorem projective_value_pullback (u v : Vertex)
    (O : (threefold coefficients).Opens) (hO : O ≤ coordinateOpen coefficients v.1)
    (W : Threefold.Opens) (_hu : W ≤ CycleQ2MarkedGradientCover.patch u)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) (hWO : W ≤ markedToProjective ⁻¹ᵁ O) :
    CycleQ2MarkedGradientCover.projectiveValue u v W hv = realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom
      (projectiveCoords v O hO W hWO) 0 (idx u) (idx v)) :=
  (congrArg (realize W) (gradient_chart_value v.1 (point v W hv) (idx u) (idx v))).trans (congrArg
    (fun z : Fin 5 → RingOn W => realize W (chartEdge seedCoefficients.toRingHom z 0 (idx u) (idx v)))
    (pulled_coordinates v O hO W hv hWO).symm)

end CycleQ2RelativeColumn

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GeometricHodgeThreefoldIncidence (nativeIso nativeIso_overBase)
open CycleQ2LiteralIncidenceCylinderMap (universalAmbientToBase)
open CycleQ2LiteralAmbientCylinder (fixedIso fixedIso_overComplex)
open CycleQ2LiteralThreefoldHodgeCech (Threefold RingOn realize)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2GeometricSurfaceExteriorSections
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
open CycleQ2GeometricSectionDifferentials CycleQ2GeometricExteriorSheaf CycleQ2ExteriorSectionNaturality
open CycleQ2ChartExteriorBinding CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev markedBase := CycleQ2LiteralThreefoldHodgeCech.structureMap
private theorem seed_spec : Spec.map (CommRingCat.ofHom incidenceSeed) = CycleQ2LiteralIncidenceTimeCurve.seedSextic := by
  change Spec.map (CommRingCat.ofHom (CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval.comp _)) = _
  rw [CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval_comp]
  rw [CycleQ2LiteralIncidenceTimeCurve.seedSextic, CycleQ2IncidenceEtaleParameter.seedPointMorphism,
    CycleQ2IncidenceTimeCurve.parameterToSextics, ← Spec.map_comp]
  rfl

theorem markedToProjective_over : markedToProjective ≫ toBase coefficients =
    markedBase ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [seed_spec]
  unfold markedToProjective
  rw [← nativeIso_overBase]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change fixedIso.inv ≫ pullback.snd _ universalAmbientToBase ≫ universalAmbientToBase = _
  rw [← pullback.condition, ← Category.assoc, ← fixedIso_overComplex]
  simp only [Iso.inv_hom_id_assoc]

private def markedSectionEquiv (W : Threefold.Opens) : Sec markedBase W ≃ₐ[ℂ] RingOn W where
  toRingEquiv := RingEquiv.refl _
  commutes' _ := rfl

theorem native_marked_chart (W : Threefold.Opens) (z : Fin 5 → RingOn W) (i j : Fin 5) :
    nativeTwoRealization markedBase W
      (chartEdge (B := Sec markedBase W) seedCoefficients.toRingHom z 0 i j) =
    realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 i j) := by
  let e := markedSectionEquiv W
  let x := chartEdge (B := Sec markedBase W) seedCoefficients.toRingHom z 0 i j
  have h := exteriorSectionLift_differentialMap Threefold.sheaf (schemeCoefficient markedBase) _
    (universalDifferential Threefold.sheaf (schemeCoefficient markedBase)) W
    (RingHom.id (Sec markedBase W)) (fun _ => rfl) (RingHom.id (RingOn W))
    (fun _ => rfl) e.toAlgHom (fun _ => rfl) 2 x
  have he : exteriorDifferentialMap e.toAlgHom 2 x =
      chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 i j := by
    rw [← CycleQ2MarkedHomogeneousLifts.map_two]
    exact chartEdge_equiv e seedCoefficients.toRingHom z 0 i j
  exact h.symm.trans (congrArg (realize W) he)
end CycleQ2RelativeColumn

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2MarkedGradientCover (Vertex idx)
open CycleQ2LiteralThreefoldHodgeCech (Threefold RingOn realize HodgeSheaf)
open CycleQ2MarkedColumnSpread (seedCoefficients)
open CycleQ2FiniteCechDescent CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2GenericDoublePoleAtlas (normalIndex)
attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "rawFamily" => CycleQ2GeometricHodgeThreefoldIncidence.sexticEval CycleQ2LiteralIncidenceCylinderMap.universalPoint
abbrev markedNativeOpens := fun i => markedToProjective ⁻¹ᵁ patch rawFamily i
private theorem transport_bound {L : Type} [PartialOrder L] (W U T : L)
    (h : W ≤ T) (e : U = T) : W ≤ U := h.trans e.ge

/-- Containment in a fixed gradient chart as a preimage of its native open. -/
theorem markedSubopen (v : Vertex) (W : Threefold.Opens) (h : W ≤ CycleQ2MarkedGradientCover.patch v) :
    W ≤ markedNativeOpens (markedIndex v) :=
  transport_bound W (markedNativeOpens (markedIndex v)) (CycleQ2MarkedGradientCover.patch v) h (markedIndex_patch v)

private abbrev spanOpen (u v : Vertex) := nativePairOpen rawFamily (markedIndex u) (markedIndex v)
private theorem firstFrame (u v : Vertex) : spanOpen u v ≤ coordinateOpen rawFamily u.1 :=
  nativePair_frame rawFamily (markedIndex u) (markedIndex v) 0 u.1 (markedIndex_chart u)
private theorem lastFrame (u v : Vertex) : spanOpen u v ≤ coordinateOpen rawFamily v.1 :=
  nativePair_frame rawFamily (markedIndex u) (markedIndex v) 1 v.1 (markedIndex_chart v)
private theorem inPreimage (u v : Vertex) (W : Threefold.Opens) (hu : W ≤ CycleQ2MarkedGradientCover.patch u)
    (hv : W ≤ CycleQ2MarkedGradientCover.patch v) : W ≤ markedToProjective ⁻¹ᵁ spanOpen u v :=
  nativePairOnCharts rawFamily markedToProjective (markedIndex u) (markedIndex v) W
    (CycleQ2MarkedGradientCover.patch u) (CycleQ2MarkedGradientCover.patch v)
    (markedIndex_patch u) (markedIndex_patch v) hu hv

abbrev markedNativeRow : cechObj markedBase markedNativeOpens 2 1 := fiberRow rawFamily incidenceSeed markedBase markedToProjective markedToProjective_over 0
abbrev markedNativeEdges : One (nativeForms markedBase) markedNativeOpens := realizedRow markedBase markedNativeOpens 2 (nativeForms markedBase) (nativeTwoRealization markedBase) markedNativeRow

private theorem chart_congr {T : Type} [CommRing T] [Algebra ℂ T]
    (p q : CycleQ2GenericSexticGradient.CoeffRing →+* ℂ) (e : p = q) (z : Fin 5 → T)
    (i j i' j' : Fin 5) (ei : i = i') (ej : j = j') :
    chartEdge p z 0 i j = chartEdge q z 0 i' j' := by
  subst q i' j'
  rfl

private theorem projectiveCoords_apply (v : Vertex) (O : (CycleQ2GeometricHodgeThreefold.threefold coefficients).Opens)
    (hb : O ≤ coordinateOpen coefficients v.1) (W : Threefold.Opens) (hW : W ≤ markedToProjective ⁻¹ᵁ O) (l : Fin 5) :
    projectiveCoords v O hb W hW l = markedToProjective.appLE O W hW
      (CycleQ2WeightedChartTransition.evaluate coefficients v.1 O hb (MvPolynomial.X l)) := rfl

private theorem eval_raw_source (i : Fin 4) (O : (CycleQ2GeometricHodgeThreefold.threefold rawFamily).Opens)
    (h : O ≤ coordinateOpen rawFamily i) (l : Fin 5) :
    CycleQ2WeightedChartTransition.evaluate rawFamily i O h
      (@MvPolynomial.X CycleQ2IncidenceTimeCurve.SexticRing (Fin 5)
        (@CommRing.toCommSemiring _ AddMonoidAlgebra.commRing) l) =
    CycleQ2WeightedChartTransition.evaluate coefficients i O h (MvPolynomial.X l) := by
  rfl
private theorem mapped_marked (v : Vertex) (O : (CycleQ2GeometricHodgeThreefold.threefold rawFamily).Opens)
    (hb : O ≤ coordinateOpen rawFamily v.1) (W : Threefold.Opens) (hW : W ≤ markedToProjective ⁻¹ᵁ O) :
    mappedCoords rawFamily markedToProjective v.1 O hb W hW = projectiveCoords v O hb W hW := by
  funext l
  exact (mappedCoords_apply rawFamily markedToProjective v.1 O hb W hW l).trans
    ((congrArg (markedToProjective.appLE O W hW) (eval_raw_source v.1 O hb l)).trans
      (projectiveCoords_apply v O hb W hW l).symm)

private abbrev markedRawEdge (u v b : Vertex) (hb : spanOpen u v ≤ coordinateOpen rawFamily b.1) :=
  let W := pairOpenOn CycleQ2MarkedGradientCover.patch u v
  refinedColumn_coords (Y := Threefold) (t := markedBase) (g := markedToProjective)
    rawFamily incidenceSeed markedToProjective_over CycleQ2MarkedGradientCover.patch markedIndex markedIndex_patch
    0 u v b.1 hb (projectiveCoords b (spanOpen u v) hb W (inPreimage u v W inf_le_left inf_le_right))
    (mapped_marked b (spanOpen u v) hb W (inPreimage u v W inf_le_left inf_le_right))

private theorem markedEdgeRealized (u v : Vertex) (W : Threefold.Opens) (z : Fin 5 → RingOn W) :
    nativeTwoRealization markedBase W (chartEdge (B := Sec markedBase W) (incidenceSeed.comp rawFamily)
      z 0 (normalIndex (markedIndex u)) (normalIndex (markedIndex v))) =
    realize W (chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 (idx u) (idx v)) :=
  (congrArg (nativeTwoRealization markedBase W) (chart_congr (T := Sec markedBase W) _ _ marked_coefficients z
    _ _ _ _ (markedIndex_normal u) (markedIndex_normal v))).trans (native_marked_chart W z (idx u) (idx v))

private abbrev full_native_value (u v b : Vertex) (hb : spanOpen u v ≤ coordinateOpen rawFamily b.1) :=
  let W := pairOpenOn CycleQ2MarkedGradientCover.patch u v
  (markedRawEdge u v b hb).trans (markedEdgeRealized u v W
    (projectiveCoords b (spanOpen u v) hb W (inPreimage u v W inf_le_left inf_le_right)))

private theorem realize_reversed {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : A →+ B) {x y : A} {p n : B} (hp : p = L x) (hn : n = L y) (h : y = -x) :
    -p = n := by rw [hp, hn, h, map_neg]

private theorem projectiveOne_from_values (u v : Vertex)
    (y : HodgeSheaf.obj.obj (Opposite.op (pairOpenOn CycleQ2MarkedGradientCover.patch u v)))
    (h : -CycleQ2MarkedGradientCover.projectiveValue v u (pairOpenOn CycleQ2MarkedGradientCover.patch u v) inf_le_left = y)
    (k : CycleQ2MarkedGradientCover.projectiveValue u v (pairOpenOn CycleQ2MarkedGradientCover.patch u v) inf_le_right = y) :
    CycleQ2MarkedGradientCover.projectiveOne u v = y := by
  unfold CycleQ2MarkedGradientCover.projectiveOne CycleQ2MarkedGradientCover.orderedValue
  split <;> assumption

private theorem chart_reverse (W : Threefold.Opens) (z : Fin 5 → RingOn W) (u v : Vertex) :
    chartEdge (B := RingOn W) seedCoefficients.toRingHom z 0 (idx u) (idx v) =
      -chartEdge seedCoefficients.toRingHom z 0 (idx v) (idx u) :=
  CycleQ2WeightedCechEdges.OverRing.edgeForm_swap ℂ _ _ _ _ _ _

/-- On each ordered overlap, the original projective gauge is the native fiber column. -/
abbrev fixed_projective_column (u v : Vertex) :=
  let W := pairOpenOn CycleQ2MarkedGradientCover.patch u v
  projectiveOne_from_values u v _
    (realize_reversed (realize W)
      (projective_value_pullback v u _ (firstFrame u v) W inf_le_right inf_le_left (inPreimage u v W inf_le_left inf_le_right))
      (full_native_value u v u (firstFrame u v))
      (chart_reverse W (projectiveCoords u _ (firstFrame u v) W (inPreimage u v W inf_le_left inf_le_right)) u v))
    ((projective_value_pullback u v _ (lastFrame u v) W inf_le_left inf_le_right (inPreimage u v W inf_le_left inf_le_right)).trans
      (full_native_value u v v (lastFrame u v)).symm)

/-- The projective one-cochain equals the original column refined to the marked gradient opens. -/
abbrev fixed_projective_cochain :=
  funext fun u => funext fun v => fixed_projective_column u v
end CycleQ2RelativeColumn

end
end
end

end
