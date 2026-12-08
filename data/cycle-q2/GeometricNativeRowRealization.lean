import Proposal.GeometricMarkedGermComparison
import Proposal.GeometricFiberColumnPullback

/-! Realization of a specialized two-form row on a refined cover commutes with pullback.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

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
#print axioms CycleQ2RelativeColumn.realize_pull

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
  additiveModuleMap j (schemeExteriorPull j _ _ (compatible_over j s t hj) 2)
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

abbrev refined {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ)) {m : ℕ} (U : Fin m → X.Opens)
    {ι : Type} (V : ι → X.Opens) (ρ : ι → Fin m) (hρ : ∀ i, V i ≤ U (ρ i)) (z : cechObj s U 2 1) :
    One (nativeForms s) V := fun i k => edgeValue _ U
    (realizedRow s U 2 _ (nativeTwoRealization s) z) (ρ i) (ρ k) _ (inf_le_left.trans (hρ i)) (inf_le_right.trans (hρ k))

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
#print axioms CycleQ2RelativeColumn.refined_pull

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
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.fiberEdge_value
