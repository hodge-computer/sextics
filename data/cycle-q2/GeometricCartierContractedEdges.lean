import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricColumnCartierContraction
import Proposal.GeometricCartierAffineTime
import Proposal.GeometricCartierEdgeDivisor

/-!
# Time contraction of marked projective edges on the Cartier cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Contraction of the actual marked projective face on subopens of its
scheme-theoretic closed fiber. Prepared for fqlx with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2CartierFaceEvaluation
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham KaehlerDifferential
  CycleQ2ProjectiveColumnFaces CycleQ2ProjectiveCartierSpecialization CycleQ2CartierMarkedSurfaceFiber
  CycleQ2ThreefoldContractionAlongMap CycleQ2ExteriorSectionNaturality CycleQ2ColumnCartierFaces
  CycleQ2SegreCech

variable (α : Fin 3 → Fin N)
abbrev overlap := opensInter markedAtlas α
abbrev edgeRing := Sec markedBase (overlap α)
abbrev closedBase := signedInclusion ≫ markedBase

abbrev frameUnit : (edgeRing α)ˣ := CycleQ2CartierCechSpecialization.restrictedUnit mark over_coefficients atlas u α
abbrev nativeEdge : deRhamModule ℂ (edgeRing α) 2 := CycleQ2CartierCechSpecialization.restrictedEdge mark over_coefficients atlas column α

theorem face_eq : markedFaces α =
    deRhamWedge ℂ (edgeRing α) 1 2 (embedOne (unitDlog ℂ (frameUnit α))) (nativeEdge α) := rfl

variable {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens}

def reduction (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) : edgeRing α →ₐ[ℂ] Sec closedBase W :=
  secPullback (sY := markedBase) (sX := closedBase) (f := signedInclusion) rfl h

/-- The two contributions use the actual projective transition, the native
first-column edge, and the section map to the signed surface. -/
theorem contracted_face (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W) :
    along 2 (reduction α h) v (markedFaces α) =
      (reduction α h ((frameUnit α)⁻¹).val * v (D ℂ _ (frameUnit α).val)) •
        exteriorDifferentialMap (reduction α h) 2 (nativeEdge α) -
      deRhamWedge ℂ (Sec closedBase W) 1 1
        (embedOne (unitDlog ℂ (Units.map (reduction α h).toMonoidHom (frameUnit α))))
        (along 1 (reduction α h) v (nativeEdge α)) := by
  rw [face_eq]
  exact CycleQ2ColumnCartierContraction.contract_log _ v _ _

section Pole
open CycleQ2RelativeRowSpecialization (changeForms)
open CycleQ2IncidenceTimeCurve (SexticRing)

private abbrev movingOpen := opensInter atlas α
private abbrev toMark := CycleQ2RelativeHodgePullback.preimageSections over_coefficients atlas α

private def markedScalar : Sec base (movingOpen α) →+* edgeRing α := (toMark α).toRingHom

def markedEquation (t : Fin 3 → ℂ) (i : Fin 3) : edgeRing α :=
  CycleQ2CartierCechSpecialization.restrictedEquation mark over_coefficients atlas (equationOn t) α i

theorem markedEquation_change (t : Fin 3 → ℂ) :
    markedEquation α t 1 = (frameUnit α).val * markedEquation α t 2 :=
  CycleQ2CartierCechSpecialization.restrictedEquation_change mark over_coefficients atlas
    (equationOn t) u (CycleQ2ProjectiveColumnFaces.equationOn_change t) α

private def specializeValue : deRhamSec base (movingOpen α) 3 →+ deRhamSec markedBase (overlap α) 3 :=
  (changeForms mark markedBase _ 3).comp (deRhamMap (toMark α) 3).toAddMonoidHom

private theorem specialize_smul (a : Sec base (movingOpen α)) (x : deRhamSec base (movingOpen α) 3) :
    specializeValue α (a • x) = markedScalar α a • specializeValue α x := by
  let : Algebra ℂ (edgeRing α) := Sec.algebra markedBase _
  let : Algebra SexticRing ℂ := mark.toAlgebra
  let : Algebra SexticRing (edgeRing α) := Sec.algebra (markedBase ≫ Spec.map (CommRingCat.ofHom mark)) _
  let : IsScalarTower SexticRing ℂ (edgeRing α) := IsScalarTower.of_algebraMap_eq'
    (CycleQ2RelativeCoefficientQuotient.section_scalars mark markedBase _)
  change changeForms mark markedBase _ 3 (deRhamMap (toMark α) 3 (a • x)) = _
  refine (congrArg (changeForms mark markedBase (overlap α) 3)
    (deRhamMap_smul (toMark α) 3 a x)).trans ?_
  exact (CycleQ2MarkedRelativeResidue.OverRing.relative (A := edgeRing α) SexticRing ℂ 3).map_smul _ _

private theorem specialize_face : specializeValue α (CycleQ2ProjectiveColumnFaces.faces α) = markedFaces α :=
  congrFun specialize_faces α

/-- Specialize the actual moving numerator in its terminal frame and insert the
surface tangent along reduction. The slots may be any ordered pair of the triple. -/
def contractedNumerator (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W)
    (t : Fin 3 → ℂ) (i j : Fin 3) : deRhamSec closedBase W 2 :=
  along 2 (reduction α h) v (specializeValue α (pole t (α i) (α j) (opensInter_le _ α i) (opensInter_le _ α j)))

/-- The column two-form on the thickening for any two slots of the triple. -/
def markedEdge (i j : Fin 3) : deRhamSec markedBase (overlap α) 2 :=
  changeForms mark markedBase _ 2 (deRhamMap (toMark α) 2
    (CycleQ2CartierCechCup.edge base atlas column (α i) (α j) (opensInter_le _ α i) (opensInter_le _ α j)))

theorem contractedNumerator_eq (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W)
    (t : Fin 3 → ℂ) (i j : Fin 3) :
    contractedNumerator α h v t i j = along 2 (reduction α h) v
      (deRhamWedge ℂ (edgeRing α) 1 2 (CycleQ2ColumnCartierFaces.embedOne (D ℂ _ (markedEquation α t j)))
        (markedEdge α i j)) := by
  apply congrArg (along 2 (reduction α h) v)
  exact CycleQ2CartierCechSpecialization.change_equationWedge mark (toMark α) _ _

private theorem transport_triangle {R S A B : Type} [CommRing R] [CommRing S] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module S B] (F : A →+ B) (g : R → S) (hl : ∀ s x, F (s • x) = g s • F x)
    {a b : R} {x y z w : A} (h : x - y + a • z = b • w) :
    F x - F y + g a • F z = g b • F w := by simpa only [map_add, map_sub, hl] using congrArg F h

private def transform (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W) :=
  (along 2 (reduction α h) v).toAddMonoidHom.comp (specializeValue α)

private theorem transform_smul (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W)
    (r : Sec base (movingOpen α)) (x : deRhamSec base (movingOpen α) 3) :
    transform α h v (r • x) = reduction α h (markedScalar α r) • transform α h v x :=
  (congrArg (along 2 (reduction α h) v) (specialize_smul α r x)).trans
    ((along 2 (reduction α h) v).map_smulₛₗ _ _)

/-- Transport an ordered Cartier boundary before instantiating the projective atlas. -/
private theorem triple {R : Type} [CommRing R] {Y : Scheme} (b : Y ⟶ Spec (CommRingCat.of R))
    {n : ℕ} (U : Fin n → Y.Opens) (c : cechObj b U 2 1)
    (un : ∀ i j : Fin n, ∀ {O : Y.Opens}, O ≤ U i → O ≤ U j → (Sec b O)ˣ)
    (eqn : ∀ i : Fin n, ∀ {O : Y.Opens}, O ≤ U i → Sec b O)
    (num : ∀ i j : Fin n, ∀ {O : Y.Opens}, O ≤ U i → O ≤ U j → deRhamSec b O 3)
    (hb : ∀ i j k : Fin n, ∀ {O : Y.Opens} (hi : O ≤ U i) (hj : O ≤ U j) (hk : O ≤ U k),
      num j k hj hk - num i k hi hk + ((un j k hj hk)⁻¹ : (Sec b O)ˣ).val • num i j hi hj =
        eqn k hk • CycleQ2CartierCechCup.face b U c un i j k hi hj hk)
    (α : Fin 3 → Fin n) {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (F : deRhamSec b (opensInter U α) 3 →+ M) (g : Sec b (opensInter U α) → A)
    (hl : ∀ s x, F (s • x) = g s • F x) :
    let H (i : Fin 3) := opensInter_le U α i
    F (num (α 1) (α 2) (H 1) (H 2)) - F (num (α 0) (α 2) (H 0) (H 2)) +
      g ((un (α 1) (α 2) (H 1) (H 2))⁻¹ : (Sec b (opensInter U α))ˣ).val • F (num (α 0) (α 1) (H 0) (H 1)) =
      g (eqn (α 2) (H 2)) • F (CycleQ2CartierCechCup.faces b U c un α) :=
  transport_triangle F g hl (hb (α 0) (α 1) (α 2) (opensInter_le U α 0) (opensInter_le U α 1) (opensInter_le U α 2))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The projective boundary identity after time contraction on the closed surface.
It includes the inverse unit converting the first edge into the last frame. -/
theorem contractedNumerator_boundary (h : W ≤ signedInclusion ⁻¹ᵁ overlap α)
    (v : Ω[edgeRing α⁄ℂ] →ₛₗ[(reduction α h).toRingHom] Sec closedBase W) (t : Fin 3 → ℂ) :
    contractedNumerator α h v t 1 2 - contractedNumerator α h v t 0 2 +
      (reduction α h ((frameUnit α)⁻¹).val) • contractedNumerator α h v t 0 1 =
    (reduction α h (markedEquation α t 2)) •
      along 2 (reduction α h) v (markedFaces α) := by
  let F := transform α h v
  let g (r : Sec base (movingOpen α)) := reduction α h (markedScalar α r)
  have hm := @triple SexticRing _ T base N atlas column u (equationOn t) (pole t)
    (@CycleQ2ProjectiveColumnFaces.pole_boundary t) α (Sec closedBase W) (deRhamSec closedBase W 2) _ _ _ F g (transform_smul α h v)
  exact hm.trans (congrArg (fun z : deRhamSec markedBase (overlap α) 3 =>
    reduction α h (markedEquation α t 2) • along 2 (reduction α h) v z) (specialize_face α))

end Pole

end CycleQ2CartierFaceEvaluation
end

/-! Direct time evaluation of the projective pole on the marked affine basis.
-/
noncomputable section
namespace CycleQ2CartierContractedEdges
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization CycleQ2ProjectiveColumnFaces
  CycleQ2CartierFaceEvaluation CycleQ2ThreefoldContractionAlongMap
variable (α : Fin 3 → Fin N) {W : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens}
private abbrev movingOpen := opensInter atlas α

private theorem inter_pre {X Y : Scheme} (f : X ⟶ Y) {n : ℕ} (U : Fin n → Y.Opens) (a : Fin 3 → Fin n) :
    opensInter (fun i => f ⁻¹ᵁ U i) a ≤ f ⁻¹ᵁ opensInter U a :=
  fun x hx => (mem_opensInter U a _).mpr ((mem_opensInter (fun i => f ⁻¹ᵁ U i) a x).mp hx)

private abbrev toMoving : overlap α ≤ CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface ⁻¹ᵁ movingOpen α :=
  inter_pre CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface atlas α

theorem withinPivot (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (j : Fin 3) :
    W ≤ CycleQ2CartierEdgeDivisor.toIncidence ⁻¹ᵁ CycleQ2RelativeConstantCurve.relativePivotOpen
      CycleQ2IncidenceEtaleParameter.incidencePoint (pivot (α j)) :=
  h.trans (signedInclusion.preimage_mono ((toMoving α).trans
    (CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface.preimage_mono ((opensInter_le atlas α j).trans inf_le_right))))

/-- The scalar in the contracted boundary is the section of the original
Cartier divisor pulled to this very open. -/
theorem reduced_equation (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (t : Fin 3 → ℂ) (j : Fin 3) :
    reduction α h (markedEquation α t j) = CycleQ2CartierEdgeDivisor.toIncidence.appLE _ W (withinPivot α h j)
      (CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α j))) := by
  let M := CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface
  let g := CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α j))
  let hj := (opensInter_le atlas α j).trans (show atlas (α j) ≤ _ from inf_le_right)
  change ((CycleQ2ProjectiveColumnFaces.T.presheaf.map (homOfLE hj).op ≫
    M.appLE (movingOpen α) (overlap α) (toMoving α) ≫ signedInclusion.appLE _ W h).hom g) = _
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]

theorem reduced_equation_kernel (h : W ≤ signedInclusion ⁻¹ᵁ overlap α) (hW : IsAffineOpen W) (t : Fin 3 → ℂ) (j : Fin 3) :
    RingHom.ker ((CycleQ2CartierEdgeDivisor.markedDivisor t).app W).hom = Ideal.span {reduction α h (markedEquation α t j)} := by
  rw [reduced_equation]
  exact CycleQ2CartierEdgeDivisor.marked_kernel t _ hW _

variable {O : CycleQ2FirstOrderSurface.firstOrderSurface.Opens} (hO : IsAffineOpen O) (h : O ≤ overlap α)
private abbrev under := signedInclusion.preimage_mono h

/-- Evaluate the moving pole numerator on the affine basis using the
normalized time tangent of the marked surface. -/
def affineNumerator (t : Fin 3 → ℂ) (i j : Fin 3) :=
  contractedNumerator α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t i j

theorem affineNumerator_boundary (t : Fin 3 → ℂ) :
    affineNumerator α hO h t 1 2 - affineNumerator α hO h t 0 2 +
      reduction α (under α h) ((frameUnit α)⁻¹).val • affineNumerator α hO h t 0 1 =
    reduction α (under α h) (markedEquation α t 2) • along 2 (reduction α (under α h))
      (CycleQ2CartierAffineTime.affineSlot h hO) (markedFaces α) :=
  contractedNumerator_boundary α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t

open CycleQ2CartierAffineTime (signedBase affine_velocity timeSection)
open CycleQ2ColumnCartierFaces (embedOne)
open KaehlerDifferential

abbrev affineEquation (t : Fin 3 → ℂ) (j : Fin 3) :=
  secRes markedBase h (markedEquation α t j)

private theorem thickWithinPivot (h : O ≤ overlap α) (k : Fin 3) :
    O ≤ CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface ⁻¹ᵁ CycleQ2RelativeConstantCurve.relativePivotOpen
      CycleQ2IncidenceEtaleParameter.incidencePoint (pivot (α k)) := by
  intro x hx
  exact ((mem_opensInter markedAtlas α x).mp (h hx) k).2

include hO in
theorem affineEquation_on_curve (t : Fin 3 → ℂ) (k : Fin 3) :
    (CycleQ2FirstOrderCurve.firstOrderCurveToSurface t).app O (affineEquation α h t k) = 0 := by
  let M := CycleQ2FirstOrderSurface.firstOrderSurfaceToSurface
  let g := CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t (pivot (α k))
  have eqn : affineEquation α h t k = M.appLE _ O (thickWithinPivot α h k) g := by
    let hj := (opensInter_le atlas α k).trans (show atlas (α k) ≤ _ from inf_le_right)
    change ((T.presheaf.map (homOfLE hj).op ≫ M.appLE (movingOpen α) (overlap α) (toMoving α) ≫
      CycleQ2FirstOrderSurface.firstOrderSurface.presheaf.map (homOfLE h).op).hom g) = _
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rw [eqn]
  exact (CycleQ2CartierEdgeDivisor.firstOrder_kernel t _ hO (thickWithinPivot α h k)).ge
    (Ideal.subset_span (Set.mem_singleton _))

abbrev affineEdge (i j : Fin 3) := deRhamSecRes markedBase h 2 (markedEdge α i j)

/-- Identify the input of the chosen affine time contraction in its own
section ring, with the terminal Cartier equation in the first slot. -/
theorem affineNumerator_eq (t : Fin 3 → ℂ) (i j : Fin 3) :
    affineNumerator α hO h t i j =
      along 2 (CycleQ2CartierAffineTime.reduction O) (affine_velocity O hO).choose
        (deRhamWedge ℂ _ 1 2 (embedOne (D ℂ _ (affineEquation α h t j))) (affineEdge α h i j)) := by
  refine (contractedNumerator_eq α (under α h) (CycleQ2CartierAffineTime.affineSlot h hO) t i j).trans ?_
  refine (CycleQ2CartierAffineTime.along_affineSlot h hO _).trans ?_
  apply congrArg (along 2 (CycleQ2CartierAffineTime.reduction O) (affine_velocity O hO).choose)
  refine (deRhamMap_wedge (secRes markedBase h) 1 2 _ _).trans ?_
  exact congrArg (fun q => deRhamWedge ℂ (Sec markedBase O) 1 2 q (affineEdge α h i j))
    (CycleQ2CartierCechSpecialization.map_equationDifferential (secRes markedBase h) (markedEquation α t j))

abbrev curveBase (t : Fin 3 → ℂ) := CycleQ2CartierEdgeDivisor.markedDivisor t ≫ signedBase
abbrev toCurve (t : Fin 3 → ℂ) (U : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens) :
    Sec signedBase U →ₐ[ℂ] Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ U) :=
  secPullback (f := CycleQ2CartierEdgeDivisor.markedDivisor t) rfl le_rfl

theorem toCurve_eq_app (t : Fin 3 → ℂ) (U : (CycleQ2CartierProjectiveCover.projectiveSurface 57 1).Opens) :
    (toCurve t U).toRingHom = ((CycleQ2CartierEdgeDivisor.markedDivisor t).app U).hom :=
  congrArg CommRingCat.Hom.hom (CycleQ2CartierEdgeDivisor.markedDivisor t).appLE_eq_app

/-- For the actual moving numerator on an affine subopen, lifting a normalized
curve velocity produces both the curve one-form lift and the regular multiple.
All three coefficient rings are the section rings of the indicated schemes. -/
theorem affineNumerator_residue_lift (t : Fin 3 → ℂ) (i j : Fin 3)
    (w : Ω[Sec markedBase O⁄ℂ] →ₛₗ[((toCurve t (signedInclusion ⁻¹ᵁ O)).comp
      (CycleQ2CartierAffineTime.reduction O)).toRingHom]
      Sec (curveBase t) ((CycleQ2CartierEdgeDivisor.markedDivisor t) ⁻¹ᵁ (signedInclusion ⁻¹ᵁ O)))
    (hw : w (D ℂ _ (timeSection O)) = 1) (hg : w (D ℂ _ (affineEquation α h t j)) = 0) :
    let π := toCurve t (signedInclusion ⁻¹ᵁ O)
    let r := CycleQ2CartierAffineTime.reduction O
    let g := affineEquation α h t j
    ∃ (b : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 1) (z : deRhamSec signedBase (signedInclusion ⁻¹ᵁ O) 2),
      CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap π 1 b =
          along 1 (π.comp r) w (affineEdge α h i j) ∧
        affineNumerator α hO h t i j - r g • z = -(deRhamWedge ℂ _ 1 1 (embedOne (D ℂ _ (r g))) b) := by
  dsimp only
  let π := toCurve t (signedInclusion ⁻¹ᵁ O)
  have hk : RingHom.ker π.toRingHom = Ideal.span {CycleQ2CartierAffineTime.reduction O (affineEquation α h t j)} := by
    rw [show π.toRingHom = _ from toCurve_eq_app t _, affineEquation, CycleQ2CartierAffineTime.reduce_res]
    exact reduced_equation_kernel α (under α h) (hO.preimage signedInclusion) t j
  have hs : Function.Surjective π := by
    change Function.Surjective (toCurve t _).toRingHom
    rw [toCurve_eq_app]
    exact (CycleQ2CartierEdgeDivisor.markedDivisor t).app_surjective _ (hO.preimage signedInclusion)
  rw [affineNumerator_eq]
  exact CycleQ2CartierAffineTime.affine_residue_lift O hO π hs
    (affineEquation α h t j) hk w hw hg (affineEdge α h i j)

/-- The direct numerator after passage to the canonical sheaf used in the marked trace. -/
def canonicalNumerator (t : Fin 3 → ℂ) (i j : Fin 3) :=
  CycleQ2CartierAffineTime.nativeRealize _ (affineNumerator α hO h t i j)

/-- The last-frame boundary identity holds inside the original canonical sheaf. -/
theorem canonicalNumerator_boundary (t : Fin 3 → ℂ) :
    canonicalNumerator α hO h t 1 2 - canonicalNumerator α hO h t 0 2 +
      reduction α (under α h) ((frameUnit α)⁻¹).val • canonicalNumerator α hO h t 0 1 =
    reduction α (under α h) (markedEquation α t 2) • CycleQ2CartierAffineTime.nativeRealize _
      (along 2 (reduction α (under α h)) (CycleQ2CartierAffineTime.affineSlot h hO) (markedFaces α)) := by
  simpa only [canonicalNumerator, map_add, map_sub, map_smulₛₗ, RingHom.id_apply] using
    congrArg (CycleQ2CartierAffineTime.nativeRealize _) (affineNumerator_boundary α hO h t)

end CycleQ2CartierContractedEdges
end
