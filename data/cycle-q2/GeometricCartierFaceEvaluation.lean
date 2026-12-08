import Proposal.GeometricProjectiveCartierSpecialization
import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricColumnCartierContraction

/-! Contraction of the actual marked projective face on subopens of its
scheme-theoretic closed fiber. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
set_option maxHeartbeats 95000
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

set_option maxHeartbeats 120000 in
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
#print axioms CycleQ2CartierFaceEvaluation.contracted_face
#print axioms CycleQ2CartierFaceEvaluation.contractedNumerator_boundary
