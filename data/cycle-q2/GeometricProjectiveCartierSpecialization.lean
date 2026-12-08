import Proposal.GeometricProjectiveColumnFaces
import Proposal.GeometricFirstOrderSurface
import Proposal.GeometricCartierCechSpecialization

/-! Pullback of the projective Cartier cocycle to the actual marked thickening.
The differential is taken over the field of constants of the marked sextic,
so the infinitesimal parameter survives until contraction.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 100000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ProjectiveCartierSpecialization
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2GeometricIncidenceProj
open CycleQ2ProjectiveColumnFaces CycleQ2FirstOrderSurface CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceTimeCurve CycleQ2IncidenceFamilyContainment CycleQ2LiteralIncidenceCylinderMap
  CycleQ2GeometricHodgeThreefoldIncidence CycleQ2IncidenceFirstOrder CycleQ2LiteralIncidenceTimeCurve
open CycleQ2CartierCechSpecialization
open scoped DualNumber

def mark : CycleQ2IncidenceTimeCurve.SexticRing →+* ℂ := seedMap.comp sexticToParameter

def markedBase := firstOrderSurfaceToBase ≫ structureDual
def markedAtlas (i : Fin N) := firstOrderSurfaceToSurface ⁻¹ᵁ atlas i

theorem over_coefficients :
    firstOrderSurfaceToSurface ≫ base = markedBase ≫ Spec.map (CommRingCat.ofHom mark) := by
  have hb : base = surfaceToBase incidencePoint ≫ parameterToSextics := by
    have hi : (nativeIso universalPoint).inv ≫ CycleQ2GeometricHodgeThreefold.toBase φ =
        weightedThreefoldToBase universalPoint := by
      rw [← nativeIso_overBase, Iso.inv_hom_id_assoc]
    simp only [base, ambient, Category.assoc, hi, CycleQ2ThreefoldCoefficientMap.morphism_overBase]
    rw [← Category.assoc (surfaceToThreefold incidencePoint), surfaceToThreefold_toBase]
    rfl
  rw [hb, ← Category.assoc, firstOrderSurfaceToSurface_overBase, Category.assoc]
  change firstOrderSurfaceToBase ≫ Spec.map (CommRingCat.ofHom firstOrderMap.toRingHom) ≫
    Spec.map (CommRingCat.ofHom sexticToParameter) =
    (firstOrderSurfaceToBase ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[ε]))) ≫ _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun g => firstOrderSurfaceToBase ≫ Spec.map g)
    (CommRingCat.hom_ext firstOrder_constant_sextic)

def specialize (q : ℕ) : cechObj base atlas 3 q →+ cechObj markedBase markedAtlas 3 q :=
  onPreimage (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas q

theorem specialize_differential (q : ℕ) (x : cechObj base atlas 3 q) :
    cechDiff markedBase markedAtlas 3 q (specialize q x) = specialize (q+1) (cechDiff base atlas 3 q x) := by
  unfold specialize markedAtlas
  exact onPreimage_differential (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas q x

/-- The marked triple is formed from the restricted Cartier unit and restricted column edge. -/
def markedFaces : cechObj markedBase markedAtlas 3 2 :=
  restrictedCup (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas column u

theorem specialize_faces : specialize 2 faces = markedFaces := by
  unfold specialize markedFaces CycleQ2ProjectiveColumnFaces.faces
  exact onPreimage_faces (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas column u

theorem marked_closed : cechDiff markedBase markedAtlas 3 2 markedFaces = 0 := by
  rw [← specialize_faces, specialize_differential, closed, map_zero]

def markedClass := (cechCohomComplex markedBase markedAtlas 3).mkH 2 markedFaces marked_closed

/-- Changing the global face representative by a boundary gives precisely
the restricted boundary on the pointed first-order surface. -/
theorem boundaries_specialize (x : cechObj base atlas 3 2)
    (h : ∃ b, cechDiff base atlas 3 1 b = x) :
    ∃ b, cechDiff markedBase markedAtlas 3 1 b = specialize 2 x := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨specialize 1 b, specialize_differential 1 b⟩

/-- Specialization on the quotient by all Čech coboundaries. -/
def specializeH : (cechCohomComplex base atlas 3).H 2 →+
    (cechCohomComplex markedBase markedAtlas 3).H 2 :=
  onH (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface) mark over_coefficients atlas

set_option maxHeartbeats 1800000 in
theorem specializeH_cartierClass : specializeH cartierClass = markedClass := by
  unfold specializeH cartierClass markedClass markedAtlas
  exact onH_mk (s := markedBase) (b := base) (f := firstOrderSurfaceToSurface)
    mark over_coefficients atlas faces closed markedFaces marked_closed specialize_faces

end CycleQ2ProjectiveCartierSpecialization
end

#print axioms CycleQ2ProjectiveCartierSpecialization.over_coefficients
#print axioms CycleQ2ProjectiveCartierSpecialization.specializeH_cartierClass
