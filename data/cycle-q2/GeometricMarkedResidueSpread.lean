import Proposal.GeometricMarkedRelativeResidue
import Mathlib.RingTheory.Localization.Away.Basic

/-! Homogeneous residue representatives on the universal hypersurface where the two selected
normal derivatives are units. Evaluation on a fiber includes the change of constants.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2MarkedResidueSpread
open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham
  CycleQ2WeightedVertexOrientation CycleQ2WeightedCechEdges CycleQ2MarkedRelativeResidue

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 5) R
variable (f : P R) (i j : Fin 5)
abbrev H := P R ⧸ Ideal.span {f}
abbrev quotient := Ideal.Quotient.mk (Ideal.span {f})
def denominator : H f := quotient f (pderiv i f * pderiv j f)
abbrev Chart := Localization.Away (denominator f i j)
def incl : P R →+* Chart f i j := (algebraMap (H f) _).comp (quotient f)
abbrev scalars : R →+* Chart f i j := (incl f i j).comp C
abbrev coords (l : Fin 5) : Chart f i j := incl f i j (X l)
def invs (l : Fin 5) : Chart f i j := Ring.inverse (incl f i j (pderiv l f))

private theorem units : IsUnit (incl f i j (pderiv i f)) ∧ IsUnit (incl f i j (pderiv j f)) := by
  have h : IsUnit (incl f i j (pderiv i f * pderiv j f)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Chart f i j) (denominator f i j)
  rw [map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

variable (k) (w : Fin 5 → ℕ) (p : P R)
def vertex : deRhamModule k (Chart f i j) 3 :=
  familyVertex k (scalars f i j) w (coords f i j) f p i (invs f i j i)
def edge : deRhamModule k (Chart f i j) 2 :=
  edgeForm k w (coords f i j) (invs f i j) (eval₂Hom (scalars f i j) (coords f i j) p) i j

variable {L B : Type} [Field L] [CommRing B] [Algebra k L] [Algebra L B] [Algebra k B] [IsScalarTower k L B]
variable (e : R →ₐ[k] L) (y : Fin 5 → B)
abbrev value : P R →+* B := eval₂Hom ((algebraMap L B).comp e.toRingHom) y
variable (hf : value k e y f = 0)
def onHypersurface : H f →+* B :=
  Ideal.Quotient.lift _ (value k e y)
    (fun _ ha => (show Ideal.span {f} ≤ RingHom.ker (value k e y) from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ha)

variable (hi : IsUnit (value k e y (pderiv i f))) (hj : IsUnit (value k e y (pderiv j f)))

include hi hj in
omit [Algebra k B] [IsScalarTower k L B] in
private theorem denom_unit : IsUnit (onHypersurface (k := k) f e y hf (denominator f i j)) := by
  change IsUnit (value k e y (pderiv i f * pderiv j f))
  rw [map_mul]
  exact hi.mul hj

def fiberMap : Chart f i j →+* B :=
  IsLocalization.Away.lift (S := Chart f i j) (denominator f i j)
    (g := onHypersurface (k := k) f e y hf) (denom_unit (k := k) f i j e y hf hi hj)

theorem fiberMap_incl (a : P R) : fiberMap (k := k) f i j e y hf hi hj (incl f i j a) = value k e y a :=
  IsLocalization.Away.lift_eq (S := Chart f i j) (g := onHypersurface (k := k) f e y hf)
    _ (denom_unit (k := k) f i j e y hf hi hj) _

def evaluate : Chart f i j →ₐ[k] B where
  toRingHom := fiberMap (k := k) f i j e y hf hi hj
  commutes' z := by
    change fiberMap (k := k) f i j e y hf hi hj (incl f i j (C (algebraMap k R z))) = _
    rw [fiberMap_incl]
    simp [value,IsScalarTower.algebraMap_apply k L B]

local notation "g" => evaluate (k := k) f i j e y hf hi hj

theorem compare_scalars : (g).toRingHom.comp (scalars f i j) = (algebraMap L B).comp e.toRingHom := by
  ext a
  change fiberMap (k := k) f i j e y hf hi hj (incl f i j (C a)) = _
  rw [fiberMap_incl]; simp [value]

theorem compare_coords : g ∘ coords f i j = y := by
  funext l
  change fiberMap (k := k) f i j e y hf hi hj (incl f i j (X l)) = _
  rw [fiberMap_incl]; simp [value]

private theorem inverse_at (l : Fin 5) (hl : IsUnit (incl f i j (pderiv l f))) :
    g (invs f i j l) = Ring.inverse (value k e y (pderiv l f)) := by
  have ha : g (incl f i j (pderiv l f)) = value k e y (pderiv l f) := fiberMap_incl (k := k) f i j e y hf hi hj _
  have hu := congrArg g (Ring.inverse_mul_cancel _ hl)
  rw [map_mul,ha,map_one] at hu
  exact left_inv_eq_right_inv hu (Ring.mul_inverse_cancel _ (ha ▸ hl.map g))

theorem vertex_fiber :
    relative k L 3 (deRhamMap g 3 (vertex (k := k) f i j w p)) =
      vertexForm L w y (MvPolynomial.map e.toRingHom f) (MvPolynomial.map e.toRingHom p) i
        (Ring.inverse (value k e y (pderiv i f))) := by
  unfold vertex
  rw [family_vertex_fiber k L _ e.toRingHom g (compare_scalars (k := k) f i j e y hf hi hj),compare_coords,
    inverse_at (k := k) f i j e y hf hi hj i (units f i j).1]

theorem edge_fiber :
    relative k L 2 (deRhamMap g 2 (edge (k := k) f i j w p)) =
      edgeForm L w y (fun l => Ring.inverse (value k e y (pderiv l f)))
        (aeval y (MvPolynomial.map e.toRingHom p)) i j := by
  unfold edge
  rw [family_edge_fiber k L _ e.toRingHom g (compare_scalars (k := k) f i j e y hf hi hj),compare_coords]
  unfold edgeForm
  simp only [Function.comp_apply,inverse_at (k := k) f i j e y hf hi hj i (units f i j).1,
    inverse_at (k := k) f i j e y hf hi hj j (units f i j).2]

end CycleQ2MarkedResidueSpread
#print axioms CycleQ2MarkedResidueSpread.vertex_fiber
#print axioms CycleQ2MarkedResidueSpread.edge_fiber
