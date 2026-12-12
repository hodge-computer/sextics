import Proposal.GeometricGenericDoublePoleResidue
import Proposal.GeometricTriplePoleTriangles

/-! # Triple-pole triangle sections on the generic weighted sextic -/

noncomputable section
namespace CycleQ2GenericTriplePoleTriangles

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (coordinateOpen equation equation_homogeneous)
open CycleQ2GenericDoublePoleAtlas (gradientCover gradientPatch normalIndex chartIndex gradientPatch_le_chart)
open CycleQ2GenericDoublePoleResidue (ambient structureMap poly coordinates normalInverses normalInverses_mul
  frameUnit coordinateChange equation_zero)
open CycleQ2TriplePoleTriangles (triangleForm triangleForm_changeFrame)

variable (p : poly) (hp : p.IsWeightedHomogeneous geometricWeight 12)

/-- The explicit degree-one form of a normalized pole-three residue in a
single coordinate frame on a threefold gradient overlap. -/
def chartTriangle (a : Fin 4) (W : ambient.Opens) (ha : W ≤ coordinateOpen coeff a)
    (i j k : Fin 16) : deRhamSec structureMap W 1 :=
  triangleForm K geometricWeight (coordinates a W ha) (normalInverses a W ha)
    (aeval (coordinates a W ha) p) (normalIndex i) (normalIndex j) (normalIndex k)

include hp in
theorem chartTriangle_res (a b : Fin 4) (W U : ambient.Opens)
    (ha : W ≤ coordinateOpen coeff a) (hb : U ≤ coordinateOpen coeff b) (h : U ≤ W)
    (i j k : Fin 16) (hi : W ≤ gradientPatch i) (hj : W ≤ gradientPatch j) (hk : W ≤ gradientPatch k) :
    deRhamSecRes structureMap h 1 (chartTriangle p a W ha i j k) = chartTriangle p b U hb i j k :=
  triangleForm_changeFrame K _ _ _ _ _ _ (coordinateChange a b W U ha hb h) _ p
    (equation_homogeneous coeff) hp (normalIndex i) (normalIndex j) (normalIndex k)
    (normalInverses_mul i a W ha hi) (normalInverses_mul j a W ha hj) (normalInverses_mul k a W ha hk)
    (normalInverses_mul i b U hb (h.trans hi)) (normalInverses_mul j b U hb (h.trans hj))
    (normalInverses_mul k b U hb (h.trans hk))

/-- The actual full Čech row on the sixteen coordinate-and-gradient opens.
The first chart determines the frame for each ordered triple of vertices. -/
def triangles : cechObj structureMap gradientCover.open_ 1 2 := fun α =>
  chartTriangle p (chartIndex (α 0)) (gradientCover.inter α)
    ((opensInter_le _ α 0).trans (gradientPatch_le_chart (α 0))) (α 0) (α 1) (α 2)

include hp in
/-- The Čech differential of the degree-one triangle component vanishes for
every weight-twelve homogeneous numerator of the generic monic sextic. -/
theorem triangles_closed : cechDiff structureMap gradientCover.open_ 1 2 (triangles p) = 0 := by
  funext α
  let W := gradientCover.inter α
  let a := chartIndex (α 0)
  have h (t : Fin 4) : W ≤ gradientPatch (α t) := opensInter_le _ α t
  let ha := (h 0).trans (gradientPatch_le_chart (α 0))
  have res (k : Fin 4) : deRhamSecRes structureMap (opensInter_le_face gradientCover.open_ α k) 1
      (triangles p (α ∘ k.succAbove)) =
      chartTriangle p a W ha (α (k.succAbove 0)) (α (k.succAbove 1)) (α (k.succAbove 2)) :=
    chartTriangle_res p hp _ a _ W _ ha (opensInter_le_face gradientCover.open_ α k) _ _ _
      (opensInter_le _ _ 0) (opensInter_le _ _ 1) (opensInter_le _ _ 2)
  change (∑ k : Fin 4, (-1 : ℤ)^k.val • deRhamSecRes structureMap
    (opensInter_le_face gradientCover.open_ α k) 1 (triangles p (α ∘ k.succAbove))) = 0
  simp only [res,Fin.sum_univ_four]
  change (1 : ℤ) • chartTriangle p a W ha (α 1) (α 2) (α 3) +
    (-1 : ℤ) • chartTriangle p a W ha (α 0) (α 2) (α 3) +
    (1 : ℤ) • chartTriangle p a W ha (α 0) (α 1) (α 3) +
    (-1 : ℤ) • chartTriangle p a W ha (α 0) (α 1) (α 2) = 0
  let φ : poly →ₐ[K] Sec structureMap W := aeval (coordinates a W ha)
  simpa only [chartTriangle,φ,aeval_X,sub_eq_add_neg,one_zsmul,neg_one_zsmul] using
    CycleQ2TriplePoleTriangles.coboundary K geometricWeight φ (equation coeff) p
      (equation_homogeneous coeff) (equation_zero a W ha) (normalInverses a W ha)
      (normalIndex (α 0)) (normalIndex (α 1)) (normalIndex (α 2)) (normalIndex (α 3))
      (normalInverses_mul _ a W ha (h 0)) (normalInverses_mul _ a W ha (h 1))
      (normalInverses_mul _ a W ha (h 2)) (normalInverses_mul _ a W ha (h 3))

end CycleQ2GenericTriplePoleTriangles

#print axioms CycleQ2GenericTriplePoleTriangles.triangles_closed
