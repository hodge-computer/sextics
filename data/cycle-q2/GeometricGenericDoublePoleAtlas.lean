import Proposal.GeometricMonicGenericSupport
import Proposal.GeometricWeightedChartTransition

/-! The normalized gradient charts give a finite affine cover of the generic sextic. -/

noncomputable section

namespace CycleQ2GenericDoublePoleAtlas

open AlgebraicGeometry TopologicalSpace
open CycleQ2GeometricHodgeThreefold
open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)
open CycleQ2WeightedChartTransition (gradientOpen gradientOpen_affine gradientOpen_cover)

/-- The sixteen opens cut out by the dehomogenized partial derivatives cover the generic fiber. -/
theorem cover : (⨆ i : Fin 4, ⨆ j : Fin 4, gradientOpen coeff i j) = ⊤ :=
  gradientOpen_cover coeff (by rw [genericCoeff_vertex]; exact isUnit_one)
    (chartGradient_span coeff gradientOpen_unit)

def indices : Fin 16 ≃ Fin 4 × Fin 4 := (@finProdFinEquiv 4 4).symm

def gradientPatch (n : Fin 16) : (threefold coeff).Opens :=
  gradientOpen coeff (indices n).1 (indices n).2

theorem gradientPatch_affine (n : Fin 16) : IsAffineOpen (gradientPatch n) :=
  gradientOpen_affine coeff (indices n).1 (indices n).2

theorem gradientPatch_cover : iSup gradientPatch = ⊤ := by
  apply top_unique
  intro x _
  have hx : x ∈ (⨆ i : Fin 4, ⨆ j : Fin 4, gradientOpen coeff i j) := by rw [cover]; trivial
  simp only [Opens.mem_iSup] at hx ⊢
  obtain ⟨i, j, hij⟩ := hx
  exact ⟨indices.symm (i, j), by simpa only [gradientPatch, Equiv.apply_symm_apply] using hij⟩

open CycleQ2WeightedChartTransition (evaluate evaluate_restrict gradientOpen_le evaluate_normal_isUnit)
open CycleQ2GeometricProjectiveCurve.Twisted (res)

def chartIndex (n : Fin 16) : Fin 4 := (indices n).1

/-- Ambient index of the chosen invertible derivative on this chart. -/
def normalIndex (n : Fin 16) : Fin 5 := (chartIndex n).castSucc.succAbove (indices n).2

theorem gradientPatch_le_chart (n : Fin 16) :
    gradientPatch n ≤ coordinateOpen coeff (chartIndex n) :=
  gradientOpen_le coeff _ _

variable (n : Fin 16) (V : (threefold coeff).Opens) (hV : V ≤ gradientPatch n)

def normal : Γ(threefold coeff, V) :=
  evaluate coeff (chartIndex n) V (hV.trans (gradientPatch_le_chart n))
    (MvPolynomial.pderiv (normalIndex n) (equation coeff))

theorem normal_isUnit : IsUnit (normal n V hV) :=
  evaluate_normal_isUnit coeff (chartIndex n) V (indices n).2 hV

def inverseNormal : Γ(threefold coeff, V) := ↑(normal_isUnit n V hV).unit⁻¹

theorem inverseNormal_mul : inverseNormal n V hV * normal n V hV = 1 :=
  (normal_isUnit n V hV).val_inv_mul

theorem inverseNormal_restrict (W : (threefold coeff).Opens) (hW : W ≤ V) :
    res (threefold coeff).sheaf hW (inverseNormal n V hV) =
      inverseNormal n W (hW.trans hV) := by
  have hres : res (threefold coeff).sheaf hW (normal n V hV) = normal n W (hW.trans hV) :=
    evaluate_restrict coeff _ _ _ _ hW _
  apply left_inv_eq_right_inv (a := normal n W (hW.trans hV))
  · let f := res (threefold coeff).sheaf hW
    exact (congrArg (fun a => f (inverseNormal n V hV) * a) hres.symm).trans
      ((f.map_mul _ _).symm.trans ((congrArg f (inverseNormal_mul n V hV)).trans f.map_one))
  · rw [mul_comm, inverseNormal_mul]

end CycleQ2GenericDoublePoleAtlas

#print axioms CycleQ2GenericDoublePoleAtlas.gradientPatch_cover

#print axioms CycleQ2GenericDoublePoleAtlas.inverseNormal_restrict
