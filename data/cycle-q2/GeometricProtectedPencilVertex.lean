import Proposal.GeometricProtectedPencilSmooth
import Proposal.GeometricProtectedPencilAction
import Proposal.GeometricTriplePoleVertex
import Proposal.GeometricFirstSpatialVertex

/-! The protected spatial residue in the homogeneous triple-pole chart of the weighted
threefold. The triple-pole vertex includes the factorial 2!, and the double-cover
coordinate change introduces a second factor of two. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CycleQ2ProtectedPencilVertex

open HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2ProtectedWeightedResidue CycleQ2ProtectedPencilQuotient MvPolynomial
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2TriplePoleVertex (poleThreeVertex vertexCoefficient)
open CycleQ2DoublePoleWeights (sexticWeight)
open KaehlerDifferential
private abbrev P := MvPolynomial (Fin 5) F
def homogeneousCoords : Fin 5 → E := ![1,t 0,t 2,t 3,t 1]
abbrev value : P →ₐ[F] E := aeval homogeneousCoords
private def normalLine : P →ₐ[F] Polynomial E :=
  aeval ![1,Polynomial.X,Polynomial.C (t 2),Polynomial.C (t 3),Polynomial.C (t 1)]
private theorem line_derivative (p : P) :
    normalLine (pderiv 1 p) = Polynomial.derivative (normalLine p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [normalLine, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    have hx : normalLine (pderiv 1 (X i)) = Polynomial.derivative (normalLine (X i)) := by
      fin_cases i <;> simp [normalLine,pderiv_X]
    rw [hx]; ring

private theorem line_eval (p : P) : (normalLine p).eval (t 0) = value p := by
  suffices he : (Polynomial.evalRingHom (t 0)).comp normalLine.toRingHom = value.toRingHom from RingHom.congr_fun he p
  apply MvPolynomial.ringHom_ext
  · intro r; simp [normalLine,value,Polynomial.algebraMap_apply]
  · intro i; fin_cases i <;> simp [normalLine,value,homogeneousCoords]

private abbrev f := equation parameter
private abbrev p := numerator parameter

private theorem derivative_jet (n : ℕ) (g : P) (q : Polynomial E) (h : normalLine g = q) :
    value (((pderiv 1)^[n]) g) = jet n q := by
  have hd : normalLine (((pderiv 1)^[n]) g) = Polynomial.derivative^[n] q := by
    induction n with
    | zero => exact h
    | succ n ih => simp only [Function.iterate_succ_apply', line_derivative, ih]
  rw [← line_eval,hd]; rfl

private theorem baseParameter : (parameter : E) = t 4 := rfl

private theorem f_line : normalLine f = Fnum := by
  simp [normalLine, f, Fnum, normalPolynomial, equation, Polynomial.algebraMap_apply, baseParameter,
    ← IsScalarTower.algebraMap_apply ℂ F E]

private theorem p_line : normalLine p = Anum := by
  simp [normalLine, p, Anum, normalPolynomial, numerator, Polynomial.algebraMap_apply, baseParameter]

theorem equation_vanishes : value f = 0 := (derivative_jet 0 f _ f_line).trans weighted_equation_zero

def normalInverse (_ : Fin 5) : E := (jet 1 Fnum)⁻¹
theorem inverse_gradient : normalInverse 1 * value (pderiv 1 f) = 1 := by
  rw [show value (pderiv 1 f) = jet 1 Fnum from derivative_jet 1 _ _ f_line]
  exact inv_mul_cancel₀ weighted_normal_ne_zero

/-- The vertex in the chart X₀=1 with X₁ as normal coordinate. -/
def vertex := poleThreeVertex sexticWeight value f p normalInverse 1

private theorem oriented_volume :
    exteriorPower.ιMulti E 3 (fun j : Fin 3 => D F E (homogeneousCoords j.succ.succ)) =
      exteriorPower.ιMulti E 3 ![D F E (t 1),D F E (t 2),D F E (t 3)] := by
  let alt := exteriorPower.ιMulti E 3 (M := Ω[E⁄F])
  let v := ![D F E (t 1),D F E (t 2),D F E (t 3)]
  let e := Equiv.swap (0 : Fin 3) 1
  let e' := Equiv.swap (1 : Fin 3) 2
  have h : (fun j : Fin 3 => D F E (homogeneousCoords j.succ.succ)) = (v ∘ e) ∘ e' := by
    funext j; fin_cases j <;> rfl
  rw [h]
  change alt ((v ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) = alt v
  rw [alt.map_swap _ (by decide : (1:Fin 3) ≠ 2), alt.map_swap _ (by decide : (0:Fin 3) ≠ 1), neg_neg]

theorem vertexCoefficient_eq :
    vertexCoefficient (value p) (fun a => value (pderiv a p)) normalInverse
      (fun a b => value (pderiv a (pderiv b p))) (fun a b => value (pderiv a (pderiv b f)))
      (fun a b c => value (pderiv a (pderiv b (pderiv c f)))) 1 =
    4 * (weightedNormalSource / (2 * jet 1 Fnum)) := by
  have e0 := derivative_jet 0 p _ p_line
  have e1 := derivative_jet 1 p _ p_line
  have e2 := derivative_jet 2 p _ p_line
  have f2 := derivative_jet 2 f _ f_line
  have f3 := derivative_jet 3 f _ f_line
  change value p = _ at e0
  change value (pderiv 1 p) = _ at e1
  change value (pderiv 1 (pderiv 1 p)) = _ at e2
  change value (pderiv 1 (pderiv 1 f)) = _ at f2
  change value (pderiv 1 (pderiv 1 (pderiv 1 f))) = _ at f3
  rw [vertexCoefficient,e0,e1,e2,f2,f3]
  simp only [normalInverse, weightedNormalSource,SplitHigherResidue.normalSourceTwo]
  field_simp [weighted_normal_ne_zero]
  ring

theorem vertex_eq : vertex = (4 : F) • spatialForm F := by
  unfold vertex poleThreeVertex
  simp only [aeval_X]
  rw [vertexCoefficient_eq]
  change _ • CycleQ2WeightedHorizontal.chartForm F sexticWeight homogeneousCoords 0 [2,3,4] =
    _ • _
  rw [CycleQ2FirstSpatialVertex.free_volume _ rfl, oriented_volume, spatialForm, ← smul_assoc]
  congr 1

theorem spatial_closed : deRhamDiff F E 3 (spatialForm F) = 0 := by
  have h : deRhamDiff F E 3 vertex = 0 :=
    CycleQ2TriplePoleVertex.poleThreeVertex_closed _ _ _ _ _ 1 0 (by decide) (by simp [value,homogeneousCoords]) equation_vanishes inverse_gradient
  rw [vertex_eq,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end CycleQ2ProtectedPencilVertex
#print axioms CycleQ2ProtectedPencilVertex.vertex_eq
#print axioms CycleQ2ProtectedPencilVertex.spatial_closed
