import Proposal.GeometricMarkedUpperFamily
import Proposal.GeometricHodgeEuler

/-! The coefficient-relative edge on a normalized gradient chart of the universal sextic. -/

noncomputable section
namespace CycleQ2RelativeColumn
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2MarkedColumnSpread (upperNumerator upperEdgeSection)
open CycleQ2MarkedResidueSpread (value evaluate)
open CycleQ2MarkedRelativeResidue (relative)

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (φ : CoeffRing →+* R)
  (x : Fin 5 → B)

def numerator (n : Fin 33) := MvPolynomial.map φ (upperNumerator n)

def inverseNormal (i : Fin 5) :=
  Ring.inverse (aeval x (MvPolynomial.map φ (pderiv i universalF)))

def chartEdge (n : Fin 33) (i j : Fin 5) : deRhamModule R B 2 :=
  CycleQ2WeightedCechEdges.OverRing.edgeForm R geometricWeight x (inverseNormal φ x)
    (aeval x (numerator φ n)) i j

/-- All 33 edges satisfy the Čech equation over the coefficient ring, with
relative differentials, on every triple of invertible normals of the hypersurface. -/
theorem chart_triangle (n : Fin 33) (i j k : Fin 5)
    (hf : aeval x (MvPolynomial.map φ universalF) = 0)
    (hi : IsUnit (aeval x (MvPolynomial.map φ (pderiv i universalF))))
    (hj : IsUnit (aeval x (MvPolynomial.map φ (pderiv j universalF))))
    (hk : IsUnit (aeval x (MvPolynomial.map φ (pderiv k universalF)))) :
    chartEdge φ x n j k - chartEdge φ x n i k + chartEdge φ x n i j = 0 := by
  have hu (l : Fin 5) (h : IsUnit (aeval x (MvPolynomial.map φ (pderiv l universalF)))) :
      inverseNormal φ x l * aeval x (pderiv l (MvPolynomial.map φ universalF)) = 1 := by
    rw [pderiv_map]
    exact Ring.inverse_mul_cancel _ h
  simpa only [chartEdge, aeval_X] using CycleQ2WeightedCechEdges.OverRing.coboundary R
    geometricWeight (aeval x) _ (numerator φ n) (CycleQ2HodgeEuler.family_homogeneous φ) hf
    (inverseNormal φ x) i j k (hu i hi) (hu j hj) (hu k hk)

section BaseChange
variable {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
  [IsScalarTower R L S] (g : B →ₐ[R] S)

private theorem change_eval (p : MvPolynomial (Fin 5) CoeffRing) :
    g (aeval x (MvPolynomial.map φ p)) =
      aeval (g ∘ x) (MvPolynomial.map ((algebraMap R L).comp φ) p) := by
  change g.toRingHom (eval₂Hom _ x (MvPolynomial.map φ p)) = _
  rw [map_eval₂Hom, aeval_def, eval₂_map]
  change eval₂ (g.toRingHom.comp (algebraMap R B)) (g ∘ x) (MvPolynomial.map φ p) = _
  rw [eval₂_map]
  apply congrArg (fun h : CoeffRing →+* S => eval₂ h (g ∘ x) p)
  apply RingHom.ext
  intro c
  exact (g.commutes (φ c)).trans (IsScalarTower.algebraMap_apply R L S (φ c))

/-- Pullback followed by change of coefficients sends the relative edge to
the relative edge of the base-changed hypersurface. Only the two normals
in this particular edge must be invertible. -/
theorem change_base (n : Fin 33) (i j : Fin 5)
    (hi : IsUnit (aeval x (MvPolynomial.map φ (pderiv i universalF))))
    (hj : IsUnit (aeval x (MvPolynomial.map φ (pderiv j universalF)))) :
    CycleQ2MarkedRelativeResidue.OverRing.relative R L 2 (deRhamMap g 2 (chartEdge φ x n i j)) =
      chartEdge ((algebraMap R L).comp φ) (g ∘ x) n i j := by
  let e := (algebraMap R L).comp φ
  have inv (l : Fin 5) (h : IsUnit (aeval x (MvPolynomial.map φ (pderiv l universalF)))) :
      g (inverseNormal φ x l) = inverseNormal e (g ∘ x) l := by
    have eq := change_eval (L := L) φ x g (pderiv l universalF)
    have hu := congrArg g (Ring.inverse_mul_cancel _ h)
    rw [map_mul, eq, map_one] at hu
    exact left_inv_eq_right_inv hu (Ring.mul_inverse_cancel _ (eq ▸ h.map g))
  rw [chartEdge, CycleQ2WeightedCechEdges.OverRing.edgeForm_map,
    CycleQ2MarkedRelativeResidue.OverRing.relative_edge]
  simp only [chartEdge, numerator, change_eval (L := L) φ x g, CycleQ2WeightedCechEdges.OverRing.edgeForm,
    Function.comp_apply, inv i hi, inv j hj, e]

end BaseChange

section Fiber
variable {L S : Type} [Field L] [CommRing S] [Algebra ℂ L] [Algebra L S] [Algebra ℂ S]
  [IsScalarTower ℂ L S] (e : CoeffRing →ₐ[ℂ] L) (y : Fin 5 → S)
  (hf : value ℂ e y universalF = 0) (i j : Fin 5)
  (hi : IsUnit (value ℂ e y (pderiv i universalF))) (hj : IsUnit (value ℂ e y (pderiv j universalF)))

/-- Evaluation of the original integral lift agrees with the coefficient-relative
edge, including the map to differentials relative to the residue field. -/
theorem chart_on_fiber (n : Fin 33) :
    relative ℂ L 2 (deRhamMap (evaluate ℂ universalF i j e y hf hi hj) 2 (upperEdgeSection n i j)) =
      chartEdge e.toRingHom y n i j := by
  rw [CycleQ2MarkedColumnSpread.upper_edge_on_fiber]
  have ev (p : MvPolynomial (Fin 5) CoeffRing) :
      value ℂ e y p = aeval y (MvPolynomial.map e.toRingHom p) := by
    rw [aeval_def, eval₂_map]
    rfl
  simp only [ev, chartEdge, numerator]
  rfl

end Fiber
end CycleQ2RelativeColumn

#print axioms CycleQ2RelativeColumn.chart_triangle
#print axioms CycleQ2RelativeColumn.chart_on_fiber
#print axioms CycleQ2RelativeColumn.change_base
