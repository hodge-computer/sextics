import Proposal.GeometricRelativeColumnCharts
import Proposal.SegreCartierEquations

/-! Cartier pole faces for the first native residue column.
The differential of the divisor equation and the native two-form edge are taken over the sextic coefficients.
Prepared for fqlx with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2ColumnCartierFaces
open HodgeComputer.CechDeRham MvPolynomial KaehlerDifferential
  CycleQ2RelativeColumn CycleQ2SegreCech
open CycleQ2GenericSexticGradient (CoeffRing universalF)

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
variable (φ : CoeffRing →+* R) (x : Fin 5 → B)

def embedOne : Ω[B⁄R] →ₗ[B] deRhamModule R B 1 :=
  { toFun := fun a => ⟨ExteriorAlgebra.ι B a, by simp⟩
    map_add' := fun a b => Subtype.ext (map_add _ a b)
    map_smul' := fun c a => Subtype.ext (map_smul _ c a) }

/-- Wedge the differential of a local equation with the native ordered edge. -/
def numerator (g : B) (i j : Fin 5) :=
  deRhamWedge R B 1 2 (embedOne (D R B g)) (chartEdge φ x 0 i j)

/-- The regular term in the last frame of an ordered triple. -/
def face (u : Bˣ) (i j : Fin 5) :=
  deRhamWedge R B 1 2 (embedOne (unitDlog R u)) (chartEdge φ x 0 i j)

/-- In the convention gⱼ = u gₖ, the alternating sum of the three pole
numerators in frame k is gₖ times the stated logarithmic face. -/
theorem pole_boundary (g : B) (u : Bˣ) (i j k : Fin 5)
    (hf : aeval x (MvPolynomial.map φ universalF) = 0)
    (hi : IsUnit (aeval x (MvPolynomial.map φ (pderiv i universalF))))
    (hj : IsUnit (aeval x (MvPolynomial.map φ (pderiv j universalF))))
    (hk : IsUnit (aeval x (MvPolynomial.map φ (pderiv k universalF)))) :
    numerator φ x g j k - numerator φ x g i k +
      (↑u⁻¹ : B) • numerator φ x ((u : B) * g) i j =
      g • face φ x u i j := by
  have h := chart_triangle φ x 0 i j k hf hi hj hk
  have h' : chartEdge φ x 0 i k = chartEdge φ x 0 j k + chartEdge φ x 0 i j := by
    apply eq_of_sub_eq_zero
    rw [show chartEdge φ x 0 i k - (chartEdge φ x 0 j k + chartEdge φ x 0 i j) =
      -(chartEdge φ x 0 j k - chartEdge φ x 0 i k + chartEdge φ x 0 i j) by abel, h, neg_zero]
  have hd : (↑u⁻¹ : B) • D R B ((u : B) * g) = D R B g + g • unitDlog R u := by
    rw [Derivation.leibniz, smul_add, smul_smul, Units.inv_mul, one_smul, unitDlog, smul_comm g]
  have hw := congrArg (fun a : Ω[B⁄R] =>
    deRhamWedge R B 1 2 (embedOne a) (chartEdge φ x 0 i j)) hd
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply] at hw
  unfold numerator face
  rw [h', map_add, hw]
  abel

/-- The four-face equation of the relative native cup on a common overlap. -/
theorem closed (u v : Bˣ) (i j k : Fin 5)
    (hf : aeval x (MvPolynomial.map φ universalF) = 0)
    (hi : IsUnit (aeval x (MvPolynomial.map φ (pderiv i universalF))))
    (hj : IsUnit (aeval x (MvPolynomial.map φ (pderiv j universalF))))
    (hk : IsUnit (aeval x (MvPolynomial.map φ (pderiv k universalF)))) :
    face φ x v j k - face φ x v i k + face φ x (u*v) i j - face φ x u i j = 0 := by
  have h := chart_triangle φ x 0 i j k hf hi hj hk
  have h' : chartEdge φ x 0 i k = chartEdge φ x 0 j k + chartEdge φ x 0 i j := by
    apply eq_of_sub_eq_zero
    rw [show chartEdge φ x 0 i k - (chartEdge φ x 0 j k + chartEdge φ x 0 i j) =
      -(chartEdge φ x 0 j k - chartEdge φ x 0 i k + chartEdge φ x 0 i j) by abel, h, neg_zero]
  simp only [face, h', unitDlog_mul, map_add, LinearMap.add_apply]
  abel

section Change
variable {L S : Type} [CommRing L] [CommRing S] [Algebra R L] [Algebra L S] [Algebra R S]
  [IsScalarTower R L S] (f : B →ₐ[R] S)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

private theorem relative_wedge (a : deRhamModule R S 1) (b : deRhamModule R S 2) :
    relative R L 3 (deRhamWedge R S 1 2 a b) =
      deRhamWedge L S 1 2 (relative R L 1 a) (relative R L 2 b) := by
  apply Subtype.ext
  simp only [relative, exteriorPower.coe_map, deRhamWedge_coe, map_mul]

theorem face_map (u : Bˣ) (i j : Fin 5)
    (hi : IsUnit (aeval x (MvPolynomial.map φ (pderiv i universalF))))
    (hj : IsUnit (aeval x (MvPolynomial.map φ (pderiv j universalF)))) :
    relative R L 3 (deRhamMap f 3 (face φ x u i j)) =
      face ((algebraMap R L).comp φ) (f ∘ x) (Units.map f.toMonoidHom u) i j := by
  unfold face
  rw [deRhamMap_wedge f 1 2, relative_wedge, change_base φ x f 0 i j hi hj]
  congr 2
  apply Subtype.ext
  simp [embedOne, relative, unitDlog, exteriorPower.coe_map, Algebra.smul_def,
    deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]

end Change
end CycleQ2ColumnCartierFaces

#print axioms CycleQ2ColumnCartierFaces.pole_boundary
#print axioms CycleQ2ColumnCartierFaces.closed
#print axioms CycleQ2ColumnCartierFaces.face_map
