import Proposal.GeometricWeightedCechEdges
import Proposal.GeometricWeightedVertexOrientation

/-! Changing the coefficient ring of the homogeneous residue representative.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedRelativeResidue
open KaehlerDifferential HodgeComputer.CechDeRham CycleQ2WeightedHorizontal
  CycleQ2WeightedCechEdges CycleQ2WeightedEdgeOrientation CycleQ2WeightedVertexOrientation
  MvPolynomial
namespace OverRing
variable (k L : Type) [CommRing k] [CommRing L] [Algebra k L]
variable {A : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

def relative (n : ℕ) : deRhamModule k A n →ₗ[A] deRhamModule L A n :=
  exteriorPower.map n (KaehlerDifferential.map k L A A)

theorem relative_chart {I : Type} (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    relative k L _ (chartForm k w x i l) = chartForm L w x i l := by
  let f := KaehlerDifferential.map k L A A
  let φ := ExteriorAlgebra.map f
  have hι (a : A) : φ (ExteriorAlgebra.ι A (D k A a)) = ExteriorAlgebra.ι A (D L A a) := by
    simp [φ,f,KaehlerDifferential.map_D]
  have hw (t : List I) : φ (wedge (A := A) (fun j => D k A (x j)) t) =
      wedge (A := A) (fun j => D L A (x j)) t := by
    induction t with
    | nil => simp [wedge]
    | cons j t h => rw [wedge,map_mul,hι,h,wedge]
  have hh (t : List I) : φ (horizontal (fun j => (w j : A) * x j) (fun j => D k A (x j)) t) =
      horizontal (fun j => (w j : A) * x j) (fun j => D L A (x j)) t := by
    induction t with
    | nil => simp [horizontal]
    | cons j t h => simp only [horizontal,map_sub,map_smul,map_mul,hw,hι,h]
  apply Subtype.ext
  exact (exteriorPower.coe_map f _).trans (hh (i :: l))

theorem relative_edge (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    relative k L 2 (CycleQ2WeightedCechEdges.OverRing.edgeForm k w x u p i j) = CycleQ2WeightedCechEdges.OverRing.edgeForm L w x u p i j := by
  rw [CycleQ2WeightedCechEdges.OverRing.edgeForm,CycleQ2WeightedCechEdges.OverRing.edgeForm,map_smul]
  congr 1
  change (relative k L 2).toAddMonoidHom (edge _ i j) = _
  rw [map_edge]
  congr 1
  funext a b c
  exact relative_chart k L w x a [b,c]

end OverRing

variable (k L : Type) [Field k] [Field L] [Algebra k L]
variable {A : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

def relative (n : ℕ) : deRhamModule k A n →ₗ[A] deRhamModule L A n :=
  exteriorPower.map n (KaehlerDifferential.map k L A A)

theorem relative_chart {I : Type} (w : I → ℕ) (x : I → A) (i : I) (l : List I) :
    relative k L _ (chartForm k w x i l) = chartForm L w x i l :=
  OverRing.relative_chart k L w x i l

theorem relative_edge (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    relative k L 2 (edgeForm k w x u p i j) = edgeForm L w x u p i j :=
  OverRing.relative_edge k L w x u p i j

section Family
variable {R B : Type} [CommRing R] [CommRing B]
  [Algebra k B] [Algebra L B] [IsScalarTower k L B]

omit [Algebra L A] [IsScalarTower k L A] [Algebra k L] [IsScalarTower k L B] in
/-- A parameter-dependent coefficient polynomial commutes with evaluation on a fiber. -/
theorem fiber_eval (φ : R →+* A) (e : R →+* L) (g : A →ₐ[k] B)
    (hg : g.toRingHom.comp φ = (algebraMap L B).comp e) (x : Fin 5 → A)
    (p : MvPolynomial (Fin 5) R) :
    g (eval₂Hom φ x p) = aeval (g ∘ x) (MvPolynomial.map e p) := by
  change g.toRingHom (eval₂Hom φ x p) = _
  rw [map_eval₂Hom,aeval_def,eval₂_map,hg]
  rfl

/-- The vertex representative over the parameter ring, before evaluating the coefficients of the sextic. -/
def familyVertex (φ : R →+* A) (w : Fin 5 → ℕ) (x : Fin 5 → A)
    (f p : MvPolynomial (Fin 5) R) (i : Fin 5) (u : A) : deRhamModule k A 3 :=
  (u^2 * eval₂Hom φ x (pderiv i p) - eval₂Hom φ x p * u^3 * eval₂Hom φ x (pderiv i (pderiv i f))) •
    signed (vertexOdd i) (chartForm k w x (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3])

omit [Algebra L A] [IsScalarTower k L A] in
theorem family_vertex_fiber (φ : R →+* A) (e : R →+* L) (g : A →ₐ[k] B)
    (hg : g.toRingHom.comp φ = (algebraMap L B).comp e) (w : Fin 5 → ℕ) (x : Fin 5 → A)
    (f p : MvPolynomial (Fin 5) R) (i : Fin 5) (u : A) :
    relative k L 3 (deRhamMap g 3 (familyVertex k φ w x f p i u)) =
      vertexForm L w (g ∘ x) (MvPolynomial.map e f) (MvPolynomial.map e p) i (g u) := by
  unfold familyVertex vertexForm CycleQ2DoublePoleWeights.vertex
  rw [deRhamMap_smul,map_smul]
  simp only [map_sub,map_mul,map_pow,pderiv_map,fiber_eval k L φ e g hg]
  congr 1
  have h := (congrArg (relative k L 3)
    (chartForm_map k g w x (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3])).trans
    (relative_chart k L w (g ∘ x) (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3])
  cases vertexOdd i
  · exact h
  · exact ((congrArg (relative k L 3) (map_neg _ _)).trans (map_neg _ _)).trans (congrArg Neg.neg h)

omit [Algebra L A] [IsScalarTower k L A] in
theorem family_edge_fiber (φ : R →+* A) (e : R →+* L) (g : A →ₐ[k] B)
    (hg : g.toRingHom.comp φ = (algebraMap L B).comp e) (w : Fin 5 → ℕ) (x u : Fin 5 → A)
    (p : MvPolynomial (Fin 5) R) (i j : Fin 5) :
    relative k L 2 (deRhamMap g 2 (edgeForm k w x u (eval₂Hom φ x p) i j)) =
      edgeForm L w (g ∘ x) (g ∘ u) (aeval (g ∘ x) (MvPolynomial.map e p)) i j := by
  rw [edgeForm_map,relative_edge,fiber_eval k L φ e g hg]

end Family
end CycleQ2MarkedRelativeResidue

#print axioms CycleQ2MarkedRelativeResidue.family_vertex_fiber
#print axioms CycleQ2MarkedRelativeResidue.family_edge_fiber
