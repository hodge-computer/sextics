import HodgeComputer.Constructions.EllipticPoints.AmbientResidue
import HodgeComputer.Constructions.EllipticPoints.AlgebraicCriterion

/-!
# Identify the Čech class by extraction of logarithmic coefficients

The two polynomial numerators come from the ambient total coboundary
calculated in ambient_reduction. Here their residues are computed in the
actual sections of X. The normal used for contraction is arbitrary.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry HodgeComputer.CechDeRham Interior Cech MvPolynomial

variable {V : X.Opens} {i : Index} {s t : Slot}

theorem contracted_vertex (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s)
    (D : Derivation ℂ P P) (a : Sec base V) (ha : aeval (frame h) (D F) * a = 1) :
    (residueData.vertex s V hs).val =
      inverseNormal i (normal_le hs)^3 •
        logRes (aeval (frame h)) D a (reducedNum (normalIndex s)) := by
  change (localVertex (frame_le hs) hs).val = _
  rw [vertex_frame _ h, localVertex]
  have hx := frame_equation h
  have hf := (eval_F _).trans hx
  have hn := inverse_normal h (normal_le hs)
  rw [logRes_independent (D' := pderiv (normalIndex s)) hf ha hn
    ⟨_,_,reduced_log _⟩, reduced_residue hx hn]

theorem contracted_edge (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s)
    (ht : V ≤ atlas.open_ t) (D : Derivation ℂ P P) (a : Sec base V)
    (ha : aeval (frame h) (D F) * a = 1) :
    (residueData.edge s t V hs ht).val =
      (inverseNormal i (normal_le hs) * inverseNormal i (normal_le ht)) •
        logRes (aeval (frame h)) D a (overlapNum (normalIndex s) (normalIndex t)) := by
  change (localEdge (frame_le hs) hs ht).val = _
  rw [edge_frame _ h, localEdge]
  have hx := frame_equation h
  have hf := (eval_F _).trans hx
  have hn := inverse_normal h (normal_le hs)
  rw [logRes_independent (D' := pderiv (normalIndex s)) hf ha hn
    ⟨_,_,overlap_log _ _⟩, overlap_residue hx hn]

/-- The Poincaré coefficients obtained from the two ambient numerators
on every member of the gradient atlas and on every double overlap. -/
structure Extracted (R : ResidueSections base atlas) : Prop where
  onVertex (s : Slot) (V : X.Opens) (h : V ≤ atlas.open_ s) :
    (R.vertex s V h).val =
      let a := inverseNormal (frameIndex s) (normal_le h)
      a^3 • logRes (aeval (frame (frame_le h))) (pderiv (normalIndex s)) a
        (reducedNum (normalIndex s))
  onEdge (s t : Slot) (V : X.Opens) (h : V ≤ atlas.open_ s) (g : V ≤ atlas.open_ t) :
    (R.edge s t V h g).val =
      let a := inverseNormal (frameIndex s) (normal_le h)
      let b := inverseNormal (frameIndex s) (normal_le g)
      (a*b) • logRes (aeval (frame (frame_le h))) (pderiv (normalIndex s)) a
        (overlapNum (normalIndex s) (normalIndex t))

theorem extracted : Extracted residueData where
  onVertex s _ h := contracted_vertex (frame_le h) h (pderiv (normalIndex s)) _
    (inverse_normal _ _)
  onEdge s _ _ h g := contracted_edge (frame_le h) h g (pderiv (normalIndex s)) _
    (inverse_normal _ _)

theorem extracted_unique {R : ResidueSections base atlas} (h : Extracted R) :
    R = residueData := by
  have hv : R.vertex = residueData.vertex := by
    funext s V hs
    exact Subtype.ext ((h.onVertex s V hs).trans (extracted.onVertex s V hs).symm)
  have he : R.edge = residueData.edge := by
    funext s t V hs ht
    exact Subtype.ext ((h.onEdge s t V hs ht).trans (extracted.onEdge s t V hs ht).symm)
  cases R
  unfold residueData at *
  cases hv
  cases he
  rfl

theorem unique_poincare_residue : ∃! R : ResidueSections base atlas, Extracted R :=
  ⟨residueData,extracted,fun _ => extracted_unique⟩

theorem poincare_criterion {R : ResidueSections base atlas} (h : Extracted R) :
    Solvable ↔ DivisorSupport (R.cohomologyClass covered) := by
  rw [extracted_unique h]
  exact algebraic_criterion

end EllipticPoints.Projective
