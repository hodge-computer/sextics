import HodgeComputer.Constructions.EllipticPoints.FrameSections
import HodgeComputer.Constructions.EllipticPoints.ResidueCech

/-!
# The global degree-four double-pole class

We construct the Čech–de Rham cocycle on the 36-open atlas of the
projective hypersurface itself. No extension of a class from the function
field, or existence of a global class with a prescribed restriction, is assumed.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham Cech

variable {V W : X.Opens} {i j : Index} {s t u : Slot}

def localVertex (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s) : deRhamSec base V 4 :=
  vertex (frame h) (normalIndex s) (inverseNormal i (normal_le hs))

def localEdge (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s) (ht : V ≤ atlas.open_ t) :
    deRhamSec base V 3 :=
  edge (frame h) (normalIndex s) (normalIndex t)
    (inverseNormal i (normal_le hs)) (inverseNormal i (normal_le ht))

theorem vertex_res (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s) (k : W ≤ V) :
    deRhamSecRes base k 4 (localVertex h hs) = localVertex (k.trans h) (k.trans hs) := by
  change deRhamMap (secRes base k) 4 _ = _
  rw [localVertex, vertex_map, frame_res, inverseNormal, section_res]
  rfl

theorem edge_res (h : V ≤ patch (c i)) (hs : V ≤ atlas.open_ s) (ht : V ≤ atlas.open_ t)
    (k : W ≤ V) :
    deRhamSecRes base k 3 (localEdge h hs ht) =
      localEdge (k.trans h) (k.trans hs) (k.trans ht) := by
  change deRhamMap (secRes base k) 3 _ = _
  rw [localEdge, edge_map, frame_res, inverseNormal, inverseNormal, section_res, section_res]
  rfl

theorem vertex_frame (h : V ≤ patch (c i)) (g : V ≤ patch (c j)) (hs : V ≤ atlas.open_ s) :
    localVertex h hs = localVertex g hs := by
  have e := inverse_normal h (normal_le hs)
  rw [localVertex, localVertex, frame_change h g]
  rw [frame_change h g] at e
  exact vertex_scale (frame_unit h g) (inverse_normal g (normal_le hs)) e

theorem edge_frame (h : V ≤ patch (c i)) (g : V ≤ patch (c j))
    (hs : V ≤ atlas.open_ s) (ht : V ≤ atlas.open_ t) :
    localEdge h hs ht = localEdge g hs ht := by
  have e := inverse_normal h (normal_le hs)
  have f := inverse_normal h (normal_le ht)
  rw [localEdge, localEdge, frame_change h g]
  rw [frame_change h g] at e f
  exact edge_scale (frame_unit h g) (inverse_normal g (normal_le hs)) e
    (inverse_normal g (normal_le ht)) f

theorem overlap (hs : V ≤ atlas.open_ s) (ht : V ≤ atlas.open_ t) :
    deRhamDiff ℂ (Sec base V) 3 (localEdge (frame_le hs) hs ht) =
      localVertex (frame_le hs) hs - localVertex (frame_le ht) ht := by
  rw [vertex_frame (frame_le ht) (frame_le hs) ht]
  exact edge_diff (frame_equation _) (inverse_normal _ _) (inverse_normal _ _)

theorem triple_overlap (hs : V ≤ atlas.open_ s) (ht : V ≤ atlas.open_ t)
    (hu : V ≤ atlas.open_ u) :
    localEdge (frame_le ht) ht hu - localEdge (frame_le hs) hs hu +
      localEdge (frame_le hs) hs ht = 0 := by
  rw [edge_frame (frame_le ht) (frame_le hs) ht hu]
  exact triangle (frame_equation _) (inverse_normal _ _) (inverse_normal _ _) (inverse_normal _ _)

/-- All compatibility conditions for the actual vertex and overlap sections. -/
def residueData : ResidueSections base atlas where
  vertex _ _ h := localVertex (frame_le h) h
  edge _ _ _ h g := localEdge (frame_le h) h g
  vertex_res _ _ _ h k := vertex_res (frame_le h) h k
  edge_res _ _ _ _ h g k := edge_res (frame_le h) h g k
  vertex_closed _ _ h := vertex_closed (frame_equation (frame_le h)) (frame_self _)
    (inverse_normal (frame_le h) (normal_le h))
  edge_diff _ _ _ := overlap
  triangle _ _ _ _ := triple_overlap

/-- The double-pole residue of a³d³ Ω/F² in the cover-independent
algebraic de Rham cohomology of the fourfold. -/
def residue : H_dR base covered 4 := residueData.cohomologyClass covered

end EllipticPoints.Projective
