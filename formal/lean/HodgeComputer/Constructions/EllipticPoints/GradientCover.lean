import HodgeComputer.Constructions.EllipticPoints.Fourfold
import HodgeComputer.Constructions.EllipticPoints.Gradient
import HodgeComputer.Constructions.EllipticPoints.FrameChange

/-!
# Finite affine cover for the residue

The charts are D₊(xᵢ ∂ⱼF). Both indices are allowed to range over all six
coordinates, so the original chart at (a,v) is one of the vertices.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeComputer.CechDeRham

def partialF (k : Index) : Cone := q (MvPolynomial.pderiv k F)

theorem partialF_mem (k : Index) : partialF k ∈ grade 5 :=
  ⟨_,homogeneous.pderiv (i := k),rfl⟩

theorem exists_normal (x : X) : ∃ k, x ∈ patch (partialF k) := by
  by_contra! h
  have h' (k : Index) : q (MvPolynomial.pderiv k F) ∈ x.asHomogeneousIdeal.toIdeal :=
    not_not.mp (h k)
  have hx : x ∈ (⨆ i, standard.open_ i) := by rw [standard.covers]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  exact hi (gradient_prime _ h' i)

abbrev Slot := Fin 36

def slots : Slot ≃ Index × Index := (@finProdFinEquiv 6 6).symm
def frameIndex (u : Slot) : Index := (slots u).1
def normalIndex (u : Slot) : Index := (slots u).2
def selectedSlot : Slot := slots.symm (0,5)

theorem frame_selected : frameIndex selectedSlot = 0 := by simp [frameIndex,selectedSlot]
theorem normal_selected : normalIndex selectedSlot = 5 := by simp [normalIndex,selectedSlot]

def atlasOpen (u : Slot) : X.Opens := patch (c (frameIndex u)) ⊓ patch (partialF (normalIndex u))

theorem atlasOpen_affine (u : Slot) : IsAffineOpen (atlasOpen u) := by
  rw [atlasOpen, patch, patch, ← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen _ _ (SetLike.mul_mem_graded (c_mem _) (partialF_mem _))
    (by decide)

theorem atlasOpen_cover : ⨆ u, atlasOpen u = ⊤ := by
  apply top_le_iff.mp
  intro x _
  obtain ⟨k,hk⟩ := exists_normal x
  have hx : x ∈ (⨆ i, standard.open_ i) := by rw [standard.covers]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  refine Opens.mem_iSup.mpr ⟨slots.symm (i,k),?_⟩
  simp only [atlasOpen, frameIndex, normalIndex, Equiv.apply_symm_apply]
  exact ⟨hi,hk⟩

def atlas : FinAffineCover X where
  m := 36
  open_ := atlasOpen
  isAffine := atlasOpen_affine
  covers := atlasOpen_cover

theorem frame_le {V : X.Opens} {u : Slot} (h : V ≤ atlas.open_ u) :
    V ≤ patch (c (frameIndex u)) := h.trans inf_le_left

theorem normal_le {V : X.Opens} {u : Slot} (h : V ≤ atlas.open_ u) :
    V ≤ patch (partialF (normalIndex u)) := h.trans inf_le_right

end EllipticPoints.Projective
