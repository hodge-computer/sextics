import Proposal.PencilMarkedSurfaceTwist
import Proposal.GeometricLiteralNegativeTwistDescent

/-! Derived first cohomology of a sheaf whose three coordinate frames
are the standard weight-d frames on the marked projective surface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedSurfaceTwistDescent
open AlgebraicGeometry CategoryTheory Opposite CycleQ2GeometricSeedNormalIdeals
  CycleQ2CartierProjectiveCover CycleQ2GeometricCartierNormalLift CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2SurfaceSectionCoefficients CycleQ2PencilMarkedSurfaceTwist
  CycleQ2GeometricProjectiveHOne CycleQ2FiniteInjectiveCech CycleQ2FiniteCechHOne
  CycleQ2FiniteCechDescent CycleQ2LiteralNegativeTwistDescent
open CycleQ2GeometricSheafLocalIso (PatchIso AddSheaf)
local notation "sr" => CycleQ2GeometricSheafLocalIso.res
abbrev S := projectiveSurface 57 1
abbrev O := coordinateIntersection 57 1
abbrev U (i : Fin 3) := O {i}
abbrev sheaf := structureAdditiveSheaf S
local instance : HasExt.{1} (AddSheaf S) := HasExt.standard _
variable (F : AddSheaf S) (d : ℕ)
theorem within {s : Finset (Fin 3)} (i : Fin 3) (h : i ∈ s) : O s ≤ U i :=
  coordinateIntersection_mono 57 1 (Finset.singleton_subset_iff.mpr h)
theorem pair_eq (i j : Fin 3) : O {i,j} = U i ⊓ U j := by
  simp only [O,U,coordinateIntersection_singleton,coordinateIntersection_pair]

variable (e : ∀ i, PatchIso F sheaf (U i))
def value {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (x : F.obj.obj (op (O s))) : Cone s :=
  encode d i hi ((e i).app (O s) (within i hi) x)

private theorem value_sub {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (a b : F.obj.obj (op (O s))) :
    value F d e i hi (a-b) = value F d e i hi a - value F d e i hi b := by
  simp only [value,encode,map_sub,mul_sub]

private theorem value_res {s t : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) (h : s ⊆ t)
    (a : F.obj.obj (op (O s))) :
    CycleQ2PencilMarkedSurfaceTwist.res h (value F d e i hi a) =
    value F d e i (h hi) (sr F (coordinateIntersection_mono 57 1 h) a) := by
  unfold value encode
  rw [map_mul, CycleQ2GeometricSurfaceCoordinates.coordinateRestriction_base, ← sectionCoefficient_restrict]
  exact congrArg (fun z : Sections t => algebraMap _ (Cone t) ((CycleQ2GeometricSurfaceCoordinates.coordinateElement 57 1 i)^d) *
    sectionCoefficient 57 1 t ⟨i,h hi⟩ z) ((e i).naturality _ _ a)

private theorem value_injective {s : Finset (Fin 3)} (i : Fin 3) (hi : i ∈ s) :
    Function.Injective (value F d e i hi) := by
  intro a b h
  have u := (coordinateElement_isUnit 57 1 i hi).pow d
  unfold value encode at h
  rw [map_pow] at h
  apply (e i).app (O s) (within i hi) |>.injective
  apply (coordinateSections 57 1 s ⟨i,hi⟩).symm.injective
  apply HomogeneousLocalization.val_injective
  exact u.mul_left_cancel h

private theorem three_cases (P : Fin 3 → Fin 3 → Prop) (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2)
    (i j : Fin 3) (hij : i < j) : P i j := by
  have cases : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
  rcases cases i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

private theorem res_eq_injective {V W : S.Opens} (h : V = W) : Function.Injective (sr F h.le) := by
  subst W
  intro x y hxy
  simpa only [CycleQ2GeometricSheafLocalIso.res_self] using hxy

/-- Compatible local coordinates of degree d force H¹ to vanish. -/
theorem hOne (same : ∀ {s : Finset (Fin 3)} (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s)
      (x : F.obj.obj (op (O s))), value F d e i hi x = value F d e j hj x) :
    Subsingleton (F.H' 1 ⊤) := by
  have cov : ⨆ i, U i = ⊤ := by
    simpa only [U,O,coordinateIntersection_singleton] using coordinate_cover 57 1 one_ne_zero
  apply hOne_subsingleton_of_three_edges F U cov
  · intro i
    let h := coordinateIntersection_singleton 57 1 i
    exact affineFrameHOne_subsingleton (h ▸ coordinateOpenChart 57 1 i) F (overIsoOfPatchIso (e i))
  intro c hc
  let edge (i j : Fin 3) (s : Finset (Fin 3)) (hi : i ∈ s) (hj : j ∈ s) :=
    edgeValue F U c i j (O s) (within i hi) (within j hj)
  let pair (i j : Fin 3) := edge i j {i,j} (by simp) (by simp)
  let a (i j : Fin 3) : Sections {i,j} := (e i).app _ (within i (by simp)) (pair i j)
  have eq (i j : Fin 3) {s t : Finset (Fin 3)} (hi : i ∈ s) (hj : j ∈ s) (h : s ⊆ t) :
      sr F (coordinateIntersection_mono 57 1 h) (edge i j s hi hj) = edge i j t (h hi) (h hj) :=
    CycleQ2GeometricSheafLocalIso.res_comp F _ _ _
  have triple (i j : Fin 3) : CycleQ2PencilMarkedSurfaceTwist.res (Finset.subset_univ {i,j})
      (encode d i (by simp) (a i j)) =
      value F d e 0 (Finset.mem_univ _) (edge i j Finset.univ (by simp) (by simp)) := by
    exact (value_res F d e i (by simp : i ∈ ({i,j} : Finset _)) (Finset.subset_univ _) (pair i j)).trans
      ((congrArg (value F d e i (Finset.mem_univ _)) (eq i j (s:={i,j}) (t:=Finset.univ) (by simp) (by simp) (Finset.subset_univ _))).trans
        (same i 0 (Finset.mem_univ _) (Finset.mem_univ _) (edge i j Finset.univ (by simp) (by simp))))
  have closed := hc 0 1 2 (O Finset.univ) (within 0 (by simp)) (within 1 (by simp)) (within 2 (by simp))
  have z : CycleQ2PencilMarkedSurfaceTwist.res (t:=Finset.univ) (by decide) (encode d 0 (by decide) (a 0 1)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by decide) (encode d 0 (by decide) (a 0 2)) +
      CycleQ2PencilMarkedSurfaceTwist.res (by decide) (encode d 1 (by decide) (a 1 2)) = 0 := by
    rw [triple,triple,triple]
    change edge 0 2 Finset.univ (by simp) (by simp) = edge 0 1 Finset.univ (by simp) (by simp) + edge 1 2 Finset.univ (by simp) (by simp) at closed
    rw [closed]
    simp only [value,encode,map_add,mul_add]
    abel
  obtain ⟨a0,a1,a2,h01,h02,h12⟩ := projective_primitives d (a 0 1) (a 0 2) (a 1 2) z
  let scalar : (i : Fin 3) → Sections {i} :=
    Fin.cases a0 (fun j => Fin.cases a1 (fun k => Fin.cases a2 (fun x => Fin.elim0 x) k) j)
  let p : Zero F U := fun i => ((e i).app _ le_rfl).symm (scalar i)
  have val (i : Fin 3) : value F d e i (Finset.mem_singleton_self i) (p i) = encode d i (by simp) (scalar i) := by
    unfold value p
    rw [AddEquiv.apply_symm_apply]
  refine ⟨p,?_⟩
  intro i j hij
  have H : encode d i (by simp) (a i j) =
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d j (by simp) (scalar j)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d i (by simp) (scalar i)) := by
    let P (k l : Fin 3) := encode d k (by simp) (a k l) =
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d l (by simp) (scalar l)) -
      CycleQ2PencilMarkedSurfaceTwist.res (by simp) (encode d k (by simp) (scalar k))
    exact three_cases P h01 h02 h12 i j hij
  rw [← val,← val,value_res,value_res] at H
  have he : pair i j = sr F (within j (by simp)) (p j) - sr F (within i (by simp)) (p i) := by
    apply value_injective F d e i (by simp)
    rw [value_sub, same i j _ _ (sr F _ (p j))]
    exact H
  have h := pair_eq i j
  apply res_eq_injective F h
  simpa only [pair,edge,edgeValue,map_sub,CycleQ2GeometricSheafLocalIso.res_comp] using he.symm

end CycleQ2PencilMarkedSurfaceTwistDescent
#print axioms CycleQ2PencilMarkedSurfaceTwistDescent.hOne
