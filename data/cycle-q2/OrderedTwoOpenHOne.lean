import Proposal.OrderedTwoOpenCokernel

/-!
# First ordered Čech cohomology is the actual signed two-chart cokernel

The equivalence is linear over the given coefficient ring and computes
the class of every original cocycle by its (1,0) overlap value.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderedTwoOpenCech

open AlgebraicGeometry HodgeComputer.CechDeRham

universe u v
variable {R : Type u} [CommRing R] {X : Scheme.{v}}
    (F : SectionData R X) (U : Fin 2 → X.Opens) (p : ℕ)

def vertex (c : F.cochains U p 0) (i : Fin 2) : F.obj (U i) p :=
  F.res (le_iInf fun _ : Fin 1 => le_refl (U i)) p (c (fun _ => i))

def signedBoundary : F.obj (U 0) p × F.obj (U 1) p →ₗ[R] F.obj (U 0 ⊓ U 1) p :=
  CycleQ2TwoChartCokernelBaseChange.boundary
    (F.res inf_le_left p) (F.res inf_le_right p)

/-- Evaluation retains precisely the difference r₀(a) - r₁(b). -/
theorem evaluate_differential (c : F.cochains U p 0) :
    evaluate F U p (F.faceDiff U p 0 c) =
      signedBoundary F U p (vertex F U p c 0, vertex F U p c 1) := by
  let α : Fin 2 → Fin 2 := ![1,0]
  let W := U 0 ⊓ U 1
  have hW : W ≤ opensInter U α := by
    apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_right
    · exact inf_le_left
  change F.res hW p
    (∑ i : Fin 2, (-1 : ℤ)^i.val •
      F.res (opensInter_le_face U α i) p (c (α ∘ i.succAbove))) = _
  rw [map_sum, Fin.sum_univ_two]
  have face (i j : Fin 2) (he : α ∘ i.succAbove = fun _ : Fin 1 => j)
      (hj : W ≤ U j) :
      F.res hW p (F.res (opensInter_le_face U α i) p (c (α ∘ i.succAbove))) =
        F.res hj p (vertex F U p c j) := by
    calc
      _ = F.res (hW.trans (opensInter_le_face U α i)) p
          (c (α ∘ i.succAbove)) := F.comp _ _ _ _
      _ = F.res (hj.trans (le_iInf fun _ : Fin 1 => le_refl (U j))) p
          (c (fun _ => j)) := F.res_congr U c he _ _
      _ = _ := (F.comp hj (le_iInf fun _ : Fin 1 => le_refl (U j)) p _).symm
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, map_neg]
  rw [face 0 0 (by funext i; fin_cases i; rfl) inf_le_left,
    face 1 1 (by funext i; fin_cases i; rfl) inf_le_right]
  rfl

private def vertexTuple (a : F.obj (U 0) p × F.obj (U 1) p) :
    (i : Fin 2) → F.obj (U i) p :=
  Fin.cons a.1 (Fin.cons a.2 (fun i => Fin.elim0 i))

def fromVertices (a : F.obj (U 0) p × F.obj (U 1) p) : F.cochains U p 0 :=
  fun α => F.res (opensInter_le U α 0) p (vertexTuple F U p a (α 0))

@[simp] theorem vertex_fromVertices_zero (a : F.obj (U 0) p × F.obj (U 1) p) :
    vertex F U p (fromVertices F U p a) 0 = a.1 := by
  exact (F.comp (le_iInf fun _ : Fin 1 => le_refl (U 0))
    (opensInter_le U (fun _ : Fin 1 => (0 : Fin 2)) 0) p a.1).trans
      (F.identity _ _ _)

@[simp] theorem vertex_fromVertices_one (a : F.obj (U 0) p × F.obj (U 1) p) :
    vertex F U p (fromVertices F U p a) 1 = a.2 := by
  exact (F.comp (le_iInf fun _ : Fin 1 => le_refl (U 1))
    (opensInter_le U (fun _ : Fin 1 => (1 : Fin 2)) 0) p a.2).trans
      (F.identity _ _ _)

def cyclesToOverlap : (row F U p).cycles 1 →ₗ[R] F.obj (U 0 ⊓ U 1) p :=
  (evaluate F U p).comp ((row F U p).cycles 1).subtype

theorem cyclesToOverlap_bijective : Function.Bijective (cyclesToOverlap F U p) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply cocycle_eq_zero F U p
    · have hx : F.faceDiff U p 1 x.val = 0 := x.property
      have hy : F.faceDiff U p 1 y.val = 0 := y.property
      exact ((F.faceDiff U p 1).map_sub x.val y.val).trans
        (by rw [hx, hy, sub_self])
    · exact ((evaluate F U p).map_sub x.val y.val).trans (sub_eq_zero.mpr he)
  · intro z
    exact ⟨⟨fromOverlap F U p z, fromOverlap_closed F U p z⟩,
      evaluate_fromOverlap F U p z⟩

def cyclesEquiv : (row F U p).cycles 1 ≃ₗ[R] F.obj (U 0 ⊓ U 1) p :=
  LinearEquiv.ofBijective (cyclesToOverlap F U p) (cyclesToOverlap_bijective F U p)

@[simp] theorem cyclesEquiv_apply (c : (row F U p).cycles 1) :
    cyclesEquiv F U p c = evaluate F U p c.val := rfl

theorem boundaries_map :
    ((row F U p).boundariesInCycles 1).map (cyclesEquiv F U p).toLinearMap =
      LinearMap.range (signedBoundary F U p) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Submodule.mem_map.mp hz
    have hb : c.val ∈ (row F U p).boundaries 1 := hc
    obtain ⟨b,hb⟩ := ((row F U p).mem_boundaries_succ_iff 0 c.val).mp hb
    refine ⟨(vertex F U p b 0, vertex F U p b 1), ?_⟩
    change signedBoundary F U p (vertex F U p b 0, vertex F U p b 1) =
      evaluate F U p c.val
    rw [← hb]
    exact (evaluate_differential F U p b).symm
  · intro z hz
    obtain ⟨a,rfl⟩ := hz
    let b := fromVertices F U p a
    let c : (row F U p).cycles 1 :=
      ⟨F.faceDiff U p 0 b, LinearMap.congr_fun (F.faceDiff_comp_faceDiff U p 0) b⟩
    refine Submodule.mem_map.mpr ⟨c, ?_, ?_⟩
    · change c.val ∈ (row F U p).boundaries 1
      exact ((row F U p).mem_boundaries_succ_iff 0 c.val).mpr ⟨b,rfl⟩
    · change evaluate F U p (F.faceDiff U p 0 (fromVertices F U p a)) =
        signedBoundary F U p a
      rw [evaluate_differential, vertex_fromVertices_zero, vertex_fromVertices_one]

/-- The actual full ordered row, including repeated tuples, computes the
signed two-chart cokernel over its original scalar ring. -/
def hOneEquiv :
    (row F U p).H 1 ≃ₗ[R]
      CycleQ2TwoChartCokernelBaseChange.Cokernel
        (F.res (show U 0 ⊓ U 1 ≤ U 0 from inf_le_left) p)
        (F.res (show U 0 ⊓ U 1 ≤ U 1 from inf_le_right) p) :=
  Submodule.Quotient.equiv ((row F U p).boundariesInCycles 1)
    (LinearMap.range (signedBoundary F U p))
    (cyclesEquiv F U p) (boundaries_map F U p)

@[simp] theorem hOneEquiv_mkH (c : F.cochains U p 1) (hc : F.faceDiff U p 1 c = 0) :
    hOneEquiv F U p ((row F U p).mkH 1 c hc) =
      (LinearMap.range (signedBoundary F U p)).mkQ (evaluate F U p c) := rfl

end CycleQ2OrderedTwoOpenCech

#print axioms CycleQ2OrderedTwoOpenCech.hOneEquiv
#print axioms CycleQ2OrderedTwoOpenCech.hOneEquiv_mkH
