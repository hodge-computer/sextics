import Proposal.OrderedTwoOpenCech

/-!
# The signed cokernel computes the full ordered two-open first row

The map retains the original edge (1,0), the original restriction maps,
and the coefficient ring. Its eventual geometric application must identify
the actual coefficient sheaf and affine base-change maps separately.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderedTwoOpenCech

open AlgebraicGeometry HodgeComputer.CechDeRham

universe u v
variable {R : Type u} [CommRing R] {X : Scheme.{v}}
    (F : SectionData R X) (U : Fin 2 → X.Opens) (p : ℕ)

private theorem pair_cover (i j : Fin 2) (hne : i ≠ j)
    (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : W ≤ U 0 ⊓ U 1 := by
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact le_inf hi hj
  · exact le_inf hj hi
  · exact (hne rfl).elim

private def fromOverlapValue (z : F.obj (U 0 ⊓ U 1) p)
    (α : Fin 2 → Fin 2) : F.obj (opensInter U α) p :=
  if h : α 0 = α 1 then 0 else
    (if α 0 = 1 then (1 : ℤ) else -1) •
      F.res (pair_cover U (α 0) (α 1) h (opensInter U α)
        (opensInter_le U α 0) (opensInter_le U α 1)) p z

/-- Extension from one overlap value to every ordered pair, with diagonal
zero and the original antisymmetry. -/
def fromOverlap : F.obj (U 0 ⊓ U 1) p →ₗ[R] F.cochains U p 1 where
  toFun := fromOverlapValue F U p
  map_add' a b := by
    funext α
    change fromOverlapValue F U p (a+b) α =
      fromOverlapValue F U p a α + fromOverlapValue F U p b α
    unfold fromOverlapValue
    split_ifs <;> simp only [map_add, smul_add, add_zero]
  map_smul' a b := by
    funext α
    change fromOverlapValue F U p (a • b) α = a • fromOverlapValue F U p b α
    unfold fromOverlapValue
    split_ifs
    · exact (smul_zero a).symm
    · simp only [one_zsmul, map_smul]
    · simp only [neg_one_zsmul, map_smul, smul_neg]

theorem fromOverlap_apply (z : F.obj (U 0 ⊓ U 1) p) (α : Fin 2 → Fin 2) :
    fromOverlap F U p z α = if h : α 0 = α 1 then 0 else
      (if α 0 = 1 then (1 : ℤ) else -1) •
        F.res (pair_cover U (α 0) (α 1) h (opensInter U α)
          (opensInter_le U α 0) (opensInter_le U α 1)) p z := rfl

@[simp] theorem evaluate_fromOverlap (z : F.obj (U 0 ⊓ U 1) p) :
    evaluate F U p (fromOverlap F U p z) = z := by
  change F.res _ p (fromOverlap F U p z ![1,0]) = z
  rw [fromOverlap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : Fin 2) ≠ 0 from by decide,
    ↓reduceDIte, ↓reduceIte, one_zsmul]
  rw [F.comp]
  exact F.identity _ _ _

private theorem fromOverlap_diagonal (z : F.obj (U 0 ⊓ U 1) p)
    (i : Fin 2) (W : X.Opens) (hi : W ≤ U i) :
    edge F U p (fromOverlap F U p z) i i W hi hi = 0 := by
  unfold edge
  rw [fromOverlap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceDIte, map_zero]

private theorem fromOverlap_forward (z : F.obj (U 0 ⊓ U 1) p)
    (W : X.Opens) (h0 : W ≤ U 0) (h1 : W ≤ U 1) :
    edge F U p (fromOverlap F U p z) 1 0 W h1 h0 =
      F.res (le_inf h0 h1) p z := by
  unfold edge
  rw [fromOverlap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : Fin 2) ≠ 0 from by decide, ↓reduceDIte, ↓reduceIte, one_zsmul]
  exact F.comp _ _ _ _

private theorem fromOverlap_reverse (z : F.obj (U 0 ⊓ U 1) p)
    (W : X.Opens) (h0 : W ≤ U 0) (h1 : W ≤ U 1) :
    edge F U p (fromOverlap F U p z) 0 1 W h0 h1 =
      -F.res (le_inf h0 h1) p z := by
  unfold edge
  rw [fromOverlap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin 2) ≠ 1 from by decide, ↓reduceDIte, ↓reduceIte, neg_one_zsmul]
  rw [map_neg, F.comp]

private theorem differential_on_tuple (c : F.cochains U p 1) (a b d : Fin 2) :
    F.faceDiff U p 1 c ![a,b,d] =
      edge F U p c b d (opensInter U ![a,b,d])
        (opensInter_le U ![a,b,d] 1) (opensInter_le U ![a,b,d] 2) -
      edge F U p c a d (opensInter U ![a,b,d])
        (opensInter_le U ![a,b,d] 0) (opensInter_le U ![a,b,d] 2) +
      edge F U p c a b (opensInter U ![a,b,d])
        (opensInter_le U ![a,b,d] 0) (opensInter_le U ![a,b,d] 1) := by
  let α : Fin 3 → Fin 2 := ![a,b,d]
  change (∑ j : Fin 3, (-1 : ℤ)^j.val •
    F.res (opensInter_le_face U α j) p (c (α ∘ j.succAbove))) = _
  rw [Fin.sum_univ_three]
  have face (j : Fin 3) (s t : Fin 2) (he : α ∘ j.succAbove = ![s,t])
      (hs : opensInter U α ≤ U s) (ht : opensInter U α ≤ U t) :
      F.res (opensInter_le_face U α j) p (c (α ∘ j.succAbove)) =
        edge F U p c s t (opensInter U α) hs ht :=
    F.res_congr U c he _ _
  rw [face 0 b d (by funext i; fin_cases i <;> rfl)
      (opensInter_le U α 1) (opensInter_le U α 2),
    face 1 a d (by funext i; fin_cases i <;> rfl)
      (opensInter_le U α 0) (opensInter_le U α 2),
    face 2 a b (by funext i; fin_cases i <;> rfl)
      (opensInter_le U α 0) (opensInter_le U α 1)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    neg_one_sq, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
  rfl

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fromOverlap_edge_cocycle (z : F.obj (U 0 ⊓ U 1) p)
    (i j k : Fin 2) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    edge F U p (fromOverlap F U p z) j k W hj hk -
      edge F U p (fromOverlap F U p z) i k W hi hk +
      edge F U p (fromOverlap F U p z) i j W hi hj = 0 := by
  rcases fin_two i with rfl | rfl <;>
    rcases fin_two j with rfl | rfl <;>
    rcases fin_two k with rfl | rfl <;>
    simp only [fromOverlap_diagonal, fromOverlap_forward, fromOverlap_reverse,
      sub_self, add_zero, sub_zero, zero_sub, neg_neg,
      add_neg_cancel, neg_add_cancel]

theorem fromOverlap_closed (z : F.obj (U 0 ⊓ U 1) p) :
    F.faceDiff U p 1 (fromOverlap F U p z) = 0 := by
  funext α
  change F.faceDiff U p 1 (fromOverlap F U p z) α = 0
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c : Fin 2, α = ![a,b,c] := by
    refine ⟨α 0,α 1,α 2,?_⟩
    funext i
    fin_cases i <;> rfl
  rw [differential_on_tuple]
  exact fromOverlap_edge_cocycle F U p z a b c (opensInter U ![a,b,c])
    (opensInter_le U ![a,b,c] 0) (opensInter_le U ![a,b,c] 1)
    (opensInter_le U ![a,b,c] 2)

end CycleQ2OrderedTwoOpenCech

#print axioms CycleQ2OrderedTwoOpenCech.fromOverlap_closed
