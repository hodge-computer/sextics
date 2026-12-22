import Proposal.SheetValue

/-! The product of the moving linear combinations of discriminants
clears the horizontal field over the generic base. We work over the
constants of the fiber derivation on the splitting field. -/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open K5Field

section
variable {L : Type*} [Field L]

private lemma kill_nat (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n)) = 0 := D.map_natCast n

private lemma kill_det (D : Derivation ℤ L L) (M : Matrix (Fin 4) (Fin 4) L)
    (h : ∀ i j, D (M i j) = 0) : D M.det = 0 := by
  rw [Matrix.det_apply,map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Units.smul_def,zsmul_eq_mul,D.leibniz,D.map_intCast,smul_zero,add_zero,Fin.prod_univ_four]
  simp only [D.leibniz,h,smul_zero,add_zero]

private lemma kill_jac (D : Derivation ℤ L L) (s q t a b u v : L)
    (hs : D s = 0) (hq : D q = 0) (ht : D t = 0) (ha : D a = 0)
    (hb : D b = 0) (hu : D u = 0) (hv : D v = 0) :
    D (J_fib s q t a b u v).det = 0 := by
  apply kill_det
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [J_fib,dE_da,dE_db,dE_dU,dE_dV,dH_dS,dH_dQ,dH_dU,dH_dV,
      D.leibniz,D.leibniz_div,D.leibniz_pow,D.map_one_eq_zero,kill_nat,
      hs,hq,ht,ha,hb,hu,hv]

end

variable {L : Type*} [Field L] [Algebra K5 L] [FiniteDimensional K5 L]

/-- Polynomials in x and y with coefficients constant along the conic. -/
def conicRing (L : Type*) [Field L] [Algebra K5 L] [FiniteDimensional K5 L] : Subring L :=
  Subring.closure {z | δL 3 z = 0 ∨ z = xL ∨ z = yL}

lemma const_mem {z : L} (h : δL 3 z = 0) : z ∈ conicRing L :=
  Subring.subset_closure (Or.inl h)

private lemma coordX : xL ∈ conicRing L := Subring.subset_closure (Or.inr (Or.inl rfl))
private lemma coordY : yL ∈ conicRing L := Subring.subset_closure (Or.inr (Or.inr rfl))

private lemma lit_mem (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : L) ∈ conicRing L := const_mem (kill_nat _ n)

private lemma div_mem {a : L} (h : a ∈ conicRing L) (n : ℕ) [n.AtLeastTwo] :
    a / (no_index (OfNat.ofNat n) : L) ∈ conicRing L := by
  rw [div_eq_mul_inv]
  apply (conicRing L).mul_mem h
  apply const_mem
  rw [Derivation.leibniz_inv,kill_nat,smul_zero]

private lemma coords : SL ∈ conicRing L ∧ QL ∈ conicRing L ∧ TL ∈ conicRing L :=
  ⟨const_mem (by simp [δL_S]),const_mem (by simp [δL_Q]),const_mem (by simp [δL_T])⟩

private lemma discs :
    DX2_of SL QL xL ∈ conicRing L ∧ DY2_of TL yL ∈ conicRing L := by
  obtain ⟨hs,hq,ht⟩ := coords (L := L)
  simp (config := {maxDischargeDepth := 30}) only [DX2_of,DY2_of,u3_of,v3_of,
    (conicRing L).add_mem,(conicRing L).sub_mem,(conicRing L).mul_mem,(conicRing L).pow_mem,hs,hq,ht,coordX,coordY,lit_mem,and_self]

private lemma contraction_mem (a b U V : L)
    (ha : a ∈ conicRing L) (hb : b ∈ conicRing L)
    (hu : U ∈ conicRing L) (hv : V ∈ conicRing L) (i : Fin 4) :
    w_of_1form (fun k => br_fn k SL QL TL xL yL U V) a b 1 i ∈ conicRing L := by
  obtain ⟨hs,hq,ht⟩ := coords (L := L)
  have br (k : Fin 5) : br_fn k SL QL TL xL yL U V ∈ conicRing L := by
    fin_cases k <;> simp (config := {maxDischargeDepth := 30}) only
      [br_fn,dLX_fn,dLY_fn,LX_of,LY_of,u_of,v_of,u3_of,v3_of,Fin.reduceFinMk,Fin.zero_eta,Fin.mk_one,
       (conicRing L).add_mem,(conicRing L).mul_mem,(conicRing L).sub_mem,(conicRing L).neg_mem,
       (conicRing L).zero_mem,(conicRing L).one_mem,div_mem,lit_mem,coordX,coordY,hs,hq,ht,hu,hv]
  fin_cases i <;> simp (config := {maxDischargeDepth := 30})
    [w_of_1form,dF5_fn,dH0_fn,br,(conicRing L).add_mem,(conicRing L).mul_mem,
     (conicRing L).sub_mem,(conicRing L).neg_mem,(conicRing L).pow_mem,
     div_mem,coordX,coordY,hs,hq,ht,ha,hb]

/-- One discriminant combination clears a sheet over the base field
enlarged by its direction and parameters. -/
theorem sheet_regular (a b U V : L)
    (hE : ∀ k : Fin 4, E_fn k SL QL TL a b U V = 0)
    (hU0 : U ≠ 0) (hV0 : V ≠ 0) (hU1 : U ≠ 1) (hV1 : V ≠ 1)
    (hJ : (J_fib SL QL TL a b U V).det ≠ 0)
    (hM : (M_abSQ SL QL TL a b U V).det ≠ 0) :
    let g := G_of SL QL TL xL yL U V
    g ≠ 0 ∧ g ∈ conicRing L ∧ ∀ i, g * w_horiz a b U V i ∈ conicRing L := by
  obtain ⟨⟨ha,hb,hu,hv⟩,hg,_⟩ := (sheet_horiz_data a b U V hE hU0 hV0 hU1 hV1 hJ hM).1
  let D := δL (L := L) 3
  have hs : D SL = 0 := by simp [D,δL_S]
  have hq : D QL = 0 := by simp [D,δL_Q]
  have ht : D TL = 0 := by simp [D,δL_T]
  have hξ : D (SL - a*TL) = 0 := by rw [map_sub,D.leibniz,hs,ht,show D a = 0 from ha]; simp
  have hη : D (QL - b*TL) = 0 := by rw [map_sub,D.leibniz,hq,ht,show D b = 0 from hb]; simp
  obtain ⟨hA,hB,hY,hX,_⟩ := D_kills_weights D a b _ _ U V ha hb hξ hη hu hv
  have hH : D (H0_of SL QL TL) = 0 := by
    simp [H0_of,D.leibniz,D.leibniz_div,D.leibniz_pow,kill_nat,hs,hq,ht]
  have hJ' := kill_jac D _ _ _ _ _ _ _ hs hq ht ha hb hu hv
  have hc : (81*H0_of SL QL TL*(J_fib SL QL TL a b U V).det)⁻¹ ∈ conicRing L := by
    apply const_mem
    change D _ = 0
    simp [D.leibniz_inv,D.leibniz,kill_nat,hH,hJ']
  obtain ⟨hx,hy⟩ := discs (L := L)
  have hu' := const_mem hu
  have hv' := const_mem hv
  refine ⟨hg,?_,?_⟩
  · simp (config := {maxDischargeDepth := 30}) only [G_of,u_of,v_of,(conicRing L).add_mem,
      (conicRing L).mul_mem,(conicRing L).sub_mem,(conicRing L).one_mem,div_mem,hx,hy,hu',hv']
  intro i
  rw [sheet_value a b U V hE hU0 hV0 hU1 hV1 hJ hM]
  have cancel (u w g j z : L) (hn : g ≠ 0) :
      g * (w / (u*g*j) * z) = w * (u*j)⁻¹ * z := by
    rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev]
    calc
      _ = (g*g⁻¹) * (w*(j⁻¹*u⁻¹)*z) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]
  rw [cancel _ _ _ _ _ hg]
  refine (conicRing L).mul_mem ((conicRing L).mul_mem ?_ hc)
    (contraction_mem a b U V (const_mem ha) (const_mem hb) hu' hv' i)
  have hl : leftFactor SL QL U ∈ conicRing L := by
    apply const_mem
    change D _ = 0
    simp [leftFactor,A1_of,D.leibniz,D.leibniz_inv,D.leibniz_pow,
      kill_nat,hs,hq,show D U = 0 from hu]
  have hr : rightFactor TL V ∈ conicRing L := by
    apply const_mem
    change D _ = 0
    simp [rightFactor,B1_of,D.leibniz,D.leibniz_inv,D.leibniz_pow,
      kill_nat,ht,show D V = 0 from hv]
  simp (config := {maxDischargeDepth := 30}) only [weight, (conicRing L).add_mem,
    (conicRing L).mul_mem,(conicRing L).sub_mem,lit_mem,hx,hy,hu',hv',hl,hr,
    const_mem hH,const_mem hA,const_mem hB,const_mem hY,const_mem hX]

/-- No separate norm in the conjugate x coordinate occurs. -/
theorem sum_regular {ι : Type*} (s : Finset ι) (a b U V : ι → L)
    (h : ∀ r ∈ s, (∀ k : Fin 4, E_fn k SL QL TL (a r) (b r) (U r) (V r) = 0) ∧
      U r ≠ 0 ∧ V r ≠ 0 ∧ U r ≠ 1 ∧ V r ≠ 1 ∧
      (J_fib SL QL TL (a r) (b r) (U r) (V r)).det ≠ 0 ∧
      (M_abSQ SL QL TL (a r) (b r) (U r) (V r)).det ≠ 0) :
    let p := ∏ r ∈ s, G_of SL QL TL xL yL (U r) (V r)
    p ≠ 0 ∧ p ∈ conicRing L ∧ ∀ i, p *
      (∑ r ∈ s, w_horiz (a r) (b r) (U r) (V r) i) ∈ conicRing L := by
  classical
  let g := fun r => G_of SL QL TL xL yL (U r) (V r)
  have hr (r) (h' : r ∈ s) : g r ≠ 0 ∧ g r ∈ conicRing L ∧
      ∀ i, g r * w_horiz (a r) (b r) (U r) (V r) i ∈ conicRing L := by
    obtain ⟨he,hu,hv,hui,hvi,hj,hm⟩ := h r h'
    exact sheet_regular _ _ _ _ he hu hv hui hvi hj hm
  dsimp only
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun r h' => (hr r h').1),
    (conicRing L).prod_mem (fun r h' => (hr r h').2.1),?_⟩
  intro i
  rw [Finset.mul_sum]
  apply (conicRing L).sum_mem
  intro r h'
  rw [← Finset.prod_erase_mul s g h',mul_assoc]
  exact (conicRing L).mul_mem
    ((conicRing L).prod_mem (fun j hj => (hr j (Finset.mem_of_mem_erase hj)).2.1)) ((hr r h').2.2 i)

end SymmetricSexticResidual.SheetCalculus
