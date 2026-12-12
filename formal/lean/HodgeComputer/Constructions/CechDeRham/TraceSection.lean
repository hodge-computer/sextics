import HodgeComputer.Constructions.CechDeRham.TraceGluing

/-!
# A section of the trace on coherent Čech rows

A form on the intersection of all spatial charts extends to an alternating
cocycle in the last Čech degree. If its trace is one, external product with
this cocycle splits the trace on compatible families of forms, before taking
any quotient by exact forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [Field K] {X Y P : Scheme.{u}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Realize an arbitrary section on an ordered intersection listing every
chart once. The factorial cancels the normalization in antisymmetrization. -/
theorem exists_last_cocycle [CharZero K] (V : FinAffineCover Y) {p q : ℕ}
    (β : Fin (q + 1) → Fin V.m) (hβ : Function.Bijective β)
    (ν : deRhamSec sY (V.inter β) p) :
    ∃ t : cechObj sY V.open_ p q, cechDiff sY V.open_ p q t = 0 ∧ t β = ν := by
  classical
  let b : cechObj sY V.open_ p q := Pi.single β (((q + 1).factorial : K) • ν)
  refine ⟨cechAltProj sY V.open_ p q b, ?_, ?_⟩
  · have hc := LinearMap.congr_fun (cechAltProj_comm_cechDiff sY V.open_ p q) b
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
    rw [← hc]
    funext α
    refine (cechAltProj_isAlt sY V.open_ p _ _).1 α fun h => ?_
    have h₁ := Fintype.card_le_of_injective α h
    have h₂ := Fintype.card_le_of_surjective β hβ.2
    simp only [Fintype.card_fin] at h₁ h₂
    omega
  · change (((q + 1).factorial : K)⁻¹) •
      (∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sY (le_of_eq (opensInter_comp_perm V.open_ β σ).symm) p (b (β ∘ σ))) = ν
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (q + 1)))]
    · change _ • ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (q + 1))) : ℤ) •
        deRhamSecRes sY le_rfl p (b β)) = ν
      rw [map_one, Units.val_one, one_zsmul, deRhamSecRes_id]
      change _ • b β = ν
      rw [show b β = _ from Pi.single_eq_same _ _, inv_smul_smul₀]
      exact_mod_cast Nat.factorial_ne_zero (q + 1)
    · intro σ _ hσ
      have hn : β ∘ σ ≠ β := fun e => hσ (Equiv.ext fun j => hβ.1 (congrFun e j))
      rw [show b (β ∘ σ) = 0 from Pi.single_eq_of_ne hn _, map_zero, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

namespace KProdData

variable (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
  {a b q : ℕ}

local notation "W" => D.cover U V

private theorem tuple_le_fst {n : ℕ} (α : Fin (n + 1) → Fin (W).m) (j : Fin (n + 1)) :
    (W).inter α ≤ D.π₁ ⁻¹ᵁ U.open_ (coverFst (α j)) :=
  (opensInter_le (W).open_ α j).trans (D.cover_le_fst U V _)

private theorem tuple_le_snd {n : ℕ} (α : Fin (n + 1) → Fin (W).m) :
    (W).inter α ≤ D.π₂ ⁻¹ᵁ V.inter (coverSnd ∘ α) := by
  intro z hz
  exact (mem_opensInter V.open_ _ _).mpr fun j =>
    D.cover_le_snd U V _ (opensInter_le (W).open_ α j hz)

private def vertex (ω : cechObj sX U.open_ a 0) (i : Fin U.m) :
    deRhamSec sX (U.open_ i) a :=
  deRhamSecRes sX (le_inter_const U i 0) a (ω (fun _ => i))

private theorem vertex_compat (ω : cechObj sX U.open_ a 0)
    (hω : cechDiff sX U.open_ a 0 ω = 0) {O : X.Opens} (i j : Fin U.m)
    (hi : O ≤ U.open_ i) (hj : O ≤ U.open_ j) :
    deRhamSecRes sX hi a (vertex U ω i) = deRhamSecRes sX hj a (vertex U ω j) := by
  let β : Fin 2 → Fin U.m := ![j, i]
  have hO : O ≤ U.inter β := le_iInf fun k => by fin_cases k <;> [exact hj; exact hi]
  have h := congrFun hω β
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes sX
    (opensInter_le_face U.open_ β k) a (ω (β ∘ k.succAbove))) = 0 at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, sub_eq_zero] at h
  have e := congrArg (deRhamSecRes sX hO a) h
  simp only [vertex, deRhamSecRes_comp_apply] at e ⊢
  have h₁ : β ∘ (0 : Fin 2).succAbove = fun _ => i := by funext k; fin_cases k; rfl
  have h₀ : β ∘ (1 : Fin 2).succAbove = fun _ => j := by funext k; fin_cases k; rfl
  exact (deRhamSecRes_cech_congr sX _ ω h₁ _ _).symm.trans
    (e.trans (deRhamSecRes_cech_congr sX _ ω h₀ _ _))

/-- Wedge the pulled-back compatible vertex forms with the spatial row. -/
def productRow (ω : cechObj sX U.open_ a 0) (t : cechObj sY V.open_ b q) :
    cechObj sP (W).open_ (a + b) q := fun α =>
  deRhamWedge K _ a b
    (deRhamMap (secPullback D.h₁ (D.tuple_le_fst U V α 0)) a (vertex U ω (coverFst (α 0))))
    (deRhamMap (secPullback D.h₂ (D.tuple_le_snd U V α)) b (t (coverSnd ∘ α)))

private theorem vertex_face (ω : cechObj sX U.open_ a 0)
    (hω : cechDiff sX U.open_ a 0 ω = 0)
    (α : Fin (q + 2) → Fin (W).m) (j : Fin (q + 2)) :
    deRhamSecRes sP (opensInter_le_face (W).open_ α j) a
        (deRhamMap (secPullback D.h₁ (D.tuple_le_fst U V (α ∘ j.succAbove) 0)) a
          (vertex U ω (coverFst (α (j.succAbove 0))))) =
      deRhamMap (secPullback D.h₁ (D.tuple_le_fst U V α 0)) a (vertex U ω (coverFst (α 0))) := by
  let i := coverFst (α (j.succAbove 0))
  let k := coverFst (α 0)
  have h : (W).inter α ≤ D.π₁ ⁻¹ᵁ (U.open_ i ⊓ U.open_ k) :=
    fun _ hx => ⟨D.tuple_le_fst U V α _ hx, D.tuple_le_fst U V α _ hx⟩
  rw [deRhamSecRes_secPullback D.h₁ inf_le_left _ h,
    vertex_compat U ω hω i k inf_le_left inf_le_right,
    ← deRhamSecRes_secPullback D.h₁ inf_le_right le_rfl h (D.tuple_le_fst U V α 0),
    deRhamSecRes_id]
  rfl

theorem productRow_closed (ω : cechObj sX U.open_ a 0) (t : cechObj sY V.open_ b q)
    (hω : cechDiff sX U.open_ a 0 ω = 0) (ht : cechDiff sY V.open_ b q t = 0) :
    cechDiff sP (W).open_ (a + b) q (D.productRow U V ω t) = 0 := by
  funext α
  let f := deRhamWedge K _ a b
    (deRhamMap (secPullback D.h₁ (D.tuple_le_fst U V α 0)) a (vertex U ω (coverFst (α 0))))
  let g := deRhamMap (secPullback D.h₂ (D.tuple_le_snd U V α)) b
  change (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • deRhamSecRes sP
    (opensInter_le_face (W).open_ α j) _ (D.productRow U V ω t (α ∘ j.succAbove))) = 0
  suffices he : _ = f (g (cechDiff sY V.open_ b q t (coverSnd ∘ α))) from
    he.trans (by rw [ht]; exact (congrArg f (map_zero g)).trans (map_zero f))
  change _ = f (g (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • deRhamSecRes sY
    (opensInter_le_face V.open_ (coverSnd ∘ α) j) b (t ((coverSnd ∘ α) ∘ j.succAbove))))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, productRow, deRhamMap_wedge]
  refine congrArg (fun z => (-1 : ℤ) ^ j.val • z)
    (congrArg₂ (fun x y => deRhamWedge K _ a b x y) (D.vertex_face U V ω hω α j) ?_)
  exact deRhamSecRes_secPullback D.h₂ (opensInter_le_face V.open_ (coverSnd ∘ α) j)
    (opensInter_le_face (W).open_ α j) (D.tuple_le_snd U V α)
    (D.tuple_le_snd U V (α ∘ j.succAbove)) b (t ((coverSnd ∘ α) ∘ j.succAbove))

private theorem pull_eq {Z : Scheme.{u}} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {π : P ⟶ Z} (hπ : π ≫ sZ = sP) {ι : Type} {O : P.Opens}
    (A : ι → Z.Opens) (w : ∀ i, deRhamSec sZ (A i) a)
    {i j : ι} (e : i = j) (hi : O ≤ π ⁻¹ᵁ A i) (hj : O ≤ π ⁻¹ᵁ A j) :
    deRhamMap (secPullback hπ hi) a (w i) =
      deRhamMap (secPullback hπ hj) a (w j) := by subst j; rfl

variable [Y.IsSeparated] {p r : ℕ} (τ : CornerFunctional sY V p r K)

theorem traceRow_productRow (ω : cechObj sX U.open_ a 0)
    (t : cechObj sY V.open_ (p + 1) (r + 1)) (ht : τ.toLinearMap (t τ.index) = 1)
    (i : Fin U.m) :
    D.traceRow U V i τ a (D.productRow U V ω t) =
      deRhamSecRes sX (le_inter_const U i 0) a (ω (fun _ => i)) := by
  rw [D.traceRow_tensor U V i τ a _
    (tensorIns a (p + 1) (a + (p + 1)) rfl (vertex U ω i ⊗ₜ[K] t τ.index))]
  · rw [tensorIns_apply_self, castForm'_rfl]
    change TensorProduct.rid K (deRhamSec sX (U.open_ i) a)
      (τ.toLinearMap.lTensor _ (vertex U ω i ⊗ₜ[K] t τ.index)) = vertex U ω i
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ht, one_smul]
  · rw [deRhamTensorMapFun_tensorIns, castForm'_rfl, productRow]
    refine congrArg₂ (fun x y => deRhamWedge K _ a (p + 1) x y) ?_ ?_
    · exact pull_eq D.h₁ U.open_ (vertex U ω)
        (show coverFst (D.leftTuple U V i τ.index 0) = i by simp [coverFst, leftTuple])
        _ (D.inter_leftTuple_le_fst U V i τ.index)
    · exact pull_eq D.h₂ V.inter t
        (show coverSnd ∘ D.leftTuple U V i τ.index = τ.index by
          funext j; simp [coverSnd, leftTuple])
        _ (D.inter_leftTuple_le_snd U V i τ.index)

theorem traceFamily_productRow (ω : cechObj sX U.open_ a 0)
    (t : cechObj sY V.open_ (p + 1) (r + 1)) (ht : τ.toLinearMap (t τ.index) = 1) :
    D.traceFamily V τ a U (D.productRow U V ω t) = ω := by
  funext α
  have h : (fun _ : Fin 1 => α 0) = α := by funext j; fin_cases j; rfl
  rw [traceFamily, D.traceRow_productRow U V τ ω t ht, deRhamSecRes_comp_apply,
    deRhamSecRes_cech_congr sX U.open_ ω h _ le_rfl, deRhamSecRes_id]
  rfl

end KProdData

end HodgeComputer.CechDeRham
