import HodgeComputer.Constructions.CechDeRham.CornerTrace
import HodgeComputer.Constructions.CechDeRham.CechRefinement

/-!
# Gluing the trace of a coherent product cocycle

Tracing a Čech cocycle of top forms produces compatible differential forms on
the first factor. The equality on overlaps holds before passing to de Rham
cohomology. We adjoin the overlap as an extra chart and compare the two
refinements obtained by sending it into either original chart.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section Tensor

variable {K : Type u} [CommRing K] {A A' B C : Type u}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K C]

/-- Restrict the first factor of a total tensor cochain. -/
def tensorMapLeft (ρ : A' →ₐ[K] A) (n : ℕ) :
    (tensorBicomplex (deRhamComplex K A') (deRhamComplex K B)).totObj n →ₗ[K]
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n where
  toFun t p q h := (deRhamMap ρ p).rTensor (deRhamModule K B q) (t p q h)
  map_add' _ _ := by funext p q h; exact LinearMap.map_add _ _ _
  map_smul' _ _ := by funext p q h; exact LinearMap.map_smul _ _ _

theorem deRhamTensorMapFun_comp_left (f : A →ₐ[K] C) (g : B →ₐ[K] C)
    (ρ : A' →ₐ[K] A) (n : ℕ)
    (t : (tensorBicomplex (deRhamComplex K A') (deRhamComplex K B)).totObj n) :
    deRhamTensorMapFun K (f.comp ρ) g n t =
      deRhamTensorMapFun K f g n (tensorMapLeft ρ n t) := by
  simp only [deRhamTensorMapFun, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = TensorProduct.lift _ ((deRhamMap ρ p.1).rTensor (deRhamModule K B (n - p.1))
    (t p.1 (n - p.1) ⟨by omega⟩))
  obtain ⟨z, hz⟩ : ∃ z : deRhamModule K A' p.1 ⊗[K] deRhamModule K B (n - p.1),
      t p.1 (n - p.1) ⟨by omega⟩ = z := ⟨_, rfl⟩
  rw [hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul α β =>
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.rTensor_tmul]
    apply Subtype.ext
    change (deRhamMap (f.comp ρ) p.1 α).1 * (deRhamMap g (n - p.1) β).1 =
      (deRhamMap f p.1 (deRhamMap ρ p.1 α)).1 * (deRhamMap g (n - p.1) β).1
    rw [deRhamMap_comp, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private lemma contract_left (ρ : A' →ₐ[K] A) (a b : ℕ) (τ : deRhamModule K B b →ₗ[K] K)
    (v : deRhamModule K A' a ⊗[K] deRhamModule K B b) :
    TensorProduct.rid K _ (τ.lTensor _ ((deRhamMap ρ a).rTensor _ v)) =
      deRhamMap ρ a (TensorProduct.rid K _ (τ.lTensor _ v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

variable {K : Type u} [Field K] {X Y P : Scheme.{u}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}
  (D : KProdData sX sY sP) {U U' : FinAffineCover X} (V : FinAffineCover Y)

namespace KProdData

/-- Refine the first factor and keep the second cover fixed. -/
def refineLeft (ρ : Refinement U U') : Refinement (D.cover U V) (D.cover U' V) where
  index := prodIdx ρ.index id
  le_open k := by
    intro x hx
    change x ∈ prodRect D.π₁ D.π₂ (U.open_ (coverFst (prodIdx ρ.index id k)))
      (V.open_ (coverSnd (prodIdx ρ.index id k)))
    rw [coverFst_prodIdx, coverSnd_prodIdx]
    exact ⟨ρ.le_open _ hx.1, hx.2⟩

private lemma refineLeft_tuple (ρ : Refinement U U') (i : Fin U'.m)
    {q : ℕ} (β : Fin (q + 1) → Fin V.m) :
    (D.refineLeft V ρ).index ∘ D.leftTuple U' V i β =
      D.leftTuple U V (ρ.index i) β := by
  funext j
  simp only [refineLeft, prodIdx, coverFst, coverSnd, leftTuple, Function.comp_apply,
    Equiv.symm_apply_apply, id_eq]

variable [Y.IsSeparated] {p q : ℕ} (τ : CornerFunctional sY V p q K) (a : ℕ)

/-- The actual trace form commutes with restriction to a smaller chart. -/
theorem traceRow_refine (ρ : Refinement U U') (i : Fin U'.m)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1)) :
    D.traceRow U' V i τ a ((D.refineLeft V ρ).cochainMap _ _ w) =
      deRhamSecRes sX (ρ.le_open i) a (D.traceRow U V (ρ.index i) τ a w) := by
  let j := ρ.index i
  let β := D.leftTuple U' V i τ.index
  let γ := D.leftTuple U V j τ.index
  have e : (D.refineLeft V ρ).index ∘ β = γ := D.refineLeft_tuple V ρ i τ.index
  have h : (D.cover U' V).inter β ≤ (D.cover U V).inter γ :=
    e ▸ (D.refineLeft V ρ).inter_le β
  have hf : (secRes sP h).comp (D.leftAlg U V j τ.index) =
      (D.leftAlg U' V i τ.index).comp (secRes sX (ρ.le_open i)) :=
    secRes_comp_secPullback D.h₁ _ _ _ _
  have hg : (secRes sP h).comp (D.rightAlg U V j τ.index) = D.rightAlg U' V i τ.index := by
    refine (secRes_comp_secPullback D.h₂ (le_refl (V.inter τ.index)) h
      (D.inter_leftTuple_le_snd U' V i τ.index) (D.inter_leftTuple_le_snd U V j τ.index)).trans ?_
    rw [secRes_id, AlgHom.comp_id]
    rfl
  obtain ⟨t, ht⟩ := (formsTensorEquiv (D.leftAlg U V j τ.index) (D.rightAlg U V j τ.index)
    (D.leftRight_bijective U V j τ.index) (a + (p + 1))).surjective (w γ)
  rw [formsTensorEquiv_apply] at ht
  rw [D.traceRow_tensor U V j τ a w t ht.symm,
    D.traceRow_tensor U' V i τ a _ (tensorMapLeft (secRes sX (ρ.le_open i)) _ t)]
  · exact contract_left (secRes sX (ρ.le_open i)) a _ τ.toLinearMap (t a _ ⟨rfl⟩)
  · refine (deRhamSecRes_cech_congr sP _ w e ((D.refineLeft V ρ).inter_le β) h).trans ?_
    change deRhamMap (secRes sP h) _ (w γ) = _
    rw [← ht, deRhamMap_deRhamTensorMapFun, hf, hg, deRhamTensorMapFun_comp_left]

variable [P.IsSeparated]

/-- Tracing after refinement is independent of the choice of containing chart. -/
theorem traceRow_refine_eq (ρ σ : Refinement U U') (i : Fin U'.m)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1))
    (hw : cechDiff sP (D.cover U V).open_ _ _ w = 0) :
    deRhamSecRes sX (ρ.le_open i) a (D.traceRow U V (ρ.index i) τ a w) =
      deRhamSecRes sX (σ.le_open i) a (D.traceRow U V (σ.index i) τ a w) := by
  rw [← D.traceRow_refine V τ a ρ i w, ← D.traceRow_refine V τ a σ i w]
  let M := cechFormComplex sP (D.cover U V) (a + (p + 1))
  let N := cechFormComplex sP (D.cover U' V) (a + (p + 1))
  have e := LinearMap.congr_fun
    (Refinement.mapH_eq sP (D.refineLeft V ρ) _ (D.refineLeft V σ) (q + 1))
    (M.mkH (Int.ofNat (q + 1)) w hw)
  obtain ⟨b, hb⟩ := (N.mem_boundaries_succ_iff (Int.ofNat q) _).mp
    ((N.mkH_eq_mkH_iff _ _ _ _ _).mp e)
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (congrArg (D.traceRow U' V i τ a) hb.symm).trans (D.traceRow_boundary U' V i τ a b)

private def adjoin (U : FinAffineCover X) (O : X.Opens) (hO : IsAffineOpen O) :
    FinAffineCover X where
  m := U.m + 1
  open_ := Fin.cons O U.open_
  isAffine := by
    intro i
    cases i using Fin.cases with
    | zero => exact hO
    | succ j => simpa only [Fin.cons_succ] using U.isAffine j
  covers := by
    refine top_unique (U.covers ▸ ?_)
    refine iSup_le fun i => ?_
    exact le_iSup_of_le i.succ (by rw [Fin.cons_succ])

private def adjoinRefine (U : FinAffineCover X) (O : X.Opens) (hO : IsAffineOpen O)
    (i : Fin U.m) (hi : O ≤ U.open_ i) : Refinement U (adjoin U O hO) where
  index := Fin.cons i id
  le_open k := by
    change (Fin.cons O U.open_ : Fin (U.m + 1) → X.Opens) k ≤
      U.open_ ((Fin.cons i id : Fin (U.m + 1) → Fin U.m) k)
    cases k using Fin.cases with
    | zero => exact hi
    | succ j => rw [Fin.cons_succ, Fin.cons_succ, id_eq]

/-- On every affine subopen of an intersection the two traces coincide. -/
theorem traceRow_overlap (i j : Fin U.m) (O : X.Opens) (hO : IsAffineOpen O)
    (hi : O ≤ U.open_ i) (hj : O ≤ U.open_ j)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1))
    (hw : cechDiff sP (D.cover U V).open_ _ _ w = 0) :
    deRhamSecRes sX hi a (D.traceRow U V i τ a w) =
      deRhamSecRes sX hj a (D.traceRow U V j τ a w) :=
  D.traceRow_refine_eq V τ a (adjoinRefine U O hO i hi) (adjoinRefine U O hO j hj)
    (0 : Fin (U.m + 1)) w hw

/-- The trace forms as a Čech zero-cochain. -/
def traceFamily (U : FinAffineCover X)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1)) : cechObj sX U.open_ a 0 :=
  fun α => deRhamSecRes sX (opensInter_le U.open_ α 0) a (D.traceRow U V (α 0) τ a w)

omit [P.IsSeparated] in
theorem traceFamily_apply (i : Fin U.m)
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1)) :
    deRhamSecRes sX (le_inter_const U i 0) a (D.traceFamily V τ a U w (fun _ => i)) =
      D.traceRow U V i τ a w := by
  rw [traceFamily, deRhamSecRes_comp_apply, deRhamSecRes_id]
  rfl

/-- A coherent cocycle gives a global differential form on the first factor. -/
theorem traceFamily_closed [X.IsSeparated]
    (w : cechObj sP (D.cover U V).open_ (a + (p + 1)) (q + 1))
    (hw : cechDiff sP (D.cover U V).open_ _ _ w = 0) :
    cechDiff sX U.open_ a 0 (D.traceFamily V τ a U w) = 0 := by
  funext α
  change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • deRhamSecRes sX
    (opensInter_le_face U.open_ α j) a (D.traceFamily V τ a U w (α ∘ j.succAbove))) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    traceFamily, deRhamSecRes_comp_apply, ← sub_eq_add_neg]
  exact sub_eq_zero.mpr (D.traceRow_overlap V τ a (α 1) (α 0) _ (U.inter_isAffine α)
    (opensInter_le U.open_ α 1) (opensInter_le U.open_ α 0) w hw)

end KProdData

end HodgeComputer.CechDeRham
