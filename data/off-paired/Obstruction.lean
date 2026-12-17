import Proposal.LogGradient

/-!
# Leading terms for the logarithmic equations

The operators Tᵢ = Dᵢ + Dᵢ(H) commute. If a weight-30 polynomial lies
in the sum of their images, its top part lies in the ideal of the
Dᵢ(H). To see this, start at any sufficiently high absent weight.
A relation in the next weight down is Koszul. Subtract its skew lift
using the Tᵢ, preserving the sum of images, and continue down to 30.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Obstruction

open MvPolynomial
variable {K : Type*} [Field K]

def D (K : Type*) [Field K] (i : Fin 4) := logD K i.castSucc

def T (H : P K) (i : Fin 4) : P K →ₗ[K] P K where
  toFun p := D K i p + D K i H * p
  map_add' x y := by rw [map_add,mul_add]; abel
  map_smul' a p := by
    rw [RingHom.id_apply, D, logD_smul, mul_smul_comm,smul_add]

theorem T_apply (H : P K) (i : Fin 4) (p : P K) : T H i p = D K i p + D K i H * p := rfl

theorem commute (H : P K) (i j : Fin 4) (p : P K) : T H i (T H j p) = T H j (T H i p) := by
  simp only [T_apply,D,map_add,Derivation.leibniz,smul_eq_mul,
    logD_comm i.castSucc j.castSucc p,logD_comm i.castSucc j.castSucc H]
  ring

def total (H : P K) : (Fin 4 → P K) →ₗ[K] P K where
  toFun u := ∑ i, T H i (u i)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum]

theorem total_apply (H : P K) (u : Fin 4 → P K) : total H u = ∑ i, T H i (u i) := rfl

theorem vanishes [CharZero K] (H : P K) (B : Matrix (Fin 4) (Fin 4) (P K)) (hs : ∀ i j, B i j = -B j i) :
    total H (fun i => ∑ j, T H j (B i j)) = 0 := by
  let z := total H (fun i => ∑ j, T H j (B i j))
  have h : z = -z := by
    simp only [z,total_apply,map_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [commute,hs i j,map_neg,map_neg]
  have hh : (2 : P K)*z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

variable {H G : P K} {u : Fin 4 → P K}

theorem diagonal_total (h : Diagonal H) (hg : Diagonal G) (he : total H u = G) :
    ∃ v, (∀ i, Diagonal (v i)) ∧ total H v = G := by
  refine ⟨fun i => part diff 0 (u i),fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _,?_⟩
  calc
    _ = part diff 0 (total H u) := by
      rw [total_apply,total_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [T_apply,T_apply,map_add,D,logD_part,part_mul (logD_preserves _ h),sub_zero]
    _ = G := by rw [he]; exact hg.weightedHomogeneousComponent_same

theorem at_weight (h : Degree 12 H) (he : total H u = G)
    (d : ℤ) (hu : ∀ i, part deg d (u i) = 0) :
    ∑ i, D K i H * part deg (d-12) (u i) = part deg d G := by
  rw [← he,total_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [T_apply,map_add,D,← logD_part,hu i,map_zero,zero_add,
    part_mul (logD_preserves _ h)]

/-- A correction arising from a skew matrix does not change the
total, and its leading term kills the chosen weight. -/
theorem lower [CharZero K] {t : Col → K} (ht : Vary t) (hg : Degree 30 G)
    (he : total (family t) u = G) (hd : ∀ i, Diagonal (u i))
    (w : ℤ) (hw : 30 ≤ w) (hu : ∀ i, part deg (w+12) (u i) = 0) :
    ∃ v, total (family t) v = G ∧ (∀ i, Diagonal (v i)) ∧
      ∀ i, part deg w (v i) = 0 := by
  have h : Degree 12 (family t) := assemble_deg t
  have h0 := at_weight h he _ hu
  rw [add_sub_cancel_right,part_zero hg (by omega)] at h0
  let z := fun i => (⟨part deg w (u i), part_preserves (hd i) _ _⟩ : Diag K)
  have hz : ∑ i, grad t i * z i = 0 := by
    apply Subtype.ext
    change (diagonal K).val (∑ i, grad t i * z i) = 0
    rw [map_sum]
    exact h0
  obtain ⟨B,_,hs,hb⟩ := Detection.skew (depth ht) hz
  let C : Matrix (Fin 4) (Fin 4) (P K) :=
    Matrix.of fun i j => part deg (w-12) (B i j).val
  have hc (i j) : C i j = -C j i := by
    simp only [C,Matrix.of_apply]
    rw [hs i j]
    exact map_neg _ _
  have hlead (i : Fin 4) :
      part deg w (u i) = ∑ j, D K j (family t) * C i j := by
    have he' := congrArg (diagonal K).val (hb i)
    rw [map_sum] at he'
    have he'' : part deg w (u i) = ∑ j, D K j (family t) * (B i j).val := he'
    have hp := congrArg (part deg w (K := K)) he''
    rw [map_sum, (weightedHomogeneousComponent_isWeightedHomogeneous w (u i)
      (w := deg)).weightedHomogeneousComponent_same] at hp
    refine hp.trans (Finset.sum_congr rfl ?_)
    exact fun j _ => part_mul (logD_preserves _ h) _ _
  let v := fun i => ∑ j, T (family t) j (C i j)
  refine ⟨u-v, ?_, ?_, ?_⟩
  · rw [map_sub,he,vanishes _ C hc,sub_zero]
  · intro i
    rw [Pi.sub_apply]
    apply (hd i).sub
    apply IsWeightedHomogeneous.sum
    intro j _
    have hc' : Diagonal (C i j) := part_preserves (show Diagonal (B i j).val from
      (B i j).property) _ _
    refine (logD_preserves _ hc').add ?_
    simpa only [D,family, zero_add] using (logD_preserves j.castSucc (assemble_diag t)).mul hc'
  · intro i
    rw [Pi.sub_apply,map_sub,sub_eq_zero,hlead]
    unfold v
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : Degree (w-12) (C i j) := weightedHomogeneousComponent_isWeightedHomogeneous _ _
    rw [T_apply,map_add,D,part_zero (logD_preserves _ hk) (by omega),zero_add,
      part_mul (logD_preserves _ h),hk.weightedHomogeneousComponent_same]

theorem absent (u : Fin 4 → P K) :
    ∃ n : ℕ, ∀ i, part deg (30+12*n) (u i) = 0 := by
  have h (i : Fin 4) : ∃ b : ℤ, ∀ d : ℤ, b < d → part deg d (u i) = 0 := by
    have hf : (Function.support (fun d => part deg d (u i))).Finite :=
      weightedHomogeneousComponent_finsupp _
    obtain ⟨b,hb⟩ := hf.bddAbove
    exact ⟨b,fun d hd => by_contra fun he => hd.not_ge (hb he)⟩
  choose b hb using h
  let n := Finset.univ.sup (fun i => (b i).toNat)
  refine ⟨n,fun i => hb i _ ?_⟩
  have he : (b i).toNat ≤ n :=
    Finset.le_sup (f := fun j => (b j).toNat) (Finset.mem_univ i)
  omega

theorem leading [CharZero K] {t : Col → K} (ht : Vary t)
    (hg : Degree 30 G) (hd : Diagonal G) (he : total (family t) u = G) :
    G ∈ gradient (family t) := by
  obtain ⟨v,hv,he⟩ := diagonal_total (assemble_diag t) hd he
  obtain ⟨n,hn⟩ := absent v
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at hn
    have h := at_weight (H := family t) (assemble_deg t) he 30 hn
    rw [hg.weightedHomogeneousComponent_same] at h
    rw [← h]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (grad_mem _ i)
  | succ n ih =>
    obtain ⟨w,hw,hv',hn'⟩ := lower ht hg he hv (30+12*n) (by omega)
      (by rw [show 30 + 12*(n:ℤ) + 12 = 30 + 12*((n+1:ℕ):ℤ) by omega]; exact hn)
    exact ih w hv' hw hn'

/-- A separating functional on the polynomial ring, annihilating
each logarithmic equation. -/
theorem functional [CharZero K] {t : Col → K} (ht : Vary t)
    (hg : Degree 30 G) (hd : Diagonal G) (hn : G ∉ gradient (family t)) :
    ∃ l : P K →ₗ[K] K, l G = 1 ∧ ∀ i p, l (T (family t) i p) = 0 := by
  let W := LinearMap.range (total (family t))
  have h : W.mkQ G ≠ 0 := by
    intro h
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero W).mp h
    exact hn (leading ht hg hd hu)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K h
  refine ⟨l.comp W.mkQ,hl,fun i p => ?_⟩
  have h0 : W.mkQ (T (family t) i p) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero W).mpr ⟨Pi.single i p,?_⟩
    rw [total_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  rw [LinearMap.comp_apply,h0,map_zero]

end OffPaired.Obstruction
