import Proposal.Diagonal

/-!
# Coefficient spaces for the Weierstrass family

We use the complete linear system, allowing a variable leading
coefficient and a quadratic term. Differentiation in every coefficient
will therefore be available.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired
open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection

variable {K L : Type*} [Field K] [Field L] {d r p : ℕ}

def assemble (d r p : ℕ) : (Label d r p → K) →ₗ[K] P K where
  toFun v := ∑ i, monomial i.val (v i)
  map_add' x y := by simp [map_add,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_monomial]

theorem assemble_apply (v : Label d r p → K) :
    assemble d r p v = ∑ i, monomial i.val (v i) := rfl

theorem assemble_coeff (v : Label d r p → K) (i : Label d r p) :
    (assemble d r p v).coeff i.val = v i := by
  classical
  rw [assemble_apply,coeff_sum]
  simp only [coeff_monomial,Subtype.val_inj]
  simp

theorem assemble_map (v : Label d r p → K) (i : K →+* L) :
    MvPolynomial.map i (assemble d r p v) = assemble d r p (i ∘ v) := by
  simp only [assemble_apply,map_sum,map_monomial,Function.comp_apply]

theorem assemble_vertical (v : Label d r p → K) (D : Derivation ℤ K K) :
    vertical D (assemble d r p v) = assemble d r p (D ∘ v) := by
  simp only [assemble_apply,map_sum,vertical_monomial,Function.comp_apply]

theorem assemble_diag (v : Label d r p → K) : Diagonal (assemble d r p v) := by
  rw [assemble_apply]
  apply IsWeightedHomogeneous.sum
  intro i _
  exact isWeightedHomogeneous_monomial _ _ _ (label_diff i)

theorem assemble_deg (v : Label d r p → K) : Degree d (assemble d r p v) := by
  rw [assemble_apply]
  apply IsWeightedHomogeneous.sum
  intro i _
  exact isWeightedHomogeneous_monomial _ _ _ (label_deg i)

theorem assemble_parity (v : Label d r p → K) :
    IsWeightedHomogeneous parity (assemble d r p v) (p : ZMod 2) := by
  rw [assemble_apply]
  apply IsWeightedHomogeneous.sum
  intro i _
  exact isWeightedHomogeneous_monomial _ _ _ (label_parity i)

theorem assemble_Xbound (v : Label d r p → K) (n : Exp) (hn : r < n 3) :
    (assemble d r p v).coeff n = 0 := by
  rw [assemble_apply,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial,ite_eq_right]
  exact fun h => hn.not_ge (h ▸ i.property.2.2.1)

theorem assemble_single (i : Label d r p) (a : K) :
    assemble d r p (Pi.single i a) = monomial i.val a := by
  classical
  rw [assemble_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]

/-- All 140 independent coefficients. -/
abbrev family (t : Col → K) : P K := assemble 12 3 0 t

theorem family_vertical (t : Col → K) (D : Derivation ℤ K K)
    (j : Col) (h : ∀ i, D (t i) = if j = i then 1 else 0) :
    vertical D (family t) = monomial j.val 1 := by
  have he : D ∘ t = Pi.single j (1 : K) := by
    ext i
    simp [h,Pi.single_apply,eq_comm]
  rw [family,assemble_vertical,he,assemble_single]

theorem is_column {n : Exp} (h : weight diff n = 0) (hd : weight deg n = 12)
    (hp : Finsupp.weight parity n = 0) : Fits 12 3 0 n := by
  rw [diff_iff] at h
  rw [deg_exp] at hd
  change (n 0 : ℤ) + n 1 + 4*n 3 = 12 at hd
  rw [parity_exp, ZMod.natCast_eq_zero_iff] at hp
  unfold Fits
  omega

theorem family_eq {H : P K} (h : Diagonal H) (hd : Degree 12 H)
    (hp : IsWeightedHomogeneous parity H 0) :
    family (fun i => H.coeff i.val) = H := by
  ext n
  by_cases hn : Fits 12 3 0 n
  · exact assemble_coeff _ ⟨n,hn⟩
  have hz : H.coeff n = 0 := by
    by_contra hne
    exact hn (is_column (h hne) (hd hne) (hp hne))
  rw [hz,family,assemble_apply,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial,ite_eq_right]
  exact fun h => hn (h ▸ i.property)

theorem diag_relation {H : P K} (h : Diagonal H) :
    logD K 4 H = logD K 0 H + logD K 1 H - logD K 2 H := by
  ext n
  rw [coeff_sub,logD_coeff,logD_coeff]
  change (n 4 : K)*H.coeff n =
    ((logD K 0 H).coeff n + (logD K 1 H).coeff n) - (n 2 : K)*H.coeff n
  rw [logD_coeff,logD_coeff]
  by_cases hn : H.coeff n = 0
  · simp [hn]
  have he : (n 0 : K) + n 1 = n 2 + n 4 := by
    simpa using congrArg (fun i : ℕ => (i : K)) (diff_iff.mp (h hn))
  rw [← add_mul,he]
  ring

theorem degree_relation {H : P K} (h : Degree 12 H) :
    logD K 0 H + logD K 1 H + (4 : K) • logD K 3 H = (12 : K) • H := by
  ext n
  change (logD K 0 H).coeff n + (logD K 1 H).coeff n +
    ((4 : K) • logD K 3 H).coeff n = _
  simp only [logD_coeff,coeff_smul,smul_eq_mul]
  by_cases hn : H.coeff n = 0
  · simp [hn]
  have he := h hn
  change weight deg n = 12 at he
  rw [deg_exp] at he
  change (n 0 : ℤ) + n 1 + 4*n 3 = 12 at he
  have hk : (n 0 : K) + n 1 + 4*n 3 = 12 := by
    have h' : n 0 + n 1 + 4*n 3 = 12 := by omega
    simpa using congrArg (fun i : ℕ => (i : K)) h'
  rw [← add_mul,← mul_assoc,← add_mul,hk]

end OffPaired
