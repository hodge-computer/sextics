import Proposal.PowerPencil
import Proposal.PowerLinear
import Proposal.PowerSextic
import HodgeComputer.Constructions.DoubleOctic.PoleReduction

/-!
# Specializing the family at the two mixed powers

Replace the third coordinate by the common linear form L. This
changes only the first ternary sextic. The mixed pair is supported
in L, Y₀, Y₁ and invariant under simultaneous negation of Y₀,Y₁,
so it is allowed in the second ternary sextic.
-/

namespace Power.Target
open MvPolynomial Power.Grading Power.Labels Power.Family Power.Linear
  Power.Twist DoubleOctic.Directions HodgeSubmission
noncomputable section

/-- All perturbations of the Fermat equation. -/
def motions : Submodule ℂ (Poly ℂ) :=
  LinearMap.range ({
    toFun := perturb
    map_add' := fun a b ↦ by simp [perturb, Finset.sum_add_distrib]
    map_smul' := fun c a ↦ by
      simp [perturb, Finset.smul_sum, smul_monomial]
  } : (Base → ℂ) →ₗ[ℂ] Poly ℂ)

theorem motion {p : Poly ℂ} (h : ∀ m ∈ p.support, ∃ i : Base, direction i = m) :
    p ∈ motions := by
  classical
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro m hm
  obtain ⟨i, rfl⟩ := h m hm
  refine ⟨Pi.single i (p.coeff (direction i)), ?_⟩
  change perturb _ = _
  rw [perturb, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [hj]

def Block (s : Finset (Fin 6)) (n : ℕ) (p : Poly ℂ) : Prop :=
  p.IsHomogeneous n ∧ p.vars ⊆ s

variable {s : Finset (Fin 6)} {p q : Poly ℂ} {n k : ℕ}

theorem Block.const (s : Finset (Fin 6)) (c : ℂ) : Block s 0 (C c) :=
  ⟨isHomogeneous_C _ c, by simp⟩

theorem Block.num (s : Finset (Fin 6)) (v : ℕ) : Block s 0 v := by
  simpa only [map_natCast] using Block.const s (v : ℂ)

theorem Block.var (i : Fin 6) (hi : i ∈ s) : Block s 1 (X i) :=
  ⟨isHomogeneous_X _ i, by simpa⟩

theorem Block.add (hp : Block s n p) (hq : Block s n q) : Block s n (p+q) :=
  ⟨hp.1.add hq.1, (vars_add_subset _ _).trans (Finset.union_subset hp.2 hq.2)⟩

theorem Block.sub (hp : Block s n p) (hq : Block s n q) : Block s n (p-q) :=
  ⟨hp.1.sub hq.1, (vars_sub_subset _).trans (Finset.union_subset hp.2 hq.2)⟩

theorem Block.mul (hp : Block s n p) (hq : Block s k q) : Block s (n+k) (p*q) :=
  ⟨hp.1.mul hq.1, (vars_mul _ _).trans (Finset.union_subset hp.2 hq.2)⟩

theorem Block.pow (hp : Block s n p) (k : ℕ) : Block s (n*k) (p^k) :=
  ⟨hp.1.pow k, (vars_pow _ _).trans hp.2⟩

theorem Block.total (hp : Block s n p) {m : Exp} (hm : m ∈ p.support) :
    m 0 + m 1 + m 2 + m 3 + m 4 + m 5 = n := by
  have he : Finsupp.degree m = n := by_contra fun h ↦ mem_support_iff.mp hm (hp.1.coeff_eq_zero h)
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc] using he

theorem Block.absent (hp : Block s n p) {m : Exp} (hm : m ∈ p.support)
    (i : Fin 6) (hi : i ∉ s) : m i = 0 :=
  mem_support_notMem_vars_zero hm (fun h ↦ hi (hp.2 h))

theorem xyz_motion (hp : Block {0, 1, 2} 6 p) : p ∈ motions := by
  apply motion
  intro m hm
  have h₃ := hp.absent hm 3 (by decide)
  have h₄ := hp.absent hm 4 (by decide)
  have h₅ := hp.absent hm 5 (by decide)
  let a := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2]
  have ha : a 0 + a 1 + a 2 = 6 := by
    simpa [a, h₃, h₄, h₅] using hp.total hm
  refine ⟨.inl ⟨a, ha⟩, ?_⟩
  ext i
  fin_cases i <;> simp [direction, a, h₃, h₄, h₅]

theorem abz_motion (hp : Block {2, 3, 4} 6 p) (hs : reflect (signAB ℂ) p = p) :
    p ∈ motions := by
  apply motion
  intro m hm
  have h₀ := hp.absent hm 0 (by decide)
  have h₁ := hp.absent hm 1 (by decide)
  have h₅ := hp.absent hm 5 (by decide)
  have ht := hp.total hm
  have h₂ : (wt m).2.1 = 0 := by
    by_contra he
    have hc := coeff_AB p m
    rw [hs, ite_eq_right he] at hc
    apply mem_support_iff.mp hm
    linear_combination hc / 2
  change (m 3 : ZMod 2) + m 4 = 0 at h₂
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h₂
  let b := Finsupp.equivFunOnFinite.symm ![m 3, m 4, m 2]
  have hb : b 0 + b 1 + b 2 = 6 ∧ b 2 % 2 = 0 := by
    simp [b]
    omega
  refine ⟨.inr (.inl ⟨b, hb⟩), ?_⟩
  ext i
  fin_cases i <;> simp [direction, b, h₀, h₁, h₅]

def shifted : Poly ℂ := (X 2 - X 0 - 2 * X 1) * C (1/3)

def extra : Poly ℂ :=
  5 * ((X 2 + X 3 + 3*X 4)^6 + (X 2 - X 3 - 3*X 4)^6) * C (1/823543)

def model : Poly ℂ :=
  X 0 ^ 6 + X 1 ^ 6 + shifted ^ 6 + X 3 ^ 6 + X 4 ^ 6 + X 5 ^ 6 + extra

theorem shifted_motion : shifted ^ 6 - X 2 ^ 6 ∈ motions := by
  apply xyz_motion
  let s : Finset (Fin 6) := {0, 1, 2}
  have x := Block.var (s := s) 0 (by decide)
  have y := Block.var (s := s) 1 (by decide)
  have z := Block.var (s := s) 2 (by decide)
  have h₂ : Block s 0 2 := by simpa only [Nat.cast_ofNat] using Block.num s 2
  exact ((((z.sub x).sub (h₂.mul y)).mul (Block.const s (1/3))).pow 6).sub (z.pow 6)

theorem extra_motion : extra ∈ motions := by
  apply abz_motion
  · let s : Finset (Fin 6) := {2, 3, 4}
    have z := Block.var (s := s) 2 (by decide)
    have a := Block.var (s := s) 3 (by decide)
    have b := Block.var (s := s) 4 (by decide)
    have h₃ : Block s 0 3 := by simpa only [Nat.cast_ofNat] using Block.num s 3
    have h₅ : Block s 0 5 := by simpa only [Nat.cast_ofNat] using Block.num s 5
    exact (h₅.mul ((((z.add a).add (h₃.mul b)).pow 6).add
      (((z.sub a).sub (h₃.mul b)).pow 6))).mul (Block.const s (1/823543))
  · simp [extra, signAB, map_ofNat, sub_eq_add_neg, add_comm]

theorem model_family : ∃ r : Base → ℂ, model = family r := by
  obtain ⟨r, hr⟩ := motions.add_mem shifted_motion extra_motion
  change perturb r = _ at hr
  refine ⟨r, ?_⟩
  rw [family, hr]
  simp [model, Fin.sum_univ_succ]
  abel

def L : Poly ℂ := X 0 + 2 * X 1 + 3 * X 2

def replace (p : Poly ℂ) : Poly ℂ →ₐ[ℂ] Poly ℂ :=
  aeval fun i ↦ if i = 2 then p else X i

@[simp] theorem replace_X (p : Poly ℂ) (i : Fin 6) :
    replace p (X i) = if i = 2 then p else X i := aeval_X _ _

@[simp] theorem replace_C (p : Poly ℂ) (c : ℂ) :
    replace p (C c) = C c := (replace p).commutes c

theorem three : 3 * C (1/3 : ℂ) = (1 : Poly ℂ) := by
  rw [show (3 : Poly ℂ) = C (3 : ℂ) from (map_ofNat _ _).symm, ← map_mul]
  norm_num

theorem replace_inj : Function.Injective (replace L) := by
  have he : (replace shifted).comp (replace L) = AlgHom.id ℂ (Poly ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = 2
    · subst i
      simp only [AlgHom.comp_apply, replace_X, ↓reduceIte, AlgHom.id_apply]
      simp [L, shifted, map_ofNat, -one_div]
      linear_combination (X 2 - X 0 - 2*X 1) * three
    · simp [hi]
  exact Function.LeftInverse.injective (g := replace shifted) (fun p ↦ DFunLike.congr_fun he p)

theorem replace_shifted : replace L shifted = X 2 := by
  simp [shifted, L, map_ofNat, -one_div]
  linear_combination (X 2) * three

theorem replace_model : replace L model = F := by
  simp [model, replace_shifted, extra, F, map_ofNat]
  rfl

theorem replace_A : replace L A = A := by simp [A]

def inverseJac (j i : Fin 6) : ℂ :=
  if j = 2 then ![-1/3, -2/3, 1/3, 0, 0, 0] i else if j = i then 1 else 0

theorem inverseJac_spec (i k : Fin 6) :
    (∑ j, C (inverseJac j i) * partialD ℂ j (replace L (X k))) = if k = i then 1 else 0 := by
  by_cases hk : k = 2
  · subst k
    rw [replace_X, ite_eq_left rfl]
    have hL : L = X 0 + C 2 * X 1 + C 3 * X 2 := by simp [L, map_ofNat]
    rw [hL]
    simp only [Fin.sum_univ_succ, Derivation.leibniz, map_add, partialD_C, partialD_X,
      smul_eq_mul, mul_zero, add_zero]
    fin_cases i <;> norm_num [inverseJac, ← map_add, ← map_mul]
  · rw [replace_X, ite_eq_right hk, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [inverseJac, hk, apply_ite]
    · intro j _ hj
      simp [Ne.symm hj]

theorem model_ne : model ≠ 0 := by
  intro h
  apply PowerInput.prime_F.ne_zero
  rw [← replace_model, h, map_zero]

theorem source : Pure (6, 1, 0) A :=
  (((pure_X 0).pow 3).mul ((pure_X 3).pow 3)).regrade (by simp [varWt, wt]; decide)

/-- The special member is the prescribed equation after the linear pullback. -/
theorem pullback (seed : SeedInput) :
    A ∈ atPole (FractionRing (Poly ℂ)) F 2 := by
  obtain ⟨r, hr⟩ := model_family
  have h : A ∈ atPole (FractionRing (Poly ℂ)) model 2 :=
    PowerProof.ordinary _ seed r _ _ hr model_ne source
  have ht := pull _ replace_inj inverseJac inverseJac_spec h
  rwa [replace_model, replace_A] at ht

theorem certificate (seed : SeedInput) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨v, hv⟩ := pullback seed
  exact DoubleOctic.PoleReduction.certificate PowerInput.degree_F PowerInput.degree_A
    PowerInput.prime_F v hv

end
end Power.Target
