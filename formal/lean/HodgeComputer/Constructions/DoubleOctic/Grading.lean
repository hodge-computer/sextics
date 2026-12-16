import HodgeComputer.Constructions.DoubleOctic.Euler
import HodgeComputer.Constructions.DoubleOctic.Projection
import Mathlib.Data.ZMod.Basic

/-!
# Degree and parity of four-variable polynomials

The two pieces of the grading are ordinary total degree and the sign
under simultaneous negation of the last two variables. Integer weights
allow negative shifts in complexes and derivatives.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Grading

open MvPolynomial DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Projection
noncomputable section

abbrev Exp := Fin 4 →₀ ℕ
abbrev Grade := ℤ × ZMod 2

/-- The bidegree of a monomial. -/
def wt (a : Exp) : Grade :=
  ((a 0 : ℤ) + a 1 + a 2 + a 3, (a 2 : ZMod 2) + a 3)

def varWt (i : Fin 4) : Grade := wt (Finsupp.single i 1)

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]

@[simp] theorem wt_add (a b : Exp) : wt (a+b) = wt a + wt b := by
  ext <;> simp only [wt, Prod.fst_add, Prod.snd_add, Finsupp.add_apply,
    Nat.cast_add] <;> ring

@[simp] theorem wt_single (i : Fin 4) (n : ℕ) : wt (Finsupp.single i n) = n • varWt i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finsupp.single_add, wt_add, ih, add_smul, one_smul]; rfl

variable {K L : Type*} [Field K] [Field L]

def Pure (g : Grade) (p : Poly K) : Prop := ∀ a, wt a ≠ g → p.coeff a = 0

variable {g h : Grade} {p q : Poly K}

theorem Pure.of_mem (hp : Pure g p) {a : Exp} (ha : a ∈ p.support) : wt a = g :=
  by_contra fun hn => mem_support_iff.mp ha (hp a hn)

theorem pure_zero : Pure g (0 : Poly K) := fun _ _ => rfl

theorem pure_monomial (a : Exp) (c : K) : Pure (wt a) (monomial a c) := by
  classical
  intro b hb
  have he : a ≠ b := fun ha => hb (congrArg wt ha.symm)
  simp [coeff_monomial, he]

theorem pure_one : Pure 0 (1 : Poly K) := by
  simpa [monomial_zero'] using pure_monomial 0 (1 : K)

theorem pure_X (i : Fin 4) : Pure (varWt i) (X i : Poly K) :=
  pure_monomial _ _

theorem Pure.add (hp : Pure g p) (hq : Pure g q) : Pure g (p+q) := by
  intro a ha
  change p.coeff a + q.coeff a = 0
  rw [hp a ha, hq a ha, zero_add]

theorem Pure.neg (hp : Pure g p) : Pure g (-p) := by
  intro a ha
  rw [coeff_neg, hp a ha, neg_zero]

theorem Pure.sub (hp : Pure g p) (hq : Pure g q) : Pure g (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Pure.smul {R : Type*} [Monoid R] [DistribMulAction R K] [SMulCommClass R K K]
    (hp : Pure g p) (c : R) : Pure g (c • p) := by
  intro a ha
  rw [coeff_smul, hp a ha, smul_zero]

theorem Pure.mul (hp : Pure g p) (hq : Pure h q) : Pure (g+h) (p*q) := by
  intro a ha
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  by_cases h₁ : wt b.1 = g
  · have h₂ : wt b.2 ≠ h := by
      intro e
      apply ha
      rw [← Finset.mem_antidiagonal.mp hb, wt_add, h₁, e]
    rw [hq _ h₂, mul_zero]
  · rw [hp _ h₁, zero_mul]

theorem Pure.pow (hp : Pure g p) (n : ℕ) : Pure (n • g) (p ^ n) := by
  induction n with
  | zero => simpa using (pure_one (K := K))
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hp

theorem pure_sum {ι : Type*} (s : Finset ι) (f : ι → Poly K) (h : ∀ i ∈ s, Pure g (f i)) :
    Pure g (∑ i ∈ s, f i) := by
  intro a ha
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi a ha

theorem pure_prod {ι : Type*} (s : Finset ι) (f : ι → Poly K) (d : ι → Grade)
    (h : ∀ i, Pure (d i) (f i)) : Pure (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pure_one (K := K))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

theorem Pure.partialD (hp : Pure g p) (i : Fin 4) :
    Pure (g - varWt i) (DoubleOctic.Directions.partialD K i p) := by
  intro a ha
  change (pderiv i p).coeff a = 0
  have he : wt (a + Finsupp.single i 1) ≠ g := by
    rw [wt_add]
    exact fun h => ha (eq_sub_iff_add_eq.mpr h)
  rw [coeff_pderiv, hp _ he, zero_mul]

theorem Pure.vertical (hp : Pure g p) (d : Derivation ℤ K K) :
    Pure g (DoubleOctic.Directions.vertical d p) := by
  rw [p.as_sum, map_sum]
  apply pure_sum
  intro a ha
  rw [vertical_monomial, ← hp.of_mem ha]
  exact pure_monomial _ _

theorem Pure.map (hp : Pure g p) (i : K →+* L) : Pure g (MvPolynomial.map i p) := by
  intro a ha
  rw [coeff_map, hp a ha, map_zero]

theorem Pure.project [Algebra K L] {p : Poly L} (hp : Pure g p) (m : L →ₗ[K] K) :
    Pure g (DoubleOctic.Projection.project m p) := by
  intro a ha
  rw [project_coeff, hp a ha, map_zero]

/-- The vector subspace of one bidegree. -/
def piece (K : Type*) [Field K] (g : Grade) : Submodule K (Poly K) where
  carrier := {p | Pure g p}
  zero_mem' := pure_zero
  add_mem' := fun hp hq => Pure.add hp hq
  smul_mem' := fun c _ hp => Pure.smul hp c

/-- Extract the bidegree-g terms. -/
def cut (g : Grade) : Poly K →ₗ[K] Poly K where
  toFun p := (basisMonomials (Fin 4) K).repr.symm
    (Finsupp.filter (fun a => wt a = g) ((basisMonomials (Fin 4) K).repr p))
  map_add' x y := by rw [map_add, Finsupp.filter_add, map_add]
  map_smul' c x := by rw [map_smul, Finsupp.filter_smul, map_smul, RingHom.id_apply]

@[simp] theorem cut_coeff (g : Grade) (p : Poly K) (a : Exp) :
    (cut g p).coeff a = if wt a = g then p.coeff a else 0 := by
  exact Finsupp.filter_apply (fun a => wt a = g) p.coeff a

theorem pure_cut (g : Grade) (p : Poly K) : Pure g (cut g p) := by
  intro a ha
  simp [ha]

theorem Pure.cut_eq (hp : Pure g p) : cut g p = p := by
  ext a
  by_cases h : wt a = g
  · simp [h]
  · simp [h, hp a h]

theorem Pure.cut_mul (hp : Pure g p) (h : Grade) (q : Poly K) :
    cut h (p * q) = p * cut (h - g) q := by
  ext a
  rw [cut_coeff, coeff_mul, coeff_mul]
  split
  · rename_i ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases he : wt b.1 = g
    · rw [← Finset.mem_antidiagonal.mp hb, wt_add, he, add_comm] at ha
      simp [eq_sub_iff_add_eq.mpr ha]
    · rw [hp _ he, zero_mul, zero_mul]
  · rename_i ha
    symm
    apply Finset.sum_eq_zero
    intro b hb
    by_cases he : wt b.1 = g
    · rw [← Finset.mem_antidiagonal.mp hb, wt_add, he, add_comm] at ha
      have ht : wt b.2 ≠ h - g := mt eq_sub_iff_add_eq.mp ha
      simp [ht]
    · rw [hp _ he, zero_mul]

end
end DoubleOctic.Grading
