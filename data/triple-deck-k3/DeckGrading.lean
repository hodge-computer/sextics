import HodgeComputer.Constructions.DoubleOctic.Specializes
import HodgeComputer.Constructions.DoubleOctic.Differential

/-!
# Weighted monomials on the threefold

This adapts the graded polynomial and label arguments of the DoubleOctic library
to the grading by weighted degree and the fourth-root action (0,0,2,1,−1).
-/

namespace Deck.Grading

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection
noncomputable section

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 5) K
abbrev Exp := Fin 5 →₀ ℕ
abbrev Grade := ℤ × ZMod 4

/-- The bidegree of a monomial. -/
def wt (a : Exp) : Grade :=
  (2 * ((a 0 : ℤ) + a 1 + a 2) + 3 * ((a 3 : ℤ) + a 4),
    2 * (a 2 : ZMod 4) + a 3 - a 4)

def degree : Grade := (12, 0)

def varWt (i : Fin 5) : Grade := wt (Finsupp.single i 1)

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]

@[simp] theorem wt_add (a b : Exp) : wt (a+b) = wt a + wt b := by
  ext <;> simp only [wt, Prod.fst_add, Prod.snd_add, Finsupp.add_apply,
    Nat.cast_add] <;> ring

@[simp] theorem wt_single (i : Fin 5) (n : ℕ) : wt (Finsupp.single i n) = n • varWt i := by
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

theorem pure_X (i : Fin 5) : Pure (varWt i) (X i : Poly K) :=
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

theorem Pure.partialD (hp : Pure g p) (i : Fin 5) :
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

end
end Deck.Grading

namespace Deck.Labels
open MvPolynomial Module Deck.Grading DoubleOctic.Specializes
noncomputable section

abbrev Label (g : Grade) := {a : Exp // wt a = g}

theorem bound {g : Grade} (a : Label g) (i : Fin 5) : a.val i < g.1.toNat + 1 := by
  have h := congrArg Prod.fst a.property
  simp only [wt] at h
  fin_cases i <;> dsimp <;> omega

instance (g : Grade) : Fintype (Label g) :=
  Fintype.ofInjective (fun a : Label g => fun i => (⟨a.val i, bound a i⟩ : Fin (g.1.toNat+1)))
    fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

variable {g : Grade} {K : Type*} [Field K]

/-- Assemble all coefficients in one homogeneous sign space. -/
def assemble (g : Grade) : (Label g → K) →ₗ[K] Poly K where
  toFun v := ∑ a : Label g, monomial a.val (v a)
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_monomial]

theorem pure_assemble (v : Label g → K) : Pure g (assemble g v) := by
  apply pure_sum
  intro a _
  have h := pure_monomial a.val (v a)
  rwa [a.property] at h

theorem coeff_assemble (v : Label g → K) (a : Label g) :
    (assemble g v).coeff a.val = v a := by
  classical
  change (∑ b : Label g, monomial b.val (v b)).coeff a.val = _
  rw [coeff_sum]
  simp only [coeff_monomial, Subtype.val_inj]
  simp

theorem assemble_coeff {p : Poly K} (hp : Pure g p) :
    assemble g (fun a => p.coeff a.val) = p := by
  ext a
  by_cases h : wt a = g
  · exact coeff_assemble _ ⟨a, h⟩
  · rw [pure_assemble _ _ h, hp _ h]

/-- Coordinates in the monomial basis. -/
def coordinates (K : Type*) [Field K] (g : Grade) : piece K g ≃ₗ[K] (Label g → K) where
  toFun p a := p.val.coeff a.val
  map_add' _ _ := rfl
  map_smul' c p := by ext a; exact coeff_smul _ _ _
  invFun v := ⟨assemble g v, pure_assemble v⟩
  left_inv p := Subtype.ext (assemble_coeff p.property)
  right_inv v := funext (coeff_assemble v)

instance (K : Type*) [Field K] (g : Grade) : Module.Finite K (piece K g) :=
  Module.Finite.equiv (coordinates K g).symm

def coefficients (g : Grade) (p : Poly K) : Label g → K := fun i => p.coeff i.val

theorem coefficients_injective {g : Grade} {p q : Poly K} (hp : Pure g p) (hq : Pure g q)
    (h : coefficients g p = coefficients g q) : p = q :=
  (assemble_coeff hp).symm.trans ((congrArg (assemble g) h).trans (assemble_coeff hq))

variable {L : Type*} [Field L] [Algebra K L]

theorem assemble_rel (t : Test K L) {g : Grade} {v : Label g → L} {w : Label g → K}
    (h : ∀ i, t.rel (v i) (w i)) : t.Poly (assemble g v) (assemble g w) := by
  intro a
  by_cases he : wt a = g
  · exact (coeff_assemble v ⟨a, he⟩).symm ▸
      (coeff_assemble w ⟨a, he⟩).symm ▸ h ⟨a, he⟩
  · rw [pure_assemble _ _ he, pure_assemble _ _ he]
    exact t.zeros

abbrev Base := Label degree ⊕ Empty

end
end Deck.Labels
