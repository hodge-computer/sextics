import HodgeComputer.Constructions.DoubleOctic.Specializes
import HodgeComputer.Constructions.DoubleOctic.Differential
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus

/-!
# Grading the six-variable calculation

We adapt the graded polynomial and label arguments from the DoubleOctic
library to ordinary degree and two signs. The coordinate order is
x, y, z, a, b, p. The first sign reverses a and b, the second reverses p.
-/

namespace PowerData
open MvPolynomial ResidueCalculus
noncomputable section

def spatial (K F : Type*) [Field K] [Field F]
    [Algebra (MvPolynomial (Fin 6) K) F] [IsFractionRing (MvPolynomial (Fin 6) K) F]
    (i : Fin 6) : Derivation ℤ F F :=
  extendRingDerivation (integerPartial (R := K) i)

end
end PowerData

namespace Power.Grading

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection
noncomputable section

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K
abbrev Exp := Fin 6 →₀ ℕ
abbrev Grade := ℤ × ZMod 2 × ZMod 2

/-- The degree and the two parities of a monomial. -/
def wt (m : Exp) : Grade :=
  ((m 0 : ℤ) + m 1 + m 2 + m 3 + m 4 + m 5, (m 3 : ZMod 2) + m 4, m 5)

def degree : Grade := (6, 0, 0)

def varWt (i : Fin 6) : Grade := wt (Finsupp.single i 1)

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]

@[simp] theorem wt_add (a b : Exp) : wt (a+b) = wt a + wt b := by
  ext <;> simp only [wt, Prod.fst_add, Prod.snd_add, Finsupp.add_apply,
    Nat.cast_add] <;> ring

@[simp] theorem wt_single (i : Fin 6) (n : ℕ) : wt (Finsupp.single i n) = n • varWt i := by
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

theorem pure_X (i : Fin 6) : Pure (varWt i) (X i : Poly K) :=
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

theorem Pure.partialD (hp : Pure g p) (i : Fin 6) :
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

/-- The vector subspace of one grade. -/
def piece (K : Type*) [Field K] (g : Grade) : Submodule K (Poly K) where
  carrier := {p | Pure g p}
  zero_mem' := pure_zero
  add_mem' := fun hp hq => Pure.add hp hq
  smul_mem' := fun c _ hp => Pure.smul hp c

end
end Power.Grading

namespace Power.Labels
open MvPolynomial Module Power.Grading DoubleOctic.Specializes
noncomputable section

abbrev Label (g : Grade) := {a : Exp // wt a = g}

theorem bound {g : Grade} (a : Label g) (i : Fin 6) : a.val i < g.1.toNat + 1 := by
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

/-- Coefficients of the sextic in x, y, z. -/
abbrev AIdx := {a : Fin 3 →₀ ℕ // a 0 + a 1 + a 2 = 6}

/-- Coefficients of the sextic in a, b, z that is even in z. -/
abbrev BIdx := {a : Fin 3 →₀ ℕ // a 0 + a 1 + a 2 = 6 ∧ a 2 % 2 = 0}

/-- The two occurrences of z⁶ have separate coefficients. -/
abbrev Base := AIdx ⊕ BIdx ⊕ Unit

end
end Power.Labels

namespace Power.Grading
open MvPolynomial

theorem Pure.regrade {K : Type*} [Field K] {g j : Grade} {p : Poly K}
    (h : Pure g p) (he : g = j) : Pure j p := he ▸ h

theorem pure_C {K : Type*} [Field K] (c : K) : Pure 0 (C c : Poly K) :=
  (pure_monomial 0 c).regrade wt_zero

end Power.Grading

namespace Power.Grading
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {g : Grade} {p : Poly K}

/-- Extract the degree-g terms. -/
def cut (g : Grade) : Poly K →ₗ[K] Poly K where
  toFun p := (basisMonomials (Fin 6) K).repr.symm
    (Finsupp.filter (fun a => wt a = g) ((basisMonomials (Fin 6) K).repr p))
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
end Power.Grading
namespace Power.Labels
open Power.Grading
noncomputable section

theorem bound3 (a : AIdx) (i : Fin 3) : a.val i < 7 := by
  have h := a.property
  fin_cases i <;> dsimp <;> omega

instance : Fintype AIdx :=
  Fintype.ofInjective (fun a : AIdx ↦ fun i ↦ (⟨a.val i, bound3 a i⟩ : Fin 7))
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

instance : Fintype BIdx :=
  Fintype.ofInjective (fun a : BIdx ↦ (⟨a.val, a.property.1⟩ : AIdx))
    fun _ _ h ↦ Subtype.ext (congrArg (fun a : AIdx ↦ a.val) h)

/-- Directions of the two coefficient blocks and the single x⁴p² direction. -/
def direction : Base → Exp
  | .inl a => Finsupp.equivFunOnFinite.symm ![a.val 0, a.val 1, a.val 2, 0, 0, 0]
  | .inr (.inl b) => Finsupp.equivFunOnFinite.symm ![0, 0, b.val 2, b.val 0, b.val 1, 0]
  | .inr (.inr ()) => Finsupp.equivFunOnFinite.symm ![4, 0, 0, 0, 0, 2]

theorem direction_degree (i : Base) : wt (direction i) = degree := by
  rcases i with a | b | u <;> simp [wt, direction, degree]
  all_goals try decide
  · exact_mod_cast a.property
  rw [← Nat.cast_add (R := ZMod 2), ZMod.natCast_eq_zero_iff]
  have h := b.property
  omega

end
end Power.Labels
