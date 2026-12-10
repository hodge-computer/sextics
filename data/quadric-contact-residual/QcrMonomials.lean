import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadric-contact residual: orbit bases and universal sextic

The arrays are the max-lex representatives in the supplied Pillar 1 data.
The three odd layers have ordinary hypersurface poles 2, 3, and 4.
-/

set_option autoImplicit false

namespace QcrMonomials

open MvPolynomial
open scoped BigOperators

abbrev Tuple := Fin 6 → ℕ
abbrev Exp := Fin 6 →₀ ℕ

noncomputable def toExp (a : Tuple) : Exp := Finsupp.equivFunOnFinite.symm a

@[simp] theorem toExp_apply (a : Tuple) (i : Fin 6) : toExp a i = a i := rfl

theorem toExp_injective : Function.Injective toExp :=
  Finsupp.equivFunOnFinite.symm.injective

theorem toExp_add (a b : Tuple) : toExp (a + b) = toExp a + toExp b := by
  ext i; rfl

theorem toExp_zero : toExp (0 : Tuple) = 0 := by
  ext i; rfl

theorem toExp_single (i : Fin 6) (n : ℕ) :
    toExp (Function.update (fun _ ↦ 0) i n) = Finsupp.single i n := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

def totalDeg (a : Tuple) : ℕ := a 0 + a 1 + a 2 + a 3 + a 4 + a 5

def yParity (a : Tuple) : ℕ := (a 3 + a 4 + a 5) % 2

def pairedEven (a : Tuple) : Prop :=
  (a 0 + a 3) % 2 = 0 ∧ (a 1 + a 4) % 2 = 0 ∧ (a 2 + a 5) % 2 = 0

instance (a : Tuple) : Decidable (pairedEven a) := by
  unfold pairedEven; infer_instance

/-- Strict lexicographic order, starting at coordinate zero. -/
def lexLt (a b : Tuple) : Prop :=
  ∃ i : Fin 6, (∀ j : Fin 6, j < i → a j = b j) ∧ a i < b i

instance (a b : Tuple) : Decidable (lexLt a b) := by
  unfold lexLt; infer_instance

theorem lexLt_add_right {a b c : Tuple} (h : lexLt a b) : lexLt (a + c) (b + c) := by
  obtain ⟨i, he, hl⟩ := h
  exact ⟨i, fun j hj ↦ congrArg (fun n ↦ n + c j) (he j hj), Nat.add_lt_add_right hl _⟩

theorem lexLt_irrefl (a : Tuple) : ¬ lexLt a a := by
  rintro ⟨i, _, hi⟩
  exact (Nat.lt_irrefl _ hi)

theorem lexLt_asymm {a b : Tuple} (h : lexLt a b) : ¬ lexLt b a := by
  obtain ⟨i, he, hl⟩ := h
  rintro ⟨j, hf, hm⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (Nat.lt_irrefl _ (hf i hij ▸ hl))
  · exact (Nat.lt_asymm hl hm)
  · exact (Nat.lt_irrefl _ (he j hji ▸ hm))

theorem lexLt_trans {a b c : Tuple} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  obtain ⟨i, he, hl⟩ := hab
  obtain ⟨j, hf, hm⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk ↦ (he k hk).trans (hf k (hk.trans hij)), hf i hij ▸ hl⟩
  · exact ⟨i, fun k hk ↦ (he k hk).trans (hf k hk), hl.trans hm⟩
  · exact ⟨j, fun k hk ↦ (he k (hk.trans hji)).trans (hf k hk), he j hji ▸ hm⟩

theorem injective_of_lex {n : ℕ} (B : Fin n → Tuple)
    (hB : ∀ i j, i < j → lexLt (B i) (B j)) : Function.Injective B := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · have ht := hB i j hij
    rw [h] at ht
    exact (lexLt_irrefl _ ht).elim
  · rfl
  · have ht := hB j i hji
    rw [h] at ht
    exact (lexLt_irrefl _ ht).elim

def sw0 (a : Tuple) : Tuple := ![a 3, a 1, a 2, a 0, a 4, a 5]
def sw1 (a : Tuple) : Tuple := ![a 0, a 4, a 2, a 3, a 1, a 5]

def orbitList (a : Tuple) : List Tuple := [a, sw0 a, sw1 a, sw0 (sw1 a)]
def orbitFinset (a : Tuple) : Finset Tuple := {a, sw0 a, sw1 a, sw0 (sw1 a)}

theorem orbitList_toFinset (a : Tuple) : (orbitList a).toFinset = orbitFinset a := by
  simp [orbitList, orbitFinset]

theorem sw0_sw0 (a : Tuple) : sw0 (sw0 a) = a := by
  funext i; fin_cases i <;> rfl

theorem sw1_sw1 (a : Tuple) : sw1 (sw1 a) = a := by
  funext i; fin_cases i <;> rfl

theorem sw0_sw1 (a : Tuple) : sw0 (sw1 a) = sw1 (sw0 a) := by
  funext i; fin_cases i <;> rfl

/-- Max-lex representative of a pair-swap orbit. -/
def canonical (a : Tuple) : Tuple :=
  ![max (a 0) (a 3), max (a 1) (a 4), a 2,
    min (a 0) (a 3), min (a 1) (a 4), a 5]

theorem canonical_sw0 (a : Tuple) : canonical (sw0 a) = canonical a := by
  funext i; fin_cases i <;> simp [canonical, sw0, max_comm, min_comm]

theorem canonical_sw1 (a : Tuple) : canonical (sw1 a) = canonical a := by
  funext i; fin_cases i <;> simp [canonical, sw1, max_comm, min_comm]

theorem canonical_of_mem {a b : Tuple} (hb : b ∈ orbitFinset a) :
    canonical b = canonical a := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · rfl
  · exact canonical_sw0 a
  · exact canonical_sw1 a
  · rw [canonical_sw0, canonical_sw1]

theorem orbit_disjoint_of_canonical {n : ℕ} (B : Fin n → Tuple)
    (hc : ∀ i, canonical (B i) = B i) (hi : Function.Injective B)
    (i j : Fin n) (hij : i ≠ j) : Disjoint (orbitFinset (B i)) (orbitFinset (B j)) := by
  rw [Finset.disjoint_left]
  intro m hmi hmj
  apply hij
  apply hi
  exact (hc i).symm.trans ((canonical_of_mem hmi).symm.trans
    ((canonical_of_mem hmj).trans (hc j)))

def B6 : Fin 33 → Tuple :=
  ![![0, 0, 3, 0, 0, 3],
    ![0, 1, 0, 0, 1, 4],
    ![0, 1, 2, 0, 1, 2],
    ![0, 1, 4, 0, 1, 0],
    ![0, 2, 1, 0, 0, 3],
    ![0, 2, 1, 0, 2, 1],
    ![0, 2, 3, 0, 0, 1],
    ![0, 3, 0, 0, 1, 2],
    ![0, 3, 0, 0, 3, 0],
    ![0, 3, 2, 0, 1, 0],
    ![0, 4, 1, 0, 0, 1],
    ![1, 0, 0, 1, 0, 4],
    ![1, 0, 2, 1, 0, 2],
    ![1, 0, 4, 1, 0, 0],
    ![1, 1, 1, 1, 1, 1],
    ![1, 2, 0, 1, 0, 2],
    ![1, 2, 0, 1, 2, 0],
    ![1, 2, 2, 1, 0, 0],
    ![1, 4, 0, 1, 0, 0],
    ![2, 0, 1, 0, 0, 3],
    ![2, 0, 1, 2, 0, 1],
    ![2, 0, 3, 0, 0, 1],
    ![2, 1, 0, 0, 1, 2],
    ![2, 1, 0, 2, 1, 0],
    ![2, 1, 2, 0, 1, 0],
    ![2, 2, 1, 0, 0, 1],
    ![2, 3, 0, 0, 1, 0],
    ![3, 0, 0, 1, 0, 2],
    ![3, 0, 0, 3, 0, 0],
    ![3, 0, 2, 1, 0, 0],
    ![3, 2, 0, 1, 0, 0],
    ![4, 0, 1, 0, 0, 1],
    ![4, 1, 0, 0, 1, 0]]

def B12 : Fin 102 → Tuple :=
  ![![0, 3, 2, 0, 3, 4],
    ![0, 3, 4, 0, 1, 4],
    ![0, 3, 4, 0, 3, 2],
    ![0, 4, 1, 0, 4, 3],
    ![0, 4, 3, 0, 2, 3],
    ![0, 4, 3, 0, 4, 1],
    ![1, 2, 2, 1, 2, 4],
    ![1, 2, 4, 1, 0, 4],
    ![1, 2, 4, 1, 2, 2],
    ![1, 3, 1, 1, 3, 3],
    ![1, 3, 3, 1, 1, 3],
    ![1, 3, 3, 1, 3, 1],
    ![1, 4, 0, 1, 2, 4],
    ![1, 4, 0, 1, 4, 2],
    ![1, 4, 2, 1, 0, 4],
    ![1, 4, 2, 1, 2, 2],
    ![1, 4, 2, 1, 4, 0],
    ![1, 4, 4, 1, 0, 2],
    ![1, 4, 4, 1, 2, 0],
    ![2, 1, 2, 2, 1, 4],
    ![2, 1, 4, 0, 1, 4],
    ![2, 1, 4, 2, 1, 2],
    ![2, 2, 1, 2, 2, 3],
    ![2, 2, 3, 0, 2, 3],
    ![2, 2, 3, 2, 0, 3],
    ![2, 2, 3, 2, 2, 1],
    ![2, 3, 0, 0, 3, 4],
    ![2, 3, 0, 2, 1, 4],
    ![2, 3, 0, 2, 3, 2],
    ![2, 3, 2, 0, 1, 4],
    ![2, 3, 2, 0, 3, 2],
    ![2, 3, 2, 2, 1, 2],
    ![2, 3, 2, 2, 3, 0],
    ![2, 3, 4, 0, 1, 2],
    ![2, 3, 4, 0, 3, 0],
    ![2, 3, 4, 2, 1, 0],
    ![2, 4, 1, 0, 2, 3],
    ![2, 4, 1, 0, 4, 1],
    ![2, 4, 1, 2, 0, 3],
    ![2, 4, 1, 2, 2, 1],
    ![2, 4, 3, 0, 0, 3],
    ![2, 4, 3, 0, 2, 1],
    ![2, 4, 3, 2, 0, 1],
    ![3, 0, 2, 3, 0, 4],
    ![3, 0, 4, 1, 0, 4],
    ![3, 0, 4, 3, 0, 2],
    ![3, 1, 1, 3, 1, 3],
    ![3, 1, 3, 1, 1, 3],
    ![3, 1, 3, 3, 1, 1],
    ![3, 2, 0, 1, 2, 4],
    ![3, 2, 0, 3, 0, 4],
    ![3, 2, 0, 3, 2, 2],
    ![3, 2, 2, 1, 0, 4],
    ![3, 2, 2, 1, 2, 2],
    ![3, 2, 2, 3, 0, 2],
    ![3, 2, 2, 3, 2, 0],
    ![3, 2, 4, 1, 0, 2],
    ![3, 2, 4, 1, 2, 0],
    ![3, 2, 4, 3, 0, 0],
    ![3, 3, 1, 1, 1, 3],
    ![3, 3, 1, 1, 3, 1],
    ![3, 3, 1, 3, 1, 1],
    ![3, 3, 3, 1, 1, 1],
    ![3, 4, 0, 1, 0, 4],
    ![3, 4, 0, 1, 2, 2],
    ![3, 4, 0, 1, 4, 0],
    ![3, 4, 0, 3, 0, 2],
    ![3, 4, 0, 3, 2, 0],
    ![3, 4, 2, 1, 0, 2],
    ![3, 4, 2, 1, 2, 0],
    ![3, 4, 2, 3, 0, 0],
    ![3, 4, 4, 1, 0, 0],
    ![4, 0, 1, 4, 0, 3],
    ![4, 0, 3, 2, 0, 3],
    ![4, 0, 3, 4, 0, 1],
    ![4, 1, 0, 2, 1, 4],
    ![4, 1, 0, 4, 1, 2],
    ![4, 1, 2, 0, 1, 4],
    ![4, 1, 2, 2, 1, 2],
    ![4, 1, 2, 4, 1, 0],
    ![4, 1, 4, 0, 1, 2],
    ![4, 1, 4, 2, 1, 0],
    ![4, 2, 1, 0, 2, 3],
    ![4, 2, 1, 2, 0, 3],
    ![4, 2, 1, 2, 2, 1],
    ![4, 2, 1, 4, 0, 1],
    ![4, 2, 3, 0, 0, 3],
    ![4, 2, 3, 0, 2, 1],
    ![4, 2, 3, 2, 0, 1],
    ![4, 3, 0, 0, 1, 4],
    ![4, 3, 0, 0, 3, 2],
    ![4, 3, 0, 2, 1, 2],
    ![4, 3, 0, 2, 3, 0],
    ![4, 3, 0, 4, 1, 0],
    ![4, 3, 2, 0, 1, 2],
    ![4, 3, 2, 0, 3, 0],
    ![4, 3, 2, 2, 1, 0],
    ![4, 3, 4, 0, 1, 0],
    ![4, 4, 1, 0, 0, 3],
    ![4, 4, 1, 0, 2, 1],
    ![4, 4, 1, 2, 0, 1],
    ![4, 4, 3, 0, 0, 1]]

def B18 : Fin 33 → Tuple :=
  ![![1, 4, 4, 1, 4, 4],
    ![2, 3, 4, 2, 3, 4],
    ![2, 4, 3, 2, 4, 3],
    ![3, 2, 4, 3, 2, 4],
    ![3, 3, 3, 3, 3, 3],
    ![3, 4, 0, 3, 4, 4],
    ![3, 4, 2, 1, 4, 4],
    ![3, 4, 2, 3, 2, 4],
    ![3, 4, 2, 3, 4, 2],
    ![3, 4, 4, 1, 2, 4],
    ![3, 4, 4, 1, 4, 2],
    ![3, 4, 4, 3, 0, 4],
    ![3, 4, 4, 3, 2, 2],
    ![3, 4, 4, 3, 4, 0],
    ![4, 1, 4, 4, 1, 4],
    ![4, 2, 3, 4, 2, 3],
    ![4, 3, 0, 4, 3, 4],
    ![4, 3, 2, 2, 3, 4],
    ![4, 3, 2, 4, 1, 4],
    ![4, 3, 2, 4, 3, 2],
    ![4, 3, 4, 0, 3, 4],
    ![4, 3, 4, 2, 1, 4],
    ![4, 3, 4, 2, 3, 2],
    ![4, 3, 4, 4, 1, 2],
    ![4, 3, 4, 4, 3, 0],
    ![4, 4, 1, 2, 4, 3],
    ![4, 4, 1, 4, 2, 3],
    ![4, 4, 1, 4, 4, 1],
    ![4, 4, 3, 0, 4, 3],
    ![4, 4, 3, 2, 2, 3],
    ![4, 4, 3, 2, 4, 1],
    ![4, 4, 3, 4, 0, 3],
    ![4, 4, 3, 4, 2, 1]]

def E36 : Fin 36 → Tuple :=
  ![![0, 0, 2, 0, 0, 4],
    ![0, 0, 4, 0, 0, 2],
    ![0, 1, 1, 0, 1, 3],
    ![0, 1, 3, 0, 1, 1],
    ![0, 2, 0, 0, 0, 4],
    ![0, 2, 0, 0, 2, 2],
    ![0, 2, 2, 0, 0, 2],
    ![0, 2, 2, 0, 2, 0],
    ![0, 2, 4, 0, 0, 0],
    ![0, 3, 1, 0, 1, 1],
    ![0, 4, 0, 0, 0, 2],
    ![0, 4, 0, 0, 2, 0],
    ![0, 4, 2, 0, 0, 0],
    ![1, 0, 1, 1, 0, 3],
    ![1, 0, 3, 1, 0, 1],
    ![1, 1, 0, 1, 1, 2],
    ![1, 1, 2, 1, 1, 0],
    ![1, 2, 1, 1, 0, 1],
    ![1, 3, 0, 1, 1, 0],
    ![2, 0, 0, 0, 0, 4],
    ![2, 0, 0, 2, 0, 2],
    ![2, 0, 2, 0, 0, 2],
    ![2, 0, 2, 2, 0, 0],
    ![2, 0, 4, 0, 0, 0],
    ![2, 1, 1, 0, 1, 1],
    ![2, 2, 0, 0, 0, 2],
    ![2, 2, 0, 0, 2, 0],
    ![2, 2, 0, 2, 0, 0],
    ![2, 2, 2, 0, 0, 0],
    ![2, 4, 0, 0, 0, 0],
    ![3, 0, 1, 1, 0, 1],
    ![3, 1, 0, 1, 1, 0],
    ![4, 0, 0, 0, 0, 2],
    ![4, 0, 0, 2, 0, 0],
    ![4, 0, 2, 0, 0, 0],
    ![4, 2, 0, 0, 0, 0]]

def E40 : Fin 40 → Tuple :=
  ![![0, 0, 0, 0, 0, 6],
    ![0, 0, 2, 0, 0, 4],
    ![0, 0, 4, 0, 0, 2],
    ![0, 0, 6, 0, 0, 0],
    ![0, 1, 1, 0, 1, 3],
    ![0, 1, 3, 0, 1, 1],
    ![0, 2, 0, 0, 0, 4],
    ![0, 2, 0, 0, 2, 2],
    ![0, 2, 2, 0, 0, 2],
    ![0, 2, 2, 0, 2, 0],
    ![0, 2, 4, 0, 0, 0],
    ![0, 3, 1, 0, 1, 1],
    ![0, 4, 0, 0, 0, 2],
    ![0, 4, 0, 0, 2, 0],
    ![0, 4, 2, 0, 0, 0],
    ![0, 6, 0, 0, 0, 0],
    ![1, 0, 1, 1, 0, 3],
    ![1, 0, 3, 1, 0, 1],
    ![1, 1, 0, 1, 1, 2],
    ![1, 1, 2, 1, 1, 0],
    ![1, 2, 1, 1, 0, 1],
    ![1, 3, 0, 1, 1, 0],
    ![2, 0, 0, 0, 0, 4],
    ![2, 0, 0, 2, 0, 2],
    ![2, 0, 2, 0, 0, 2],
    ![2, 0, 2, 2, 0, 0],
    ![2, 0, 4, 0, 0, 0],
    ![2, 1, 1, 0, 1, 1],
    ![2, 2, 0, 0, 0, 2],
    ![2, 2, 0, 0, 2, 0],
    ![2, 2, 0, 2, 0, 0],
    ![2, 2, 2, 0, 0, 0],
    ![2, 4, 0, 0, 0, 0],
    ![3, 0, 1, 1, 0, 1],
    ![3, 1, 0, 1, 1, 0],
    ![4, 0, 0, 0, 0, 2],
    ![4, 0, 0, 2, 0, 0],
    ![4, 0, 2, 0, 0, 0],
    ![4, 2, 0, 0, 0, 0],
    ![6, 0, 0, 0, 0, 0]]

def tangentIdx : Fin 36 → Fin 40 :=
  ![1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
      29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

theorem E40_tangentIdx : ∀ m, E40 (tangentIdx m) = E36 m := by decide +kernel
theorem tangentIdx_injective : Function.Injective tangentIdx := by decide +kernel

abbrev Label := Fin 33 ⊕ Fin 102 ⊕ Fin 33

def labelTuple : Label → Tuple
  | .inl i => B6 i
  | .inr (.inl i) => B12 i
  | .inr (.inr i) => B18 i

def labelPole : Label → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

theorem B6_deg : ∀ i, totalDeg (B6 i) = 6 := by decide +kernel
theorem B6_odd : ∀ i, yParity (B6 i) = 1 := by decide +kernel
theorem B6_pairedEven : ∀ i, pairedEven (B6 i) := by decide +kernel
theorem B6_le_four : ∀ i k, B6 i k ≤ 4 := by decide +kernel
theorem B6_strictMono : ∀ i j, i < j → lexLt (B6 i) (B6 j) := by decide +kernel

theorem B6_injective : Function.Injective B6 :=
  injective_of_lex B6 B6_strictMono

theorem B6_canonical : ∀ i, canonical (B6 i) = B6 i := by decide +kernel

theorem B6_orbit_disjoint : ∀ i j, i ≠ j →
    Disjoint (orbitFinset (B6 i)) (orbitFinset (B6 j)) :=
  orbit_disjoint_of_canonical B6 B6_canonical B6_injective

theorem B12_deg : ∀ i, totalDeg (B12 i) = 12 := by decide +kernel
theorem B12_odd : ∀ i, yParity (B12 i) = 1 := by decide +kernel
theorem B12_pairedEven : ∀ i, pairedEven (B12 i) := by decide +kernel
theorem B12_le_four : ∀ i k, B12 i k ≤ 4 := by decide +kernel
theorem B12_strictMono : ∀ i j, i < j → lexLt (B12 i) (B12 j) := by decide +kernel

theorem B12_injective : Function.Injective B12 :=
  injective_of_lex B12 B12_strictMono

theorem B12_canonical : ∀ i, canonical (B12 i) = B12 i := by decide +kernel

theorem B12_orbit_disjoint : ∀ i j, i ≠ j →
    Disjoint (orbitFinset (B12 i)) (orbitFinset (B12 j)) :=
  orbit_disjoint_of_canonical B12 B12_canonical B12_injective

theorem B18_deg : ∀ i, totalDeg (B18 i) = 18 := by decide +kernel
theorem B18_odd : ∀ i, yParity (B18 i) = 1 := by decide +kernel
theorem B18_pairedEven : ∀ i, pairedEven (B18 i) := by decide +kernel
theorem B18_le_four : ∀ i k, B18 i k ≤ 4 := by decide +kernel
theorem B18_strictMono : ∀ i j, i < j → lexLt (B18 i) (B18 j) := by decide +kernel

theorem B18_injective : Function.Injective B18 :=
  injective_of_lex B18 B18_strictMono

theorem B18_canonical : ∀ i, canonical (B18 i) = B18 i := by decide +kernel

theorem B18_orbit_disjoint : ∀ i j, i ≠ j →
    Disjoint (orbitFinset (B18 i)) (orbitFinset (B18 j)) :=
  orbit_disjoint_of_canonical B18 B18_canonical B18_injective

theorem E36_deg : ∀ i, totalDeg (E36 i) = 6 := by decide +kernel
theorem E36_even : ∀ i, yParity (E36 i) = 0 := by decide +kernel
theorem E36_pairedEven : ∀ i, pairedEven (E36 i) := by decide +kernel
theorem E36_le_four : ∀ i k, E36 i k ≤ 4 := by decide +kernel
theorem E36_strictMono : ∀ i j, i < j → lexLt (E36 i) (E36 j) := by decide +kernel

theorem E36_injective : Function.Injective E36 :=
  injective_of_lex E36 E36_strictMono

theorem E36_canonical : ∀ i, canonical (E36 i) = E36 i := by decide +kernel

theorem E36_orbit_disjoint : ∀ i j, i ≠ j →
    Disjoint (orbitFinset (E36 i)) (orbitFinset (E36 j)) :=
  orbit_disjoint_of_canonical E36 E36_canonical E36_injective

theorem E40_deg : ∀ i, totalDeg (E40 i) = 6 := by decide +kernel
theorem E40_even : ∀ i, yParity (E40 i) = 0 := by decide +kernel
theorem E40_pairedEven : ∀ i, pairedEven (E40 i) := by decide +kernel
theorem E40_le_six : ∀ i k, E40 i k ≤ 6 := by decide +kernel
theorem E40_strictMono : ∀ i j, i < j → lexLt (E40 i) (E40 j) := by decide +kernel

theorem E40_injective : Function.Injective E40 :=
  injective_of_lex E40 E40_strictMono

theorem E40_canonical : ∀ i, canonical (E40 i) = E40 i := by decide +kernel

theorem E40_orbit_disjoint : ∀ i j, i ≠ j →
    Disjoint (orbitFinset (E40 i)) (orbitFinset (E40 j)) :=
  orbit_disjoint_of_canonical E40 E40_canonical E40_injective

theorem labelTuple_le_four (s : Label) (k : Fin 6) : labelTuple s k ≤ 4 := by
  rcases s with i | (i | i)
  · exact B6_le_four i k
  · exact B12_le_four i k
  · exact B18_le_four i k

theorem labelTuple_odd (s : Label) : yParity (labelTuple s) = 1 := by
  rcases s with i | (i | i)
  · exact B6_odd i
  · exact B12_odd i
  · exact B18_odd i

theorem labelTuple_deg (s : Label) : totalDeg (labelTuple s) = 6 * (labelPole s - 1) := by
  rcases s with i | (i | i)
  · exact B6_deg i
  · exact B12_deg i
  · exact B18_deg i

theorem labelTuple_pairedEven (s : Label) : pairedEven (labelTuple s) := by
  rcases s with i | (i | i)
  · exact B6_pairedEven i
  · exact B12_pairedEven i
  · exact B18_pairedEven i

theorem labelTuple_injective : Function.Injective labelTuple := by
  rintro (a | (a | a)) (b | (b | b)) h
  · exact congrArg Sum.inl (B6_injective h)
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B6_deg, B12_deg] at hd
    omega
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B6_deg, B18_deg] at hd
    omega
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B12_deg, B6_deg] at hd
    omega
  · exact congrArg (fun i ↦ Sum.inr (Sum.inl i)) (B12_injective h)
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B12_deg, B18_deg] at hd
    omega
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B18_deg, B6_deg] at hd
    omega
  · have hd := congrArg totalDeg h
    simp only [labelTuple, B18_deg, B12_deg] at hd
    omega
  · exact congrArg (fun i ↦ Sum.inr (Sum.inr i)) (B18_injective h)

/-- Multiplicity at a specified representative, with duplicate orbit elements removed. -/
def orbitMult (e a b : Tuple) : ℕ :=
  (((orbitFinset e).product (orbitFinset a)).filter (fun p ↦ p.1 + p.2 = b)).card

theorem orbitMult_le_four (e a b : Tuple) : orbitMult e a b ≤ 4 := by
  let s := ((orbitFinset e).product (orbitFinset a)).filter (fun p ↦ p.1 + p.2 = b)
  have h : s.card ≤ (orbitFinset e).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq he
      apply Prod.ext he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      funext i
      have h1 := congrFun hp' i
      have h2 := congrFun hq' i
      have h3 := congrFun he i
      change p.1 i + p.2 i = b i at h1
      change q.1 i + q.2 i = b i at h2
      omega
  exact h.trans Finset.card_le_four

def upMult (e : Fin 36) (a : Fin 33) (b : Fin 102) : ℕ :=
  orbitMult (E36 e) (B6 a) (B12 b)

def dnMult (e : Fin 36) (b : Fin 102) (c : Fin 33) : ℕ :=
  orbitMult (E36 e) (B12 b) (B18 c)

theorem upMult_le_four (e : Fin 36) (a : Fin 33) (b : Fin 102) : upMult e a b ≤ 4 :=
  orbitMult_le_four _ _ _

theorem dnMult_le_four (e : Fin 36) (b : Fin 102) (c : Fin 33) : dnMult e b c ≤ 4 :=
  orbitMult_le_four _ _ _

def compMult (e f : Fin 36) (a c : Fin 33) : ℕ :=
  ∑ b : Fin 102, upMult e a b * dnMult f b c

def revCompMult (e f : Fin 36) (c a : Fin 33) : ℕ :=
  ∑ b : Fin 102, dnMult e b c * upMult f a b

noncomputable section Polynomials

def orbitPoly (R : Type*) [CommRing R] (a : Tuple) : MvPolynomial (Fin 6) R :=
  ∑ m ∈ orbitFinset a, monomial (toExp m) 1

theorem monomial_toExp (R : Type*) [CommRing R] (a : Tuple) :
    monomial (toExp a) (1 : R) = ∏ i : Fin 6, X i ^ a i := by
  have h : Finsupp.indicator Finset.univ (fun i _ ↦ a i) = toExp a := by
    ext i; simp
  simpa only [h] using (MvPolynomial.prod_X_pow a Finset.univ).symm

theorem orbitPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : Tuple) : map φ (orbitPoly R a) = orbitPoly S a := by
  simp only [orbitPoly, map_sum, map_monomial, map_one]

def universalF (R : Type*) [CommRing R] :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 40) R) :=
  ∑ e : Fin 40, C (X e : MvPolynomial (Fin 40) R) *
    orbitPoly (MvPolynomial (Fin 40) R) (E40 e)

def fermatF (R : Type*) [CommRing R] : MvPolynomial (Fin 6) R :=
  ∑ i : Fin 6, X i ^ 6

def fermatPoint (R : Type*) [CommRing R] (e : Fin 40) : R :=
  if e ∈ ({0, 3, 15, 39} : Finset (Fin 40)) then 1 else 0

private theorem fermat_orbit_0 : orbitFinset (E40 0) =
    {![0, 0, 0, 0, 0, 6]} := by decide +kernel

private theorem fermat_poly_0 (R : Type*) [CommRing R] :
    orbitPoly R (E40 0) = X 5 ^ 6 := by
  rw [orbitPoly, fermat_orbit_0]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem fermat_orbit_3 : orbitFinset (E40 3) =
    {![0, 0, 6, 0, 0, 0]} := by decide +kernel

private theorem fermat_poly_3 (R : Type*) [CommRing R] :
    orbitPoly R (E40 3) = X 2 ^ 6 := by
  rw [orbitPoly, fermat_orbit_3]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem fermat_orbit_15 : orbitFinset (E40 15) =
    {![0, 0, 0, 0, 6, 0], ![0, 6, 0, 0, 0, 0]} := by decide +kernel

private theorem fermat_poly_15 (R : Type*) [CommRing R] :
    orbitPoly R (E40 15) = X 4 ^ 6 + X 1 ^ 6 := by
  rw [orbitPoly, fermat_orbit_15]
  simp [monomial_toExp, Fin.prod_univ_succ]

private theorem fermat_orbit_39 : orbitFinset (E40 39) =
    {![0, 0, 0, 6, 0, 0], ![6, 0, 0, 0, 0, 0]} := by decide +kernel

private theorem fermat_poly_39 (R : Type*) [CommRing R] :
    orbitPoly R (E40 39) = X 3 ^ 6 + X 0 ^ 6 := by
  rw [orbitPoly, fermat_orbit_39]
  simp [monomial_toExp, Fin.prod_univ_succ]

theorem map_universalF_fermat (R : Type*) [CommRing R] :
    map (eval (fermatPoint R)) (universalF R) = fermatF R := by
  simp only [universalF, map_sum, map_mul, map_C, eval_X, orbitPoly_map]
  let S : Finset (Fin 40) := {0, 3, 15, 39}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · simp [S, fermatPoint, fermat_poly_0, fermat_poly_3, fermat_poly_15,
      fermat_poly_39, fermatF, Fin.sum_univ_succ]
    ring
  · intro e _ he
    have hz : fermatPoint R e = 0 := by
      change (if e ∈ S then (1 : R) else 0) = 0
      simp only [he, ↓reduceIte]
    rw [hz, map_zero, zero_mul]

/-- The supplied sorted data place the protected source at index 28. -/
theorem B6_source_index : B6 (28 : Fin 33) = ![3, 0, 0, 3, 0, 0] := by decide +kernel

private theorem source_orbit : orbitFinset (B6 (28 : Fin 33)) =
    {![3, 0, 0, 3, 0, 0]} := by decide +kernel

/-- The target source orbit is a singleton over every commutative ring. -/
theorem orbitPoly_source (R : Type*) [CommRing R] :
    orbitPoly R (B6 (28 : Fin 33)) = X 0 ^ 3 * X 3 ^ 3 := by
  rw [orbitPoly, source_orbit]
  simp [monomial_toExp, Fin.prod_univ_succ]

def targetPointQ : Fin 40 → ℚ := fun e ↦
  match e.val with
  | 0 => 1 / 1
  | 3 => 1 / 1
  | 15 => 1 / 1
  | 18 => 10 / 7
  | 19 => 5 / 7
  | 24 => 5 / 1
  | 27 => 5 / 1
  | 29 => 5 / 1
  | 36 => 5 / 1
  | 39 => 1 / 1
  | _ => 0

end Polynomials

end QcrMonomials
