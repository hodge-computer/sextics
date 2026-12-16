import HodgeComputer.Constructions.DoubleOctic.LocalCalculus
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

/-!
# Four spatial derivatives and one coefficient derivative

Each derivation of the coefficient field acts on the polynomial ring
with the variables held fixed. This action commutes with all spatial
derivatives. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Directions

open MvPolynomial TrivSqZeroExt DoubleOctic.LocalCalculus
noncomputable section

variable {L σ : Type*} [CommRing L]

section Coeff

local notation "P" => MvPolynomial σ L

/-- Dual-number evaluation on all coefficients. -/
def coeffLift (σ : Type*) (d : Derivation ℤ L L) :
    MvPolynomial σ L →+* TrivSqZeroExt (MvPolynomial σ L) (MvPolynomial σ L) :=
  eval₂Hom (tangent C d) (fun i => TrivSqZeroExt.inl (X i))

theorem coeffLift_fst (d : Derivation ℤ L L) (p : P) : (coeffLift σ d p).fst = p := by
  have h : (fstHom P P P).toRingHom.comp (coeffLift σ d) = RingHom.id P := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply, coeffLift, eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply, coeffLift, eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h p

/-- Differentiate only the coefficients. -/
def vertical (d : Derivation ℤ L L) : Derivation ℤ P P := by
  refine Derivation.mk'
    ((sndHom P P).toAddMonoidHom.comp (coeffLift σ d).toAddMonoidHom).toIntLinearMap ?_
  intro x y
  change (coeffLift σ d (x * y)).snd =
    x • (coeffLift σ d y).snd + y • (coeffLift σ d x).snd
  rw [map_mul, snd_mul, coeffLift_fst, coeffLift_fst]
  change _ + (coeffLift σ d x).snd * y = _ + y * (coeffLift σ d x).snd
  rw [mul_comm _ y]

@[simp] theorem vertical_C (d : Derivation ℤ L L) (c : L) :
    vertical d (C c : P) = C (d c) := by
  change (coeffLift σ d (C c)).snd = _
  rw [coeffLift, eval₂Hom_C]
  rfl

@[simp] theorem vertical_X (d : Derivation ℤ L L) (i : σ) : vertical d (X i) = 0 := by
  change (coeffLift σ d (X i)).snd = 0
  rw [coeffLift, eval₂Hom_X']
  rfl

theorem deriv_ext {d δ : Derivation ℤ P P}
    (hC : ∀ c, d (C c) = δ (C c)) (hX : ∀ i, d (X i) = δ (X i)) : d = δ := by
  apply DFunLike.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p s hp => rw [Derivation.leibniz, Derivation.leibniz, hp, hX]

theorem vertical_smul (d : Derivation ℤ L L) (c : L) :
    (vertical (σ := σ) (c • d)) = (C c : P) • vertical (σ := σ) d := by
  apply deriv_ext <;> intro a <;> simp

theorem vertical_map_zero {K : Type*} [CommRing K] [Algebra K L]
    (d : Derivation ℤ L L) (hd : ∀ c, d (algebraMap K L c) = 0) (p : MvPolynomial σ K) :
    vertical d (MvPolynomial.map (algebraMap K L) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hd]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, map_X, Derivation.leibniz, vertical_X, hp, smul_zero, smul_zero,
      add_zero]

/-- A partial derivation viewed over the prime ring. -/
def partialD (L : Type*) [CommRing L] (i : σ) :
    Derivation ℤ (MvPolynomial σ L) (MvPolynomial σ L) :=
  (pderiv i).restrictScalars ℤ

@[simp] theorem partialD_C (i : σ) (c : L) : partialD L i (C c) = 0 := pderiv_C

@[simp] theorem partialD_X (i j : σ) [DecidableEq σ] :
    partialD L i (X j) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp only [↓reduceIte]
    exact pderiv_X_self i
  · simp only [h, ↓reduceIte]
    exact pderiv_X_of_ne h

theorem commute_of_generators (a b : Derivation ℤ P P)
    (hc : ∀ c, a (b (C c)) = b (a (C c)))
    (hx : ∀ i, a (b (X i)) = b (a (X i))) : Function.Commute a b := by
  have hz : ⁅a, b⁆ = 0 := by
    apply deriv_ext
    · intro c
      simp [Derivation.commutator_apply, hc]
    · intro i
      simp [Derivation.commutator_apply, hx]
  intro p
  have h := DFunLike.congr_fun hz p
  simpa [Derivation.commutator_apply, sub_eq_zero] using h

theorem partials_commute (i j : σ) : Function.Commute (partialD L i) (partialD L j) := by
  classical
  apply commute_of_generators
  · intro c; simp
  · intro k; simp [apply_ite]

theorem vertical_commute (d : Derivation ℤ L L) (i : σ) :
    Function.Commute (vertical d) (partialD L i) := by
  classical
  apply commute_of_generators
  · intro c; simp
  · intro k; simp [apply_ite]

end Coeff

/-- Four spatial derivatives followed by the coefficient derivative. -/
def five (d : Derivation ℤ L L) :
    Fin 5 → Derivation ℤ (MvPolynomial (Fin 4) L) (MvPolynomial (Fin 4) L) :=
  Fin.lastCases (vertical d) (fun i => partialD L i)

@[simp] theorem five_spatial (d : Derivation ℤ L L) (i : Fin 4) :
    five d i.castSucc = partialD L i := Fin.lastCases_castSucc i

@[simp] theorem five_last (d : Derivation ℤ L L) : five d (Fin.last 4) = vertical d :=
  Fin.lastCases_last

theorem five_commute (d : Derivation ℤ L L) (i j : Fin 5) : Function.Commute (five d i) (five d j) := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact Function.Commute.refl _
  · rw [five_last, five_spatial]; exact vertical_commute _ _
  · rw [five_last, five_spatial]; exact (vertical_commute _ _).symm
  · rw [five_spatial, five_spatial]; exact partials_commute _ _

end
end DoubleOctic.Directions
