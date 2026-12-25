import Proposal.PfChartDirections

/-!
# The presentation chart and its two tangent fields

Use the columns of the inverse Jacobian as integral directions.
Reduction of the resulting Jacobian is the identity. In particular the
two vertical derivations on the rational function field commute and their
values on all forty-two coefficients specialize to the last two directions.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Matrix Power.Place
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
noncomputable section

def index : Parameters ≃ Fin 42 := finSumFinEquiv

theorem free_rows : ∀ (i : Fin 42) (j : Fin 2),
    (frame i (j.natAdd 40) : ZMod 7) = if j.natAdd 40 = i then 1 else 0 := by
  decide +kernel

variable (L : Type) [Field L] [CharZero L]
  [Algebra (MvPolynomial Parameters ℚ) L] [IsFractionRing (MvPolynomial Parameters ℚ) L]

def entry (a : Fin 42) : localAt Parameters L :=
  center a + ∑ i : Parameters, (frame (index i) a : localAt Parameters L) * raw L i

def coord : Parameters → localAt Parameters L :=
  Sum.elim (output (entry L)) (fun i => entry L (i.natAdd 40))

omit [CharZero L] in
@[simp] theorem at_zero (a : Fin 42) :
    π Parameters L (entry L a) = (center a : ZMod 7) := by
  simp [entry]

theorem pd_entry (i : Parameters) (a : Fin 42) :
    pd L i (entry L a) = (frame (index i) a : localAt Parameters L) := by
  have dz (n : ℤ) : pd L i n = 0 := by simp
  simp only [entry, map_add, map_sum, Derivation.leibniz, smul_eq_mul, dz,
    mul_zero, zero_add, add_zero, pd_raw, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

def jet (v : Parameters → ZMod 7) : localAt Parameters L →+* Jet where
  toFun x := (π Parameters L x, ∑ i, v i * π Parameters L (pd L i x))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add (π Parameters L) x y
    · change (∑ i, v i * π Parameters L (pd L i (x + y))) =
        (∑ i, v i * π Parameters L (pd L i x)) + (∑ i, v i * π Parameters L (pd L i y))
      simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (π Parameters L) x y
    · change (∑ i, v i * π Parameters L (pd L i (x * y))) =
        π Parameters L x * (∑ i, v i * π Parameters L (pd L i y)) +
        (∑ i, v i * π Parameters L (pd L i x)) * π Parameters L y
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring

theorem jet_fst (v : Parameters → ZMod 7) (x : localAt Parameters L) :
    (jet L v x).fst = π Parameters L x := rfl

theorem jet_snd (v : Parameters → ZMod 7) (x : localAt Parameters L) :
    (jet L v x).snd = ∑ i, v i * π Parameters L (pd L i x) := rfl

theorem jet_basis (i : Parameters) (x : localAt Parameters L) :
    (jet L (Pi.single i 1) x).snd = π Parameters L (pd L i x) := by
  rw [jet_snd]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem jet_entry (i : Parameters) :
    jet L (Pi.single i 1) ∘ entry L = motion (index i) := by
  funext a
  apply TrivSqZeroExt.ext
  · exact at_zero L a
  · rw [Function.comp_apply, jet_basis, pd_entry, map_intCast]
    rfl

theorem chart : Chart (coord L) := by
  intro i j
  simp only [← index.injective.eq_iff, ← jet_basis]
  cases j with
  | inl j =>
    change (jet L (Pi.single i 1) (output (entry L) j)).snd =
      if j.castAdd 2 = index i then 1 else 0
    rw [map_output, jet_entry]
    exact response_eq (index i) j
  | inr j =>
    change (jet L (Pi.single i 1) (entry L (j.natAdd 40))).snd =
      if j.natAdd 40 = index i then 1 else 0
    rw [jet_basis, pd_entry, map_intCast, free_rows]

/-- The two vertical fields, integral at the chosen point. -/
def vertical (i : Fin 2) :
    Derivation ℤ (localAt Parameters L) (localAt Parameters L) :=
  onRing (dual (coord L) (.inr i)) fun x hx => by simpa using (chart L).small (.inr i) 1 x hx

@[simp] theorem vertical_val (i : Fin 2) (x : localAt Parameters L) :
    (vertical L i x).val = dual (coord L) (.inr i) x.val := rfl

theorem vertical_raw (i : Fin 2) (j : Parameters) :
    π Parameters L (vertical L i (raw L j)) = if .inr i = j then 1 else 0 := by
  have he : vertical L i (raw L j) = (tangent (coord L))⁻¹ (.inr i) j :=
    Subtype.ext (dual_var _ _)
  rw [he]
  change (π Parameters L).mapMatrix (tangent (coord L))⁻¹ (.inr i) j = _
  rw [(chart L).map_inverse, Matrix.one_apply]

theorem vertical_specialization (i : Fin 2) (a : Fin 42) :
    π Parameters L (vertical L i (entry L a)) = (frame (i.natAdd 40) a : ZMod 7) := by
  have dz (k : ℤ) : vertical L i k = 0 := by simp
  simp only [entry, map_add, map_sum, Derivation.leibniz, smul_eq_mul, dz, map_mul,
    vertical_raw, map_intCast, mul_ite, mul_one, mul_zero, zero_add,
    add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

theorem vertical_fixed (i : Fin 2) (j : Fin 40) :
    dual (coord L) (.inr i) (ground (coord L) j) = 0 := by
  simp only [ground, (chart L).dual_apply, reduceCtorEq, ite_false]

theorem vertical_commute :
    Function.Commute (dual (coord L) (.inr 0)) (dual (coord L) (.inr 1)) :=
  (chart L).commute _ _

/-- The affine change of parameters is invertible, already modulo seven.
A vanishing input motion would induce a vanishing motion of every chart
coordinate by functoriality over the dual numbers. -/
def axes : Matrix Parameters Parameters ℤ :=
  Matrix.of fun i j => frame (index j) (index i)

theorem jet_coord (v : Parameters → ZMod 7) (i : Parameters) :
    (jet L v (coord L i)).snd = v i := by
  rw [jet_snd]
  simp only [chart L _ _, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include L in
theorem axes_det : axes.det ≠ 0 := by
  intro h
  have h' := congrArg (Int.castRingHom (ZMod 7)) h
  rw [RingHom.map_det, map_zero] at h'
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h'
  have hjet : jet L v ∘ entry L = jet L 0 ∘ entry L := by
    funext a
    apply TrivSqZeroExt.ext
    · simp only [Function.comp_apply, jet_fst]
    · rw [Function.comp_apply, Function.comp_apply, jet_snd, jet_snd]
      simp only [pd_entry, map_intCast, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      obtain ⟨i, rfl⟩ := index.surjective a
      have hrow := congrFun hz i
      change (∑ j, (frame (index j) (index i) : ZMod 7) * v j) = 0 at hrow
      simpa only [mul_comm] using hrow
  apply hv
  funext i
  have he : jet L v (coord L i) = jet L 0 (coord L i) := by
    cases i with
    | inl j => simp only [coord, Sum.elim_inl, map_output, hjet]
    | inr j => exact congrFun hjet _
  rw [← jet_coord L v i, ← jet_coord L 0 i, he]

end
end PfaffianCurrent.Separation.Presentation
