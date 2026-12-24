import Proposal.CartierSeparation
import HodgeComputer.Constructions.DoubleOctic.Seed

/-!
# A two-dimensional fiber of the parameter map

Take the first coordinates of a chart as generators of the ground field.
The last two coordinate derivations kill that field. The chart supplies
commutativity as well as all the integrality needed for Cartier separation.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation
open Power.Place Power.Hasse
noncomputable section

abbrev Axis (ι : Type) := ι ⊕ Fin 2
abbrev Parameters := Axis (Fin 40)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L : Type} [Field L] [CharZero L] [Algebra (MvPolynomial (Axis ι) ℚ) L]
  [IsFractionRing (MvPolynomial (Axis ι) ℚ) L]
  {y : Axis ι → localAt (Axis ι) L}

/-- The base coordinates. -/
def ground (y : Axis ι → localAt (Axis ι) L) (i : ι) : L := (y (.inl i)).val

/-- The vertical Taylor map. -/
def expansion (hy : Chart y) : localAt (Axis ι) L →+* Series :=
  special hy (.inr 0) (.inr 1)

theorem origin (hy : Chart y) (β : localAt (Axis ι) L) :
    PowerSeries.coeff 0 (PowerSeries.coeff 0 (expansion hy β)) = π (Axis ι) L β :=
  at_origin _ _ _ _

theorem first (hy : Chart y) {β γ : localAt (Axis ι) L}
    (h : γ.val = dual y (.inr 0) β.val) :
    expansion hy γ = d₁ (expansion hy β) :=
  two_outer _ _ _ h

theorem second (hy : Chart y) {β γ : localAt (Axis ι) L}
    (h : γ.val = dual y (.inr 1) β.val) :
    expansion hy γ = d₂ (expansion hy β) :=
  two_inner _ _ _ (hy.commute _ _) h

theorem independent (hy : Chart y) : AlgebraicIndependent ℚ (ground y) := by
  apply DoubleOctic.Differential.independent
  intro v
  let D := fun i : ι => v i • dual y (.inl i)
  refine ⟨∑ i, D i, fun j => ?_⟩
  have h (s : Finset ι) (x : L) : (∑ i ∈ s, D i) x = ∑ i ∈ s, v i * dual y (.inl i) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]
      rfl
  rw [h]
  simp [ground, hy.dual_apply, mul_ite]

variable (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
  [IsFractionRing (MvPolynomial ι ℚ) K]

/-- Embed the coefficient field by the first coordinates of the chart. -/
def embedding (hy : Chart y) : K →ₐ[ℚ] L :=
  IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp (independent hy))

theorem embedding_apply (hy : Chart y) (p : MvPolynomial ι ℚ) :
    embedding K hy (algebraMap (MvPolynomial ι ℚ) K p) = MvPolynomial.aeval (ground y) p :=
  IsFractionRing.lift_algebraMap (algebraicIndependent_iff_injective_aeval.mp (independent hy)) p

section
variable {K} [Algebra K L]

omit [CharZero K] in
/-- Use an already chosen embedding when the ground field is fixed independently. -/
theorem on_fiber (hy : Chart y)
    (hmap : ∀ p, algebraMap K L (algebraMap (MvPolynomial ι ℚ) K p) =
      MvPolynomial.aeval (ground y) p)
    (β : localAt (Axis ι) L) (α : Series)
    (hβ : expansion hy β = α) (hc : Recurs α)
    (h0 : PowerSeries.coeff 0 (PowerSeries.coeff 0 α) ≠ 0) :
    ∃ d e : Derivation K L L, d.restrictScalars ℤ = dual y (.inr 0) ∧
      e.restrictScalars ℤ = dual y (.inr 1) ∧ Function.Commute d e ∧
      ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧ (∀ x, m (e x) = 0) ∧ m β.val = 1 := by
  have hfix (i : Fin 2) : ∀ x, dual y (.inr i) (algebraMap K L x) = 0 :=
    DoubleOctic.Seed.fixed (x := ground y) _ (fun j => by simp [ground, hy.dual_apply]) hmap
  let D (i : Fin 2) := DoubleOctic.Seed.relative (dual y (.inr i)) (hfix i)
  have hr (i : Fin 2) : (D i).restrictScalars ℤ = dual y (.inr i) :=
    DFunLike.ext _ _ (fun _ => rfl)
  exact ⟨D 0, D 1, hr 0, hr 1, fun x => hy.commute _ _ x,
    separate hy _ _ (D 0) (D 1) (hr 0) (hr 1) β α hβ hc h0⟩

end

/-- Take ι = Fin 40 for the Pfaffian parameter surface. The only arithmetic
inputs beyond the chart are the recurrence and the nonzero reduction. -/
theorem from_chart (hy : Chart y) (β : localAt (Axis ι) L)
    (hc : Recurs (expansion hy β)) (h0 : π (Axis ι) L β ≠ 0) :
    letI : Algebra K L := (embedding K hy).toRingHom.toAlgebra
    ∃ d e : Derivation K L L, d.restrictScalars ℤ = dual y (.inr 0) ∧
      e.restrictScalars ℤ = dual y (.inr 1) ∧ Function.Commute d e ∧
      ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧ (∀ x, m (e x) = 0) ∧ m β.val = 1 := by
  let : Algebra K L := (embedding K hy).toRingHom.toAlgebra
  exact on_fiber (K := K) hy (embedding_apply K hy) β (expansion hy β) rfl hc
    (by rw [origin]; exact h0)

end
end PfaffianCurrent.Separation
