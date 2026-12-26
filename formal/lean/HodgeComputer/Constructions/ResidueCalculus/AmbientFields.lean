import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials

/-!
# Constants and trace for rational vector fields

The coefficient field is the common kernel of the coordinate derivations.
Normalized trace preserves the divergence equation and any simultaneous
tangency conditions over the base.

From `off-paired` by `fqlx` (OpenAI Codex and Lean Beam assistance)
and the moving-cubic proof of `cycle-q2` by `benediamond` (#368).
The latter proof and this generalization used OpenAI Codex assistance.
-/

noncomputable section
namespace AmbientCurve
open ResidueCalculus

variable {σ ι K L : Type*} [Field K] [Field L]

/-- The coefficient field fixed by all spatial derivatives. -/
def constants (D : ι → Derivation ℤ K K) : Subfield K where
  carrier := {x | ∀ i, D i x = 0}
  add_mem' := fun ha hb i => by rw [map_add, ha i, hb i, add_zero]
  zero_mem' := fun i => map_zero _
  neg_mem' := fun ha i => by rw [map_neg, ha i, neg_zero]
  mul_mem' := fun ha hb i => by rw [Derivation.leibniz, ha i, hb i, smul_zero, smul_zero, add_zero]
  one_mem' := fun i => Derivation.map_one_eq_zero _
  inv_mem' := fun _ ha i => by rw [Derivation.leibniz_inv, ha i, smul_zero]

variable [Fintype ι] [CharZero K] [Algebra K L] [FiniteDimensional K L]

/-- A tangent field giving the requested divergence upstairs descends preserving all
tangencies. The trace is normalized by the extension degree. -/
theorem descend (d : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (hE : ∀ i x, E i (algebraMap K L x) = algebraMap K L (d i x))
    (f : σ → K) (A : K) (Z : ι → L)
    (htan : ∀ l, ∑ i, Z i * E i (algebraMap K L (f l)) = 0)
    (hdiv : fieldDivergence E Z = algebraMap K L A) :
    ∃ T : ι → K, (∀ l, ∑ i, T i * d i (f l) = 0) ∧ fieldDivergence d T = A := by
  let tr := Algebra.normalizedTrace K L
  refine ⟨fun i => tr (Z i), fun l => ?_, ?_⟩
  · have hmul (x : L) (b : K) : tr (x * algebraMap K L b) = tr x * b := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have h := congrArg tr (htan l)
    rw [map_sum, map_zero] at h
    simpa only [hE, hmul] using h
  · have h := congrArg (Algebra.normalizedTrace K L) hdiv
    rw [fieldDivergence, map_sum, Algebra.normalizedTrace_algebraMap_apply_eq_self] at h
    simp_rw [fun i => finiteNormalizedTrace_derivation (d i) (E i) (hE i)] at h
    exact h

/-- Descend a primitive over a finite extension when there are no level constraints. -/
theorem descend_divergence (D : ι → Derivation ℤ K K) (a : K)
    (h : ∃ w : ι → L, fieldDivergence (fun i => extendFiniteDerivation (D i)) w =
      algebraMap K L a) :
    ∃ v : ι → K, fieldDivergence D v = a := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,_,hv⟩ := descend D (fun i => extendFiniteDerivation (D i))
    (fun i => extendFiniteDerivation_apply (D i)) Empty.elim a w (fun i => i.elim) hw
  exact ⟨v,hv⟩

end AmbientCurve
