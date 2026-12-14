import Proposal.OrderThreeFixedCohomology
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A twisted order-three surjection restricted to the required character

The geometric comparison must satisfy `b (f x) = z^2 • f (a x)`.
Under that exact identity, a surjection on the unrestricted spaces induces
a surjection from the `z`-eigenspace onto the literal fixed kernel of `b`.
The inverse-character Reynolds operator supplies an explicit preimage.

The last constructions descend this map through any specified surjective
quotient whose kernel is killed. No geometric action, Jacobian comparison,
or numerical bound is asserted by this algebraic helper alone.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderThreeTwistedCharacter

open CycleQ2OrderThreeFixedCohomology (average average_apply average_fixed
  average_eq_self average_natural)

variable {K : Type*} [Field K]
  {V W J : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup J] [Module K J]

abbrev Eigen (a : Module.End K V) (z : K) :=
  LinearMap.ker (a - z • LinearMap.id)

abbrev Fixed (b : Module.End K W) := LinearMap.ker (b - LinearMap.id)

theorem eigen_eq (a : Module.End K V) (z : K) (x : Eigen a z) :
    a x.val = z • x.val := sub_eq_zero.mp x.property

theorem fixed_eq (b : Module.End K W) (x : Fixed b) :
    b x.val = x.val := sub_eq_zero.mp x.property

variable (z : K) (hz : z ^ 3 = 1)

include hz in
theorem cube_twist (a : Module.End K V) (ha : ∀ x, a (a (a x)) = x) (x : V) :
    (z ^ 2 • a) ((z ^ 2 • a) ((z ^ 2 • a) x)) = x := by
  change z ^ 2 • a (z ^ 2 • a (z ^ 2 • a x)) = x
  simp only [map_smul, smul_smul, ha]
  have hc : z ^ 2 * (z ^ 2 * z ^ 2) = 1 := by
    calc
      _ = (z ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hz, one_pow]
  rw [hc, one_smul]

/-- The inverse-character Reynolds operator, with the original action `a`. -/
def characterProjector (a : Module.End K V) : Module.End K V :=
  average (z ^ 2 • a)

include hz in
theorem characterProjector_apply (a : Module.End K V) (x : V) :
    characterProjector z a x =
      (3 : K)⁻¹ • (x + z ^ 2 • a x + z • a (a x)) := by
  rw [characterProjector, average_apply]
  change (3 : K)⁻¹ • (x + z ^ 2 • a x + z ^ 2 • a (z ^ 2 • a x)) = _
  rw [map_smul, smul_smul]
  have hc : z ^ 2 * z ^ 2 = z := by
    calc
      _ = z ^ 3 * z := by ring
      _ = z := by rw [hz, one_mul]
  rw [hc]

include hz in
theorem characterProjector_eigen (a : Module.End K V)
    (ha : ∀ x, a (a (a x)) = x) (x : V) :
    a (characterProjector z a x) = z • characterProjector z a x := by
  have h := average_fixed (z ^ 2 • a) (cube_twist z hz a ha) x
  have he := congrArg (fun v : V => z • v) h
  change z • (z ^ 2 • a (characterProjector z a x)) =
    z • characterProjector z a x at he
  rw [smul_smul, show z * z ^ 2 = 1 by rw [← pow_succ', hz], one_smul] at he
  exact he

include hz in
theorem characterProjector_eq_self [CharZero K] (a : Module.End K V)
    {x : V} (hx : a x = z • x) : characterProjector z a x = x := by
  apply average_eq_self
  change z ^ 2 • a x = x
  rw [hx, smul_smul, show z ^ 2 * z = 1 by rw [← pow_succ, hz], one_smul]

variable (a : Module.End K V) (b : Module.End K W) (f : V →ₗ[K] W)
  (hf : ∀ x, b (f x) = z ^ 2 • f (a x))

include hf in
theorem map_characterProjector (x : V) :
    f (characterProjector z a x) = average b (f x) := by
  apply average_natural
  intro v
  change f (z ^ 2 • a v) = b (f v)
  rw [map_smul]
  exact (hf v).symm

/-- Restriction uses the literal source eigenspace and target fixed kernel. -/
def eigenToFixed : Eigen a z →ₗ[K] Fixed b :=
  (f.comp (Eigen a z).subtype).codRestrict (Fixed b) (fun x => by
    change b (f x.val) - f x.val = 0
    rw [hf, eigen_eq a z x, map_smul, smul_smul,
      show z ^ 2 * z = 1 by rw [← pow_succ, hz], one_smul, sub_self])

@[simp] theorem eigenToFixed_apply (x : Eigen a z) :
    (eigenToFixed z hz a b f hf x).val = f x.val := rfl

include hz hf in
theorem eigenToFixed_surjective [CharZero K]
    (ha : ∀ x, a (a (a x)) = x) (hs : Function.Surjective f) :
    Function.Surjective (eigenToFixed z hz a b f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  refine ⟨⟨characterProjector z a x, ?_⟩, ?_⟩
  · change a (characterProjector z a x) - z • characterProjector z a x = 0
    exact sub_eq_zero.mpr (characterProjector_eigen z hz a ha x)
  · apply Subtype.ext
    change f (characterProjector z a x) = y.val
    rw [map_characterProjector z a b f hf, hx]
    exact average_eq_self b (fixed_eq b y)

section Quotient

variable (q : Eigen a z →ₗ[K] J) (hq : Function.Surjective q)
  (hker : LinearMap.ker q ≤ LinearMap.ker (eigenToFixed z hz a b f hf))

/-- Descent through the specified quotient map, retaining its actual carrier. -/
def quotientToFixed : J →ₗ[K] Fixed b :=
  q.liftOfSurjective hq ⟨eigenToFixed z hz a b f hf, hker⟩

@[simp] theorem quotientToFixed_apply (x : Eigen a z) :
    quotientToFixed z hz a b f hf q hq hker (q x) =
      eigenToFixed z hz a b f hf x :=
  LinearMap.equivOfSurjective_apply hq hker

include hz hf in
theorem quotientToFixed_surjective [CharZero K]
    (ha : ∀ x, a (a (a x)) = x) (hs : Function.Surjective f) :
    Function.Surjective (quotientToFixed z hz a b f hf q hq hker) := by
  intro y
  obtain ⟨x, hx⟩ := eigenToFixed_surjective z hz a b f hf ha hs y
  exact ⟨q x, (quotientToFixed_apply z hz a b f hf q hq hker x).trans hx⟩

include hz hf q hq hker in
theorem fixed_finite_finrank_le [CharZero K] [Module.Finite K J]
    (ha : ∀ x, a (a (a x)) = x) (hs : Function.Surjective f) :
    Module.Finite K (Fixed b) ∧ Module.finrank K (Fixed b) ≤ Module.finrank K J := by
  have hs' := quotientToFixed_surjective z hz a b f hf q hq hker ha hs
  exact ⟨Module.Finite.of_surjective (quotientToFixed z hz a b f hf q hq hker) hs',
    LinearMap.finrank_le_finrank_of_surjective hs'⟩

end Quotient
end CycleQ2OrderThreeTwistedCharacter

#print axioms CycleQ2OrderThreeTwistedCharacter.characterProjector_eigen
#print axioms CycleQ2OrderThreeTwistedCharacter.eigenToFixed_surjective
#print axioms CycleQ2OrderThreeTwistedCharacter.quotientToFixed_surjective
#print axioms CycleQ2OrderThreeTwistedCharacter.fixed_finite_finrank_le
