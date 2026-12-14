import Proposal.GeometricHodgeTwistRatios
import Proposal.GeometricHodgeTwistCech

/-!
# Frame changes for Laurent monomials on the common open

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Change of weight-one frame for Laurent monomials

On the common coordinate torus, all four weight-one coordinate ratios
are units. The weight-two coordinate is regular there. Their monomial
of integral degree t transforms by precisely the t-th power of the
transition unit, including for negative twists and Laurent exponents.
-/

noncomputable section
namespace CycleQ2HodgeTwistMonomials
open AlgebraicGeometry CycleQ2HodgeTwistRatios CycleQ2HodgeTwistCech
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (V : (threefold φ).Opens)
variable (hV : ∀ i, V ≤ U φ i)

def units (i : Vertex) (e : Exp) : Γ(threefold φ,V)ˣ :=
  ∏ a, transition φ i a V (hV i) (hV a) ^ e a

theorem units_change (i k : Vertex) (e : Exp) :
    units φ V hV i e = transition φ i k V (hV i) (hV k) ^ (∑ a, e a) * units φ V hV k e := by
  unfold units
  let u := transition φ i k V (hV i) (hV k)
  have hpow (S : Finset Vertex) : u ^ (∑ a ∈ S, e a) = ∏ a ∈ S, u ^ e a := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [ha, zpow_add, ih]
  rw [show transition φ i k V (hV i) (hV k) ^ (∑ a, e a) = _ from hpow Finset.univ,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [← mul_zpow, show u * transition φ k a V (hV k) (hV a) =
    transition φ i a V (hV i) (hV a) from transition_comp φ i k a V _ _ _]

def weightTwo (i : Vertex) : Γ(threefold φ,V) :=
  normalized φ i (coord φ (Fin.last 4)) (show coord φ (Fin.last 4) ∈ grade φ 2 from
    coord_mem_grade φ (Fin.last 4)) V (hV i)

theorem weightTwo_change (i k : Vertex) :
    weightTwo φ V hV i = (transition φ i k V (hV i) (hV k) : Γ(threefold φ,V)) ^ 2 * weightTwo φ V hV k :=
  normalized_change φ i k _ _ _ (hV i) (hV k)

def monomial (i : Vertex) (j : Fin 3) (e : Exp) : Γ(threefold φ,V) :=
  (units φ V hV i e : Γ(threefold φ,V)) * weightTwo φ V hV i ^ j.val

/-- On the common torus a partial denominator differs from the full
denominator by the actual omitted coordinate ratio. -/
theorem partial_monomial (i a : Vertex) :
    monomial φ V hV a 2 (partialExponent i) =
      ratio φ a i V (hV a) * monomial φ V hV a 2 negativeExponent := by
  have he (k : Vertex) : partialExponent i k =
      (if k = i then (1 : ℤ) else 0) + negativeExponent k := by
    by_cases hk : k = i <;> simp [partialExponent, negativeExponent, hk]
  have hu : units φ V hV a (partialExponent i) =
      transition φ a i V (hV a) (hV i) * units φ V hV a negativeExponent := by
    simp only [units, he, zpow_add, Finset.prod_mul_distrib]
    congr 1
    have hp : (fun k : Vertex => transition φ a k V (hV a) (hV k) ^
        (if k = i then (1 : ℤ) else 0)) =
        fun k => if k = i then transition φ a k V (hV a) (hV k) else 1 := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [hp]
    simp
  rw [monomial, hu, Units.val_mul, mul_assoc]
  rfl

/-- The literal homogeneous fraction transforms by the degree-t line-bundle cocycle. -/
theorem monomial_change (i k : Vertex) (j : Fin 3) (e : Exp) {t : ℤ}
    (ht : (∑ a, e a) + 2 * (j.val : ℤ) = t) :
    monomial φ V hV i j e =
      (transition φ i k V (hV i) (hV k) ^ t : Γ(threefold φ,V)ˣ).val * monomial φ V hV k j e := by
  let u := transition φ i k V (hV i) (hV k)
  have hw : (u.val ^ 2) ^ j.val = (u ^ (2 * (j.val : ℤ))).val := by
    rw [zpow_mul, zpow_natCast]
    rfl
  rw [monomial, units_change φ V hV i k, weightTwo_change φ V hV i k, mul_pow]
  change ((u ^ (∑ a, e a)) * units φ V hV k e).val *
    ((u.val ^ 2) ^ j.val * weightTwo φ V hV k ^ j.val) =
    (u ^ t).val * ((units φ V hV k e).val * weightTwo φ V hV k ^ j.val)
  rw [hw, ← ht, zpow_add, Units.val_mul, Units.val_mul]
  ring

/-- Evaluation of a finite Laurent expansion in a single frame of the common torus. -/
def evaluate (ρ : R →+* Γ(threefold φ,V)) (i : Vertex) (p : NormalForm R) : Γ(threefold φ,V) :=
  ∑ j, (p j).sum fun e c => ρ c * monomial φ V hV i j e

theorem evaluate_smul (ρ : R →+* Γ(threefold φ,V)) (i : Vertex) (a : R)
    (p : NormalForm R) :
    evaluate φ V hV ρ i (a • p) = ρ a * evaluate φ V hV ρ i p := by
  rw [evaluate, evaluate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (a • p j).sum (fun e c => ρ c * monomial φ V hV i j e) = _
  rw [Finsupp.sum_smul_index (fun _ => by rw [map_zero, zero_mul]), Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro e _
  rw [map_mul, mul_assoc]

theorem evaluate_change (ρ : R →+* Γ(threefold φ,V)) (i k : Vertex) {t : ℤ}
    {S : Finset Vertex} (p : sections R t S) :
    evaluate φ V hV ρ i p.val = (transition φ i k V (hV i) (hV k) ^ t : Γ(threefold φ,V)ˣ).val *
      evaluate φ V hV ρ k p.val := by
  rw [evaluate, evaluate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hallowed : Allowed t S j e := by
    by_contra hf
    exact (Finsupp.mem_support_iff.mp he) (p.property j e hf)
  rw [monomial_change φ V hV i k j e hallowed.1]
  ring

end CycleQ2HodgeTwistMonomials
end

/-!
## Coefficients on the common open of the moving threefold

Degree-zero constants on the cone have the same projective fraction in
each weight-one frame. This gives one ring map of parameters for all
Laurent evaluations on the quadruple intersection.
-/

noncomputable section
namespace CycleQ2HodgeTwistAnchor
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeTwistRatios CycleQ2HodgeTwistCech
open CycleQ2GeometricProjectiveCurve.Twisted (res)
open CycleQ2GenericSexticGradient (CoeffRing)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

abbrev torus : (threefold φ).Opens := Finset.univ.inf (coordinateOpen φ)

theorem torus_le (i : Vertex) : torus φ ≤ coordinateOpen φ i :=
  Finset.inf_le (Finset.mem_univ i)

theorem torus_le_face (S : Finset Vertex) : torus φ ≤ S.inf (coordinateOpen φ) :=
  Finset.le_inf fun i _ => torus_le φ i

def frameCoefficient (i : Vertex) : R →+* Γ(threefold φ,torus φ) :=
  ((res (threefold φ).sheaf (torus_le φ i)).comp
    (Proj.awayToSection (grade φ) (coord φ i.castSucc)).hom).comp (chartCoefficient φ i)

def commonCoefficient : R →+* Γ(threefold φ,torus φ) := frameCoefficient φ 0

theorem coefficient_fraction (i : Vertex) (c : R) :
    chartCoefficient φ i c =
      Away.mk (grade φ) (weightOne_mem_grade φ i) 0 (coefficient φ c).val (by
        simpa using (coefficient φ c).property) := by
  apply HomogeneousLocalization.val_injective
  rw [chartCoefficient_val, Away.val_mk]
  simp only [pow_zero]
  change algebraMap (cone φ) (Localization.Away (coord φ i.castSucc)) (quotient φ (MvPolynomial.C c)) =
    Localization.mk (quotient φ (MvPolynomial.C c)) 1
  exact (Localization.mk_one_eq_algebraMap _).symm

theorem frameCoefficient_eq (i : Vertex) : frameCoefficient φ i = commonCoefficient φ := by
  apply RingHom.ext
  intro c
  have h (a : Vertex) : frameCoefficient φ a c =
      normalized φ a (coefficient φ c).val (coefficient φ c).property (torus φ) (torus_le φ a) := by
    change (res _ _) ((Proj.awayToSection _ _) (chartCoefficient φ a c)) = _
    rw [coefficient_fraction]
    rfl
  rw [commonCoefficient, h i, h 0]
  simpa only [pow_zero, one_mul] using normalized_change φ i 0 (coefficient φ c).val
    (coefficient φ c).property (torus φ) (torus_le φ i) (torus_le φ 0)

end CycleQ2HodgeTwistAnchor
end
