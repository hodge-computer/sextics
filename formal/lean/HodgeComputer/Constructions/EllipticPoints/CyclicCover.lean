import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic

/-!
# The cyclic-cover criterion in coordinates

Lemma 1 of Diamond and Burns, *A Moving-Point Criterion for Rational Exactness on
a Skew Sextic*. We use the ordered coordinates b, c, d, e. Exactness of a top
form is expressed by its coefficient being a divergence in these coordinates.
The reverse direction uses the normalized trace of the primitive multiplied
by w⁵, which removes the need to choose a generator of the deck group.
-/

noncomputable section
namespace EllipticPoints.CyclicCover
open ResidueCalculus

variable {K : Type*} [Field K]

/-- Equation (1) with the designated pair of derivations. -/
def PairEquation (D T : Derivation ℤ K K) (G d : K) : Prop :=
  ∃ u v : K, 6 / 5 * G * (D u + T v) - D G * u - T G * v = d ^ 3

/-- The logarithmic twist of a derivation associated with the density w⁻⁵. -/
def twist (G : K) (D : Derivation ℤ K K) : K →+ K where
  toFun x := D x + x * (-(5 / 6 * (D G / G)))
  map_zero' := by simp
  map_add' x y := by rw [map_add]; ring

theorem twist_apply (G : K) (D : Derivation ℤ K K) (x : K) :
    twist G D x = D x + x * (-(5 / 6 * (D G / G))) := rfl

/-- The full twisted divergence equation in the coordinate basis. -/
def FullEquation (δ : Fin 4 → Derivation ℤ K K) (G d : K) : Prop :=
  ∃ a : Fin 4 → K, ∑ i, twist G (δ i) (a i) = 5 / 6 * d ^ 3 / G

/-- The twist preserves the Lie bracket. -/
theorem twist_bracket [CharZero K] (G : K) (D T B : Derivation ℤ K K)
    (h : ∀ x, D (T x) - T (D x) = B x) (x : K) :
    twist G D (twist G T x) - twist G T (twist G D x) = twist G B x := by
  by_cases hG : G = 0
  · simp [hG, twist_apply, ← h]
  have zero5 (δ : Derivation ℤ K K) : δ 5 = 0 := by simpa using δ.map_natCast 5
  have zero6 (δ : Derivation ℤ K K) : δ 6 = 0 := by simpa using δ.map_natCast 6
  simp only [twist_apply, ← h, map_add, map_neg, Derivation.leibniz,
    Derivation.leibniz_div, zero5, zero6, smul_eq_mul]
  field_simp
  ring

/-- The explicit elimination in equation (8), including the second commutator. -/
theorem eliminate (L M B N : K →+ K)
    (hLM : ∀ x, L (M x) - M (L x) = B x) (hBM : ∀ x, B (M x) - M (B x) = N x)
    (u v p q : K) :
    L (u + M p + M (M q)) + M (v - L p - L (M q) - B q) =
      L u + M v + B p + N q := by
  simp only [map_add, map_sub]
  linear_combination hLM p + hLM (M q) + hBM q

/-- T in equation (1). -/
def contact (δ : Fin 4 → Derivation ℤ K K) (b d : K) : Derivation ℤ K K :=
  δ 1 + b • δ 2 + d • δ 3

theorem contact_apply (δ : Fin 4 → Derivation ℤ K K) (b d x : K) :
    contact δ b d x = δ 1 x + b * δ 2 x + d * δ 3 x := rfl

variable (δ : Fin 4 → Derivation ℤ K K) (b d G : K)

private theorem bracket (comm : ∀ i j, Function.Commute (δ i) (δ j))
    (i : Fin 4) (x : K) :
    δ i (contact δ b d x) - contact δ b d (δ i x) =
      δ i b * δ 2 x + δ i d * δ 3 x := by
  simp only [contact_apply, map_add, Derivation.leibniz, smul_eq_mul,
    comm i 1 x, comm i 2 x, comm i 3 x]
  ring

private theorem change_basis (hdb : δ 2 b = 0) (hed : δ 3 d = 0) (v p q : K) :
    twist G (contact δ b d) v + twist G (δ 2) p + twist G (δ 3) q =
      twist G (δ 1) v + twist G (δ 2) (p + b * v) + twist G (δ 3) (q + d * v) := by
  simp only [twist_apply, contact_apply, map_add, Derivation.leibniz,
    smul_eq_mul, hdb, hed]
  ring

variable [CharZero K]

private theorem pair_normalize (hG : G ≠ 0) (D T : Derivation ℤ K K) (u v : K) :
    6 / 5 * G * (D u + T v) - D G * u - T G * v = d ^ 3 ↔
      twist G D u + twist G T v = 5 / 6 * d ^ 3 / G := by
  simp only [twist_apply]
  constructor
  · intro h
    field_simp
    linear_combination 5 * h
  · intro h
    field_simp at h ⊢
    linear_combination h

/-- Recover the pair with the formulas of (8). Keeping the formulas
visible allows control of the polar locus after elimination. -/
theorem recover (hG : G ≠ 0) (comm : ∀ i j, Function.Commute (δ i) (δ j))
    (hbb : δ 0 b = 1) (hbd : δ 0 d = 0) (hdb : δ 2 b = 0)
    (hdd : δ 2 d = 1) (hed : δ 3 d = 0)
    (a : Fin 4 → K) (ha : ∑ i, twist G (δ i) (a i) = 5/6*d^3/G) :
    let L := twist G (δ 0)
    let M := twist G (contact δ b d)
    let B := twist G (δ 2)
    let p := a 2 - b * a 1
    let q := a 3 - d * a 1
    let u := a 0 + M p + M (M q)
    let v := a 1 - L p - L (M q) - B q
    6/5*G*(δ 0 u + contact δ b d v) - δ 0 G*u - contact δ b d G*v = d^3 := by
  have hD : ∀ x, δ 0 (contact δ b d x) - contact δ b d (δ 0 x) = δ 2 x := by
    intro x
    rw [bracket δ b d comm, hbb, hbd, one_mul, zero_mul, add_zero]
  have hB : ∀ x, δ 2 (contact δ b d x) - contact δ b d (δ 2 x) = δ 3 x := by
    intro x
    rw [bracket δ b d comm, hdb, hdd, zero_mul, one_mul, zero_add]
  let L := twist G (δ 0)
  let M := twist G (contact δ b d)
  let B := twist G (δ 2)
  let p := a 2 - b * a 1
  let q := a 3 - d * a 1
  apply (pair_normalize d G hG _ _ _ _).mpr
  rw [eliminate L M B (twist G (δ 3)) (twist_bracket G _ _ _ hD)
    (twist_bracket G _ _ _ hB)]
  rw [Fin.sum_univ_four] at ha
  have e := change_basis δ b d G hdb hed (a 1) p q
  rw [show p + b * a 1 = a 2 from sub_add_cancel ..,
    show q + d * a 1 = a 3 from sub_add_cancel ..] at e
  unfold L M B
  linear_combination e + ha

/-- Two derivations suffice to produce every possible twisted divergence. -/
theorem pair_iff_full (hG : G ≠ 0) (comm : ∀ i j, Function.Commute (δ i) (δ j))
    (hbb : δ 0 b = 1) (hbd : δ 0 d = 0) (hdb : δ 2 b = 0)
    (hdd : δ 2 d = 1) (hed : δ 3 d = 0) :
    PairEquation (δ 0) (contact δ b d) G d ↔ FullEquation δ G d := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨![u,v,b*v,d*v], ?_⟩
    rw [Fin.sum_univ_four]
    have e := change_basis δ b d G hdb hed v 0 0
    simp only [map_zero, add_zero, zero_add] at e
    change twist G (δ 0) u + twist G (δ 1) v + twist G (δ 2) (b*v) +
      twist G (δ 3) (d*v) = _
    rw [add_assoc, add_assoc, ← add_assoc (twist G (δ 1) v), ← e]
    exact (pair_normalize d G hG _ _ _ _).mp h
  · rintro ⟨a,ha⟩
    exact ⟨_,_,recover δ b d G hG comm hbb hbd hdb hdd hed a ha⟩

section Descent

variable {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]

/-- Trace descent of the twisted equation along any finite extension. -/
theorem full_extension :
    FullEquation δ G d ↔
      FullEquation (fun i => extendFiniteDerivation (L := F) (δ i))
        (algebraMap K F G) (algebraMap K F d) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i => algebraMap K F (a i), ?_⟩
    simpa only [twist_apply, extendFiniteDerivation_apply, map_sum, map_div₀,
      map_mul, map_ofNat, map_pow, map_neg, map_add] using congrArg (algebraMap K F) ha
  · rintro ⟨v,hv⟩
    refine ⟨fun i => Algebra.normalizedTrace K F (v i), ?_⟩
    apply finiteNormalizedTrace_firstOrder δ (fun i => extendFiniteDerivation (L := F) (δ i))
      (fun i => extendFiniteDerivation_apply (δ i))
      (fun i => -(5 / 6 * (δ i G / G))) (5 / 6 * d ^ 3 / G) v
    simpa only [twist_apply, extendFiniteDerivation_apply, map_div₀, map_mul,
      map_ofNat, map_pow, map_neg] using hv

/-- Equation (7), conjugating each component separately. -/
theorem untwist (D : Derivation ℤ K K) (w x : K) (hw : w ≠ 0) :
    twist (w ^ 6) D (w ^ 5 * x) = w ^ 5 * D x := by
  rw [twist_apply, D.leibniz, D.leibniz_pow, D.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- The coefficient of Φ in the ordered coordinate volume form. -/
def phi (d w : K) : K := 5 / 6 * d ^ 3 / w ^ 11

theorem full_untwist (w : K) (hw : w ≠ 0) :
    FullEquation δ (w ^ 6) d ↔ ∃ v : Fin 4 → K, ∑ i, δ i (v i) = phi d w := by
  have h (v : Fin 4 → K) :
      (∑ i, twist (w ^ 6) (δ i) (w ^ 5 * v i)) = 5 / 6 * d ^ 3 / w ^ 6 ↔
      (∑ i, δ i (v i)) = phi d w := by
    simp only [untwist _ _ _ hw, ← Finset.mul_sum]
    have he : 5 / 6 * d ^ 3 / w ^ 6 = w ^ 5 * phi d w := by
      unfold phi
      field_simp
    rw [he, mul_right_inj' (pow_ne_zero 5 hw)]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i => a i / w ^ 5, (h _).mp ?_⟩
    simpa only [mul_div_cancel₀ _ (pow_ne_zero 5 hw)] using ha
  · rintro ⟨v,hv⟩
    exact ⟨fun i => w ^ 5 * v i, (h v).mpr hv⟩

/-- The cyclic-cover statement for any commuting frame satisfying the
coordinate rules used in the brackets. A sixth root in any finite extension
suffices, so irreducibility of the covering equation is unnecessary here. -/
theorem pair_iff_cover (hG : G ≠ 0) (comm : ∀ i j, Function.Commute (δ i) (δ j))
    (hbb : δ 0 b = 1) (hbd : δ 0 d = 0) (hdb : δ 2 b = 0)
    (hdd : δ 2 d = 1) (hed : δ 3 d = 0) (w : F) (hw : w ^ 6 = algebraMap K F G) :
    PairEquation (δ 0) (contact δ b d) G d ↔
      ∃ v : Fin 4 → F, ∑ i, extendFiniteDerivation (δ i) (v i) =
        phi (algebraMap K F d) w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hG (by simpa using hw.symm)
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [pair_iff_full δ b d G hG comm hbb hbd hdb hdd hed,
    full_extension (F := F) δ d G, ← hw]
  exact full_untwist _ _ w hw0

end Descent
end EllipticPoints.CyclicCover

namespace EllipticPoints.CyclicCover.Skew
open ResidueCalculus

abbrev Poly := MvPolynomial (Fin 4) ℂ
abbrev Base := FractionRing Poly

/-- Coordinates in the order b, c, d, e. -/
def z (i : Fin 4) : Base := algebraMap Poly Base (MvPolynomial.X i)

/-- Partial differentiation on the rational function field, by the quotient rule. -/
def deriv (i : Fin 4) :=
  extendRingDerivation (P := Poly) (L := Base) (integerPartial (R := ℂ) i)

theorem commute (i j : Fin 4) : Function.Commute (deriv i) (deriv j) :=
  extendRingDerivation_commute (P := Poly) (L := Base) _ _ (integerPartials_commute i j)

theorem deriv_z (i j : Fin 4) : deriv i (z j) = if j = i then 1 else 0 := by
  have h₀ := extendRingDerivation_apply (P := Poly) (L := Base) (integerPartial (R := ℂ) i)
    (MvPolynomial.X j)
  refine h₀.trans ?_
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    exact (congrArg (algebraMap Poly Base) (integerPartial_X_self (R := ℂ) i)).trans (map_one _)
  · rw [ite_eq_right h]
    exact (congrArg (algebraMap Poly Base) (integerPartial_X_of_ne (R := ℂ) i j h)).trans (map_zero _)

def G : Base :=
  1 + z 0 ^ 6 + z 1 ^ 6 + z 2 ^ 6 + z 3 ^ 6 +
    z 0 * z 2 * z 3 * (1 + z 0 ^ 2 * z 1 + (z 2 ^ 2 - z 3 ^ 2) / 7)

theorem G_ne : G ≠ 0 := by
  let x : Fin 4 → Poly := MvPolynomial.X
  let P : Poly := 7 * (1 + x 0 ^ 6 + x 1 ^ 6 + x 2 ^ 6 + x 3 ^ 6) +
    x 0 * x 2 * x 3 * (7 * (1 + x 0 ^ 2 * x 1) + (x 2 ^ 2 - x 3 ^ 2))
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (0 : ℂ))) h
    simp only [P, x, map_add, map_mul, map_pow, map_one, map_ofNat, map_sub, map_zero,
      MvPolynomial.eval_X] at this
    norm_num at this
  have hm : algebraMap Poly Base P = 7 * G := by
    simp only [G, z, P, x, map_add, map_mul, map_sub, map_one, map_ofNat, map_pow]
    ring
  intro h
  apply hP
  apply IsFractionRing.injective Poly Base
  rw [hm, h, mul_zero, map_zero]

/-- Choose a sixth root and work in the subfield that it generates. -/
def selected : AlgebraicClosure Base :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap Base (AlgebraicClosure Base) G)
    (n := 6) (by decide)).choose

abbrev Cover := IntermediateField.adjoin Base {selected}

def w : Cover := IntermediateField.AdjoinSimple.gen Base selected

theorem w_pow : w ^ 6 = algebraMap Base Cover G := by
  apply Subtype.ext
  exact (IsAlgClosed.exists_pow_nat_eq (algebraMap Base (AlgebraicClosure Base) G)
    (n := 6) (by decide)).choose_spec

def D := deriv 0
def T := contact deriv (z 0) (z 2)

/-- Lemma 1 in divergence coordinates over the specified complex function
fields. The right side is exactness of Φ in the b,c,d,e basis. -/
theorem lemma1 :
    (∃ u v : Base, 6 / 5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
    (∃ v : Fin 4 → Cover, ∑ i, extendFiniteDerivation (deriv i) (v i) =
      5 / 6 * (algebraMap Base Cover (z 2)) ^ 3 / w ^ 11) := by
  apply pair_iff_cover deriv (z 0) (z 2) G G_ne commute _ _ _ _ _ w w_pow
  all_goals rw [deriv_z]; rfl

end EllipticPoints.CyclicCover.Skew
