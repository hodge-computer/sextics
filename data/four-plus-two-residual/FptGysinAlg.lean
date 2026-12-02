import HodgeComputer.Constructions.CechDeRham.Operations
import HodgeComputer.Constructions.CechDeRham.Support

/-!
# Weight-0 Five-Open Algebraic Čech–de Rham 4-Cocycle

Algebraic construction of the weight-0 5-open Čech–de Rham
total 4-cocycle `(a_{ijk}, b_{ij}, 0)` associated to ANY weighted-homogeneous relation
`f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` with weights `(2, 3, 2, 4, 4, 3)` over any char-0 field `K`:

1. **Part 1 (Covariant Exterior Calculus in `DeRhamAlg K A`):**
   - `covDer f₄ u₄ m x := d(x) - (m / 4) (x / f₄) d(f₄)` for `m : ℤ` and unit `f₄`.
   - Leibniz rule `covDer_mul`, inverse rule `covDer_inv`, scaling covariance `covDer_scale`,
     and weight-0 total exterior derivative formulas `covDer_totDiff_mul₂` / `covDer_totDiff_mul₃`
     (where all `d(f₄)` terms cancel identically!).
2. **Part 2 (The 10 Explicit 2-Forms `a_{ijk}` and 2 Explicit 3-Forms `b_{23}, b_{04}`):**
   - Manifestly regular on their respective triple/double intersections (zero hidden cancellations!).
   - Strictly weight-0 invariant under `f_i ↦ λ^{w_i} f_i` (`rawA*_scale`, `rawB*_scale`).
   - Exact `(0 ↔ 2, 3 ↔ 4)` duality cutting all 17 Čech–de Rham cocycle identities in half:
     - all 5 Čech 2-cocycle identities `δ a = 0`,
     - all 10 mixed identities `δ b = d a`,
     - all 10 closedness identities `d b = 0` (`b_{ij} = 0` except `b_{23}, b_{04}`),
     - strict vanishing on `{0, 1, 2}` (`a_{012} = 0`, `b_{01} = b_{02} = b_{12} = 0`).
3. **Part 3 (Scheme-Level 5-Open Supported Gysin Cocycle `FiveOpenGysinData`):**
   - Alternating extension from strictly increasing triples/pairs to arbitrary Čech tuples.
   - `FiveOpenGysinData.cocycle`, `cocycle_closed`, `cocycle_pullback_eq_zero`, and
     `FiveOpenGysinData.supportClass : H_dR_support hj hX hW 4`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Covariant Exterior Calculus in `DeRhamAlg K A` -/

section BasicDA

variable {K : Type u} [CommRing K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Shorthand for the 1-form `d(a) ∈ DeRhamAlg K A`. -/
def dA (a : A) : DeRhamAlg K A :=
  ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)

lemma dA_mem_one (a : A) : dA (K := K) a ∈ ⋀[A]^1 (KaehlerDifferential K A) := by
  simp [dA]

lemma dA_add (a b : A) : dA (K := K) (a + b) = dA a + dA b := by
  simp [dA, map_add]

lemma dA_neg (a : A) : dA (K := K) (-a) = -dA a := by
  simp [dA, map_neg]

lemma dA_sub (a b : A) : dA (K := K) (a - b) = dA a - dA b := by
  simp [dA, map_sub]

lemma dA_zero : dA (K := K) (0 : A) = 0 := by
  simp [dA]

lemma dA_one : dA (K := K) (1 : A) = 0 := by
  simp [dA]

lemma dA_algebraMap (c : K) : dA (K := K) (algebraMap K A c) = 0 := by
  simp [dA, Derivation.map_algebraMap]

lemma dA_mul (a b : A) : dA (K := K) (a * b) = a • dA b + b • dA a := by
  simp [dA, Derivation.leibniz, map_add, map_smul]

lemma dA_pow (a : A) (n : ℕ) : dA (K := K) (a ^ n) = (n : A) • (a ^ (n - 1) • dA a) := by
  induction n with
  | zero => simp [dA_one]
  | succ k ih =>
    rw [pow_succ, dA_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      rw [pow_succ]
      ring

lemma dA_inv_unit (u : Aˣ) :
    dA (K := K) (u⁻¹ : Aˣ).1 = -((u⁻¹ : Aˣ).1 ^ 2) • dA (K := K) u.1 := by
  have h1 : dA (K := K) (u.1 * (u⁻¹ : Aˣ).1) = 0 := by
    rw [Units.mul_inv, dA_one]
  rw [dA_mul] at h1
  have h2 : u.1 • dA (K := K) (u⁻¹ : Aˣ).1 = -(u⁻¹ : Aˣ).1 • dA (K := K) u.1 := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h1
  have h3 := congrArg ((u⁻¹ : Aˣ).1 • ·) h2
  rw [smul_smul, Units.inv_mul, one_smul, smul_smul] at h3
  rw [h3]
  congr 1
  rw [pow_two]; ring

lemma dA_sq (a : A) : dA (K := K) a * dA a = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma dA_anticomm (a b : A) : dA (K := K) a * dA b = -(dA b * dA a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma deRhamTotalDiff_dA (a : A) : deRhamTotalDiff K A (dA (K := K) a) = 0 :=
  deRhamTotalDiff_ι_D K A a

lemma deRhamTotalDiff_smul (a : A) (x : DeRhamAlg K A) :
    deRhamTotalDiff K A (a • x) = dA a * x + a • deRhamTotalDiff K A x := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
      ← Algebra.smul_def]
  rfl

lemma deRhamTotalDiff_ι_mul (v : KaehlerDifferential K A) (y : DeRhamAlg K A) :
    deRhamTotalDiff K A (ExteriorAlgebra.ι A v * y) =
      deRhamTotalDiff K A (ExteriorAlgebra.ι A v) * y -
        ExteriorAlgebra.ι A v * deRhamTotalDiff K A y := by
  rw [deRhamTotalDiff_mul, deRhamParity_ι, neg_mul, sub_eq_add_neg]

lemma deRhamAlgMap_dA {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (a : A) :
    deRhamAlgMap φ (dA (K := K) a) = dA (K := K) (φ a) := by
  rw [dA, deRhamAlgMap_ι, kaehlerMap_D]
  rfl

lemma deRhamAlgMap_smul_A {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

lemma isUnit_mul_inv {a : A} (ua : IsUnit a) : a * ua.unit⁻¹.1 = 1 :=
  ua.mul_val_inv

lemma isUnit_inv_mul {a : A} (ua : IsUnit a) : ua.unit⁻¹.1 * a = 1 :=
  ua.val_inv_mul

lemma isUnit_algMap_inv {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    {a : A} (ua : IsUnit a) :
    φ ua.unit⁻¹.1 = (ua.map φ.toRingHom).unit⁻¹.1 := by
  apply (ua.map φ.toRingHom).mul_left_cancel
  change φ a * φ ua.unit⁻¹.1 = (ua.map φ.toRingHom).unit.1 * (ua.map φ.toRingHom).unit⁻¹.1
  rw [← map_mul, isUnit_mul_inv ua, map_one, Units.mul_inv]

lemma isUnit_scale_inv {a : A} (ua : IsUnit a) (L : Aˣ) (m : ℕ) :
    ((L.isUnit.pow m).mul ua).unit⁻¹.1 = (L⁻¹ : Aˣ).1 ^ m * ua.unit⁻¹.1 := by
  apply ((L.isUnit.pow m).mul ua).mul_left_cancel
  calc
    (L.1 ^ m * a) * ((L.isUnit.pow m).mul ua).unit⁻¹.1 = 1 :=
      isUnit_mul_inv ((L.isUnit.pow m).mul ua)
    _ = (L.1 * (L⁻¹ : Aˣ).1) ^ m * (a * ua.unit⁻¹.1) := by
      rw [Units.mul_inv, isUnit_mul_inv ua, one_pow, mul_one]
    _ = (L.1 ^ m * a) * ((L⁻¹ : Aˣ).1 ^ m * ua.unit⁻¹.1) := by
      rw [mul_pow]; ring

lemma ι_anticomm (u v : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v =
      -(ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

lemma ι_cyclic (u v w : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A w =
      ExteriorAlgebra.ι A w * ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v := by
  rw [mul_assoc, ι_anticomm v w, mul_neg, ← mul_assoc, ι_anticomm u w, neg_mul, neg_neg]

end BasicDA

section CovariantCalculus

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Covariant Kähler 1-form of an element `x : A` of integer weight `m : ℤ` relative to a
weight-4 unit `f₄ : A`: `D_{f₄}(x) := D(x) - (m / 4) (x / f₄) D(f₄) ∈ Ω¹_{A/K}`. -/
def covDer1 (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) : KaehlerDifferential K A :=
  KaehlerDifferential.D K A x -
    ((m : K) / 4) • ((x * u4.unit⁻¹.1) • KaehlerDifferential.D K A f4)

/-- Covariant exterior 1-form in `DeRhamAlg K A`: `ι(covDer1 f₄ u₄ m x)`. -/
def covDer (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) : DeRhamAlg K A :=
  ExteriorAlgebra.ι A (covDer1 (K := K) f4 u4 m x)

lemma covDer_eq (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x =
      dA x - ((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA f4) := by
  unfold covDer covDer1 dA
  rw [map_sub, ← algebraMap_smul A ((m : K) / 4), map_smul, map_smul, algebraMap_smul]

lemma covDer_mem_one (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by
  simp [covDer]

lemma covDer_mul_self (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x * covDer (K := K) f4 u4 m x = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma covDer_anticomm (f4 : A) (u4 : IsUnit f4) (m n : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m x * covDer (K := K) f4 u4 n y =
      -(covDer (K := K) f4 u4 n y * covDer (K := K) f4 u4 m x) :=
  ι_anticomm _ _

lemma covDer_anticomm_dA (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m x * dA (K := K) y = -(dA (K := K) y * covDer (K := K) f4 u4 m x) :=
  ι_anticomm _ _

lemma covDer_cyclic (f4 : A) (u4 : IsUnit f4) (a b c : ℤ) (x y z : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c z =
      covDer (K := K) f4 u4 c z * covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y :=
  ι_cyclic _ _ _

lemma covDer_add (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m (x + y) = covDer f4 u4 m x + covDer f4 u4 m y := by
  simp only [covDer_eq, dA_add, add_mul, add_smul, smul_add]
  abel

lemma covDer_neg (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m (-x) = -covDer f4 u4 m x := by
  simp only [covDer_eq, dA_neg, neg_mul, neg_smul, smul_neg]
  abel

lemma covDer_zero (f4 : A) (u4 : IsUnit f4) (m : ℤ) :
    covDer (K := K) f4 u4 m 0 = 0 := by
  simp [covDer_eq, dA_zero]

lemma covDer_one (f4 : A) (u4 : IsUnit f4) :
    covDer (K := K) f4 u4 0 1 = 0 := by
  simp [covDer_eq, dA_one]

lemma dA_eq_covDer_add (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    dA (K := K) x = covDer f4 u4 m x + ((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA f4) := by
  simp [covDer_eq]

lemma covDer_mul (f4 : A) (u4 : IsUnit f4) (m n : ℤ) (x y : A) :
    covDer (K := K) f4 u4 (m + n) (x * y) =
      x • covDer f4 u4 n y + y • covDer f4 u4 m x := by
  simp only [covDer_eq, dA_mul, smul_sub, Int.cast_add, add_div, add_smul]
  have h1 : x • (((n : K) / 4) • ((y * u4.unit⁻¹.1) • dA (K := K) f4)) =
      ((n : K) / 4) • ((x * y * u4.unit⁻¹.1) • dA (K := K) f4) := by
    rw [smul_comm, smul_smul, mul_assoc]
  have h2 : y • (((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA (K := K) f4)) =
      ((m : K) / 4) • ((x * y * u4.unit⁻¹.1) • dA (K := K) f4) := by
    rw [smul_comm, smul_smul]; congr 2; ring
  rw [h1, h2]
  abel

lemma covDer_inv (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (ux : IsUnit x) :
    covDer (K := K) f4 u4 (-m) ux.unit⁻¹.1 =
      -(ux.unit⁻¹.1 ^ 2) • covDer f4 u4 m x := by
  have h1 : covDer (K := K) f4 u4 (m + -m) (x * ux.unit⁻¹.1) = 0 := by
    rw [add_neg_cancel, isUnit_mul_inv ux, covDer_one]
  rw [covDer_mul] at h1
  have h2 : x • covDer (K := K) f4 u4 (-m) ux.unit⁻¹.1 =
      -(ux.unit⁻¹.1 • covDer f4 u4 m x) := eq_neg_of_add_eq_zero_left h1
  have h3 := congrArg (ux.unit⁻¹.1 • ·) h2
  rw [smul_smul, isUnit_inv_mul ux, one_smul, smul_neg, smul_smul, ← pow_two, ← neg_smul] at h3
  exact h3

lemma covDer_inv_sq (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (ux : IsUnit x) :
    covDer (K := K) f4 u4 (-(2 * m)) (ux.unit⁻¹.1 ^ 2) =
      -((2 : K) • ((ux.unit⁻¹.1 ^ 3) • covDer f4 u4 m x)) := by
  have h2m : -(2 * m) = -m + -m := by omega
  rw [h2m, pow_two, covDer_mul, covDer_inv f4 u4 m x ux, neg_smul, smul_neg, smul_smul,
      ← pow_succ', ← neg_add, two_smul]

lemma covDer_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    deRhamAlgMap φ (covDer (K := K) f4 u4 m x) =
      covDer (K := K) (φ f4) (u4.map φ.toRingHom) m (φ x) := by
  simp only [covDer_eq, map_sub, map_smul, deRhamAlgMap_dA, deRhamAlgMap_smul_A, map_mul,
    isUnit_algMap_inv φ u4]

lemma deRhamTotalDiff_covDer (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) =
      ((m : K) / 4) • (u4.unit⁻¹.1 • (dA f4 * covDer (K := K) f4 u4 m x)) := by
  have h0 : deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) =
      -((m : K) / 4) • (u4.unit⁻¹.1 • (dA x * dA f4)) := by
    simp only [covDer_eq, map_sub, map_smul, deRhamTotalDiff_dA, zero_sub, deRhamTotalDiff_smul,
        smul_zero, add_zero, dA_mul, dA_inv_unit]
    rw [u4.unit_spec, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, dA_sq,
        smul_zero, smul_zero, zero_add, neg_smul]
  have h1 : dA (K := K) f4 * covDer (K := K) f4 u4 m x = -(dA x * dA f4) := by
    simp only [covDer_eq, mul_sub, mul_smul_comm]
    rw [dA_sq, smul_zero, smul_zero, sub_zero, dA_anticomm]
  rw [h0, h1, smul_neg, smul_neg, neg_smul]

lemma deRhamTotalDiff_covDer_mul (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (y : DeRhamAlg K A) :
    deRhamTotalDiff K A (covDer (K := K) f4 u4 m x * y) =
      deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) * y -
        covDer (K := K) f4 u4 m x * deRhamTotalDiff K A y :=
  deRhamTotalDiff_ι_mul _ _

lemma covDer_totDiff_mul₂ (f4 : A) (u4 : IsUnit f4) (m a b : ℤ) (hwt : m + a + b = 0)
    (g x y : A) :
    deRhamTotalDiff K A (g • (covDer (K := K) f4 u4 a x * covDer f4 u4 b y)) =
      covDer (K := K) f4 u4 m g * covDer f4 u4 a x * covDer f4 u4 b y := by
  rw [deRhamTotalDiff_smul, deRhamTotalDiff_covDer_mul,
      deRhamTotalDiff_covDer, deRhamTotalDiff_covDer]
  have hanticomm : covDer (K := K) f4 u4 a x * (dA f4 * covDer f4 u4 b y) =
      -(dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y)) := by
    rw [← mul_assoc, covDer_anticomm_dA, neg_mul, mul_assoc]
  rw [mul_smul_comm, mul_smul_comm, hanticomm, smul_neg, smul_neg, sub_neg_eq_add,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (dA f4), smul_add,
      smul_comm g ((a : K) / 4), smul_comm g ((b : K) / 4), smul_smul]
  rw [dA_eq_covDer_add f4 u4 m g, add_mul, smul_mul_assoc, smul_mul_assoc, add_assoc]
  set Z := (g * u4.unit⁻¹.1) • (dA (K := K) f4 * (covDer (K := K) f4 u4 a x * covDer f4 u4 b y))
  have hsum : ((m : K) / 4) • Z + (((a : K) / 4) • Z + ((b : K) / 4) • Z) = 0 := by
    rw [← add_smul, ← add_smul]
    have hK : (m : K) + (a : K) + (b : K) = 0 := by
      have h1 : ((m + a + b : ℤ) : K) = 0 := by rw [hwt, Int.cast_zero]
      simpa only [Int.cast_add] using h1
    have hc : ((m : K) / 4) + (((a : K) / 4) + ((b : K) / 4)) = 0 := by
      rw [← add_div, ← add_div, ← add_assoc, hK, zero_div]
    rw [hc, zero_smul]
  rw [hsum, add_zero, mul_assoc]

lemma covDer_totDiff_mul₃ (f4 : A) (u4 : IsUnit f4) (m a b c : ℤ) (hwt : m + a + b + c = 0)
    (g x y z : A) :
    deRhamTotalDiff K A
        (g • (covDer (K := K) f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z)) =
      covDer (K := K) f4 u4 m g *
        covDer f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z := by
  have hx := covDer_mem_one (K := K) f4 u4 a x
  have hy := covDer_mem_one (K := K) f4 u4 b y
  have hxy : covDer (K := K) f4 u4 a x * covDer f4 u4 b y ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
    SetLike.GradedMul.mul_mem hx hy
  have hpar2 : deRhamParity K A (covDer (K := K) f4 u4 a x * covDer f4 u4 b y) =
      covDer f4 u4 a x * covDer f4 u4 b y := by
    rw [deRhamParity_mem_exteriorPower K A hxy]; simp
  rw [deRhamTotalDiff_smul, deRhamTotalDiff_mul, hpar2, deRhamTotalDiff_covDer_mul,
      deRhamTotalDiff_covDer, deRhamTotalDiff_covDer, deRhamTotalDiff_covDer]
  have h1 : covDer (K := K) f4 u4 a x * (dA f4 * covDer f4 u4 b y) =
      -(dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y)) := by
    rw [← mul_assoc, covDer_anticomm_dA, neg_mul, mul_assoc]
  have h2 : covDer (K := K) f4 u4 a x * covDer f4 u4 b y * (dA f4 * covDer f4 u4 c z) =
      dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z) := by
    have hc2 : covDer (K := K) f4 u4 a x * covDer f4 u4 b y * dA f4 =
        dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y) := by
      have hp := deRhamParity_mul_ι_comm K A (covDer f4 u4 a x * covDer f4 u4 b y)
        (KaehlerDifferential.D K A f4)
      rw [hpar2] at hp
      exact hp
    rw [← mul_assoc, hc2, mul_assoc]
  rw [mul_smul_comm, mul_smul_comm, h1, smul_neg, smul_neg, sub_neg_eq_add,
      add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h2,
      mul_assoc (dA f4), mul_assoc (dA f4),
      smul_add, smul_add,
      smul_comm g ((a : K) / 4), smul_comm g ((b : K) / 4), smul_comm g ((c : K) / 4),
      smul_smul]
  rw [dA_eq_covDer_add f4 u4 m g, add_mul, smul_mul_assoc, smul_mul_assoc, add_assoc]
  set Z := (g * u4.unit⁻¹.1) •
    (dA (K := K) f4 * (covDer (K := K) f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z))
  have hsum : ((m : K) / 4) • Z + ((((a : K) / 4) • Z + ((b : K) / 4) • Z) + ((c : K) / 4) • Z) = 0 := by
    rw [← add_smul, ← add_smul, ← add_smul]
    have hK : (m : K) + (a : K) + (b : K) + (c : K) = 0 := by
      have h1 : ((m + a + b + c : ℤ) : K) = 0 := by rw [hwt, Int.cast_zero]
      simpa only [Int.cast_add] using h1
    have hc : ((m : K) / 4) + ((((a : K) / 4) + ((b : K) / 4)) + ((c : K) / 4)) = 0 := by
      rw [← add_div, ← add_div, ← add_div]
      have : (m : K) + ((a : K) + (b : K) + (c : K)) = 0 := by
        rw [← add_assoc, ← add_assoc, hK]
      rw [this, zero_div]
    rw [hc, zero_smul]
  rw [hsum, add_zero, ← mul_assoc, ← mul_assoc]

section CharZeroCovDer

variable [CharZero K]

lemma covDer_self (f4 : A) (u4 : IsUnit f4) :
    covDer (K := K) f4 u4 4 f4 = 0 := by
  simp [covDer_eq, isUnit_mul_inv u4]

lemma covDer_scale (f4 : A) (u4 : IsUnit f4) (m : ℕ) (x : A) (L : Aˣ) :
    covDer (K := K) (L.1 ^ 4 * f4) ((L.isUnit.pow 4).mul u4) (m : ℤ) (L.1 ^ m * x) =
      L.1 ^ m • covDer (K := K) f4 u4 (m : ℤ) x := by
  have huinv : ((L.isUnit.pow 4).mul u4).unit⁻¹.1 = (L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1 :=
    isUnit_scale_inv u4 L 4
  simp only [covDer_eq, huinv, dA_mul, dA_pow, Int.cast_natCast]
  have h1 : (L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1)) • (L.1 ^ 4 • dA (K := K) f4) =
      (L.1 ^ m * (x * u4.unit⁻¹.1)) • dA (K := K) f4 := by
    rw [smul_smul]
    congr 1
    calc
      L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1) * L.1 ^ 4
        = L.1 ^ m * (x * u4.unit⁻¹.1) * (L.1 * (L⁻¹ : Aˣ).1) ^ 4 := by rw [mul_pow]; ring
      _ = L.1 ^ m * (x * u4.unit⁻¹.1) := by rw [Units.mul_inv, one_pow, mul_one]
  have h2 : ((m : K) / 4) • ((L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1)) •
      (f4 • ((4 : A) • (L.1 ^ 3 • dA (K := K) L.1)))) =
      x • ((m : A) • (L.1 ^ (m - 1) • dA (K := K) L.1)) := by
    rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← algebraMap_smul A ((m : K) / 4),
        smul_smul]
    congr 1
    cases m with
    | zero => simp
    | succ k =>
      have h4 : algebraMap K A (((k + 1 : ℕ) : K) / 4) * (4 : A) = ((k + 1 : ℕ) : A) := by
        rw [show (4 : A) = algebraMap K A 4 from (map_ofNat (algebraMap K A) 4).symm, ← map_mul,
            div_mul_cancel₀ _ (by norm_num), map_natCast]
      have hL4 : L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3 = L.1 ^ k := by
        calc
          L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3
            = L.1 ^ k * (L.1 * (L⁻¹ : Aˣ).1) ^ 4 := by rw [mul_pow, pow_succ]; ring
          _ = L.1 ^ k := by rw [Units.mul_inv, one_pow, mul_one]
      have hfu : u4.unit⁻¹.1 * f4 = 1 := isUnit_inv_mul u4
      simp only [Nat.add_sub_cancel]
      linear_combination
        (x * (u4.unit⁻¹.1 * f4) * (L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3)) * h4 +
        (x * ((k + 1 : ℕ) : A) * (L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3)) * hfu +
        (x * ((k + 1 : ℕ) : A)) * hL4
  rw [show (4 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, smul_add, smul_add, h1, h2, smul_sub,
      smul_comm (L.1 ^ m), smul_smul (L.1 ^ m)]
  abel

lemma covDer_change_ref (f3 f4 : A) (u3 : IsUnit f3) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f3 u3 m x =
      covDer (K := K) f4 u4 m x -
        ((m : K) / 4) • ((x * u3.unit⁻¹.1) • covDer (K := K) f4 u4 4 f3) := by
  have h4 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  simp only [covDer_eq, h4, one_smul, smul_sub]
  have hcancel : (x * u3.unit⁻¹.1) • ((f3 * u4.unit⁻¹.1) • dA (K := K) f4) =
      (x * u4.unit⁻¹.1) • dA (K := K) f4 := by
    rw [smul_smul]
    congr 1
    have hfu : u3.unit⁻¹.1 * f3 = 1 := isUnit_inv_mul u3
    calc
      x * u3.unit⁻¹.1 * (f3 * u4.unit⁻¹.1) = x * (u3.unit⁻¹.1 * f3) * u4.unit⁻¹.1 := by ring
      _ = x * u4.unit⁻¹.1 := by rw [hfu, mul_one]
  rw [hcancel]
  abel

end CharZeroCovDer

end CovariantCalculus

/-! ## Part 2: The 10 Explicit 2-Forms `a_{ijk}` and 2 Explicit 3-Forms `b_{23}, b_{04}` -/

section GysinForms

/-- Weights `(2, 3, 2, 4, 4, 3)` of `(f₀, f₁, f₂, f₃, f₄, f₅)`. -/
def gysinWt : Fin 6 → ℕ := ![2, 3, 2, 4, 4, 3]

/-- The `(0 ↔ 2, 3 ↔ 4)` duality involution on 6-tuples `f : Fin 6 → A`. -/
def swapF {A : Type v} (f : Fin 6 → A) : Fin 6 → A := ![f 2, f 1, f 0, f 4, f 3, f 5]

/-- Weighted rescaling `f_i ↦ L^{w_i} * f_i` by a unit `L : Aˣ`. -/
def scaleF {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) : Fin 6 → A :=
  fun i => L.1 ^ gysinWt i * f i

lemma swapF_swapF {A : Type v} (f : Fin 6 → A) : swapF (swapF f) = f := by
  funext i; fin_cases i <;> rfl

lemma swapF_rel {A : Type v} [CommRing A] {f : Fin 6 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0) :
    swapF f 2 * swapF f 3 + swapF f 0 * swapF f 4 + swapF f 1 * swapF f 5 = 0 := by
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hrel

lemma scaleF_swap {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) :
    scaleF L (swapF f) = swapF (scaleF L f) := by
  funext i
  fin_cases i <;> rfl

lemma swapF_comp {A B : Type v} (φ : A → B) (f : Fin 6 → A) :
    swapF (φ ∘ f) = φ ∘ swapF f := by
  funext i; fin_cases i <;> rfl

section FormsDef

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

def rawA013 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (u0.unit⁻¹.1 * u1.unit⁻¹.1) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA023 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (-(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1)) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA123 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA124 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA013 (K := K) (swapF f) u2 u1 u4

def rawA024 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA023 (K := K) (swapF f) u2 u0 u4

def rawA014 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA123 (K := K) (swapF f) u1 u0 u4

def rawA134 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  (-(1 / 2 : K)) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) •
    (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 4 (f 3)))

def rawA034 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 2 (f 0) * covDer (K := K) (f 4) u4 4 (f 3))) +
  (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 4 (f 3)) -
  (u0.unit⁻¹.1 * u4.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 3 (f 5))

def rawA234 (f : Fin 6 → A) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA034 (K := K) (swapF f) u2 u4 u3

def rawB23 (f : Fin 6 → A) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) : DeRhamAlg K A :=
  (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) •
    ((f 4 • covDer (K := K) (f 3) u3 3 (f 5) - f 5 • covDer (K := K) (f 3) u3 4 (f 4)) *
      covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawB04 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u4 : IsUnit (f 4)) : DeRhamAlg K A :=
  rawB23 (K := K) (swapF f) u0 u4

/-! ### Degree Membership (`⋀²` and `⋀³`) -/

private lemma mem_two_of_covDer (f4 : A) (u4 : IsUnit f4) (a b : ℤ) (x y : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y ∈
      ⋀[A]^2 (KaehlerDifferential K A) :=
  SetLike.GradedMul.mul_mem (covDer_mem_one f4 u4 a x) (covDer_mem_one f4 u4 b y)

private lemma mem_three_of_covDer (f4 : A) (u4 : IsUnit f4) (a b c : ℤ) (x y z : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c z ∈
      ⋀[A]^3 (KaehlerDifferential K A) :=
  SetLike.GradedMul.mul_mem (mem_two_of_covDer f4 u4 a b x y) (covDer_mem_one f4 u4 c z)

lemma rawA013_mem (f : Fin 6 → A) (u0 u1 u3) :
    rawA013 (K := K) f u0 u1 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA023_mem (f : Fin 6 → A) (u0 u2 u3) :
    rawA023 (K := K) f u0 u2 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA123_mem (f : Fin 6 → A) (u1 u2 u3) :
    rawA123 (K := K) f u1 u2 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA124_mem (f : Fin 6 → A) (u1 u2 u4) :
    rawA124 (K := K) f u1 u2 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA013_mem _ _ _ _)

lemma rawA024_mem (f : Fin 6 → A) (u0 u2 u4) :
    rawA024 (K := K) f u0 u2 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA023_mem _ _ _ _)

lemma rawA014_mem (f : Fin 6 → A) (u0 u1 u4) :
    rawA014 (K := K) f u0 u1 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA123_mem _ _ _ _)

lemma rawA134_mem (f : Fin 6 → A) (u1 u3 u4) :
    rawA134 (K := K) f u1 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  unfold rawA134
  rw [← algebraMap_smul A (-(1 / 2 : K))]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _))

lemma rawA034_mem (f : Fin 6 → A) (u0 u3 u4) :
    rawA034 (K := K) f u0 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  unfold rawA034
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [← algebraMap_smul A (3 / 4 : K)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _))
  · exact Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)
  · exact Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA234_mem (f : Fin 6 → A) (u2 u3 u4) :
    rawA234 (K := K) f u2 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA034_mem _ _ _ _)

lemma rawB23_mem (f : Fin 6 → A) (u2 u3) :
    rawB23 (K := K) f u2 u3 ∈ ⋀[A]^3 (KaehlerDifferential K A) := by
  unfold rawB23
  refine Submodule.smul_mem _ _ ?_
  rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_three_of_covDer _ _ _ _ _ _ _ _))
    (Submodule.smul_mem _ _ (mem_three_of_covDer _ _ _ _ _ _ _ _))

lemma rawB04_mem (f : Fin 6 → A) (u0 u4) :
    rawB04 (K := K) f u0 u4 ∈ ⋀[A]^3 (KaehlerDifferential K A) :=
  rawB23_mem _ _ _

/-! ### Functoriality Along `φ : A →ₐ[K] B` -/

section Functoriality

variable {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

lemma rawA013_map (f : Fin 6 → A) (u0 u1 u3) :
    deRhamAlgMap φ (rawA013 (K := K) f u0 u1 u3) =
      rawA013 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA013, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA023_map (f : Fin 6 → A) (u0 u2 u3) :
    deRhamAlgMap φ (rawA023 (K := K) f u0 u2 u3) =
      rawA023 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA023, deRhamAlgMap_smul_A, map_neg, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA123_map (f : Fin 6 → A) (u1 u2 u3) :
    deRhamAlgMap φ (rawA123 (K := K) f u1 u2 u3) =
      rawA123 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA123, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA124_map (f : Fin 6 → A) (u1 u2 u4) :
    deRhamAlgMap φ (rawA124 (K := K) f u1 u2 u4) =
      rawA124 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA124, rawA124, map_neg]
  congr 1
  have h1 := rawA013_map (K := K) φ (swapF f) u2 u1 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA013 (K := K) g₁ a1 b1 c1 = rawA013 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA024_map (f : Fin 6 → A) (u0 u2 u4) :
    deRhamAlgMap φ (rawA024 (K := K) f u0 u2 u4) =
      rawA024 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA024, rawA024, map_neg]
  congr 1
  have h1 := rawA023_map (K := K) φ (swapF f) u2 u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA023 (K := K) g₁ a1 b1 c1 = rawA023 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA014_map (f : Fin 6 → A) (u0 u1 u4) :
    deRhamAlgMap φ (rawA014 (K := K) f u0 u1 u4) =
      rawA014 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA014, rawA014, map_neg]
  congr 1
  have h1 := rawA123_map (K := K) φ (swapF f) u1 u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA123 (K := K) g₁ a1 b1 c1 = rawA123 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA134_map (f : Fin 6 → A) (u1 u3 u4) :
    deRhamAlgMap φ (rawA134 (K := K) f u1 u3 u4) =
      rawA134 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  simp only [rawA134, map_smul, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA034_map (f : Fin 6 → A) (u0 u3 u4) :
    deRhamAlgMap φ (rawA034 (K := K) f u0 u3 u4) =
      rawA034 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  simp only [rawA034, map_sub, map_add, map_smul, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA234_map (f : Fin 6 → A) (u2 u3 u4) :
    deRhamAlgMap φ (rawA234 (K := K) f u2 u3 u4) =
      rawA234 (K := K) (φ ∘ f) (u2.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA234, rawA234, map_neg]
  congr 1
  have h1 := rawA034_map (K := K) φ (swapF f) u2 u4 u3
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA034 (K := K) g₁ a1 b1 c1 = rawA034 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawB23_map (f : Fin 6 → A) (u2 u3) :
    deRhamAlgMap φ (rawB23 (K := K) f u2 u3) =
      rawB23 (K := K) (φ ∘ f) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawB23, deRhamAlgMap_smul_A, map_mul, map_sub, map_pow, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawB04_map (f : Fin 6 → A) (u0 u4) :
    deRhamAlgMap φ (rawB04 (K := K) f u0 u4) =
      rawB04 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawB04, rawB04]
  have h1 := rawB23_map (K := K) φ (swapF f) u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 a2 b2),
      rawB23 (K := K) g₁ a1 b1 = rawB23 (K := K) g₂ a2 b2 := by
    rintro _ _ rfl _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _)

end Functoriality

end FormsDef

/-! ### Weight-0 Scaling Invariance & All 17 Algebraic Cocycle Equations -/

section ScalingAndCocycle

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Fundamental covariant-derivative relation on `f 3` invertible:
`f₃ ω₂^{(3)} + f₄ ω₀^{(3)} + f₀ ω₄^{(3)} + f₅ ω₁^{(3)} + f₁ ω₅^{(3)} = 0`. -/
lemma covDer3_rel {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u3 : IsUnit (f 3)) :
    f 3 • covDer (K := K) (f 3) u3 2 (f 2) +
    f 4 • covDer (K := K) (f 3) u3 2 (f 0) +
    f 0 • covDer (K := K) (f 3) u3 4 (f 4) +
    f 5 • covDer (K := K) (f 3) u3 3 (f 1) +
    f 1 • covDer (K := K) (f 3) u3 3 (f 5) = 0 := by
  have h0 : covDer (K := K) (f 3) u3 6 (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) = 0 := by
    rw [hrel, covDer_zero]
  rw [covDer_add, covDer_add] at h0
  rw [show (6 : ℤ) = 2 + 4 by norm_num, covDer_mul, covDer_mul] at h0
  rw [show (2 + 4 : ℤ) = 3 + 3 by norm_num, covDer_mul] at h0
  rw [covDer_self, smul_zero, zero_add] at h0
  rw [← h0]; abel

/-- Fundamental covariant-derivative relation on `f 4` invertible:
`f₃ ω₂^{(4)} + f₂ ω₃^{(4)} + f₄ ω₀^{(4)} + f₅ ω₁^{(4)} + f₁ ω₅^{(4)} = 0`. -/
lemma covDer4_rel {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u4 : IsUnit (f 4)) :
    f 3 • covDer (K := K) (f 4) u4 2 (f 2) +
    f 2 • covDer (K := K) (f 4) u4 4 (f 3) +
    f 4 • covDer (K := K) (f 4) u4 2 (f 0) +
    f 5 • covDer (K := K) (f 4) u4 3 (f 1) +
    f 1 • covDer (K := K) (f 4) u4 3 (f 5) = 0 := by
  have h := covDer3_rel (K := K) (swapF_rel hrel) u4
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [← h]; abel

lemma scale_unit {f : Fin 6 → A} (L : Aˣ) (i : Fin 6) (ui : IsUnit (f i)) :
    IsUnit (scaleF L f i) :=
  (L.isUnit.pow (gysinWt i)).mul ui

private lemma L_inv_pow_mul (L : Aˣ) (n : ℕ) : (L⁻¹ : Aˣ).1 ^ n * L.1 ^ n = 1 := by
  rw [← mul_pow, Units.inv_mul, one_pow]

lemma rawA013_scale (L : Aˣ) (f : Fin 6 → A) (u0 u1 u3) :
    rawA013 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 1 u1) (scale_unit L 3 u3) =
      rawA013 (K := K) f u0 u1 u3 := by
  simp only [rawA013, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u1 L 3]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h2 := L_inv_pow_mul L 2
  have h3 := L_inv_pow_mul L 3
  linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1 * (L⁻¹ : Aˣ).1 ^ 3 * L.1 ^ 3) * h2 +
    (u0.unit⁻¹.1 * u1.unit⁻¹.1) * h3

lemma rawA023_scale (L : Aˣ) (f : Fin 6 → A) (u0 u2 u3) :
    rawA023 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawA023 (K := K) f u0 u2 u3 := by
  simp only [rawA023, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h8 : (L⁻¹ : Aˣ).1 ^ 8 * L.1 ^ 8 = 1 := L_inv_pow_mul L 8
  linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h8

lemma rawA123_scale (L : Aˣ) (f : Fin 6 → A) (u1 u2 u3) :
    rawA123 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawA123 (K := K) f u1 u2 u3 := by
  simp only [rawA123, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u1 L 3, isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h9 : (L⁻¹ : Aˣ).1 ^ 9 * L.1 ^ 9 = 1 := L_inv_pow_mul L 9
  linear_combination (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h9

lemma rawA134_scale (L : Aˣ) (f : Fin 6 → A) (u1 u3 u4) :
    rawA134 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA134 (K := K) f u1 u3 u4 := by
  simp only [rawA134, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u1 L 3, isUnit_scale_inv u3 L 4]
  have hc1 := covDer_scale (K := K) (f 4) u4 3 (f 1) L
  have hc3 := covDer_scale (K := K) (f 4) u4 4 (f 3) L
  simp only [Nat.cast_ofNat] at hc1 hc3
  rw [hc1, hc3, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 2
  have h7 : (L⁻¹ : Aˣ).1 ^ 7 * L.1 ^ 7 = 1 := L_inv_pow_mul L 7
  linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * h7

lemma rawA034_scale (L : Aˣ) (f : Fin 6 → A) (u0 u3 u4) :
    rawA034 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA034 (K := K) f u0 u3 u4 := by
  simp only [rawA034, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u3 L 4, isUnit_scale_inv u4 L 4]
  have hc0 := covDer_scale (K := K) (f 4) u4 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 4) u4 3 (f 1) L
  have hc3 := covDer_scale (K := K) (f 4) u4 4 (f 3) L
  have hc5 := covDer_scale (K := K) (f 4) u4 3 (f 5) L
  simp only [Nat.cast_ofNat] at hc0 hc1 hc3 hc5
  rw [hc0, hc1, hc3, hc5]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  · congr 1
    · congr 2
      have h6 : (L⁻¹ : Aˣ).1 ^ 6 * L.1 ^ 6 = 1 := L_inv_pow_mul L 6
      linear_combination (u0.unit⁻¹.1 * u3.unit⁻¹.1) * h6
    · congr 1
      have h10 : (L⁻¹ : Aˣ).1 ^ 10 * L.1 ^ 10 = 1 := L_inv_pow_mul L 10
      linear_combination (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * h10
  · congr 1
    have h6 : (L⁻¹ : Aˣ).1 ^ 6 * L.1 ^ 6 = 1 := L_inv_pow_mul L 6
    linear_combination (u0.unit⁻¹.1 * u4.unit⁻¹.1) * h6

lemma rawB23_scale (L : Aˣ) (f : Fin 6 → A) (u2 u3) :
    rawB23 (K := K) (scaleF L f) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawB23 (K := K) f u2 u3 := by
  simp only [rawB23, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  have hc4 := covDer_scale (K := K) (f 3) u3 4 (f 4) L
  have hc5 := covDer_scale (K := K) (f 3) u3 3 (f 5) L
  simp only [Nat.cast_ofNat] at hc0 hc1 hc4 hc5
  rw [hc0, hc1, hc4, hc5]
  have hmid : (L.1 ^ 4 * f 4) • (L.1 ^ 3 • covDer (K := K) (f 3) u3 3 (f 5)) -
      (L.1 ^ 3 * f 5) • (L.1 ^ 4 • covDer (K := K) (f 3) u3 4 (f 4)) =
      L.1 ^ 7 • (f 4 • covDer (K := K) (f 3) u3 3 (f 5) - f 5 • covDer (K := K) (f 3) u3 4 (f 4)) := by
    rw [smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hmid]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have h12 : (L⁻¹ : Aˣ).1 ^ 12 * L.1 ^ 12 = 1 := L_inv_pow_mul L 12
  linear_combination (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * h12

lemma rawA124_scale (L : Aˣ) (f : Fin 6 → A) (u1 u2 u4) :
    rawA124 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 2 u2) (scale_unit L 4 u4) =
      rawA124 (K := K) f u1 u2 u4 := by
  unfold rawA124
  have h := rawA013_scale (K := K) L (swapF f) u2 u1 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA024_scale (L : Aˣ) (f : Fin 6 → A) (u0 u2 u4) :
    rawA024 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 2 u2) (scale_unit L 4 u4) =
      rawA024 (K := K) f u0 u2 u4 := by
  unfold rawA024
  have h := rawA023_scale (K := K) L (swapF f) u2 u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA014_scale (L : Aˣ) (f : Fin 6 → A) (u0 u1 u4) :
    rawA014 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 1 u1) (scale_unit L 4 u4) =
      rawA014 (K := K) f u0 u1 u4 := by
  unfold rawA014
  have h := rawA123_scale (K := K) L (swapF f) u1 u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA234_scale (L : Aˣ) (f : Fin 6 → A) (u2 u3 u4) :
    rawA234 (K := K) (scaleF L f) (scale_unit L 2 u2) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA234 (K := K) f u2 u3 u4 := by
  unfold rawA234
  have h := rawA034_scale (K := K) L (swapF f) u2 u4 u3
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawB04_scale (L : Aˣ) (f : Fin 6 → A) (u0 u4) :
    rawB04 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 4 u4) =
      rawB04 (K := K) f u0 u4 := by
  unfold rawB04
  have h := rawB23_scale (K := K) L (swapF f) u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using h

lemma rawA134_swap (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA134 (K := K) (swapF f) u1 u4 u3 = -rawA134 (K := K) f u1 u3 u4 := by
  simp only [rawA134, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 := covDer_change_ref (K := K) (f 3) (f 4) u3 u4 3 (f 1)
  have hc4 := covDer_change_ref (K := K) (f 3) (f 4) u3 u4 4 (f 4)
  rw [covDer_self, zero_sub] at hc4
  have h4 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  rw [h4, one_smul] at hc4
  rw [hc1, hc4, sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, covDer_mul_self, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero,
      smul_neg, smul_neg, smul_smul]
  have hu4 : u4.unit⁻¹.1 * f 4 = 1 := isUnit_inv_mul u4
  have hcoeff : u1.unit⁻¹.1 * u4.unit⁻¹.1 * (f 4 * u3.unit⁻¹.1) = u1.unit⁻¹.1 * u3.unit⁻¹.1 := by
    linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * hu4
  rw [hcoeff]

omit [CharZero K] in
/-- Čech equation (1/5): `(0, 1, 2, 3)`. -/
lemma cech_0123 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    rawA123 (K := K) f u1 u2 u3 - rawA023 f u0 u2 u3 + rawA013 f u0 u1 u3 = 0 := by
  simp only [rawA123, rawA023, rawA013, neg_smul, sub_neg_eq_add, ← add_smul]
  have hcoef :
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
      f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
      u0.unit⁻¹.1 * u1.unit⁻¹.1 = 0 := by
    have h0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have h1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
    have h2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have h3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
          f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u1.unit⁻¹.1
        = (f 0 * u0.unit⁻¹.1) * (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 1 * u1.unit⁻¹.1) * (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u1.unit⁻¹.1) := by
          rw [h0, h1, h2, h3]; ring
      _ = (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) := by ring
      _ = 0 := by rw [hrel, zero_mul]
  rw [hcoef, zero_smul]

omit [CharZero K] in
/-- Čech equation (2/5): `(0, 1, 2, 4)` (duality image of `(0, 1, 2, 3)`!). -/
lemma cech_0124 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    rawA124 (K := K) f u1 u2 u4 - rawA024 f u0 u2 u4 + rawA014 f u0 u1 u4 = 0 := by
  have h := cech_0123 (K := K) (swapF_rel hrel) u2 u1 u0 u4
  simp only [rawA124, rawA024, rawA014]
  have hneg : -(rawA123 (K := K) (swapF f) u1 u0 u4 - rawA023 (swapF f) u2 u0 u4 +
      rawA013 (swapF f) u2 u1 u4) = 0 := by rw [h, neg_zero]
  rw [← hneg]; abel

/-- Čech equation (3/5): `(0, 1, 3, 4)`. -/
lemma cech_0134 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA134 (K := K) f u1 u3 u4 - rawA034 f u0 u3 u4 + rawA014 f u0 u1 u4 - rawA013 f u0 u1 u3 = 0 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have hω11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have hω33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
  have hω31 : ω3 * ω1 = -(ω1 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 1)
  have h013 : rawA013 (K := K) f u0 u1 u3 =
      (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) -
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
      (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
    unfold rawA013
    rw [covDer_change_ref (f 3) (f 4) u3 u4 2 (f 0), covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1)]
    have h24 : ((2 : ℤ) : K) / 4 = (1 / 2 : K) := by norm_num
    have h34 : ((3 : ℤ) : K) / 4 = (3 / 4 : K) := by norm_num
    rw [h24, h34]
    have h1 : (ω0 - (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • ω3)) *
        (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) =
        ω0 * ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω31, smul_neg, smul_neg, sub_neg_eq_add]
    rw [h1, smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (1 / 2 : K),
        smul_smul, smul_smul]
    have hc1 : u0.unit⁻¹.1 * u1.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) = u0.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u1
    have hc0 : u0.unit⁻¹.1 * u1.unit⁻¹.1 * (f 0 * u3.unit⁻¹.1) = u1.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u0
    rw [hc1, hc0]
  have h014 : rawA014 (K := K) f u0 u1 u4 =
      (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω1) +
      (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) +
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1) := by
    simp only [rawA014, rawA123, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
    have hpull : (f 3 * u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω2 * ω1) =
        (u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • ((f 3 • ω2) * ω1) := by
      rw [smul_mul_assoc, smul_smul]; congr 1; ring
    rw [hpull, hrel4, neg_mul, smul_neg, neg_neg]
    simp only [add_mul, smul_mul_assoc, hω11, smul_zero, add_zero, smul_add, smul_smul]
    have c1 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 2 =
        f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    have c2 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 4 = u0.unit⁻¹.1 * u1.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1) * isUnit_inv_mul u4
    have c3 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 1 = u0.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u1
    rw [c1, c2, c3]
  rw [h013, h014]
  change (-(1 / 2 : K)) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) -
      ((3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω1) +
        (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) +
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1)) -
      ((u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) -
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) = 0
  rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), covDer_anticomm (f 4) u4 3 3 (f 5) (f 1)]
  simp only [smul_neg, neg_smul]
  have h13 : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) = 0 := by
    have hhalf : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) =
        -((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_eq_add_neg, ← neg_add, ← add_smul]
      have h1 : (1 / 2 : K) + (1 / 2 : K) = 1 := by norm_num
      rw [h1, one_smul]
    have hsum : -(u1.unit⁻¹.1 * u3.unit⁻¹.1) -
        f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
        f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 = 0 := by
      have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
      have hu1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
      have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
      have hu4 : f 4 * u4.unit⁻¹.1 = 1 := isUnit_mul_inv u4
      calc
        -(u1.unit⁻¹.1 * u3.unit⁻¹.1) -
            f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
            f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1
          = -((f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * (u1.unit⁻¹.1 * u3.unit⁻¹.1)) -
            (f 1 * u1.unit⁻¹.1) * (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) -
            (f 3 * u3.unit⁻¹.1) * (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) := by
            rw [hu0, hu1, hu3, hu4]; ring
        _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
              (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) := by ring
        _ = 0 := by rw [hrel, neg_zero, zero_mul]
    have hre : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) =
        (-((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
          (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) := by abel
    rw [hre, hhalf, ← neg_smul, ← sub_smul, ← sub_smul, hsum, zero_smul]
  rw [← h13]; abel

/-- Čech equation (4/5): `(1, 2, 3, 4)` (duality image of `(0, 1, 3, 4)`!). -/
lemma cech_1234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA234 (K := K) f u2 u3 u4 - rawA134 f u1 u3 u4 + rawA124 f u1 u2 u4 - rawA123 f u1 u2 u3 = 0 := by
  have h := cech_0134 (K := K) (swapF_rel hrel) u2 u1 u4 u3
  have h134 := rawA134_swap (K := K) f u1 u3 u4
  have h014 : rawA014 (K := K) (swapF f) u2 u1 u3 = -rawA123 (K := K) f u1 u2 u3 := by
    unfold rawA014
    have hcongr : ∀ (g : Fin 6 → A) (hg : g = f) (a b c),
        rawA123 (K := K) g a b c = rawA123 (K := K) f u1 u2 u3 := by
      rintro _ rfl _ _ _; rfl
    exact congrArg Neg.neg (hcongr (swapF (swapF f)) (swapF_swapF f) _ _ _)
  rw [h134, h014] at h
  change -rawA034 (K := K) (swapF f) u2 u4 u3 - rawA134 f u1 u3 u4 +
      (-rawA013 (K := K) (swapF f) u2 u1 u4) - rawA123 f u1 u2 u3 = 0
  rw [← h]; abel

/-- Čech equation (5/5): `(0, 2, 3, 4)` (direct, zero division by `f 1`!). -/
lemma cech_0234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA234 (K := K) f u2 u3 u4 - rawA034 f u0 u3 u4 + rawA024 f u0 u2 u4 - rawA023 f u0 u2 u3 = 0 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have hω11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have hω33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
  have hω31 : ω3 * ω1 = -(ω1 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 1)
  have hω35 : ω3 * ω5 = -(ω5 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 5)
  have hω51 : ω5 * ω1 = -(ω1 * ω5) := covDer_anticomm (f 4) u4 3 3 (f 5) (f 1)
  have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
    eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
  have h24 : ((2 : ℤ) : K) / 4 = (1 / 2 : K) := by norm_num
  have h34 : ((3 : ℤ) : K) / 4 = (3 / 4 : K) := by norm_num
  have h44 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  -- 1. Expand `-rawA023` in ref `4`:
  have h023 : -rawA023 (K := K) f u0 u2 u3 =
      (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) -
      (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) +
      (1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) := by
    unfold rawA023
    rw [neg_smul, neg_neg,
        covDer_change_ref (f 3) (f 4) u3 u4 2 (f 0),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1), h24, h34]
    have hprod : (ω0 - (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • ω3)) *
        (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) =
        ω0 * ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω31, smul_neg, smul_neg, sub_neg_eq_add]
    rw [hprod, smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (1 / 2 : K),
        smul_smul, smul_smul]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 0 * u3.unit⁻¹.1) =
        f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u0
    rw [c1, c2]
  -- 2. Expand `rawA234` in ref `4` and eliminate `f₃ ω₂`:
  have h234 : rawA234 (K := K) f u2 u3 u4 =
      (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
      (1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
      (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) := by
    simp only [rawA234, rawA034, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [covDer_change_ref (f 3) (f 4) u3 u4 2 (f 2),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1),
        covDer_change_ref (f 3) (f 4) u3 u4 4 (f 4),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 5),
        covDer_self, zero_sub, h24, h34, h44, one_smul]
    have hp1 : (ω2 - (1 / 2 : K) • ((f 2 * u3.unit⁻¹.1) • ω3)) * (-((f 4 * u3.unit⁻¹.1) • ω3)) =
        -((f 4 * u3.unit⁻¹.1) • (ω2 * ω3)) := by
      rw [sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          hω33, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero]
    have hp2 : (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) * (-((f 4 * u3.unit⁻¹.1) • ω3)) =
        -((f 4 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          hω33, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero]
    have hp3 : (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) *
        (ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • ω3)) =
        ω1 * ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • (ω1 * ω3)) +
        (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω5 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω35, smul_neg, smul_neg, sub_neg_eq_add]
    rw [hp1, hp2, hp3]
    have ht1 : -((3 / 4 : K) • ((u2.unit⁻¹.1 * u4.unit⁻¹.1) • (-((f 4 * u3.unit⁻¹.1) • (ω2 * ω3))))) =
        (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) -
        (3 / 4 : K) • ((f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) := by
      rw [smul_neg, smul_neg, neg_neg, smul_smul]
      have hc : u2.unit⁻¹.1 * u4.unit⁻¹.1 * (f 4 * u3.unit⁻¹.1) =
          u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 3 := by
        linear_combination (u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u4 -
          (u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u3
      rw [hc, ← smul_smul, ← smul_mul_assoc, hrel4, neg_mul, smul_neg, smul_neg]
      simp only [add_mul, smul_mul_assoc, hω33, smul_zero, zero_add, smul_add, smul_smul]
      have a0 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 4 = f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have a1 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 5 = f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have a5 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 1 = f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      rw [a0, a1, a5, neg_smul, neg_add, neg_add]; abel
    have ht2 : -((f 5 * u2.unit⁻¹.1 * u4.unit⁻¹.1 * u3.unit⁻¹.1) • (-((f 4 * u3.unit⁻¹.1) • (ω1 * ω3)))) =
        (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) := by
      rw [smul_neg, neg_neg, smul_smul]
      congr 1
      linear_combination (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u4
    have ht3 : (u2.unit⁻¹.1 * u3.unit⁻¹.1) •
        (ω1 * ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • (ω1 * ω3)) +
          (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω5 * ω3))) =
        (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
        (3 / 4 : K) • ((f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) := by
      rw [smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (3 / 4 : K),
          smul_smul, smul_smul]
      have c5 : u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 5 * u3.unit⁻¹.1) = f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have c1 : u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) = f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      rw [c5, c1]
    have hcoeff13 : -((3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))) +
        (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) =
        -((1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))) := by
      set z := (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)
      have h1 : -((3 / 4 : K) • z) + z - (3 / 4 : K) • z =
          ((-(3 / 4 : K)) + 1 - (3 / 4 : K)) • z := by
        rw [sub_smul, add_smul, neg_smul, one_smul]
      rw [h1, show (-(3 / 4 : K)) + 1 - (3 / 4 : K) = -(1 / 2 : K) by norm_num, neg_smul]
    rw [neg_sub, sub_eq_add_neg, neg_add, ht1, ht2, ht3]
    calc
      ((u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) -
          (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) +
          (3 / 4 : K) • (f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) +
          ((-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) -
            (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
            (3 / 4 : K) • (f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3) +
            (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))
        = (-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) +
          (-((3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
            (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
            (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
          (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) := by abel
      _ = _ := by rw [hcoeff13]; abel
  -- 3. Expand `rawA024` via `covDer4_rel`:
  have h024 : rawA024 (K := K) f u0 u2 u4 =
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) +
      (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := by
    simp only [rawA024, rawA023, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_smul, neg_neg]
    have hpull : (f 5 * u2.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω2 * ω1) =
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • ((f 3 • ω2) * ω1) := by
      rw [smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u3
    rw [hpull, hrel4, neg_mul, smul_neg]
    simp only [add_mul, smul_mul_assoc, hω11, smul_zero, add_zero, smul_add, smul_smul]
    rw [hω31, hω51]
    simp only [smul_neg, neg_add, neg_neg]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 2 =
        f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u2
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 4 =
        f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u4
    have c3 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 1 =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    rw [c1, c2, c3]; abel
  -- 4. Combine all 4 terms:
  have hsum03 : -(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) -
      u0.unit⁻¹.1 * u3.unit⁻¹.1 -
      f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 = 0 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      -(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) - u0.unit⁻¹.1 * u3.unit⁻¹.1 -
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2
        = -((f 0 * u0.unit⁻¹.1) * (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) -
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u3.unit⁻¹.1) -
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by
          rw [hu0, hu2, hu3]; ring
      _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = 0 := by rw [hrel, neg_zero, zero_mul]
  have hsum15 : u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u4.unit⁻¹.1 +
      f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 = 0 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    have hu4 : f 4 * u4.unit⁻¹.1 = 1 := isUnit_mul_inv u4
    calc
      u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u4.unit⁻¹.1 +
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1
        = (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * (u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u4.unit⁻¹.1) +
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
          rw [hu0, hu2, hu3, hu4]; ring
      _ = (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) := by ring
      _ = 0 := by rw [hrel, zero_mul]
  have hkill03 : (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) -
      (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) = 0 := by
    calc
      _ = (3 / 4 : K) • ((-(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) -
            u0.unit⁻¹.1 * u3.unit⁻¹.1 -
            f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) := by
          rw [sub_smul, sub_smul, neg_smul, smul_sub, smul_sub, neg_smul, smul_neg]
      _ = 0 := by rw [hsum03, zero_smul, smul_zero]
  have hkill15 : (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) +
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) +
      (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) = 0 := by
    rw [← add_smul, ← add_smul, hsum15, zero_smul]
  have h034_def : rawA034 (K := K) f u0 u3 u4 =
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := rfl
  rw [sub_eq_add_neg _ (rawA023 f u0 u2 u3), h234, h034_def, h024, h023]
  have hcomb : ((-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) -
      (1 / 2 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) +
      (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5)) -
      ((3 / 4 : K) • (u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) +
        (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) -
        (3 / 4 : K) • (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) +
        (1 / 2 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) =
      ((-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) -
        (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3))) +
      ((u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) +
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) +
        (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) := by abel
  rw [hcomb, hkill03, hkill15, add_zero]

/-! ### Exterior Derivative Equations (`d a = δ b` and `d b = 0`) -/

omit [CharZero K] in
/-- Mixed equation (1/10): `d(a_{013}) = 0`. -/
lemma diff_rawA013 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA013 (K := K) f u0 u1 u3) = 0 := by
  unfold rawA013
  rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
  rw [show (-5 : ℤ) = (-2) + (-3) by norm_num, covDer_mul,
      covDer_inv (f 3) u3 2 (f 0) u0, covDer_inv (f 3) u3 3 (f 1) u1]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have h1 : covDer (K := K) (f 3) u3 3 (f 1) * covDer (K := K) (f 3) u3 2 (f 0) *
      covDer (K := K) (f 3) u3 3 (f 1) = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h2 : covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 2 (f 0) *
      covDer (K := K) (f 3) u3 3 (f 1) = 0 := by
    rw [covDer_mul_self, zero_mul]
  rw [h1, h2]
  simp

omit [CharZero K] in
/-- Mixed equation (2/10): `d(a_{124}) = 0` (duality of `d(a_{013}) = 0`). -/
lemma diff_rawA124 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA124 (K := K) f u1 u2 u4) = 0 := by
  rw [rawA124, map_neg, diff_rawA013 (swapF f) u2 u1 u4, neg_zero]

omit [CharZero K] in
/-- Mixed equation (3/10): `d(a_{134}) = 0`. -/
lemma diff_rawA134 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA134 (K := K) f u1 u3 u4) = 0 := by
  unfold rawA134
  rw [map_smul, covDer_totDiff_mul₂ (f 4) u4 (-7) 3 4 (by norm_num)]
  rw [show (-7 : ℤ) = (-3) + (-4) by norm_num, covDer_mul,
      covDer_inv (f 4) u4 3 (f 1) u1, covDer_inv (f 4) u4 4 (f 3) u3]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have h1 : covDer (K := K) (f 4) u4 4 (f 3) * covDer (K := K) (f 4) u4 3 (f 1) *
      covDer (K := K) (f 4) u4 4 (f 3) = 0 := by
    rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h2 : covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 3 (f 1) *
      covDer (K := K) (f 4) u4 4 (f 3) = 0 := by
    rw [covDer_mul_self, zero_mul]
  rw [h1, h2]
  simp

/-- Mixed equation (4/10): `d(a_{023}) = b_{23}`. -/
lemma diff_rawA023 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA023 (K := K) f u0 u2 u3) = rawB23 (K := K) f u2 u3 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hω00 : ω0 * ω0 * ω1 = 0 := by rw [covDer_mul_self, zero_mul]
  have h101 : ω1 * ω0 * ω1 = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have hLHS0 : deRhamTotalDiff K A (rawA023 (K := K) f u0 u2 u3) =
      -((u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1)) -
      (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)) • (ω5 * ω0 * ω1) := by
    unfold rawA023
    rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
    rw [covDer_neg,
        show (-5 : ℤ) = (-1) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 4 (f 3) u3, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 1 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 2) u2]
    rw [show (1 : ℤ) = 3 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 0) u0]
    change -(u3.unit⁻¹.1 • ((f 5 * u0.unit⁻¹.1) • (-(u2.unit⁻¹.1 ^ 2) • ω2) +
        u2.unit⁻¹.1 • (f 5 • (-(u0.unit⁻¹.1 ^ 2) • ω0) + u0.unit⁻¹.1 • ω5))) * ω0 * ω1 = _
    simp only [neg_mul, add_mul, smul_mul_assoc, smul_add, hω00, smul_zero, neg_zero, zero_add,
      smul_smul, neg_add, sub_eq_add_neg]
  have hrel3 : f 3 • ω2 * ω0 * ω1 = -(f 0 • (ω4 * ω0 * ω1) + f 1 • (ω5 * ω0 * ω1)) := by
    have h1 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
    rw [h1, neg_mul, neg_mul]
    simp only [add_mul, smul_mul_assoc, hω00, h101, smul_zero, zero_add, add_zero]
  have hterm2 : -((u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1)) =
      -((f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1)) -
      ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1)) := by
    have hp : -(u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (f 3 • ω2 * ω0 * ω1) := by
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1) * isUnit_inv_mul u3
    rw [← neg_smul, hp, hrel3, smul_neg, smul_add, smul_smul, smul_smul, neg_add]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 0 =
        f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u0
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 1 =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2, sub_eq_add_neg]
  have hsum5 : -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
      u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1) =
      f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
          u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)
        = -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)) := by
          rw [hu2, hu3]; ring
      _ = -(f 2 * f 3 + f 1 * f 5) * (u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = (f 0 * f 4) * (u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
          have h' : -(f 2 * f 3 + f 1 * f 5) = f 0 * f 4 := by linear_combination -hrel
          rw [h']
      _ = (f 0 * u0.unit⁻¹.1) * (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by rw [hu0, one_mul]
  have hb23_def : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hLHS0, hterm2, hb23_def, ← hsum5, sub_smul, neg_smul]
  abel

/-- Mixed equation (5/10): `d(a_{123}) = b_{23}`. -/
lemma diff_rawA123 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA123 (K := K) f u1 u2 u3) = rawB23 (K := K) f u2 u3 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hω00 : ω0 * ω0 * ω1 = 0 := by rw [covDer_mul_self, zero_mul]
  have h101 : ω1 * ω0 * ω1 = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have hLHS0 : deRhamTotalDiff K A (rawA123 (K := K) f u1 u2 u3) =
      (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) +
      (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)) • (ω4 * ω0 * ω1) := by
    unfold rawA123
    rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
    rw [show (-5 : ℤ) = (-1) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 4 (f 3) u3, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 1 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 2) u2]
    rw [show (1 : ℤ) = 4 + (-3) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 3 (f 1) u1]
    change u3.unit⁻¹.1 • ((f 4 * u1.unit⁻¹.1) • (-(u2.unit⁻¹.1 ^ 2) • ω2) +
        u2.unit⁻¹.1 • (f 4 • (-(u1.unit⁻¹.1 ^ 2) • ω1) + u1.unit⁻¹.1 • ω4)) * ω0 * ω1 = _
    simp only [add_mul, smul_mul_assoc, smul_add, h101, smul_zero, zero_add, smul_smul]
  have hrel3 : f 3 • ω2 * ω0 * ω1 = -(f 0 • (ω4 * ω0 * ω1) + f 1 • (ω5 * ω0 * ω1)) := by
    have h1 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
    rw [h1, neg_mul, neg_mul]
    simp only [add_mul, smul_mul_assoc, hω00, h101, smul_zero, zero_add, add_zero]
  have hterm2 : (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
      (f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) +
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) := by
    have hp : (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
        (-(f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2)) • (f 3 • ω2 * ω0 * ω1) := by
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1) * isUnit_inv_mul u3
    rw [hp, hrel3, neg_smul, smul_neg, neg_neg, smul_add, smul_smul, smul_smul]
    have c1 : f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 0 =
        f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 1 =
        f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u1
    rw [c1, c2]
  have hsum4 : f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
      u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1) =
      -(f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
    have hu1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
          u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)
        = f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)) := by
          rw [hu2, hu3]; ring
      _ = (f 2 * f 3 + f 0 * f 4) * (u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = -(f 1 * f 5) * (u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
          have h' : f 2 * f 3 + f 0 * f 4 = -(f 1 * f 5) := by linear_combination hrel
          rw [h']
      _ = -((f 1 * u1.unit⁻¹.1) * (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2)) := by ring
      _ = -(f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by rw [hu1, one_mul]
  have hb23_def : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hLHS0, hterm2, hb23_def, sub_eq_add_neg, ← neg_smul, ← hsum4, add_smul]
  abel

/-- Mixed equation (6/10): `d(a_{024}) = -b_{04}` (duality of `d(a_{023}) = b_{23}`). -/
lemma diff_rawA024 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA024 (K := K) f u0 u2 u4) = -rawB04 (K := K) f u0 u4 := by
  rw [rawA024, map_neg, diff_rawA023 (swapF_rel hrel) u2 u0 u4, rawB04]

/-- Mixed equation (7/10): `d(a_{014}) = -b_{04}` (duality of `d(a_{123}) = b_{23}`). -/
lemma diff_rawA014 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA014 (K := K) f u0 u1 u4) = -rawB04 (K := K) f u0 u4 := by
  rw [rawA014, map_neg, diff_rawA123 (swapF_rel hrel) u1 u0 u4, rawB04]

/-- Mixed equation (8/10): `d(a_{034}) = -b_{04}`. -/
lemma diff_rawA034 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA034 (K := K) f u0 u3 u4) = -rawB04 (K := K) f u0 u4 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have h003 : ω0 * ω0 * ω3 = 0 := by rw [covDer_mul_self, zero_mul]
  have h303 : ω3 * ω0 * ω3 = 0 := by
    rw [covDer_anticomm (f 4) u4 4 2 (f 3) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h313 : ω3 * ω1 * ω3 = 0 := by
    rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have ht1 : deRhamTotalDiff K A
      ((3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3))) = 0 := by
    rw [map_smul, covDer_totDiff_mul₂ (f 4) u4 (-6) 2 4 (by norm_num)]
    rw [show (-6 : ℤ) = (-2) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 2 (f 0) u0, covDer_inv (f 4) u4 4 (f 3) u3]
    change (3 / 4 : K) • ((u0.unit⁻¹.1 • (-(u3.unit⁻¹.1 ^ 2) • ω3) +
        u3.unit⁻¹.1 • (-(u0.unit⁻¹.1 ^ 2) • ω0)) * ω0 * ω3) = 0
    simp only [add_mul, smul_mul_assoc, h003, h303, smul_zero, add_zero]
  have ht2 : deRhamTotalDiff K A
      ((f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3)) =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1 * ω3) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω0 * ω1 * ω3) := by
    rw [covDer_totDiff_mul₂ (f 4) u4 (-7) 3 4 (by norm_num)]
    rw [show (-7 : ℤ) = (-3) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 4) u4, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-3 : ℤ) = 1 + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 3) u3]
    rw [show (1 : ℤ) = 3 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 2 (f 0) u0]
    change u4.unit⁻¹.1 • ((f 5 * u0.unit⁻¹.1) • (-(u3.unit⁻¹.1 ^ 2) • ω3) +
        u3.unit⁻¹.1 • (f 5 • (-(u0.unit⁻¹.1 ^ 2) • ω0) + u0.unit⁻¹.1 • ω5)) * ω1 * ω3 = _
    simp only [add_mul, neg_mul, smul_mul_assoc, smul_add, neg_smul, smul_neg, smul_smul,
      h313, smul_zero, neg_zero, zero_add]
    rw [add_comm, sub_eq_add_neg]
    have c1 : u4.unit⁻¹.1 * (u3.unit⁻¹.1 * u0.unit⁻¹.1) = u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    have c2 : u4.unit⁻¹.1 * (u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 ^ 2)) =
        f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    rw [c1, c2]
  have ht3 : deRhamTotalDiff K A ((u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) =
      -((u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω0 * ω1 * ω5)) := by
    rw [covDer_totDiff_mul₂ (f 4) u4 (-6) 3 3 (by norm_num)]
    rw [show (-6 : ℤ) = (-2) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 4) u4, covDer_self, smul_zero, smul_zero, zero_add,
        covDer_inv (f 4) u4 2 (f 0) u0]
    change (u4.unit⁻¹.1 • (-(u0.unit⁻¹.1 ^ 2) • ω0)) * ω1 * ω5 = _
    simp only [neg_mul, smul_mul_assoc, neg_smul, smul_neg, smul_smul]
    have c1 : u4.unit⁻¹.1 * u0.unit⁻¹.1 ^ 2 = u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by ring
    rw [c1]
  have hLHS : deRhamTotalDiff K A (rawA034 (K := K) f u0 u3 u4) =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω5 * ω1) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω0 * ω1) +
      (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω5 * ω0 * ω1) := by
    have hdef : rawA034 (K := K) f u0 u3 u4 =
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := rfl
    rw [hdef, map_sub, map_add, ht1, zero_add, ht2, ht3, sub_neg_eq_add,
        covDer_cyclic (f 4) u4 3 3 4 (f 5) (f 1) (f 3),
        covDer_cyclic (f 4) u4 2 3 4 (f 0) (f 1) (f 3),
        covDer_cyclic (f 4) u4 2 3 3 (f 0) (f 1) (f 5)]
  have hRHS : -rawB04 (K := K) f u0 u4 =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω5 * ω1) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω0 * ω1) +
      (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω5 * ω0 * ω1) := by
    have hb04 : rawB04 (K := K) f u0 u4 =
        (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) • ((f 3 • ω5 - f 5 • ω3) * ω2 * ω1) := rfl
    have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
    have hpull : (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) • ((f 3 • ω5 - f 5 • ω3) * ω2 * ω1) =
        (u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) •
          ((f 3 • ω5 - f 5 • ω3) * (f 3 • ω2) * ω1) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
    have h11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
    have h33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
    have h55 : ω5 * ω5 = 0 := covDer_mul_self _ _ _ _
    have h53 : ω5 * ω3 = -(ω3 * ω5) := covDer_anticomm (f 4) u4 3 4 (f 5) (f 3)
    have hmid : -((f 3 • ω5 - f 5 • ω3) * (f 3 • ω2) * ω1) =
        (f 0 * f 4) • (ω3 * ω5 * ω1) -
        (f 5 * f 4) • (ω3 * ω0 * ω1) +
        (f 3 * f 4) • (ω5 * ω0 * ω1) := by
      rw [hrel4, mul_neg, neg_mul, neg_neg]
      have hk1 : ω5 * ω1 * ω1 = 0 := by rw [mul_assoc, h11, mul_zero]
      have hk2 : ω3 * ω1 * ω1 = 0 := by rw [mul_assoc, h11, mul_zero]
      simp only [sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h33, h55, hk1, hk2, smul_zero, add_zero, sub_zero, zero_sub]
      rw [h53, neg_mul, neg_mul, smul_mul_assoc, smul_neg, smul_neg,
          smul_sub, smul_smul, smul_smul, smul_smul]
      have hc : -(f 2 * f 3) - f 1 * f 5 = f 0 * f 4 := by linear_combination -hrel
      have hcomb : -((f 2 * f 3) • (ω3 * ω5 * ω1)) - (f 1 * f 5) • (ω3 * ω5 * ω1) =
          (f 0 * f 4) • (ω3 * ω5 * ω1) := by
        rw [← neg_smul, ← sub_smul, hc]
      have c2 : f 4 * f 5 = f 5 * f 4 := mul_comm _ _
      have c3 : f 4 * f 3 = f 3 * f 4 := mul_comm _ _
      rw [c2, c3]
      calc
        -((f 2 * f 3) • (ω3 * ω5 * ω1)) +
            ((f 3 * f 4) • (ω5 * ω0 * ω1) - (f 5 * f 4) • (ω3 * ω0 * ω1)) +
            -((f 1 * f 5) • (ω3 * ω5 * ω1))
          = (-((f 2 * f 3) • (ω3 * ω5 * ω1)) - (f 1 * f 5) • (ω3 * ω5 * ω1)) -
            (f 5 * f 4) • (ω3 * ω0 * ω1) + (f 3 * f 4) • (ω5 * ω0 * ω1) := by abel
        _ = _ := by rw [hcomb]
    rw [hb04, hpull, ← smul_neg, hmid, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have hu0 : u0.unit⁻¹.1 * f 0 = 1 := isUnit_inv_mul u0
    have hu3 : u3.unit⁻¹.1 * f 3 = 1 := isUnit_inv_mul u3
    have hu4 : u4.unit⁻¹.1 * f 4 = 1 := isUnit_inv_mul u4
    have c1 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 0 * f 4) =
        u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      calc
        u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 0 * f 4)
          = u0.unit⁻¹.1 * (u0.unit⁻¹.1 * f 0) * u3.unit⁻¹.1 * u4.unit⁻¹.1 * (u4.unit⁻¹.1 * f 4) := by ring
        _ = u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by rw [hu0, hu4, mul_one, mul_one]
    have c2 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 5 * f 4) =
        f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * hu4
    have c3 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 3 * f 4) =
        u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by
      calc
        u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 3 * f 4)
          = u0.unit⁻¹.1 ^ 2 * (u3.unit⁻¹.1 * f 3) * u4.unit⁻¹.1 * (u4.unit⁻¹.1 * f 4) := by ring
        _ = u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by rw [hu3, hu4, mul_one, mul_one]
    rw [c1, c2, c3]
  rw [hLHS, hRHS]

/-- Mixed equation (9/10): `d(a_{234}) = b_{23}` (duality of `d(a_{034}) = -b_{04}`). -/
lemma diff_rawA234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA234 (K := K) f u2 u3 u4) = rawB23 (K := K) f u2 u3 := by
  have h := diff_rawA034 (K := K) (swapF_rel hrel) u2 u4 u3
  have hb : rawB04 (K := K) (swapF f) u2 u3 = rawB23 (K := K) f u2 u3 := by
    unfold rawB04
    have hcongr : ∀ (g : Fin 6 → A) (hg : g = f) (a b),
        rawB23 (K := K) g a b = rawB23 (K := K) f u2 u3 := by
      rintro _ rfl _ _; rfl
    exact hcongr (swapF (swapF f)) (swapF_swapF f) _ _
  rw [hb] at h
  rw [rawA234, map_neg, h, neg_neg]

/-- Closedness equation (1/2): `d(b_{23}) = 0` (direct, zero division by `f 0` or `f 1`!). -/
lemma diff_rawB23 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawB23 (K := K) f u2 u3) = 0 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hdef : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  have h54 : ω5 * ω4 = -(ω4 * ω5) := covDer_anticomm (f 3) u3 3 4 (f 5) (f 4)
  have h1 : deRhamTotalDiff K A
      ((f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1)) =
      (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1) -
      (2 : K) • ((f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1)) := by
    rw [covDer_totDiff_mul₃ (f 3) u3 (-8) 3 2 3 (by norm_num)]
    rw [show (-8 : ℤ) = 0 + (-8) by norm_num, covDer_mul,
        show (-8 : ℤ) = -(2 * 4) by norm_num, covDer_inv_sq (f 3) u3 4 (f 3) u3,
        covDer_self, smul_zero, smul_zero, neg_zero, smul_zero, zero_add]
    rw [show (0 : ℤ) = 4 + (-(2 * 2)) by norm_num, covDer_mul,
        covDer_inv_sq (f 3) u3 2 (f 2) u2]
    change u3.unit⁻¹.1 ^ 2 • (f 4 • -((2 : K) • (u2.unit⁻¹.1 ^ 3 • ω2)) +
        u2.unit⁻¹.1 ^ 2 • ω4) * ω5 * ω0 * ω1 = _
    simp only [smul_add, smul_neg, add_mul, neg_mul, smul_mul_assoc, smul_smul]
    rw [smul_comm _ (2 : K), smul_smul, add_comm, sub_eq_add_neg]
    have c1 : u3.unit⁻¹.1 ^ 2 * u2.unit⁻¹.1 ^ 2 = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : u3.unit⁻¹.1 ^ 2 * f 4 * u2.unit⁻¹.1 ^ 3 = f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2]
  have h2 : deRhamTotalDiff K A
      ((f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1)) =
      -((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
      (2 : K) • ((f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1)) := by
    rw [covDer_totDiff_mul₃ (f 3) u3 (-9) 4 2 3 (by norm_num)]
    rw [show (-9 : ℤ) = (-1) + (-8) by norm_num, covDer_mul,
        show (-8 : ℤ) = -(2 * 4) by norm_num, covDer_inv_sq (f 3) u3 4 (f 3) u3,
        covDer_self, smul_zero, smul_zero, neg_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 3 + (-(2 * 2)) by norm_num, covDer_mul,
        covDer_inv_sq (f 3) u3 2 (f 2) u2]
    change u3.unit⁻¹.1 ^ 2 • (f 5 • -((2 : K) • (u2.unit⁻¹.1 ^ 3 • ω2)) +
        u2.unit⁻¹.1 ^ 2 • ω5) * ω4 * ω0 * ω1 = _
    simp only [smul_add, smul_neg, add_mul, neg_mul, smul_mul_assoc, smul_smul]
    rw [h54, neg_mul, neg_mul, smul_neg, smul_comm _ (2 : K), smul_smul, add_comm, sub_eq_add_neg]
    have c1 : u3.unit⁻¹.1 ^ 2 * u2.unit⁻¹.1 ^ 2 = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : u3.unit⁻¹.1 ^ 2 * f 5 * u2.unit⁻¹.1 ^ 3 = f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2]
  have hrel3 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
    eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
  have h00 : ω0 * ω0 = 0 := covDer_mul_self _ _ _ _
  have h11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have h44 : ω4 * ω4 = 0 := covDer_mul_self _ _ _ _
  have h55 : ω5 * ω5 = 0 := covDer_mul_self _ _ _ _
  have h0401 : ω0 * ω4 * ω0 * ω1 = 0 := by
    have h04 : ω0 * ω4 = -(ω4 * ω0) := covDer_anticomm (f 3) u3 2 4 (f 0) (f 4)
    rw [h04, neg_mul, neg_mul, mul_assoc ω4, h00, mul_zero, zero_mul, neg_zero]
  have h0501 : ω0 * ω5 * ω0 * ω1 = 0 := by
    have h05 : ω0 * ω5 = -(ω5 * ω0) := covDer_anticomm (f 3) u3 2 3 (f 0) (f 5)
    rw [h05, neg_mul, neg_mul, mul_assoc ω5, h00, mul_zero, zero_mul, neg_zero]
  have h1401 : ω1 * ω4 * ω0 * ω1 = 0 := by
    have hcyc : ω1 * ω4 * ω0 = ω0 * ω1 * ω4 := covDer_cyclic (f 3) u3 3 4 2 (f 1) (f 4) (f 0)
    have h41 : ω4 * ω1 = -(ω1 * ω4) := covDer_anticomm (f 3) u3 4 3 (f 4) (f 1)
    rw [hcyc, mul_assoc (ω0 * ω1), h41, mul_neg, mul_assoc ω0, ← mul_assoc ω1, h11,
        zero_mul, mul_zero, neg_zero]
  have h1501 : ω1 * ω5 * ω0 * ω1 = 0 := by
    have hcyc : ω1 * ω5 * ω0 = ω0 * ω1 * ω5 := covDer_cyclic (f 3) u3 3 3 2 (f 1) (f 5) (f 0)
    have h51 : ω5 * ω1 = -(ω1 * ω5) := covDer_anticomm (f 3) u3 3 3 (f 5) (f 1)
    rw [hcyc, mul_assoc (ω0 * ω1), h51, mul_neg, mul_assoc ω0, ← mul_assoc ω1, h11,
        zero_mul, mul_zero, neg_zero]
  have hw2 : (f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1 =
      (f 2 * f 3) • (ω4 * ω5 * ω0 * ω1) := by
    rw [hrel3, neg_mul, neg_mul, sub_mul, sub_mul]
    simp only [add_mul, smul_mul_assoc, h0401, h0501, h1401, h1501, h44, h55,
      smul_zero, add_zero, zero_add, neg_add, neg_mul, neg_zero]
    simp only [h54, neg_mul, smul_neg, neg_neg, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1
    linear_combination -hrel
  rw [hdef, map_sub, h1, h2]
  have h2K : ∀ z : DeRhamAlg K A, (2 : K) • z = z + z := fun z => by
    rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
  have hcomb : (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1) -
      (2 : K) • ((f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1)) -
      (-((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
        (2 : K) • ((f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1))) =
      (2 : K) • ((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
      (2 : K) • ((u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3) •
        ((f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1)) := by
    have hsplit : (u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3) •
        ((f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1) =
        (f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1) -
        (f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1) := by
      rw [sub_mul, sub_mul]
      simp only [smul_mul_assoc, smul_sub, smul_smul]
      congr 2
      · linear_combination (f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
      · linear_combination (f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
    rw [hsplit, smul_sub, h2K, h2K, h2K]
    abel
  rw [hcomb, hw2, smul_smul]
  have hu2 : u2.unit⁻¹.1 * f 2 = 1 := isUnit_inv_mul u2
  have hu3 : u3.unit⁻¹.1 * f 3 = 1 := isUnit_inv_mul u3
  have hc : u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3 * (f 2 * f 3) = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
    calc
      u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3 * (f 2 * f 3)
        = u2.unit⁻¹.1 ^ 2 * (u2.unit⁻¹.1 * f 2) * u3.unit⁻¹.1 ^ 2 * (u3.unit⁻¹.1 * f 3) := by ring
      _ = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by rw [hu2, hu3, mul_one, mul_one]
  rw [hc, sub_self]

/-- Closedness equation (2/2): `d(b_{04}) = 0` (duality of `d(b_{23}) = 0`). -/
lemma diff_rawB04 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawB04 (K := K) f u0 u4) = 0 :=
  diff_rawB23 (K := K) (swapF_rel hrel) u0 u4

end ScalingAndCocycle

end GysinForms

/-! ## Part 3: Alternating 5-Open Cocycle & Scheme-Level `FiveOpenGysinData` -/

section AlternatingBubbleSort

/-- Inversion count of a 3-tuple in `Fin 5`. -/
private def inv3 (a b c : Fin 5) : ℕ :=
  (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if c < b then 1 else 0)

/-- Inversion count of a 4-tuple in `Fin 5`. -/
private def inv4 (a b c d : Fin 5) : ℕ :=
  (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
  (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0)

/-- Alternating bubble-sort reduction for a 3-variable Čech coboundary `δF(a,b,c,d)`:
if `F` is alternating and `δF = 0` on strictly increasing 4-tuples satisfying a predicate `P`
on each index, then `δF = 0` on ALL 4-tuples satisfying `P`! -/
lemma alt3_cech_eq_zero {M : Type*} [AddCommGroup M]
    (P : Fin 5 → Prop)
    (F : Fin 5 → Fin 5 → Fin 5 → M)
    (h01 : ∀ a b c, F a b c = -F b a c)
    (h12 : ∀ a b c, F a b c = -F a c b)
    (hdiag : ∀ a c, F a a c = 0)
    (hord : ∀ a b c d : Fin 5, P a → P b → P c → P d →
      a < b → b < c → c < d → F b c d - F a c d + F a b d - F a b c = 0)
    {a b c d : Fin 5} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    F b c d - F a c d + F a b d - F a b c = 0 := by
  let δ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M := fun w x y z =>
    F x y z - F w y z + F w x z - F w x y
  have hδ01 : ∀ w x y z, δ x w y z = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h01 x w z, h01 x w y]; abel
  have hδ12 : ∀ w x y z, δ w y x z = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h01 y x z, h12 w y x]; abel
  have hδ23 : ∀ w x y z, δ w x z y = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h12 x z y, h12 w z y]; abel
  have hδdiag01 : ∀ w y z, δ w w y z = 0 := fun w y z => by
    dsimp only [δ]
    rw [hdiag w z, hdiag w y]; abel
  have hrec : ∀ (n : ℕ) (w x y z : Fin 5), P w → P x → P y → P z → inv4 w x y z ≤ n →
      δ w x y z = 0 := by
    intro n
    induction n with
    | zero =>
      intro w x y z hw hx hy hz hinv
      have hwx : ¬ x < w := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      have hxy : ¬ y < x := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      have hyz : ¬ z < y := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      rcases eq_or_lt_of_le (not_lt.mp hwx) with rfl | hlt1
      · exact hδdiag01 w y z
      · rcases eq_or_lt_of_le (not_lt.mp hxy) with rfl | hlt2
        · have h12' : F w x x = 0 := by
            have h0 : F x x w = 0 := hdiag x w
            have h1 : F w x x = -F x w x := h01 w x x
            have h2 : F x w x = -F x x w := h12 x w x
            rw [h1, h2, h0, neg_zero, neg_zero]
          dsimp only [δ]
          rw [hdiag x z, h12']; abel
        · rcases eq_or_lt_of_le (not_lt.mp hyz) with rfl | hlt3
          · have h23' : ∀ u, F u y y = 0 := fun u => by
              rw [h01 u y y, h12 y u y, hdiag y u, neg_zero, neg_zero]
            dsimp only [δ]
            rw [h23' x, h23' w]; abel
          · exact hord w x y z hw hx hy hz hlt1 hlt2 hlt3
    | succ k ih =>
      intro w x y z hw hx hy hz hinv
      by_cases h1 : x < w
      · rw [← neg_eq_zero, ← hδ01]
        apply ih x w y z hx hw hy hz
        simp only [inv4] at hinv ⊢
        have h1' : ¬ w < x := not_lt.mpr (le_of_lt h1)
        simp only [h1, h1', ↓reduceIte] at hinv ⊢
        omega
      · by_cases h2 : y < x
        · rw [← neg_eq_zero, ← hδ12]
          apply ih w y x z hw hy hx hz
          simp only [inv4] at hinv ⊢
          have h2' : ¬ x < y := not_lt.mpr (le_of_lt h2)
          simp only [h2, h2', ↓reduceIte] at hinv ⊢
          omega
        · by_cases h3 : z < y
          · rw [← neg_eq_zero, ← hδ23]
            apply ih w x z y hw hx hz hy
            simp only [inv4] at hinv ⊢
            have h3' : ¬ y < z := not_lt.mpr (le_of_lt h3)
            simp only [h3, h3', ↓reduceIte] at hinv ⊢
            omega
          · apply ih w x y z hw hx hy hz
            have hinv0 : inv4 w x y z = 0 := by
              have hle1 : w ≤ x := not_lt.mp h1
              have hle2 : x ≤ y := not_lt.mp h2
              have hle3 : y ≤ z := not_lt.mp h3
              simp only [inv4]
              have : ¬ y < w := not_lt.mpr (hle1.trans hle2)
              have : ¬ z < w := not_lt.mpr ((hle1.trans hle2).trans hle3)
              have : ¬ z < x := not_lt.mpr (hle2.trans hle3)
              simp [*]
            omega
  exact hrec (inv4 a b c d) a b c d ha hb hc hd (le_refl _)

/-- Alternating bubble-sort reduction for `δG(a,b,c) = D(a,b,c)` on 3-tuples. -/
lemma alt2_cech_eq {M : Type*} [AddCommGroup M]
    (P : Fin 5 → Prop)
    (G : Fin 5 → Fin 5 → M)
    (D : Fin 5 → Fin 5 → Fin 5 → M)
    (hGswap : ∀ a b, G a b = -G b a)
    (hGdiag : ∀ a, G a a = 0)
    (hD01 : ∀ a b c, D a b c = -D b a c)
    (hD12 : ∀ a b c, D a b c = -D a c b)
    (hDdiag : ∀ a c, D a a c = 0)
    (hord : ∀ a b c : Fin 5, P a → P b → P c → a < b → b < c →
      G b c - G a c + G a b = D a b c)
    {a b c : Fin 5} (ha : P a) (hb : P b) (hc : P c) :
    G b c - G a c + G a b = D a b c := by
  let E : Fin 5 → Fin 5 → Fin 5 → M := fun w x y => (G x y - G w y + G w x) - D w x y
  have hE01 : ∀ w x y, E x w y = -E w x y := fun w x y => by
    dsimp only [E]; rw [hGswap x w, hD01 x w y]; abel
  have hE12 : ∀ w x y, E w y x = -E w x y := fun w x y => by
    dsimp only [E]; rw [hGswap y x, hD12 w y x]; abel
  have hEdiag01 : ∀ w y, E w w y = 0 := fun w y => by
    dsimp only [E]; rw [hGdiag w, hDdiag w y]; abel
  have hEdiag12 : ∀ w x, E w x x = 0 := fun w x => by
    dsimp only [E]
    have hD : D w x x = 0 := by rw [hD01 w x x, hD12 x w x, hDdiag x w, neg_zero, neg_zero]
    rw [hGdiag x, hD]; abel
  have hrec : ∀ (n : ℕ) (w x y : Fin 5), P w → P x → P y → inv3 w x y ≤ n → E w x y = 0 := by
    intro n
    induction n with
    | zero =>
      intro w x y hw hx hy hinv
      have hwx : ¬ x < w := by simp only [inv3] at hinv; split_ifs at hinv <;> omega
      have hxy : ¬ y < x := by simp only [inv3] at hinv; split_ifs at hinv <;> omega
      rcases eq_or_lt_of_le (not_lt.mp hwx) with rfl | hlt1
      · exact hEdiag01 w y
      · rcases eq_or_lt_of_le (not_lt.mp hxy) with rfl | hlt2
        · exact hEdiag12 w x
        · exact sub_eq_zero.mpr (hord w x y hw hx hy hlt1 hlt2)
    | succ k ih =>
      intro w x y hw hx hy hinv
      by_cases h1 : x < w
      · rw [← neg_eq_zero, ← hE01]
        apply ih x w y hx hw hy
        simp only [inv3] at hinv ⊢
        have h1' : ¬ w < x := not_lt.mpr (le_of_lt h1)
        simp only [h1, h1', ↓reduceIte] at hinv ⊢
        omega
      · by_cases h2 : y < x
        · rw [← neg_eq_zero, ← hE12]
          apply ih w y x hw hy hx
          simp only [inv3] at hinv ⊢
          have h2' : ¬ x < y := not_lt.mpr (le_of_lt h2)
          simp only [h2, h2', ↓reduceIte] at hinv ⊢
          omega
        · apply ih w x y hw hx hy
          have hinv0 : inv3 w x y = 0 := by
            have hle1 : w ≤ x := not_lt.mp h1
            have hle2 : x ≤ y := not_lt.mp h2
            simp only [inv3]
            have : ¬ y < w := not_lt.mpr (hle1.trans hle2)
            simp [*]
          omega
  exact sub_eq_zero.mp (hrec (inv3 a b c) a b c ha hb hc (le_refl _))

end AlternatingBubbleSort

section AlternatingGysinForms

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Ordered 2-form `a_{ijk} ∈ Ω²_{A/K}` (`0` unless `(i,j,k)` is one of the 9 nonzero ordered triples). -/
def gysinAOrd (f : Fin 6 → A) (i j k : Fin 5) : deRhamModule K A 2 :=
  match i.1, j.1, k.1 with
  | 0, 1, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) then
      ⟨rawA013 f h.1 h.2.1 h.2.2, rawA013_mem _ _ _ _⟩ else 0
  | 0, 2, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ⟨rawA023 f h.1 h.2.1 h.2.2, rawA023_mem _ _ _ _⟩ else 0
  | 1, 2, 3 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ⟨rawA123 f h.1 h.2.1 h.2.2, rawA123_mem _ _ _ _⟩ else 0
  | 1, 2, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      ⟨rawA124 f h.1 h.2.1 h.2.2, rawA124_mem _ _ _ _⟩ else 0
  | 0, 1, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      ⟨rawA014 f h.1 h.2.1 h.2.2, rawA014_mem _ _ _ _⟩ else 0
  | 0, 2, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      ⟨rawA024 f h.1 h.2.1 h.2.2, rawA024_mem _ _ _ _⟩ else 0
  | 1, 3, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA134 f h.1 h.2.1 h.2.2, rawA134_mem _ _ _ _⟩ else 0
  | 0, 3, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA034 f h.1 h.2.1 h.2.2, rawA034_mem _ _ _ _⟩ else 0
  | 2, 3, 4 => if h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA234 f h.1 h.2.1 h.2.2, rawA234_mem _ _ _ _⟩ else 0
  | _, _, _ => 0

/-- Fully alternating 2-form `a_{ijk} ∈ Ω²_{A/K}` defined for all `i j k : Fin 5`. -/
def gysinA (f : Fin 6 → A) (i j k : Fin 5) : deRhamModule K A 2 :=
  if i < j ∧ j < k then gysinAOrd f i j k
  else if i < k ∧ k < j then -gysinAOrd f i k j
  else if j < i ∧ i < k then -gysinAOrd f j i k
  else if j < k ∧ k < i then gysinAOrd f j k i
  else if k < i ∧ i < j then gysinAOrd f k i j
  else if k < j ∧ j < i then -gysinAOrd f k j i
  else 0

/-- Fully alternating 3-form `b_{ij} ∈ Ω³_{A/K}` defined for all `i j : Fin 5`. -/
def gysinB (f : Fin 6 → A) (i j : Fin 5) : deRhamModule K A 3 :=
  match i.1, j.1 with
  | 2, 3 => if h : IsUnit (f 2) ∧ IsUnit (f 3) then ⟨rawB23 f h.1 h.2, rawB23_mem _ _ _⟩ else 0
  | 3, 2 => if h : IsUnit (f 2) ∧ IsUnit (f 3) then -⟨rawB23 f h.1 h.2, rawB23_mem _ _ _⟩ else 0
  | 0, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 4) then ⟨rawB04 f h.1 h.2, rawB04_mem _ _ _⟩ else 0
  | 4, 0 => if h : IsUnit (f 0) ∧ IsUnit (f 4) then -⟨rawB04 f h.1 h.2, rawB04_mem _ _ _⟩ else 0
  | _, _ => 0

omit [CharZero K] in
lemma gysinA_swap01 (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) f i j k = -gysinA (K := K) f j i k := by
  unfold gysinA
  split_ifs <;> first | (simp; done) | omega

omit [CharZero K] in
lemma gysinA_swap12 (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) f i j k = -gysinA (K := K) f i k j := by
  unfold gysinA
  split_ifs <;> first | (simp; done) | omega

omit [CharZero K] in
lemma gysinA_diag01 (f : Fin 6 → A) (i k : Fin 5) :
    gysinA (K := K) f i i k = 0 := by
  unfold gysinA
  split_ifs <;> first | rfl | omega

omit [CharZero K] in
lemma gysinB_swap (f : Fin 6 → A) (i j : Fin 5) :
    gysinB (K := K) f i j = -gysinB (K := K) f j i := by
  unfold gysinB
  fin_cases i <;> fin_cases j <;> dsimp <;> split_ifs <;> simp

omit [CharZero K] in
lemma gysinB_diag (f : Fin 6 → A) (i : Fin 5) :
    gysinB (K := K) f i i = 0 := by
  unfold gysinB
  fin_cases i <;> rfl

omit [CharZero K] in
lemma gysinA_lt_three (f : Fin 6 → A) {i j k : Fin 5}
    (hi : i.1 < 3) (hj : j.1 < 3) (hk : k.1 < 3) :
    gysinA (K := K) f i j k = 0 := by
  have hord : ∀ a b c : Fin 5, a.1 < 3 → b.1 < 3 → c.1 < 3 → gysinAOrd (K := K) f a b c = 0 := by
    intro a b c ha hb hc
    unfold gysinAOrd
    split <;> first | omega | rfl
  unfold gysinA
  split_ifs <;> simp [hord, hi, hj, hk]

omit [CharZero K] in
lemma gysinB_lt_three (f : Fin 6 → A) {i j : Fin 5} (hi : i.1 < 3) (hj : j.1 < 3) :
    gysinB (K := K) f i j = 0 := by
  unfold gysinB
  split <;> first | omega | rfl

omit [CharZero K] in
lemma gysinA_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f : Fin 6 → A) {i j k : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc)) (uk : IsUnit (f k.castSucc)) :
    deRhamMap φ 2 (gysinA (K := K) f i j k) = gysinA (K := K) (φ ∘ f) i j k := by
  have hord : ∀ (a b c : Fin 5),
      IsUnit (f a.castSucc) → IsUnit (f b.castSucc) → IsUnit (f c.castSucc) →
      deRhamMap φ 2 (gysinAOrd (K := K) f a b c) = gysinAOrd (K := K) (φ ∘ f) a b c := by
    intro a b c ua ub uc
    apply Subtype.ext
    change deRhamAlgMap φ (gysinAOrd (K := K) f a b c).1 = (gysinAOrd (K := K) (φ ∘ f) a b c).1
    unfold gysinAOrd
    split
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 1 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA013_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA023_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA123_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA124_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 1 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA014_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA024_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA134_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA034_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 2 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dite_eq_left (show IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dite_eq_left (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA234_map φ f ua ub uc
    · exact map_zero _
  unfold gysinA
  split_ifs <;> simp only [map_neg, map_zero, hord, ui, uj, uk]

omit [CharZero K] in
lemma gysinB_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f : Fin 6 → A) {i j : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc)) :
    deRhamMap φ 3 (gysinB (K := K) f i j) = gysinB (K := K) (φ ∘ f) i j := by
  apply Subtype.ext
  change deRhamAlgMap φ (gysinB (K := K) f i j).1 = (gysinB (K := K) (φ ∘ f) i j).1
  unfold gysinB
  split
  · next h1 h2 =>
    have hi : i = 2 := Fin.ext h1; have hj : j = 3 := Fin.ext h2; subst hi hj
    rw [dite_eq_left (show IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ui, uj⟩),
        dite_eq_left (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from ⟨ui.map φ.toRingHom, uj.map φ.toRingHom⟩)]
    exact rawB23_map φ f ui uj
  · next h1 h2 =>
    have hi : i = 3 := Fin.ext h1; have hj : j = 2 := Fin.ext h2; subst hi hj
    rw [dite_eq_left (show IsUnit (f 2) ∧ IsUnit (f 3) from ⟨uj, ui⟩),
        dite_eq_left (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from ⟨uj.map φ.toRingHom, ui.map φ.toRingHom⟩)]
    simpa only [Submodule.coe_neg, map_neg] using congrArg Neg.neg (rawB23_map φ f uj ui)
  · next h1 h2 =>
    have hi : i = 0 := Fin.ext h1; have hj : j = 4 := Fin.ext h2; subst hi hj
    rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 4) from ⟨ui, uj⟩),
        dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 4) from ⟨ui.map φ.toRingHom, uj.map φ.toRingHom⟩)]
    exact rawB04_map φ f ui uj
  · next h1 h2 =>
    have hi : i = 4 := Fin.ext h1; have hj : j = 0 := Fin.ext h2; subst hi hj
    rw [dite_eq_left (show IsUnit (f 0) ∧ IsUnit (f 4) from ⟨uj, ui⟩),
        dite_eq_left (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 4) from ⟨uj.map φ.toRingHom, ui.map φ.toRingHom⟩)]
    simpa only [Submodule.coe_neg, map_neg] using congrArg Neg.neg (rawB04_map φ f uj ui)
  · exact map_zero _

lemma gysinA_scale (L : Aˣ) (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) (scaleF L f) i j k = gysinA (K := K) f i j k := by
  have hu_iff : ∀ r : Fin 6, IsUnit (scaleF L f r) ↔ IsUnit (f r) := fun r => by
    constructor
    · intro h
      have h1 := ((L⁻¹ : Aˣ).isUnit.pow (gysinWt r)).mul h
      have heq : (L⁻¹ : Aˣ).1 ^ gysinWt r * scaleF L f r = f r := by
        dsimp only [scaleF]
        rw [← mul_assoc, L_inv_pow_mul, one_mul]
      rwa [heq] at h1
    · exact scale_unit L r
  have hord : ∀ a b c : Fin 5, gysinAOrd (K := K) (scaleF L f) a b c = gysinAOrd (K := K) f a b c := by
    intro a b c
    apply Subtype.ext
    unfold gysinAOrd
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 1).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dite_eq_left h]
        exact rawA013_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dite_eq_left h]
        exact rawA023_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · rw [dite_eq_left ⟨(hu_iff 1).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dite_eq_left h]
        exact rawA123_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 1).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA124_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 1).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA014_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA024_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 1).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA134_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA034_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dite_eq_left ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dite_eq_left h]
        exact rawA234_scale L f h.1 h.2.1 h.2.2
      · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
    · rfl
  unfold gysinA
  split_ifs <;> simp [hord]

lemma gysinB_scale (L : Aˣ) (f : Fin 6 → A) (i j : Fin 5) :
    gysinB (K := K) (scaleF L f) i j = gysinB (K := K) f i j := by
  have hu_iff : ∀ r : Fin 6, IsUnit (scaleF L f r) ↔ IsUnit (f r) := fun r => by
    constructor
    · intro h
      have h1 := ((L⁻¹ : Aˣ).isUnit.pow (gysinWt r)).mul h
      have heq : (L⁻¹ : Aˣ).1 ^ gysinWt r * scaleF L f r = f r := by
        dsimp only [scaleF]
        rw [← mul_assoc, L_inv_pow_mul, one_mul]
      rwa [heq] at h1
    · exact scale_unit L r
  apply Subtype.ext
  unfold gysinB
  split
  · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
    · rw [dite_eq_left ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2⟩, dite_eq_left h]
      exact rawB23_scale L f h.1 h.2
    · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
  · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
    · rw [dite_eq_left ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2⟩, dite_eq_left h]
      simpa only [Submodule.coe_neg] using congrArg Neg.neg (rawB23_scale L f h.1 h.2)
    · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
  · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
    · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 4).mpr h.2⟩, dite_eq_left h]
      exact rawB04_scale L f h.1 h.2
    · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
  · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
    · rw [dite_eq_left ⟨(hu_iff 0).mpr h.1, (hu_iff 4).mpr h.2⟩, dite_eq_left h]
      simpa only [Submodule.coe_neg] using congrArg Neg.neg (rawB04_scale L f h.1 h.2)
    · rw [dite_eq_right (by simpa [hu_iff] using h), dite_eq_right h]
  · rfl

/-- Full Čech 2-cocycle identity `δ a = 0` for ALL `i₀ i₁ i₂ i₃ : Fin 5`! -/
theorem gysinA_cech {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ i₃ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc))
    (u₂ : IsUnit (f i₂.castSucc)) (u₃ : IsUnit (f i₃.castSucc)) :
    gysinA (K := K) f i₁ i₂ i₃ - gysinA f i₀ i₂ i₃ + gysinA f i₀ i₁ i₃ - gysinA f i₀ i₁ i₂ = 0 := by
  refine alt3_cech_eq_zero (fun r => IsUnit (f r.castSucc)) (gysinA (K := K) f)
    (gysinA_swap01 f) (gysinA_swap12 f) (gysinA_diag01 f) ?_ u₀ u₁ u₂ u₃
  intro a b c d ua ub uc ud hab hbc hcd
  apply Subtype.ext
  have hfin : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨
      (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  rcases hfin with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h2 : IsUnit (f 2) := uc; have h3 : IsUnit (f 3) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h2, h3] using cech_0123 (K := K) hrel h0 h1 h2 h3
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h2 : IsUnit (f 2) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h2, h4] using cech_0124 (K := K) hrel h0 h1 h2 h4
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h3, h4] using cech_0134 (K := K) hrel h0 h1 h3 h4
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h2, h3, h4] using cech_0234 (K := K) hrel h0 h2 h3 h4
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h1, h2, h3, h4] using cech_1234 (K := K) hrel h1 h2 h3 h4

/-- Full mixed identity `δ b = d a` for ALL `i₀ i₁ i₂ : Fin 5`! -/
theorem gysinB_cech_eq_diff {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc)) (u₂ : IsUnit (f i₂.castSucc)) :
    gysinB (K := K) f i₁ i₂ - gysinB f i₀ i₂ + gysinB f i₀ i₁ =
      deRhamDiff K A 2 (gysinA (K := K) f i₀ i₁ i₂) := by
  refine alt2_cech_eq (fun r => IsUnit (f r.castSucc)) (gysinB (K := K) f)
    (fun a b c => deRhamDiff K A 2 (gysinA (K := K) f a b c))
    (gysinB_swap f) (gysinB_diag f)
    (fun a b c => by rw [gysinA_swap01 f a b c, map_neg])
    (fun a b c => by rw [gysinA_swap12 f a b c, map_neg])
    (fun a c => by rw [gysinA_diag01 f a c, map_zero]) ?_ u₀ u₁ u₂
  intro a b c ua ub uc hab hbc
  apply Subtype.ext
  have hfin : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
      (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨
      (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨
      (a = 1 ∧ b = 3 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 4) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  rcases hfin with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [gysinB, gysinA, gysinAOrd]
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h1, h3] using (diff_rawA013 (K := K) f h0 h1 h3).symm
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h2, h3] using (diff_rawA023 (K := K) hrel h0 h2 h3).symm
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h2, h3] using (diff_rawA123 (K := K) hrel h1 h2 h3).symm
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h1, h4] using (diff_rawA014 (K := K) hrel h0 h1 h4).symm
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h2, h4] using (diff_rawA024 (K := K) hrel h0 h2 h4).symm
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h2, h4] using (diff_rawA124 (K := K) f h1 h2 h4).symm
  · have h0 : IsUnit (f 0) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h3, h4] using (diff_rawA034 (K := K) hrel h0 h3 h4).symm
  · have h1 : IsUnit (f 1) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h3, h4] using (diff_rawA134 (K := K) f h1 h3 h4).symm
  · have h2 : IsUnit (f 2) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h2, h3, h4] using (diff_rawA234 (K := K) hrel h2 h3 h4).symm

/-- Full closedness identity `d b = 0` for ALL `i₀ i₁ : Fin 5`! -/
theorem gysinB_diff_eq_zero {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (i₀ i₁ : Fin 5) :
    deRhamDiff K A 3 (gysinB (K := K) f i₀ i₁) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff K A (gysinB (K := K) f i₀ i₁).1 = 0
  unfold gysinB
  split
  · split_ifs with h
    · exact diff_rawB23 hrel h.1 h.2
    · exact map_zero _
  · split_ifs with h
    · simp only [Submodule.coe_neg, map_neg, diff_rawB23 hrel h.1 h.2, neg_zero]
    · exact map_zero _
  · split_ifs with h
    · exact diff_rawB04 hrel h.1 h.2
    · exact map_zero _
  · split_ifs with h
    · simp only [Submodule.coe_neg, map_neg, diff_rawB04 hrel h.1 h.2, neg_zero]
    · exact map_zero _
  · exact map_zero _

end AlternatingGysinForms

section SchemeFiveOpenGysin

variable {K : Type u} [Field K] [CharZero K]

/-- Abstract scheme-level input for the weight-0 5-open Čech–de Rham 4-cocycle:
a finite affine cover `U` of `X` whose opens carry tags `tag : Fin U.m → Fin 5` and local
6-tuples `f a : Fin 6 → Sec sX (U.open_ a)` satisfying `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0`,
`IsUnit (f a (tag a))`, and weighted transition `f b = L^{w} * f a` on overlaps. -/
structure FiveOpenGysinData {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) where
  tag : Fin U.m → Fin 5
  f : ∀ a : Fin U.m, Fin 6 → Sec sX (U.open_ a)
  rel : ∀ a : Fin U.m, f a 2 * f a 3 + f a 0 * f a 4 + f a 1 * f a 5 = 0
  unit_tag : ∀ a : Fin U.m, IsUnit (f a (tag a).castSucc)
  trans : ∀ (a b : Fin U.m) (W : X.Opens) (ha : W ≤ U.open_ a) (hb : W ≤ U.open_ b),
    ∃ L : (Sec sX W)ˣ, ∀ i : Fin 6, secRes sX hb (f b i) = L.1 ^ gysinWt i * secRes sX ha (f a i)

namespace FiveOpenGysinData

variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X}

/-- Restricted 6-tuple on an intersection `U.inter α`, read from the 0-th open `α 0`. -/
def interF (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    Fin 6 → Sec sX (U.inter α) :=
  fun i => secRes sX (opensInter_le U.open_ α 0) (D.f (α 0) i)

omit [CharZero K] in
lemma interF_rel (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    D.interF α 2 * D.interF α 3 + D.interF α 0 * D.interF α 4 + D.interF α 1 * D.interF α 5 = 0 := by
  simp only [interF, ← map_mul, ← map_add, D.rel (α 0), map_zero]

omit [CharZero K] in
lemma interF_unit (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 1) → Fin U.m)
    (k : Fin (q + 1)) :
    IsUnit (D.interF α (D.tag (α k)).castSucc) := by
  obtain ⟨L, hL⟩ := D.trans (α 0) (α k) (U.inter α)
    (opensInter_le U.open_ α 0) (opensInter_le U.open_ α k)
  have hu : IsUnit (secRes sX (opensInter_le U.open_ α k) (D.f (α k) (D.tag (α k)).castSucc)) :=
    (D.unit_tag (α k)).map (secRes sX (opensInter_le U.open_ α k)).toRingHom
  rw [hL (D.tag (α k)).castSucc] at hu
  exact isUnit_of_mul_isUnit_right hu

omit [CharZero K] in
lemma interF_res_face (D : FiveOpenGysinData sX U) {q : ℕ} (α : Fin (q + 2) → Fin U.m)
    (k : Fin (q + 2)) :
    ∃ L : (Sec sX (U.inter α))ˣ,
      (secRes sX (opensInter_le_face U.open_ α k) ∘ D.interF (α ∘ k.succAbove)) =
        scaleF L (D.interF α) := by
  obtain ⟨L, hL⟩ := D.trans (α 0) (α (k.succAbove 0)) (U.inter α)
    (opensInter_le U.open_ α 0) (opensInter_le U.open_ α (k.succAbove 0))
  refine ⟨L, funext fun i => ?_⟩
  change ((secRes sX (opensInter_le_face U.open_ α k)).comp
      (secRes sX (opensInter_le U.open_ (α ∘ k.succAbove) 0))) (D.f (α (k.succAbove 0)) i) = _
  rw [secRes_comp]
  exact hL i

/-- The `(2, 2)` component `a ∈ C²(U, Ω²)` of the 5-open Gysin 4-cocycle. -/
def compA (D : FiveOpenGysinData sX U) : cechObj sX U.open_ 2 2 :=
  fun α => gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2))

/-- The `(3, 1)` component `b ∈ C¹(U, Ω³)` of the 5-open Gysin 4-cocycle. -/
def compB (D : FiveOpenGysinData sX U) : cechObj sX U.open_ 3 1 :=
  fun α => gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1))

/-- The explicit total degree-4 Čech–de Rham cochain `(a, b, 0)` on `U`. -/
def cocycle (D : FiveOpenGysinData sX U) : (cechDeRhamBicomplex sX U).totObj 4 :=
  fun p q _ =>
    if hp : p = 2 then
      if hq : q = 2 then hp ▸ hq ▸ D.compA else 0
    else if hp3 : p = 3 then
      if hq1 : q = 1 then hp3 ▸ hq1 ▸ D.compB else 0
    else 0

lemma cechDiff_compA (D : FiveOpenGysinData sX U) :
    cechDiff sX U.open_ 2 2 D.compA = 0 := by
  funext α
  change ∑ k : Fin 4, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 2 (D.compA (α ∘ k.succAbove)) = 0
  have hface : ∀ k : Fin 4,
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 2 (D.compA (α ∘ k.succAbove)) =
        gysinA (K := K) (D.interF α)
          (D.tag (α (k.succAbove 0))) (D.tag (α (k.succAbove 1))) (D.tag (α (k.succAbove 2))) := by
    intro k
    change deRhamMap (secRes sX (opensInter_le_face U.open_ α k)) 2
        (gysinA (K := K) (D.interF (α ∘ k.succAbove)) _ _ _) = _
    rw [gysinA_map _ _ (D.interF_unit (α ∘ k.succAbove) 0)
        (D.interF_unit (α ∘ k.succAbove) 1) (D.interF_unit (α ∘ k.succAbove) 2)]
    obtain ⟨L, hL⟩ := D.interF_res_face α k
    rw [hL, gysinA_scale]
    rfl
  simp only [hface, Fin.sum_univ_four]
  have hcech := gysinA_cech (K := K) (D.interF_rel α)
    (D.interF_unit α 0) (D.interF_unit α 1) (D.interF_unit α 2) (D.interF_unit α 3)
  have h0v : (0 : Fin 4).1 = 0 := rfl
  have h1v : (1 : Fin 4).1 = 1 := rfl
  have h2v : (2 : Fin 4).1 = 2 := rfl
  have h3v : (3 : Fin 4).1 = 3 := rfl
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have hcu : (-1 : ℤ) ^ 3 = -1 := by norm_num
  simp only [h0v, h1v, h2v, h3v, pow_zero, pow_one, hsq, hcu, one_smul, neg_smul]
  change gysinA (K := K) (D.interF α) (D.tag (α 1)) (D.tag (α 2)) (D.tag (α 3)) +
      -(gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 2)) (D.tag (α 3))) +
      gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 3)) +
      -(gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2))) = 0
  rw [← hcech]; abel

lemma cechDiff_compB_eq_diff_compA (D : FiveOpenGysinData sX U) :
    cechDiff sX U.open_ 3 1 D.compB = cechDeRhamDH sX U 2 2 D.compA := by
  funext α
  change ∑ k : Fin 3, (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 3 (D.compB (α ∘ k.succAbove)) =
    deRhamDiff K (Sec sX (U.inter α)) 2 (D.compA α)
  have hface : ∀ k : Fin 3,
      deRhamSecRes sX (opensInter_le_face U.open_ α k) 3 (D.compB (α ∘ k.succAbove)) =
        gysinB (K := K) (D.interF α)
          (D.tag (α (k.succAbove 0))) (D.tag (α (k.succAbove 1))) := by
    intro k
    change deRhamMap (secRes sX (opensInter_le_face U.open_ α k)) 3
        (gysinB (K := K) (D.interF (α ∘ k.succAbove)) _ _) = _
    rw [gysinB_map _ _ (D.interF_unit (α ∘ k.succAbove) 0) (D.interF_unit (α ∘ k.succAbove) 1)]
    obtain ⟨L, hL⟩ := D.interF_res_face α k
    rw [hL, gysinB_scale]
    rfl
  simp only [hface, Fin.sum_univ_three]
  have hmix := gysinB_cech_eq_diff (K := K) (D.interF_rel α)
    (D.interF_unit α 0) (D.interF_unit α 1) (D.interF_unit α 2)
  have h0v : (0 : Fin 3).1 = 0 := rfl
  have h1v : (1 : Fin 3).1 = 1 := rfl
  have h2v : (2 : Fin 3).1 = 2 := rfl
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  simp only [h0v, h1v, h2v, pow_zero, pow_one, hsq, one_smul, neg_smul]
  change gysinB (K := K) (D.interF α) (D.tag (α 1)) (D.tag (α 2)) +
      -(gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 2))) +
      gysinB (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) =
    deRhamDiff K (Sec sX (U.inter α)) 2
      (gysinA (K := K) (D.interF α) (D.tag (α 0)) (D.tag (α 1)) (D.tag (α 2)))
  rw [← hmix]; abel

lemma diff_compB (D : FiveOpenGysinData sX U) :
    cechDeRhamDH sX U 3 1 D.compB = 0 := by
  funext α
  exact gysinB_diff_eq_zero (K := K) (D.interF_rel α) (D.tag (α 0)) (D.tag (α 1))

/-- **Main Cocycle Theorem:** `D.cocycle` is a closed total degree-4 Čech–de Rham cocycle! -/
theorem cocycle_closed (D : FiveOpenGysinData sX U) :
    (cechDeRhamComplex sX U).d 4 D.cocycle = 0 := by
  change (cechDeRhamBicomplex sX U).totD 4 D.cocycle = 0
  funext p q h
  have hpq : p + q = 5 := h.down
  have hcases : (p = 0 ∧ q = 5) ∨ (p = 1 ∧ q = 4) ∨ (p = 2 ∧ q = 3) ∨
      (p = 3 ∧ q = 2) ∨ (p = 4 ∧ q = 1) ∨ (p = 5 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [KBicomplex.totD_zero_succ]; simp [cocycle]
  · rw [KBicomplex.totD_succ_succ]; simp [cocycle]
  · rw [KBicomplex.totD_succ_succ]
    have h0 : D.cocycle 1 3 ⟨rfl⟩ = 0 := by simp [cocycle]
    have h2 : D.cocycle 2 2 ⟨rfl⟩ = D.compA := by simp [cocycle]; rfl
    rw [h0, h2, map_zero, zero_add]
    change (-1 : ℤ) ^ 2 • cechDiff sX U.open_ 2 2 D.compA = 0
    rw [D.cechDiff_compA, smul_zero]
  · rw [KBicomplex.totD_succ_succ]
    have h2 : D.cocycle 2 2 ⟨rfl⟩ = D.compA := by simp [cocycle]; rfl
    have h3 : D.cocycle 3 1 ⟨rfl⟩ = D.compB := by simp [cocycle]; rfl
    rw [h2, h3]
    change cechDeRhamDH sX U 2 2 D.compA + (-1 : ℤ) ^ 3 • cechDiff sX U.open_ 3 1 D.compB = 0
    rw [D.cechDiff_compB_eq_diff_compA]
    have hcu : (-1 : ℤ) ^ 3 = -1 := by norm_num
    rw [hcu, neg_smul, one_smul, add_neg_cancel]
  · rw [KBicomplex.totD_succ_succ]
    have h3 : D.cocycle 3 1 ⟨rfl⟩ = D.compB := by simp [cocycle]; rfl
    have h4 : D.cocycle 4 0 ⟨rfl⟩ = 0 := by simp [cocycle]
    rw [h3, h4, map_zero, smul_zero, add_zero]
    exact D.diff_compB
  · rw [KBicomplex.totD_succ_zero]; simp [cocycle]

omit [CharZero K] in
/-- **Strict Support Vanishing:** Pulling `D.cocycle` back to ANY cover `V` refining the opens
with `tag < 3` is strictly zero at the cochain level! -/
theorem cocycle_pullback_eq_zero (D : FiveOpenGysinData sX U)
    {W : Scheme.{u}} {sW : W ⟶ Spec (CommRingCat.of K)} {j : W ⟶ X} (hj : j ≫ sX = sW)
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    (pullbackChainMap hj V U ρ hρ).f 4 D.cocycle = 0 := by
  funext p q h α
  change deRhamMap _ p (D.cocycle p q h (ρ ∘ α)) = 0
  have hpq : p + q = 4 := h.down
  have hcases : (p = 0 ∧ q = 4) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2) ∨
      (p = 3 ∧ q = 1) ∨ (p = 4 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 : D.cocycle 0 4 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h0, map_zero]
  · have h1 : D.cocycle 1 3 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h1, map_zero]
  · have h2 : D.cocycle 2 2 h (ρ ∘ α) = D.compA (ρ ∘ α) := by simp [cocycle]
    rw [h2, compA]
    dsimp only [Function.comp_apply]
    rw [gysinA_lt_three _ (htag (α 0)) (htag (α 1)) (htag (α 2)), map_zero]
  · have h3 : D.cocycle 3 1 h (ρ ∘ α) = D.compB (ρ ∘ α) := by simp [cocycle]
    rw [h3, compB]
    dsimp only [Function.comp_apply]
    rw [gysinB_lt_three _ (htag (α 0)) (htag (α 1)), map_zero]
  · have h4 : D.cocycle 4 0 h (ρ ∘ α) = 0 := by simp [cocycle]; rfl
    rw [h4, map_zero]

/-- **Supported Gysin Class:** Canonical supported class in `H⁴_{X \ W}(X / K)` built directly
from `D.cocycle` via `H_dR_support_of_ker_cocycle`! -/
def supportClass (D : FiveOpenGysinData sX U) [X.IsSeparated]
    {W : Scheme.{u}} [W.IsSeparated] {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : W ⟶ X} (hj : j ≫ sX = sW)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W))
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    H_dR_support hj hX hW 4 :=
  H_dR_support_of_ker_cocycle hj hX hW U V ρ hρ 4 D.cocycle D.cocycle_closed
    (D.cocycle_pullback_eq_zero hj V ρ hρ htag)

lemma supportClass_to_H_dR (D : FiveOpenGysinData sX U) [X.IsSeparated]
    {W : Scheme.{u}} [W.IsSeparated] {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : W ⟶ X} (hj : j ≫ sX = sW)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W))
    (V : FinAffineCover W) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (htag : ∀ i : Fin V.m, (D.tag (ρ i)).1 < 3) :
    H_dR_support_to_H_dR hj hX hW 4 (D.supportClass hj hX hW V ρ hρ htag) =
      H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 D.cocycle D.cocycle_closed) :=
  H_dR_support_to_H_dR_of_ker_cocycle hj hX hW U V ρ hρ 4 D.cocycle D.cocycle_closed
    (D.cocycle_pullback_eq_zero hj V ρ hρ htag)

end FiveOpenGysinData

end SchemeFiveOpenGysin

end FptCech
