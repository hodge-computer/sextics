import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Tactic

/-!
# FptCyclicHomotopy: Zariski Pole-Order Contracting Homotopy & Cyclic-Cover de Rham Quasi-Iso

Parameterized over any characteristic-0 field `K` with a primitive 3rd root of unity
`ζ ∈ K` (`ζ^2 + ζ + 1 = 0`).

Contains:
1. `CubicExt A h`: explicit rank-3 free cubic cover `A[u]/(u^3 + h)` (`(p0, p1, p2)` coordinates)
   with deck automorphism `deckAut ζ` (`u ↦ ζ • u`), universal property, functoriality, and
   localization compatibility.
2. Eigenspace cochain subcomplexes `eigenComplex C ω λ` for an order-3 chain automorphism `ω`,
   commuting with cohomology, plus the First-Quadrant Bicomplex Row-Quasi-Iso Theorem.
3. Coordinate-free interior contraction `interiorContraction φ` and Cartan Lie derivative
   `lieDeriv φ = ι_φ ∘ d + d ∘ ι_φ` on `HodgeComputer.CechDeRham.DeRhamAlg K A`.
4. Local affine analysis on `B = CubicExt A h`:
   - Smooth Jacobian case (`SmoothCoordData K A h r`: `{dh, ds_1, …, ds_r}` free basis of `Ω¹_{A/K}`):
     free basis `{du, ds_1, …, ds_r}` of `Ω¹_{B/K}`, exact `Tr_π` isomorphism `Ω^p_{A/K} ≃ Ω^p_{B/K}[1]`,
     exact Zariski pole-order contracting homotopy `H_pole(u/h^m α + du/h^m ∧ β) = (1/(1-3m)) u/h^m β`
     satisfying `d ∘ H_pole + H_pole ∘ d = id` on every graded piece `Gr_m Q^•` (`m ≥ 1`), and
     the local quasi-isomorphism `Ω•_{B/K}[ζ] ≃_qis Ω•_{B_h/K}[ζ]`.
   - Étale case (`IsUnit h`): exact isomorphisms `Ω^p_{A/K} ≃ Ω^p_{B/K}[1]` and
     `(Ω•_{A/K}, ∇_{1/3}) ≃ Ω•_{B/K}[ζ]`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

/-! ## Part 1: Explicit Rank-3 Free Cubic Extension `CubicExt A h` (`u³ = -h`) -/

/-- Explicit rank-3 free cubic cover `A[u]/(u³ + h)` represented as triples `(p0, p1, p2)`
standing for `p0 + p1 * u + p2 * u²`, avoiding quotient boilerplate. -/
@[ext]
structure CubicExt {A : Type u} (h : A) where
  p0 : A
  p1 : A
  p2 : A

namespace CubicExt

section RingStruct

variable {A : Type u} [CommRing A] {h : A}

instance : Zero (CubicExt h) := ⟨⟨0, 0, 0⟩⟩
instance : One (CubicExt h) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CubicExt h) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CubicExt h) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CubicExt h) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CubicExt h) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CubicExt h).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CubicExt h).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CubicExt h).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CubicExt h).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CubicExt h).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CubicExt h).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CubicExt h) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CubicExt h) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CubicExt h) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CubicExt h) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CubicExt h) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CubicExt h) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CubicExt h) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CubicExt h) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CubicExt h) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CubicExt h) :
    (x * y).p0 = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CubicExt h) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CubicExt h) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CubicExt h) where
  add_assoc a b c := by ext <;> simp only [add_p0, add_p1, add_p2] <;> ring
  zero_add a := by ext <;> simp only [add_p0, add_p1, add_p2, zero_p0, zero_p1, zero_p2] <;> ring
  add_zero a := by ext <;> simp only [add_p0, add_p1, add_p2, zero_p0, zero_p1, zero_p2] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_p0, sub_p1, sub_p2, add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2, zero_p0, zero_p1, zero_p2] <;> ring
  add_comm a b := by ext <;> simp only [add_p0, add_p1, add_p2] <;> ring
  left_distrib a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2] <;> ring
  zero_mul a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2] <;> ring
  mul_zero a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2] <;> ring
  mul_assoc a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2] <;> ring
  one_mul a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2] <;> ring
  mul_one a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2] <;> ring
  mul_comm a b := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2] <;> ring

@[simp] lemma natCast_p0 (n : ℕ) : (n : CubicExt h).p0 = n := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma natCast_p1 (n : ℕ) : (n : CubicExt h).p1 = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma natCast_p2 (n : ℕ) : (n : CubicExt h).p2 = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma ofNat_p0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p0 = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat, natCast_p0, Nat.cast_ofNat]

@[simp] lemma ofNat_p1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p1 = 0 := by
  rw [← Nat.cast_ofNat, natCast_p1]

@[simp] lemma ofNat_p2 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p2 = 0 := by
  rw [← Nat.cast_ofNat, natCast_p2]

/-- Canonical inclusion `A →+* CubicExt h`. -/
def ofBaseRingHom : A →+* CubicExt h where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra A (CubicExt h) :=
  (ofBaseRingHom (h := h)).toAlgebra

@[simp] lemma algebraMap_apply (a : A) :
    (algebraMap A (CubicExt h) a) = ⟨a, 0, 0⟩ := rfl

@[simp] lemma smul_p0 (a : A) (x : CubicExt h) : (a • x).p0 = a * x.p0 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p0 = _; simp

@[simp] lemma smul_p1 (a : A) (x : CubicExt h) : (a • x).p1 = a * x.p1 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p1 = _; simp

@[simp] lemma smul_p2 (a : A) (x : CubicExt h) : (a • x).p2 = a * x.p2 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p2 = _; simp

/-- The generator `u = (0, 1, 0)` satisfying `u³ + h = 0`. -/
def uElem : CubicExt h := ⟨0, 1, 0⟩

@[simp] lemma uElem_p0 : (uElem (h := h)).p0 = 0 := rfl
@[simp] lemma uElem_p1 : (uElem (h := h)).p1 = 1 := rfl
@[simp] lemma uElem_p2 : (uElem (h := h)).p2 = 0 := rfl

lemma uElem_sq : (uElem (h := h)) ^ 2 = ⟨0, 0, 1⟩ := by
  rw [sq]; ext <;> simp

lemma uElem_cube : (uElem (h := h)) ^ 3 = -algebraMap A (CubicExt h) h := by
  rw [pow_succ, uElem_sq]; ext <;> simp

lemma uElem_cube_add_h : (uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0 := by
  rw [uElem_cube, neg_add_cancel]

lemma mk_eq_decomp (x : CubicExt h) :
    x = algebraMap A (CubicExt h) x.p0 +
        algebraMap A (CubicExt h) x.p1 * uElem +
        algebraMap A (CubicExt h) x.p2 * uElem ^ 2 := by
  rw [uElem_sq]
  ext <;> simp

lemma ofBase_injective : Function.Injective (algebraMap A (CubicExt h)) := fun _ _ hab =>
  congrArg CubicExt.p0 hab

lemma isSMulRegular_ofBase {a : A} (ha : IsSMulRegular A a) :
    IsSMulRegular (CubicExt h) (algebraMap A (CubicExt h) a) := by
  intro x y hxy
  ext
  · exact ha (by simpa using congrArg CubicExt.p0 hxy)
  · exact ha (by simpa using congrArg CubicExt.p1 hxy)
  · exact ha (by simpa using congrArg CubicExt.p2 hxy)

/-- `A`-basis `{1, u, u²}` of `CubicExt h`. -/
def basisA : Module.Basis (Fin 3) A (CubicExt h) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i => match i with | 0 => x.p0 | 1 => x.p1 | 2 => x.p2
      invFun := fun f => ⟨f 0, f 1, f 2⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
      map_smul' := fun a x => by funext i; fin_cases i <;> simp }

end RingStruct

section AlgebraStruct

variable {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A] {h : A}

instance instAlgebraK : Algebra K (CubicExt h) :=
  ((algebraMap A (CubicExt h)).comp (algebraMap K A)).toAlgebra

instance instIsScalarTower : IsScalarTower K A (CubicExt h) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma smulK_p0 (k : K) (x : CubicExt h) : (k • x).p0 = k • x.p0 := by
  rw [← algebraMap_smul A k x, smul_p0, Algebra.smul_def]

@[simp] lemma smulK_p1 (k : K) (x : CubicExt h) : (k • x).p1 = k • x.p1 := by
  rw [← algebraMap_smul A k x, smul_p1, Algebra.smul_def]

@[simp] lemma smulK_p2 (k : K) (x : CubicExt h) : (k • x).p2 = k • x.p2 := by
  rw [← algebraMap_smul A k x, smul_p2, Algebra.smul_def]

/-- Canonical `K`-algebra inclusion `A →ₐ[K] CubicExt h`. -/
def ofBase : A →ₐ[K] CubicExt h :=
  IsScalarTower.toAlgHom K A (CubicExt h)

@[simp] lemma ofBase_apply (a : A) : ofBase (K := K) (h := h) a = ⟨a, 0, 0⟩ := rfl

/-- Universal property of `CubicExt h` as a `K`-algebra: any `φ : A →ₐ[K] R` and `r : R` with
`r³ + φ h = 0` induce a unique `K`-algebra hom `CubicExt h →ₐ[K] R` sending `u ↦ r`. -/
def lift {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) : CubicExt h →ₐ[K] R where
  toFun x := φ x.p0 + φ x.p1 * r + φ x.p2 * r ^ 2
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [add_p0, add_p1, add_p2, map_add]; ring
  map_mul' x y := by
    have hr3 : r ^ 3 = -φ h := eq_neg_of_add_eq_zero_left hr
    have hr4 : r ^ 4 = -φ h * r := by rw [pow_succ, hr3]
    simp only [mul_p0, mul_p1, mul_p2, map_sub, map_add, map_mul]
    calc
      φ x.p0 * φ y.p0 - φ h * (φ x.p1 * φ y.p2 + φ x.p2 * φ y.p1) +
        (φ x.p0 * φ y.p1 + φ x.p1 * φ y.p0 - φ h * (φ x.p2 * φ y.p2)) * r +
        (φ x.p0 * φ y.p2 + φ x.p1 * φ y.p1 + φ x.p2 * φ y.p0) * r ^ 2
      _ = φ x.p0 * φ y.p0 + (φ x.p1 * φ y.p2 + φ x.p2 * φ y.p1) * r ^ 3 +
          (φ x.p0 * φ y.p1 + φ x.p1 * φ y.p0) * r + (φ x.p2 * φ y.p2) * r ^ 4 +
          (φ x.p0 * φ y.p2 + φ x.p1 * φ y.p1 + φ x.p2 * φ y.p0) * r ^ 2 := by
        rw [hr3, hr4]; ring
      _ = (φ x.p0 + φ x.p1 * r + φ x.p2 * r ^ 2) * (φ y.p0 + φ y.p1 * r + φ y.p2 * r ^ 2) := by
        ring
  commutes' k := by simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma lift_ofBase {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) (a : A) :
    lift φ r hr (ofBase (K := K) a) = φ a := by
  simp [lift]

@[simp] lemma lift_uElem {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) :
    lift φ r hr uElem = r := by
  simp [lift]

/-- Functorial pushforward `CubicExt h →ₐ[K] CubicExt (f h)` along `f : A →ₐ[K] B`. -/
def map {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) :
    CubicExt h →ₐ[K] CubicExt (f h) where
  toFun x := ⟨f x.p0, f x.p1, f x.p2⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]
  map_mul' x y := by ext <;> simp [map_sub, map_add, map_mul]
  commutes' k := by
    ext
    · exact f.commutes k
    · exact map_zero f
    · exact map_zero f

@[simp] lemma map_p0 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p0 = f x.p0 := rfl
@[simp] lemma map_p1 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p1 = f x.p1 := rfl
@[simp] lemma map_p2 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p2 = f x.p2 := rfl

@[simp] lemma map_ofBase {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (a : A) :
    map f (ofBase (K := K) (h := h) a) = ofBase (K := K) (f a) := by
  ext <;> simp

@[simp] lemma map_uElem {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) :
    map f (uElem (h := h)) = uElem := by
  ext <;> simp

/-- Order-3 deck automorphism `u ↦ ζ • u` on `CubicExt h` (fixing `A`). -/
def deckAut (ζ : K) (hζ : ζ ^ 3 = 1) : CubicExt h ≃ₐ[K] CubicExt h where
  toFun x := ⟨x.p0, ζ • x.p1, (ζ ^ 2) • x.p2⟩
  invFun x := ⟨x.p0, (ζ ^ 2) • x.p1, ζ • x.p2⟩
  left_inv x := by
    ext
    · rfl
    · simp only [smul_smul]; rw [show ζ ^ 2 * ζ = ζ ^ 3 by ring, hζ, one_smul]
    · simp only [smul_smul]; rw [show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ, one_smul]
  right_inv x := by
    ext
    · rfl
    · simp only [smul_smul]; rw [show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ, one_smul]
    · simp only [smul_smul]; rw [show ζ ^ 2 * ζ = ζ ^ 3 by ring, hζ, one_smul]
  map_add' x y := by ext <;> simp [smul_add]
  map_mul' x y := by
    have hζ3 : ζ ^ 3 = 1 := hζ
    have hζ4 : ζ ^ 4 = ζ := by rw [pow_succ, hζ3, one_mul]
    ext
    · simp only [mul_p0, Algebra.smul_def]
      symm
      calc
        x.p0 * y.p0 - h * (algebraMap K A ζ * x.p1 * (algebraMap K A (ζ ^ 2) * y.p2) +
            algebraMap K A (ζ ^ 2) * x.p2 * (algebraMap K A ζ * y.p1))
        _ = x.p0 * y.p0 - h * (algebraMap K A (ζ ^ 3) * (x.p1 * y.p2 + x.p2 * y.p1)) := by
          rw [show ζ ^ 3 = ζ * ζ ^ 2 by ring, map_mul]; ring
        _ = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := by rw [hζ3, map_one, one_mul]
    · simp only [mul_p1, Algebra.smul_def]
      symm
      calc
        x.p0 * (algebraMap K A ζ * y.p1) + algebraMap K A ζ * x.p1 * y.p0 -
            h * (algebraMap K A (ζ ^ 2) * x.p2 * (algebraMap K A (ζ ^ 2) * y.p2))
        _ = algebraMap K A ζ * (x.p0 * y.p1 + x.p1 * y.p0) -
            h * (algebraMap K A (ζ ^ 4) * (x.p2 * y.p2)) := by
          rw [show ζ ^ 4 = ζ ^ 2 * ζ ^ 2 by ring, map_mul]; ring
        _ = algebraMap K A ζ * (x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2)) := by
          rw [hζ4]; ring
    · simp only [mul_p2, Algebra.smul_def]
      rw [show ζ ^ 2 = ζ * ζ by ring, map_mul]; ring
  commutes' k := by
    ext
    · rfl
    · exact smul_zero ζ
    · exact smul_zero (ζ ^ 2)

@[simp] lemma deckAut_p0 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p0 = x.p0 := rfl

@[simp] lemma deckAut_p1 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p1 = ζ • x.p1 := rfl

@[simp] lemma deckAut_p2 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p2 = (ζ ^ 2) • x.p2 := rfl

@[simp] lemma deckAut_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) (a : A) :
    deckAut (K := K) (h := h) ζ hζ (ofBase (K := K) a) = ofBase (K := K) a := by
  ext <;> simp [deckAut]

lemma deckAut_comp_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) :
    (deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp (ofBase (K := K) (h := h)) =
      ofBase (K := K) (h := h) := by
  ext a <;> simp [deckAut, ofBase]

@[simp] lemma deckAut_uElem (ζ : K) (hζ : ζ ^ 3 = 1) :
    deckAut (K := K) (h := h) ζ hζ uElem = ζ • uElem := by
  ext <;> simp [deckAut]

lemma deckAut_comp_deckAut_comp_deckAut (ζ : K) (hζ : ζ ^ 3 = 1) :
    ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
      ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
        (deckAut (K := K) (h := h) ζ hζ).toAlgHom)) = AlgHom.id K (CubicExt h) := by
  ext x
  · rfl
  · change ζ • (ζ • (ζ • x.p1)) = x.p1
    rw [smul_smul, smul_smul, show ζ * ζ * ζ = ζ ^ 3 by ring, hζ, one_smul]
  · change ζ ^ 2 • (ζ ^ 2 • (ζ ^ 2 • x.p2)) = x.p2
    rw [smul_smul, smul_smul, show ζ ^ 2 * ζ ^ 2 * ζ ^ 2 = (ζ ^ 3) ^ 2 by ring,
        hζ, one_pow, one_smul]

lemma map_comp_deckAut {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    (map (h := h) f).comp (deckAut ζ hζ).toAlgHom =
      (deckAut ζ hζ).toAlgHom.comp (map (h := h) f) := by
  ext x <;> simp [map, deckAut]

lemma isLocalization_map_of_isLocalization {B : Type u} [CommRing B] [Algebra K B]
    (M : Submonoid A) (f : A →ₐ[K] B)
    (hL : @IsLocalization A _ M B _ f.toRingHom.toAlgebra) :
    @IsLocalization (CubicExt h) _ (M.map (ofBase (K := K) (h := h)).toMonoidHom)
      (CubicExt (f h)) _ (map f).toRingHom.toAlgebra := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsLocalization M B := hL
  let _ : Algebra (CubicExt h) (CubicExt (f h)) := (map f).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨m, hm⟩ : M)
    refine isUnit_iff_exists_inv.mpr ⟨ofBase (K := K) (h := f h) ((u⁻¹ : Bˣ) : B), ?_⟩
    change map f (ofBase (K := K) m) * ofBase (K := K) ((u⁻¹ : Bˣ) : B) = 1
    rw [map_ofBase, ← map_mul]
    have hmul : f m * ((u⁻¹ : Bˣ) : B) = 1 := by
      have : f m = (u : B) := hu.symm
      rw [this, Units.mul_inv]
    rw [hmul, map_one]
  · intro y
    obtain ⟨⟨a0, s0⟩, h0⟩ := IsLocalization.surj M y.p0
    obtain ⟨⟨a1, s1⟩, h1⟩ := IsLocalization.surj M y.p1
    obtain ⟨⟨a2, s2⟩, h2⟩ := IsLocalization.surj M y.p2
    let s : M := s0 * s1 * s2
    refine ⟨⟨⟨a0 * (s1 : A) * (s2 : A), a1 * (s0 : A) * (s2 : A), a2 * (s0 : A) * (s1 : A)⟩,
      ⟨ofBase (K := K) (s : A), ⟨s, s.2, rfl⟩⟩⟩, ?_⟩
    change y * map f (ofBase (K := K) (s : A)) = map f _
    rw [map_ofBase]
    ext
    · change y.p0 * f (s0 * s1 * s2) - f h * (y.p1 * 0 + y.p2 * 0) = f (a0 * s1 * s2)
      simp only [map_mul, mul_zero, add_zero, sub_zero]
      have h0' : y.p0 * f s0 = f a0 := h0
      calc y.p0 * (f s0 * f s1 * f s2) = (y.p0 * f s0) * f s1 * f s2 := by ring
        _ = f a0 * f s1 * f s2 := by rw [h0']
    · change y.p0 * 0 + y.p1 * f (s0 * s1 * s2) - f h * (y.p2 * 0) = f (a1 * s0 * s2)
      simp only [map_mul, mul_zero, zero_add, sub_zero]
      have h1' : y.p1 * f s1 = f a1 := h1
      calc y.p1 * (f s0 * f s1 * f s2) = (y.p1 * f s1) * f s0 * f s2 := by ring
        _ = f a1 * f s0 * f s2 := by rw [h1']
    · change y.p0 * 0 + y.p1 * 0 + y.p2 * f (s0 * s1 * s2) = f (a2 * s0 * s1)
      simp only [map_mul, mul_zero, zero_add]
      have h2' : y.p2 * f s2 = f a2 := h2
      calc y.p2 * (f s0 * f s1 * f s2) = (y.p2 * f s2) * f s0 * f s1 := by ring
        _ = f a2 * f s0 * f s1 := by rw [h2']
  · intro x y hxy
    have h0 : f x.p0 = f y.p0 := congrArg CubicExt.p0 hxy
    have h1 : f x.p1 = f y.p1 := congrArg CubicExt.p1 hxy
    have h2 : f x.p2 = f y.p2 := congrArg CubicExt.p2 hxy
    obtain ⟨c0, hc0⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h0
    obtain ⟨c1, hc1⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h1
    obtain ⟨c2, hc2⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h2
    refine ⟨⟨ofBase (K := K) (c0 * c1 * c2 : A), ⟨c0 * c1 * c2, (c0 * c1 * c2).2, rfl⟩⟩, ?_⟩
    ext
    · change (c0 * c1 * c2 : A) * x.p0 - h * (0 * x.p2 + 0 * x.p1) =
        (c0 * c1 * c2 : A) * y.p0 - h * (0 * y.p2 + 0 * y.p1)
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p0 = (c1 : A) * (c2 : A) * ((c0 : A) * x.p0) := by ring
        _ = (c1 : A) * (c2 : A) * ((c0 : A) * y.p0) := by rw [hc0]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p0 := by ring
    · change (c0 * c1 * c2 : A) * x.p1 + 0 * x.p0 - h * (0 * x.p2) =
        (c0 * c1 * c2 : A) * y.p1 + 0 * y.p0 - h * (0 * y.p2)
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p1 = (c0 : A) * (c2 : A) * ((c1 : A) * x.p1) := by ring
        _ = (c0 : A) * (c2 : A) * ((c1 : A) * y.p1) := by rw [hc1]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p1 := by ring
    · change (c0 * c1 * c2 : A) * x.p2 + 0 * x.p1 + 0 * x.p0 =
        (c0 * c1 * c2 : A) * y.p2 + 0 * y.p1 + 0 * y.p0
      simp only [zero_mul, add_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p2 = (c0 : A) * (c1 : A) * ((c2 : A) * x.p2) := by ring
        _ = (c0 : A) * (c1 : A) * ((c2 : A) * y.p2) := by rw [hc2]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p2 := by ring

end AlgebraStruct

end CubicExt

/-! ## Part 2: Eigenspace Subcomplexes & Bicomplex Row-Quasi-Isomorphism -/

section HomologicalAlgebra

variable {K : Type u} [Field K]

/-- Eigenspace submodule `ker (ω.f n - μ • id)` in degree `n`. -/
abbrev eigenSubmodule (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) (n : ℤ) :
    Submodule K (C.obj n) :=
  LinearMap.ker (ω.f n - μ • LinearMap.id)

lemma mem_eigenSubmodule_iff (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) (n : ℤ)
    (x : C.obj n) :
    x ∈ eigenSubmodule C ω μ n ↔ ω.f n x = μ • x := by
  simp [eigenSubmodule, sub_eq_zero]

/-- Eigenspace subcomplex `ker (ω - μ • id)` of a `KComplex K` under an endomorphism `ω`. -/
def eigenComplex (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) : KComplex.{u, v} K where
  obj n := eigenSubmodule C ω μ n
  addCommGroup n := inferInstance
  module n := inferInstance
  d n :=
    { toFun := fun x => ⟨C.d n x.1, by
        rw [mem_eigenSubmodule_iff, ← ω.comm_apply,
            (mem_eigenSubmodule_iff C ω μ n x.1).mp x.2, map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  d_comp_d n := LinearMap.ext fun x => Subtype.ext (C.d_d n x.1)

/-- Canonical inclusion chain map `eigenComplex C ω μ → C`. -/
def eigenIncl (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) :
    KChainMap (eigenComplex C ω μ) C where
  f n := (eigenSubmodule C ω μ n).subtype
  comm _ := LinearMap.ext fun _ => rfl

/-- Projection chain map `e_μ = (1/3)(1 + μ² ω + μ ω²)` onto `eigenComplex C ω μ`
when `ω³ = id` and `μ³ = 1` in a char-0 field `K`. -/
def eigenProj [CharZero K] (C : KComplex.{u, v} K) (ω : KChainMap C C)
    (hω3 : ω.comp (ω.comp ω) = KChainMap.id C) (μ : K) (hμ3 : μ ^ 3 = 1) :
    KChainMap C (eigenComplex C ω μ) where
  f n :=
    { toFun := fun x =>
        ⟨(3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)), by
          rw [mem_eigenSubmodule_iff]
          have h3x : ω.f n (ω.f n (ω.f n x)) = x := by
            have := LinearMap.congr_fun (congrArg (fun φ => φ.f n) hω3) x
            simpa [KChainMap.comp, KChainMap.id] using this
          rw [map_smul, map_add, map_add, map_smul, map_smul, h3x,
              smul_comm μ ((3 : K)⁻¹)]
          congr 1
          rw [smul_add, smul_add, smul_smul, smul_smul,
              show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul, ← sq]
          abel⟩
      map_add' := fun x y => Subtype.ext <| by
        change (3 : K)⁻¹ • ((x + y) + μ ^ 2 • ω.f n (x + y) + μ • ω.f n (ω.f n (x + y))) =
          (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) +
          (3 : K)⁻¹ • (y + μ ^ 2 • ω.f n y + μ • ω.f n (ω.f n y))
        simp only [map_add, smul_add]
        abel
      map_smul' := fun k x => Subtype.ext <| by
        change (3 : K)⁻¹ • (k • x + μ ^ 2 • ω.f n (k • x) + μ • ω.f n (ω.f n (k • x))) =
          k • ((3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)))
        simp only [map_smul, smul_add]
        rw [smul_comm ((3 : K)⁻¹) k, smul_comm (μ ^ 2) k, smul_comm μ k,
            smul_comm ((3 : K)⁻¹) k, smul_comm ((3 : K)⁻¹) k] }
  comm n := LinearMap.ext fun x => Subtype.ext <| by
    change C.d n ((3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x))) =
      (3 : K)⁻¹ • (C.d n x + μ ^ 2 • ω.f (n + 1) (C.d n x) +
        μ • ω.f (n + 1) (ω.f (n + 1) (C.d n x)))
    simp only [map_smul, map_add, ω.comm_apply]

lemma eigenProj_comp_eigenIncl [CharZero K] (C : KComplex.{u, v} K) (ω : KChainMap C C)
    (hω3 : ω.comp (ω.comp ω) = KChainMap.id C) (μ : K) (hμ3 : μ ^ 3 = 1) :
    (eigenProj C ω hω3 μ hμ3).comp (eigenIncl C ω μ) = KChainMap.id (eigenComplex C ω μ) := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (3 : K)⁻¹ • (x.1 + μ ^ 2 • ω.f n x.1 + μ • ω.f n (ω.f n x.1)) = x.1
  have hx : ω.f n x.1 = μ • x.1 := (mem_eigenSubmodule_iff C ω μ n x.1).mp x.2
  rw [hx, map_smul, hx, smul_smul, smul_smul, smul_smul,
      show μ ^ 2 * μ = μ ^ 3 by ring, show μ * μ * μ = μ ^ 3 by ring, hμ3, one_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  rw [← one_smul K x.1, ← add_smul, ← add_smul, smul_smul]
  have h1 : (3 : K)⁻¹ * (1 + 1 + 1) = 1 := by field_simp [h3]; ring
  rw [h1, one_smul]

/-- For an order-3 chain automorphism `ω`, `H^n(eigenComplex C ω μ)` is canonically isomorphic
to the `μ`-eigenspace `ker (ω.mapH n - μ • id)` inside `H^n(C)`. -/
def eigenComplex_H_equiv [CharZero K] (C : KComplex.{u, v} K) (ω : KChainMap C C)
    (hω3 : ω.comp (ω.comp ω) = KChainMap.id C) (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) :
    (eigenComplex C ω μ).H n ≃ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) := by
  let fwd : (eigenComplex C ω μ).H n →ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) :=
    { toFun := fun z => ⟨(eigenIncl C ω μ).mapH n z, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
        induction z using Submodule.Quotient.induction_on with | H z =>
        rcases z with ⟨⟨x, hx⟩, hdx⟩
        have hxe : ω.f n x = μ • x := (mem_eigenSubmodule_iff C ω μ n x).mp hx
        have hdx' : C.d n x = 0 := congrArg Subtype.val hdx
        change C.mkH n (ω.f n x) (by rw [ω.comm_apply, hdx', map_zero]) = μ • C.mkH n x hdx'
        change Submodule.Quotient.mk (⟨ω.f n x, _⟩ : C.cycles n) =
          Submodule.Quotient.mk (⟨μ • x, _⟩ : C.cycles n)
        congr 1; exact Subtype.ext hxe⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let bwd : LinearMap.ker (ω.mapH n - μ • LinearMap.id) →ₗ[K] (eigenComplex C ω μ).H n :=
    ((eigenProj C ω hω3 μ hμ3).mapH n).comp (LinearMap.ker _).subtype
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext z
    rcases z with ⟨z, hz⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hz
    change ((eigenIncl C ω μ).mapH n ((eigenProj C ω hω3 μ hμ3).mapH n z)) = z
    induction z using Submodule.Quotient.induction_on with | H z =>
    rcases z with ⟨x, hx⟩
    have hdx : C.d n x = 0 := hx
    have hz1 : ω.mapH n (C.mkH n x hdx) = μ • C.mkH n x hdx := hz
    have hz2 : ω.mapH n (ω.mapH n (C.mkH n x hdx)) = (μ ^ 2) • C.mkH n x hdx := by
      rw [hz1, map_smul, hz1, smul_smul, sq]
    have hsum :
        (eigenIncl C ω μ).mapH n ((eigenProj C ω hω3 μ hμ3).mapH n (C.mkH n x hdx)) =
        (3 : K)⁻¹ • (C.mkH n x hdx + μ ^ 2 • ω.mapH n (C.mkH n x hdx) +
          μ • ω.mapH n (ω.mapH n (C.mkH n x hdx))) := by
      change Submodule.Quotient.mk
          (⟨(3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)), _⟩ : C.cycles n) =
        (3 : K)⁻¹ • (Submodule.Quotient.mk (⟨x, hx⟩ : C.cycles n) +
          μ ^ 2 • Submodule.Quotient.mk (⟨ω.f n x, _⟩ : C.cycles n) +
          μ • Submodule.Quotient.mk (⟨ω.f n (ω.f n x), _⟩ : C.cycles n))
      rfl
    change (eigenIncl C ω μ).mapH n ((eigenProj C ω hω3 μ hμ3).mapH n (C.mkH n x hdx)) =
      C.mkH n x hdx
    rw [hsum, hz2, hz1, smul_smul, smul_smul,
        show μ ^ 2 * μ = μ ^ 3 by ring, show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul]
    have h3 : (3 : K) ≠ 0 := by norm_num
    rw [← one_smul K (C.mkH n x hdx), ← add_smul, ← add_smul, smul_smul]
    have h1 : (3 : K)⁻¹ * (1 + 1 + 1) = 1 := by field_simp [h3]; ring
    rw [h1, one_smul]
  · refine LinearMap.ext fun z => ?_
    change ((eigenProj C ω hω3 μ hμ3).mapH n) ((eigenIncl C ω μ).mapH n z) = z
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (eigenProj C ω hω3 μ hμ3) (eigenIncl C ω μ) n).symm z
    rw [eigenProj_comp_eigenIncl, KChainMap.mapH_id] at h1
    exact h1

/-- Restriction of an `ω`-equivariant chain map `φ : C → D` to `eigenComplex`. -/
def eigenChainMap {C D : KComplex.{u, v} K} {ωC : KChainMap C C} {ωD : KChainMap D D}
    (φ : KChainMap C D) (hφ : ωD.comp φ = φ.comp ωC) (μ : K) :
    KChainMap (eigenComplex C ωC μ) (eigenComplex D ωD μ) where
  f n :=
    { toFun := fun x => ⟨φ.f n x.1, by
        rw [mem_eigenSubmodule_iff]
        have hx := (mem_eigenSubmodule_iff C ωC μ n x.1).mp x.2
        have := LinearMap.congr_fun (congrArg (fun ψ => ψ.f n) hφ) x.1
        simpa [KChainMap.comp, hx] using this⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm n := LinearMap.ext fun x => Subtype.ext (φ.comm_apply n x.1)

/-- A morphism of first-quadrant bicomplexes `B₁ → B₂`. -/
structure KBicomplexMap (B₁ B₂ : KBicomplex.{u, v} K) where
  f : ∀ p q : ℕ, B₁.obj p q →ₗ[K] B₂.obj p q
  commH : ∀ p q : ℕ, (B₂.dH p q).comp (f p q) = (f (p + 1) q).comp (B₁.dH p q)
  commV : ∀ p q : ℕ, (B₂.dV p q).comp (f p q) = (f p (q + 1)).comp (B₁.dV p q)

namespace KBicomplexMap

lemma commH_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dH p q (Φ.f p q x) = Φ.f (p + 1) q (B₁.dH p q x) :=
  LinearMap.congr_fun (Φ.commH p q) x

lemma commV_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dV p q (Φ.f p q x) = Φ.f p (q + 1) (B₁.dV p q x) :=
  LinearMap.congr_fun (Φ.commV p q) x

/-- The `q`-th horizontal row complex `B^{•, q}` of a first-quadrant bicomplex. -/
def rowComplex (B : KBicomplex.{u, v} K) (q : ℕ) : KComplex.{u, v} K :=
  KComplex.ofNat (fun p => B.obj p q) (fun p => B.dH p q) (fun p => B.dH_dH p q)

/-- The `q`-th horizontal row chain map `B₁^{•, q} → B₂^{•, q}`. -/
def rowMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (q : ℕ) :
    KChainMap (rowComplex B₁ q) (rowComplex B₂ q) where
  f n := match n with
    | Int.ofNat p => Φ.f p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => Φ.commH p q
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : B₂.obj 0 q) = Φ.f 0 q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Degree-`m` total linear map `B₁.totObj m →ₗ[K] B₂.totObj m`. -/
def totMapFun {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (m : ℕ) :
    B₁.totObj m →ₗ[K] B₂.totObj m where
  toFun x p q h := Φ.f p q (x p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' _ _ := by funext p q h; exact map_smul _ _ _

/-- Induced chain map on total complexes `Tot(B₁) → Tot(B₂)`. -/
def totMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) :
    KChainMap B₁.tot B₂.tot where
  f n := match n with
    | Int.ofNat m => Φ.totMapFun m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun (x : B₁.totObj m) => by
      funext p q h
      have hd : p + q = m + 1 := h.down
      change B₂.totD m (Φ.totMapFun m x) p q h = Φ.f p q (B₁.totD m x p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          exact Φ.commV_apply 0 q' (x 0 q' ⟨by omega⟩)
      | succ p' =>
        cases q with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          exact Φ.commH_apply p' 0 (x p' 0 ⟨by omega⟩)
        | succ q' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
          congr 1
          · exact Φ.commH_apply p' (q' + 1) (x p' (q' + 1) ⟨by omega⟩)
          · congr 1
            exact Φ.commV_apply (p' + 1) q' (x (p' + 1) q' ⟨by omega⟩)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h; change (0 : B₂.obj p q) = Φ.f p q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- First-quadrant row-fiber bicomplex `Fib_H(Φ)` with `(p, q)` entry `B₁^{p, q} × B₂^{p-1, q}`
(and `B₁^{0, q}` at `p = 0`), horizontal differential `(dH a, Φ a - dH b)`, and vertical
differential `(dV a, dV b)`. -/
private def rowFibBicomplex {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) :
    KBicomplex.{u, v} K where
  obj p q := match p with
    | 0 => B₁.obj 0 q
    | p' + 1 => B₁.obj (p' + 1) q × B₂.obj p' q
  addCommGroup p q := match p with
    | 0 => B₁.addCommGroup 0 q
    | p' + 1 => @Prod.instAddCommGroup _ _ (B₁.addCommGroup (p' + 1) q) (B₂.addCommGroup p' q)
  module p q := match p with
    | 0 => B₁.module 0 q
    | p' + 1 => @Prod.instModule _ _ _ _ _ _ (B₁.module (p' + 1) q) (B₂.module p' q)
  dH p q := match p with
    | 0 =>
      { toFun := fun a => (B₁.dH 0 q a, Φ.f 0 q a)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
    | p' + 1 =>
      { toFun := fun ab => (B₁.dH (p' + 1) q ab.1, Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (by simp [map_add]; abel)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (by simp [map_smul, smul_sub]) }
  dV p q := match p with
    | 0 => B₁.dV 0 q
    | p' + 1 =>
      { toFun := fun ab => (B₁.dV (p' + 1) q ab.1, B₂.dV p' q ab.2)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  dH_dH p q := match p with
    | 0 => LinearMap.ext fun a => Prod.ext (B₁.dH_dH_apply 0 q a) <| by
        change Φ.f 1 q (B₁.dH 0 q a) - B₂.dH 0 q (Φ.f 0 q a) = 0
        rw [Φ.commH_apply 0 q a, sub_self]
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.dH_dH_apply (p' + 1) q ab.1) <| by
        change Φ.f (p' + 2) q (B₁.dH (p' + 1) q ab.1) -
          B₂.dH (p' + 1) q (Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2) = 0
        rw [map_sub, B₂.dH_dH_apply, sub_zero, Φ.commH_apply (p' + 1) q ab.1, sub_self]
  dV_dV p q := match p with
    | 0 => B₁.dV_dV 0 q
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.dV_dV_apply (p' + 1) q ab.1) (B₂.dV_dV_apply p' q ab.2)
  comm p q := match p with
    | 0 => LinearMap.ext fun a => Prod.ext (B₁.comm_apply 0 q a) (Φ.commV_apply 0 q a)
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.comm_apply (p' + 1) q ab.1) <| by
        change B₂.dV (p' + 1) q (Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2) =
          Φ.f (p' + 1) (q + 1) (B₁.dV (p' + 1) q ab.1) - B₂.dH p' (q + 1) (B₂.dV p' q ab.2)
        rw [map_sub, Φ.commV_apply (p' + 1) q ab.1, B₂.comm_apply]

/-- Helper packing `(a, b) ∈ B₁.totObj (m + 1) × B₂.totObj m` into `(rowFibBicomplex Φ).totObj (m + 1)`. -/
private def mkRowFibTot {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (m : ℕ) (a : B₁.totObj (m + 1)) (b : B₂.totObj m) :
    (rowFibBicomplex Φ).totObj (m + 1) :=
  fun p q h =>
    match p with
    | 0 => a 0 q h
    | p' + 1 => (a (p' + 1) q h, b p' q ⟨by have := h.down; omega⟩)

/-- Differential of `mkRowFibTot`: first component is `B₁.totD (m + 1) a`, second is `Φ(a) - B₂.totD m b`. -/
private lemma totD_mkRowFibTot {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (m : ℕ) (a : B₁.totObj (m + 1)) (b : B₂.totObj m) :
    (rowFibBicomplex Φ).totD (m + 1) (mkRowFibTot Φ m a b) =
      mkRowFibTot Φ (m + 1) (B₁.totD (m + 1) a) (Φ.totMapFun (m + 1) a - B₂.totD m b) := by
  funext p q h
  have hd : p + q = m + 2 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [KBicomplex.totD_zero_succ]
      change B₁.dV 0 q' (a 0 q' ⟨by omega⟩) = B₁.totD (m + 1) a 0 (q' + 1) h
      rw [KBicomplex.totD_zero_succ]
  | succ p' =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      refine Prod.ext ?_ ?_
      · cases p' with
        | zero => omega
        | succ p'' =>
          change B₁.dH (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) = B₁.totD (m + 1) a (p'' + 2) 0 h
          rw [KBicomplex.totD_succ_zero]
      · cases p' with
        | zero => omega
        | succ p'' =>
          change Φ.f (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) - B₂.dH p'' 0 (b p'' 0 ⟨by omega⟩) =
            Φ.f (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) - B₂.totD m b (p'' + 1) 0 ⟨by omega⟩
          rw [KBicomplex.totD_succ_zero]
    | succ q' =>
      rw [KBicomplex.totD_succ_succ]
      refine Prod.ext ?_ ?_
      · cases p' with
        | zero =>
          change B₁.dH 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ 1 • B₁.dV 1 q' (a 1 q' ⟨by omega⟩) =
            B₁.totD (m + 1) a 1 (q' + 1) h
          rw [KBicomplex.totD_succ_succ]
        | succ p'' =>
          change B₁.dH (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ (p'' + 2) • B₁.dV (p'' + 2) q' (a (p'' + 2) q' ⟨by omega⟩) =
            B₁.totD (m + 1) a (p'' + 2) (q' + 1) h
          rw [KBicomplex.totD_succ_succ]
      · cases p' with
        | zero =>
          change Φ.f 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ 1 • B₂.dV 0 q' (b 0 q' ⟨by omega⟩) =
            Φ.f 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) - B₂.totD m b 0 (q' + 1) ⟨by omega⟩
          rw [KBicomplex.totD_zero_succ, pow_one, neg_smul, one_zsmul, sub_eq_add_neg]
        | succ p'' =>
          change (Φ.f (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) -
              B₂.dH p'' (q' + 1) (b p'' (q' + 1) ⟨by omega⟩)) +
              (-1 : ℤ) ^ (p'' + 2) • B₂.dV (p'' + 1) q' (b (p'' + 1) q' ⟨by omega⟩) =
            Φ.f (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) -
              B₂.totD m b (p'' + 1) (q' + 1) ⟨by omega⟩
          rw [KBicomplex.totD_succ_succ, pow_succ, mul_neg_one, neg_smul]
          abel

/-- Helper packing `a ∈ B₁.totObj 0` into `(rowFibBicomplex Φ).totObj 0`. -/
private def mkRowFibTot0 {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (a : B₁.totObj 0) : (rowFibBicomplex Φ).totObj 0 :=
  fun p q h =>
    match p, q with
    | 0, 0 => a 0 0 h
    | _ + 1, _ => (by have := h.down; omega)
    | 0, _ + 1 => (by have := h.down; omega)

private lemma totD_mkRowFibTot0 {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (a : B₁.totObj 0) :
    (rowFibBicomplex Φ).totD 0 (mkRowFibTot0 Φ a) =
      mkRowFibTot Φ 0 (B₁.totD 0 a) (Φ.totMapFun 0 a) := by
  funext p q h
  have hd : p + q = 1 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hq : q' = 0 := by omega
      subst hq
      rw [KBicomplex.totD_zero_succ]
      change B₁.dV 0 0 (a 0 0 ⟨rfl⟩) = B₁.totD 0 a 0 1 ⟨rfl⟩
      rw [KBicomplex.totD_zero_succ]
  | succ p' =>
    have hp : p' = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [KBicomplex.totD_succ_zero]
    refine Prod.ext ?_ rfl
    change B₁.dH 0 0 (a 0 0 ⟨rfl⟩) = B₁.totD 0 a 1 0 ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero]

/-- **First-Quadrant Bicomplex Row-Quasi-Isomorphism Theorem:**
If a morphism `Φ : B₁ → B₂` of first-quadrant bicomplexes induces a quasi-isomorphism on every
horizontal row `B₁^{•, q} → B₂^{•, q}`, then `Φ.totMap : Tot(B₁) → Tot(B₂)` is a
quasi-isomorphism! -/
theorem totMap_isQuasiIso_of_row_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K}
    (Φ : KBicomplexMap B₁ B₂) (hrow : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso) :
    Φ.totMap.IsQuasiIso := by
  -- 1. Every row of `rowFibBicomplex Φ` is exact (augmented by `0`), so `Tot(rowFibBicomplex Φ)` is acyclic.
  have haug :
      ((rowFibBicomplex Φ).augRowToTot (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)
        (fun _ => 0) (fun q => by ext; simp) (fun q => by ext; simp)).IsQuasiIso := by
    refine (rowFibBicomplex Φ).augRowToTot_isQuasiIso
      (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)
      (fun _ => 0) (fun q => by ext; simp) (fun q => by ext; simp) ?_ ?_ ?_
    · intro _ _ _ _; rfl
    · intro q a ha
      refine ⟨PUnit.unit, ?_⟩
      let a₀ : (rowComplex B₁ q).obj 0 := a
      have ha1 : (rowComplex B₁ q).d 0 a₀ = 0 := congrArg Prod.fst ha
      have ha2 : (Φ.rowMap q).f 0 a₀ = 0 := congrArg Prod.snd ha
      have h0 : (Φ.rowMap q).mapH 0 ((rowComplex B₁ q).mkH 0 a₀ ha1) = 0 := by
        rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        rw [ha2]; exact Submodule.zero_mem _
      have hinj : (rowComplex B₁ q).mkH 0 a₀ ha1 = 0 := (hrow q 0).1 (h0.trans (map_zero _).symm)
      rw [KComplex.mkH_eq_zero_iff] at hinj
      obtain ⟨y, hy⟩ := hinj
      have hy0 : y = PUnit.unit := rfl
      subst hy0
      exact hy
    · intro p q ab hab
      let a₁ : (rowComplex B₁ q).obj ((Int.ofNat p) + 1) := ab.1
      let b₁ : (rowComplex B₂ q).obj (Int.ofNat p) := ab.2
      have h1 : (rowComplex B₁ q).d ((Int.ofNat p) + 1) a₁ = 0 := congrArg Prod.fst hab
      have h2 : (Φ.rowMap q).f ((Int.ofNat p) + 1) a₁ - (rowComplex B₂ q).d (Int.ofNat p) b₁ = 0 :=
        congrArg Prod.snd hab
      have hbd : (Φ.rowMap q).f ((Int.ofNat p) + 1) a₁ ∈
          (rowComplex B₂ q).boundaries ((Int.ofNat p) + 1) := by
        rw [KComplex.mem_boundaries_succ_iff]
        exact ⟨b₁, (sub_eq_zero.mp h2).symm⟩
      have h0 : (Φ.rowMap q).mapH ((Int.ofNat p) + 1)
          ((rowComplex B₁ q).mkH ((Int.ofNat p) + 1) a₁ h1) = 0 := by
        rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        exact hbd
      have hinj : (rowComplex B₁ q).mkH ((Int.ofNat p) + 1) a₁ h1 = 0 :=
        (hrow q ((Int.ofNat p) + 1)).1 (h0.trans (map_zero _).symm)
      rw [KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_succ_iff] at hinj
      obtain ⟨a0, ha0⟩ := hinj
      have hcy : (rowComplex B₂ q).d (Int.ofNat p) ((Φ.rowMap q).f (Int.ofNat p) a0 - b₁) = 0 := by
        rw [map_sub, (Φ.rowMap q).comm_apply, ha0, (sub_eq_zero.mp h2).symm, sub_self]
      obtain ⟨c, hc⟩ := (hrow q (Int.ofNat p)).2 ((rowComplex B₂ q).mkH (Int.ofNat p) _ hcy)
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a1, ha1⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hc
      rw [Submodule.Quotient.eq] at hc
      change (Φ.rowMap q).f (Int.ofNat p) a1 - ((Φ.rowMap q).f (Int.ofNat p) a0 - b₁) ∈
          (rowComplex B₂ q).boundaries (Int.ofNat p) at hc
      cases p with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hy0 : y = PUnit.unit := rfl
        subst hy0
        let a0' : B₁.obj 0 q := a0
        let a1' : B₁.obj 0 q := a1
        let a₁' : B₁.obj 1 q := a₁
        let b₁' : B₂.obj 0 q := b₁
        have ha0' : B₁.dH 0 q a0' = a₁' := ha0
        have ha1' : B₁.dH 0 q a1' = 0 := ha1
        have hzero : Φ.f 0 q a1' - (Φ.f 0 q a0' - b₁') = 0 := hy.symm
        refine ⟨a0' - a1', Prod.ext ?_ ?_⟩
        · change B₁.dH 0 q (a0' - a1') = a₁'
          rw [map_sub, ha0', ha1', sub_zero]
        · change Φ.f 0 q (a0' - a1') = b₁'
          have h1 : Φ.f 0 q a1' = Φ.f 0 q a0' - b₁' := sub_eq_zero.mp hzero
          rw [map_sub, h1, sub_sub_cancel]
      | succ p' =>
        have hc' : (Φ.rowMap q).f (Int.ofNat (p' + 1)) a1 -
            ((Φ.rowMap q).f (Int.ofNat (p' + 1)) a0 - b₁) ∈
            (rowComplex B₂ q).boundaries (Int.ofNat p' + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨b2, hb2⟩ := hc'
        let a0' : B₁.obj (p' + 1) q := a0
        let a1' : B₁.obj (p' + 1) q := a1
        let a₁' : B₁.obj (p' + 2) q := a₁
        let b₁' : B₂.obj (p' + 1) q := b₁
        let b2' : B₂.obj p' q := b2
        have ha0' : B₁.dH (p' + 1) q a0' = a₁' := ha0
        have ha1' : B₁.dH (p' + 1) q a1' = 0 := ha1
        have hb2' : B₂.dH p' q b2' = Φ.f (p' + 1) q a1' - (Φ.f (p' + 1) q a0' - b₁') := hb2
        refine ⟨(a0' - a1', -b2'), Prod.ext ?_ ?_⟩
        · change B₁.dH (p' + 1) q (a0' - a1') = a₁'
          rw [map_sub, ha0', ha1', sub_zero]
        · change Φ.f (p' + 1) q (a0' - a1') - B₂.dH p' q (-b2') = b₁'
          rw [map_sub, map_neg, sub_neg_eq_add, hb2']
          abel
  have htot_sub : ∀ n : ℤ, Subsingleton ((rowFibBicomplex Φ).tot.H n) := fun n => by
    have h0 : Subsingleton ((KComplex.ofNat (K := K) (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)).H n) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (by cases n <;> rfl)
      rw [this]
    exact ⟨fun x y => (haug.equiv n).symm.injective (h0.elim _ _)⟩
  -- Acyclicity of `(rowFibBicomplex Φ).tot` in degree 0 and degree `k + 1`:
  have hacyc0 : ∀ z : (rowFibBicomplex Φ).totObj 0, (rowFibBicomplex Φ).totD 0 z = 0 → z = 0 := by
    intro z hz
    let z' : (rowFibBicomplex Φ).tot.obj 0 := z
    have hz' : (rowFibBicomplex Φ).tot.d 0 z' = 0 := hz
    have hq : (rowFibBicomplex Φ).tot.mkH 0 z' hz' = 0 := Subsingleton.elim _ _
    rw [KComplex.mkH_eq_zero_iff] at hq
    obtain ⟨y, hy⟩ := hq
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    exact hy.symm
  have hacycSucc : ∀ (k : ℕ) (z : (rowFibBicomplex Φ).totObj (k + 1)),
      (rowFibBicomplex Φ).totD (k + 1) z = 0 →
      ∃ w : (rowFibBicomplex Φ).totObj k, (rowFibBicomplex Φ).totD k w = z := by
    intro k z hz
    let z' : (rowFibBicomplex Φ).tot.obj (Int.ofNat k + 1) := z
    have hz' : (rowFibBicomplex Φ).tot.d (Int.ofNat k + 1) z' = 0 := hz
    have hq : (rowFibBicomplex Φ).tot.mkH (Int.ofNat k + 1) z' hz' = 0 := Subsingleton.elim _ _
    rw [KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_succ_iff] at hq
    exact hq
  -- 2. Prove bijectivity of `Φ.totMap.mapH n` directly from `hacyc0` and `hacycSucc`!
  intro n
  cases n with
  | negSucc k =>
    have : Subsingleton (B₁.tot.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext rfl; rw [this]⟩
    have : Subsingleton (B₂.tot.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext rfl; rw [this]⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat m =>
    refine ⟨?_, ?_⟩
    · -- Injectivity on `H^m`: show `ker (Φ.totMap.mapH m) = ⊥`
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a, ha⟩
      have hda : B₁.tot.d (Int.ofNat m) a = 0 := ha
      change Φ.totMap.mapH (Int.ofNat m) (B₁.tot.mkH (Int.ofNat m) a hda) = 0 at hc
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hc
      change B₁.tot.mkH (Int.ofNat m) a hda = 0
      rw [KComplex.mkH_eq_zero_iff]
      cases m with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hy0 : y = PUnit.unit := rfl
        subst hy0
        let a0 : B₁.totObj 0 := a
        have hda0 : B₁.totD 0 a0 = 0 := hda
        have hΦa : Φ.totMapFun 0 a0 = 0 := hy.symm
        have hz : (rowFibBicomplex Φ).totD 0 (mkRowFibTot0 Φ a0) = 0 := by
          rw [totD_mkRowFibTot0, hda0, hΦa]
          funext p q h; cases p <;> rfl
        have ha0 : mkRowFibTot0 Φ a0 = 0 := hacyc0 _ hz
        refine ⟨PUnit.unit, ?_⟩
        symm; funext p q h
        have hd : p + q = 0 := h.down
        cases p with
        | succ _ => omega
        | zero =>
          cases q with
          | succ _ => omega
          | zero => exact congrFun (congrFun (congrFun ha0 0) 0) h
      | succ k =>
        have hc' : Φ.totMap.f (Int.ofNat (k + 1)) a ∈ B₂.tot.boundaries (Int.ofNat k + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨b, hb⟩ := hc'
        let a1 : B₁.totObj (k + 1) := a
        let b0 : B₂.totObj k := b
        have hda1 : B₁.totD (k + 1) a1 = 0 := hda
        have hb0 : B₂.totD k b0 = Φ.totMapFun (k + 1) a1 := hb
        have hz : (rowFibBicomplex Φ).totD (k + 1) (mkRowFibTot Φ k a1 b0) = 0 := by
          rw [totD_mkRowFibTot, hda1, sub_eq_zero.mpr hb0.symm]
          funext p q h; cases p <;> rfl
        obtain ⟨w, hw⟩ := hacycSucc k _ hz
        let a1' : B₁.tot.obj (Int.ofNat k + 1) := a
        change a1' ∈ B₁.tot.boundaries (Int.ofNat k + 1)
        rw [KComplex.mem_boundaries_succ_iff]
        cases k with
        | zero =>
          let a' : B₁.totObj 0 := fun p q h =>
            match p, q with
            | 0, 0 => w 0 0 h
            | _ + 1, _ => (by have := h.down; omega)
            | 0, _ + 1 => (by have := h.down; omega)
          have hw' : w = mkRowFibTot0 Φ a' := by
            funext p q h; have hd : p + q = 0 := h.down
            cases p with
            | succ _ => omega
            | zero => cases q with | succ _ => omega | zero => rfl
          rw [hw', totD_mkRowFibTot0] at hw
          refine ⟨a', ?_⟩
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        | succ k' =>
          let a' : B₁.totObj (k' + 1) := fun p q h =>
            match p with | 0 => w 0 q h | p' + 1 => (w (p' + 1) q h).1
          let b' : B₂.totObj k' := fun p q h => (w (p + 1) q ⟨by have := h.down; omega⟩).2
          have hw' : w = mkRowFibTot Φ k' a' b' := by
            funext p q h; cases p <;> rfl
          rw [hw', totD_mkRowFibTot] at hw
          refine ⟨a', ?_⟩
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
    · -- Surjectivity on `H^m`: pack `(0, b)` in degree `m + 1` and apply `hacycSucc m`!
      intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨b, hb⟩
      let b0 : B₂.totObj m := b
      have hdb0 : B₂.totD m b0 = 0 := hb
      have hz : (rowFibBicomplex Φ).totD (m + 1) (mkRowFibTot Φ m 0 b0) = 0 := by
        rw [totD_mkRowFibTot, map_zero, map_zero, hdb0, sub_zero]
        funext p q h; cases p <;> rfl
      obtain ⟨w, hw⟩ := hacycSucc m _ hz
      cases m with
      | zero =>
        let a : B₁.tot.obj (Int.ofNat 0) := fun p q h =>
          match p, q with
          | 0, 0 => w 0 0 h
          | _ + 1, _ => (by have := h.down; omega)
          | 0, _ + 1 => (by have := h.down; omega)
        have hw' : w = mkRowFibTot0 Φ a := by
          funext p q h; have hd : p + q = 0 := h.down
          cases p with
          | succ _ => omega
          | zero => cases q with | succ _ => omega | zero => rfl
        rw [hw', totD_mkRowFibTot0] at hw
        have ha : B₁.tot.d (Int.ofNat 0) a = 0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        have hΦa : Φ.totMapFun 0 a = b0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw (p + 1)) q) ⟨by have := h.down; omega⟩
          exact congrArg Prod.snd h1
        refine ⟨B₁.tot.mkH (Int.ofNat 0) a ha, ?_⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk (⟨Φ.totMapFun 0 a, _⟩ : B₂.tot.cycles (Int.ofNat 0)) =
          Submodule.Quotient.mk ⟨b, hb⟩
        congr 1; exact Subtype.ext hΦa
      | succ k =>
        let a : B₁.tot.obj (Int.ofNat (k + 1)) := fun p q h =>
          match p with | 0 => w 0 q h | p' + 1 => (w (p' + 1) q h).1
        let b' : B₂.totObj k := fun p q h => (w (p + 1) q ⟨by have := h.down; omega⟩).2
        have hw' : w = mkRowFibTot Φ k a b' := by
          funext p q h; cases p <;> rfl
        rw [hw', totD_mkRowFibTot] at hw
        have ha : B₁.tot.d (Int.ofNat (k + 1)) a = 0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        have hΦa : Φ.totMapFun (k + 1) a - B₂.totD k b' = b0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw (p + 1)) q) ⟨by have := h.down; omega⟩
          exact congrArg Prod.snd h1
        refine ⟨B₁.tot.mkH (Int.ofNat (k + 1)) a ha, ?_⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change Φ.totMap.f (Int.ofNat (k + 1)) a - b ∈ B₂.tot.boundaries (Int.ofNat k + 1)
        rw [KComplex.mem_boundaries_succ_iff]
        refine ⟨b', ?_⟩
        change B₂.totD k b' = Φ.totMapFun (k + 1) a - b0
        exact eq_sub_of_add_eq (by rw [← hΦa, add_sub_cancel])

end KBicomplexMap

end HomologicalAlgebra

/-! ## Part 3: Interior Contraction, Cartan Formula & Affine Pole-Order Contracting Homotopy -/

section InteriorContraction

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

/-- Ring hom `a ↦ (a, 0)` from `A` into `DeRhamSuperDual K A`. -/
private def superDualMap0 : A →+* DeRhamSuperDual K A where
  toFun a := ⟨algebraMap A (DeRhamAlg K A) a, 0⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] private lemma superDualMap0_fst (a : A) :
    (superDualMap0 (K := K) a).fst = algebraMap A (DeRhamAlg K A) a := rfl

@[simp] private lemma superDualMap0_snd (a : A) :
    (superDualMap0 (K := K) a).snd = 0 := rfl

/-- `A`-algebra structure on `DeRhamSuperDual K A` via `a ↦ (a, 0)` (used for interior contraction). -/
@[instance_reducible]
private def superDualAlgA0 : Algebra A (DeRhamSuperDual K A) :=
  (superDualMap0 (K := K)).toAlgebra' fun a u => by
    ext
    · exact Algebra.commutes a u.fst
    · simp only [DeRhamSuperDual.mul_snd, superDualMap0_fst, superDualMap0_snd,
        zero_mul, zero_add, mul_zero, add_zero, AlgHom.commutes]
      exact Algebra.commutes a u.snd

section SuperDualContraction

attribute [local instance] superDualAlgA0

/-- Lift of an `A`-linear functional `φ : Ω[A⁄K] →ₗ[A] A` to `DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A`. -/
private def contractionLift (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A := by
  let ψ : KaehlerDifferential K A →ₗ[A] DeRhamSuperDual K A :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι A ω, algebraMap A (DeRhamAlg K A) (φ ω)⟩
      map_add' := fun x y => by ext <;> simp [map_add]
      map_smul' := fun a x => by
        ext
        · change ExteriorAlgebra.ι A (a • x) =
            (superDualMap0 (K := K) a).fst * ExteriorAlgebra.ι A x
          rw [superDualMap0_fst, map_smul, Algebra.smul_def]
        · change algebraMap A (DeRhamAlg K A) (φ (a • x)) =
            (superDualMap0 (K := K) a).snd * ExteriorAlgebra.ι A x +
              deRhamParity K A (superDualMap0 (K := K) a).fst *
                algebraMap A (DeRhamAlg K A) (φ x)
          rw [superDualMap0_snd, superDualMap0_fst, map_smul, smul_eq_mul, map_mul,
              zero_mul, zero_add, AlgHom.commutes] }
  refine ExteriorAlgebra.lift A ⟨ψ, fun ω => ?_⟩
  ext
  · simp [ψ]
  · change algebraMap A (DeRhamAlg K A) (φ ω) * ExteriorAlgebra.ι A ω +
        deRhamParity K A (ExteriorAlgebra.ι A ω) * algebraMap A (DeRhamAlg K A) (φ ω) = 0
    rw [deRhamParity_ι, neg_mul, Algebra.commutes (φ ω), add_neg_cancel]

private lemma contractionLift_fst (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    (contractionLift φ x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact superDualMap0_fst a
  | ι ω =>
    dsimp only [contractionLift]
    rw [ExteriorAlgebra.lift_ι_apply]; rfl
  | add x y hx hy => rw [map_add, DeRhamSuperDual.add_fst, hx, hy]
  | mul x y hx hy => rw [map_mul, DeRhamSuperDual.mul_fst, hx, hy]

/-- Interior contraction `ι_φ : ⋀• Ω[A⁄K] →ₗ[A] ⋀• Ω[A⁄K]` associated to an `A`-linear functional
`φ : Ω[A⁄K] →ₗ[A] A`. -/
def interiorContraction (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₗ[A] DeRhamAlg K A where
  toFun x := (contractionLift φ x).snd
  map_add' x y := by rw [map_add, DeRhamSuperDual.add_snd]
  map_smul' a x := by
    change (contractionLift φ (a • x)).snd = a • (contractionLift φ x).snd
    rw [map_smul, Algebra.smul_def]
    change (superDualMap0 (K := K) a * contractionLift φ x).snd = a • (contractionLift φ x).snd
    rw [DeRhamSuperDual.mul_snd, superDualMap0_snd, superDualMap0_fst,
        zero_mul, zero_add, AlgHom.commutes, Algebra.smul_def]

@[simp] lemma interiorContraction_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    interiorContraction φ (algebraMap A (DeRhamAlg K A) a) = 0 := by
  change (contractionLift φ (algebraMap A (DeRhamAlg K A) a)).snd = 0
  rw [AlgHom.commutes]
  exact superDualMap0_snd a

@[simp] lemma interiorContraction_ι (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω : KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ι A ω) = algebraMap A (DeRhamAlg K A) (φ ω) := by
  change (contractionLift φ (ExteriorAlgebra.ι A ω)).snd = _
  dsimp only [contractionLift]
  rw [ExteriorAlgebra.lift_ι_apply]; rfl

end SuperDualContraction

lemma interiorContraction_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y := by
  change (contractionLift φ (x * y)).snd = _
  rw [map_mul, DeRhamSuperDual.mul_snd, contractionLift_fst, contractionLift_fst]
  rfl

lemma interiorContraction_parity (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (deRhamParity K A x) = -deRhamParity K A (interiorContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap, map_zero, neg_zero]
  | ι ω =>
    rw [deRhamParity_ι, map_neg, interiorContraction_ι, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        deRhamParity_apply_self, hx, hy]
    simp only [neg_mul, mul_neg]; abel

lemma interiorContraction_comp_self (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (interiorContraction φ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [interiorContraction_algebraMap, map_zero]
  | ι ω => rw [interiorContraction_ι, interiorContraction_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy =>
    rw [interiorContraction_mul, map_add, interiorContraction_mul, interiorContraction_mul,
        hx, hy, zero_mul, mul_zero, zero_add, add_zero, interiorContraction_parity,
        neg_mul, add_neg_cancel]

lemma interiorContraction_mem_exteriorPower_zero (φ : KaehlerDifferential K A →ₗ[A] A)
    {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^0 (KaehlerDifferential K A)) :
    interiorContraction φ x = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    have h1 : (1 : DeRhamAlg K A) = algebraMap A (DeRhamAlg K A) 1 := by simp
    rw [h1, interiorContraction_algebraMap]
  · simp
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro a u _ hu; rw [map_smul, hu, smul_zero]

private lemma interiorContraction_ιMulti_mem (φ : KaehlerDifferential K A →ₗ[A] A)
    (p : ℕ) (v : Fin (p + 1) → KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ιMulti A (p + 1) v) ∈
      ⋀[A]^p (KaehlerDifferential K A) := by
  induction p with
  | zero =>
    have hv : ExteriorAlgebra.ιMulti A 1 v = ExteriorAlgebra.ι A (v 0) := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [hv, interiorContraction_ι, Algebra.algebraMap_eq_smul_one]
    have h1 : (1 : DeRhamAlg K A) ∈ ⋀[A]^0 (KaehlerDifferential K A) := by
      have : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [this]; exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
    exact Submodule.smul_mem _ (φ (v 0)) h1
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti A (k + 2) v =
        ExteriorAlgebra.ι A (v 0) * ExteriorAlgebra.ιMulti A (k + 1) (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hsucc, interiorContraction_mul, interiorContraction_ι, deRhamParity_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ (φ (v 0))
        (ExteriorAlgebra.ιMulti_range A (k + 1) (Set.mem_range_self _))
    · have h1 : -ExteriorAlgebra.ι A (v 0) ∈ ⋀[A]^1 (KaehlerDifferential K A) :=
        Submodule.neg_mem _ (by simp)
      have hmul := SetLike.GradedMul.mul_mem h1 (ih (Fin.tail v))
      rwa [show 1 + k = k + 1 by omega] at hmul

lemma interiorContraction_mem_exteriorPower (φ : KaehlerDifferential K A →ₗ[A] A)
    {p : ℕ} {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A)) :
    interiorContraction φ x ∈ ⋀[A]^p (KaehlerDifferential K A) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (p + 1)] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact interiorContraction_ιMulti_mem φ p v
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu

/-- Cartan Lie derivative `L_φ = ι_φ ∘ d + d ∘ ι_φ` on `DeRhamAlg K A`. -/
def lieDeriv (φ : KaehlerDifferential K A →ₗ[A] A) : DeRhamAlg K A →ₗ[K] DeRhamAlg K A :=
  (interiorContraction φ).restrictScalars K ∘ₗ deRhamTotalDiff K A +
    deRhamTotalDiff K A ∘ₗ (interiorContraction φ).restrictScalars K

lemma lieDeriv_apply (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    lieDeriv φ x =
      interiorContraction φ (deRhamTotalDiff K A x) +
        deRhamTotalDiff K A (interiorContraction φ x) := rfl

lemma lieDeriv_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (algebraMap A (DeRhamAlg K A) a) =
      algebraMap A (DeRhamAlg K A) (φ (KaehlerDifferential.D K A a)) := by
  rw [lieDeriv_apply, deRhamTotalDiff_algebraMap, interiorContraction_ι,
      interiorContraction_algebraMap, map_zero, add_zero]

lemma lieDeriv_ι_D (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (φ (KaehlerDifferential.D K A a))) := by
  rw [lieDeriv_apply, deRhamTotalDiff_ι_D, map_zero, zero_add, interiorContraction_ι,
      deRhamTotalDiff_algebraMap]

/-- Cartan's magic formula: `L_φ` is a degree-0 derivation of `DeRhamAlg K A`. -/
lemma lieDeriv_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    lieDeriv φ (x * y) = lieDeriv φ x * y + x * lieDeriv φ y := by
  simp only [lieDeriv_apply, deRhamTotalDiff_mul, map_add, interiorContraction_mul,
    deRhamTotalDiff_parity, interiorContraction_parity, deRhamParity_apply_self,
    neg_mul, add_mul, mul_add]
  abel

/-- Projection `Π_{φ, ω₀}` killing a 1-form `ω₀` with `φ(ω₀) = 1`:
`x ↦ x - ι(ω₀) * ι_φ(x)` on `DeRhamAlg K A`. -/
def projKer (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A) :
    DeRhamAlg K A →ₐ[A] DeRhamAlg K A :=
  ExteriorAlgebra.lift A
    ⟨{ toFun := fun ω => ExteriorAlgebra.ι A (ω - φ ω • ω₀)
       map_add' := fun u v => by simp [map_add, add_smul, sub_add_sub_comm]
       map_smul' := fun a u => by simp [map_smul, smul_sub, mul_smul] },
     fun ω => ExteriorAlgebra.ι_sq_zero _⟩

@[simp] lemma projKer_ι (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ ω : KaehlerDifferential K A) :
    projKer φ ω₀ (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι A (ω - φ ω • ω₀) := by
  simp [projKer]

/-- Universal splitting identity `x = Π(x) + ι(ω₀) * ι_φ(x)`! -/
lemma projKer_add_wedge_contraction (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω₀ : KaehlerDifferential K A) (x : DeRhamAlg K A) :
    projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, interiorContraction_algebraMap, mul_zero, add_zero]
  | ι ω =>
    rw [projKer_ι, map_sub, map_smul, interiorContraction_ι, Algebra.smul_def,
        Algebra.commutes (φ ω), sub_add_cancel]
  | add x y hx hy =>
    rw [map_add, map_add, mul_add]
    calc
      projKer φ ω₀ x + projKer φ ω₀ y +
        (ExteriorAlgebra.ι A ω₀ * interiorContraction φ x +
         ExteriorAlgebra.ι A ω₀ * interiorContraction φ y)
      _ = (projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x) +
          (projKer φ ω₀ y + ExteriorAlgebra.ι A ω₀ * interiorContraction φ y) := by abel
      _ = x + y := by rw [hx, hy]
  | mul x y hx hy =>
    have hcomm : projKer φ ω₀ x * ExteriorAlgebra.ι A ω₀ =
        ExteriorAlgebra.ι A ω₀ * deRhamParity K A x := by
      have h1 := deRhamParity_mul_ι_comm K A (deRhamParity K A (projKer φ ω₀ x)) ω₀
      rw [deRhamParity_apply_self] at h1
      have h2 : deRhamParity K A (projKer φ ω₀ x) =
          deRhamParity K A x + ExteriorAlgebra.ι A ω₀ * deRhamParity K A (interiorContraction φ x) := by
        have hx' := congrArg (deRhamParity K A) hx
        rw [map_add, map_mul, deRhamParity_ι, neg_mul] at hx'
        exact eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using hx')
      rw [h1, h2, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero]
    rw [map_mul, interiorContraction_mul, mul_add]
    calc
      projKer φ ω₀ x * projKer φ ω₀ y +
        (ExteriorAlgebra.ι A ω₀ * (interiorContraction φ x * y) +
         ExteriorAlgebra.ι A ω₀ * (deRhamParity K A x * interiorContraction φ y))
      _ = projKer φ ω₀ x * projKer φ ω₀ y +
          (projKer φ ω₀ x * ExteriorAlgebra.ι A ω₀) * interiorContraction φ y +
          ExteriorAlgebra.ι A ω₀ * interiorContraction φ x * y := by
        rw [hcomm, ← mul_assoc, ← mul_assoc]; abel
      _ = projKer φ ω₀ x * (projKer φ ω₀ y + ExteriorAlgebra.ι A ω₀ * interiorContraction φ y) +
          ExteriorAlgebra.ι A ω₀ * interiorContraction φ x * y := by
        rw [mul_add, mul_assoc]
      _ = (projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x) * y := by
        rw [hy, add_mul]
      _ = x * y := by rw [hx]

lemma interiorContraction_projKer (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω₀ : KaehlerDifferential K A) (hφ : φ ω₀ = 1) (x : DeRhamAlg K A) :
    interiorContraction φ (projKer φ ω₀ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap]
  | ι ω =>
    rw [projKer_ι, interiorContraction_ι, map_sub, map_smul, hφ, smul_eq_mul, mul_one,
        sub_self, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy => rw [map_mul, interiorContraction_mul, hx, hy, zero_mul, mul_zero, add_zero]

end InteriorContraction

/-! ## Part 4: Smooth Coordinate Basis & Affine Pole-Order Contracting Homotopy -/

section AffineHomotopy

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A]

/-- Smooth local coordinate hypothesis on an affine chart `A`: `{dh, ds_0, …, ds_{r-1}}` is a free
`A`-basis of `Ω¹_{A/K}`. -/
structure SmoothCoordData (K : Type u) [Field K] [CharZero K]
    (A : Type u) [CommRing A] [Algebra K A] (h : A) (r : ℕ) where
  s : Fin r → A
  basis : Module.Basis (Option (Fin r)) A (KaehlerDifferential K A)
  basis_none : basis none = KaehlerDifferential.D K A h
  basis_some : ∀ i, basis (some i) = KaehlerDifferential.D K A (s i)

namespace SmoothCoordData

variable {h : A} {r : ℕ} (D : SmoothCoordData K A h r)

/-- Coordinate partial derivation `∂_h : A → A` (`∂_h h = 1`, `∂_h s_i = 0`). -/
def partialH : Derivation K A A :=
  (D.basis.coord none).compDer (KaehlerDifferential.D K A)

/-- Coordinate partial derivations `∂_{s_i} : A → A` (`∂_{s_i} h = 0`, `∂_{s_i} s_j = δ_{ij}`). -/
def partialS (i : Fin r) : Derivation K A A :=
  (D.basis.coord (some i)).compDer (KaehlerDifferential.D K A)

@[simp] lemma partialH_h : D.partialH h = 1 := by
  change D.basis.coord none (KaehlerDifferential.D K A h) = 1
  rw [← D.basis_none, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_same]

@[simp] lemma partialH_s (i : Fin r) : D.partialH (D.s i) = 0 := by
  change D.basis.coord none (KaehlerDifferential.D K A (D.s i)) = 0
  rw [← D.basis_some i, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

@[simp] lemma partialS_h (i : Fin r) : D.partialS i h = 0 := by
  change D.basis.coord (some i) (KaehlerDifferential.D K A h) = 0
  rw [← D.basis_none, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

@[simp] lemma partialS_s (i j : Fin r) : D.partialS i (D.s j) = if i = j then 1 else 0 := by
  change D.basis.coord (some i) (KaehlerDifferential.D K A (D.s j)) = _
  rw [← D.basis_some j, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

lemma D_eq_sum (a : A) :
    KaehlerDifferential.D K A a =
      D.partialH a • KaehlerDifferential.D K A h +
        ∑ i : Fin r, D.partialS i a • KaehlerDifferential.D K A (D.s i) := by
  have hrep := (D.basis.sum_repr (KaehlerDifferential.D K A a)).symm
  rw [Fintype.sum_option] at hrep
  simpa [D.basis_none, D.basis_some, partialH, partialS] using hrep

/-- On `B = CubicExt h`, the lifted `K`-derivation `B → B^{Option (Fin r)}` sending
`u ↦ e_none`, `s_i ↦ e_{some i}`, and `a ∈ A ↦ (-3 u² ∂_h(a), ∂_{s_i}(a))`.
Written directly in `CubicExt h` components (`p0, p1, p2`) so all axioms reduce by `ring` in `A`. -/
def cubicDeriv : Derivation K (CubicExt h) (Option (Fin r) → CubicExt h) where
  toFun x idx :=
    match idx with
    | none =>
      { p0 := x.p1 + 3 * h * D.partialH x.p1
        p1 := 2 * x.p2 + 3 * h * D.partialH x.p2
        p2 := -(3 * D.partialH x.p0) }
    | some i =>
      { p0 := D.partialS i x.p0
        p1 := D.partialS i x.p1
        p2 := D.partialS i x.p2 }
  map_add' x y := by
    funext idx
    cases idx with
    | none => apply CubicExt.ext <;> simp [map_add] <;> ring
    | some i => apply CubicExt.ext <;> simp [map_add]
  map_smul' k x := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        simp only [Pi.smul_apply, RingHom.id_apply, CubicExt.smulK_p0, CubicExt.smulK_p1,
          CubicExt.smulK_p2, D.partialH.map_smul, smul_add, smul_neg, mul_smul_comm]
    | some i =>
      apply CubicExt.ext <;>
        simp only [Pi.smul_apply, RingHom.id_apply, CubicExt.smulK_p0, CubicExt.smulK_p1,
          CubicExt.smulK_p2, (D.partialS i).map_smul]
  map_one_eq_zero' := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        change _ = (0 : A) <;>
        simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2, Derivation.map_one_eq_zero]
    | some i =>
      apply CubicExt.ext <;>
        change _ = (0 : A) <;>
        simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2, Derivation.map_one_eq_zero]
  leibniz' x y := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          map_sub, map_add, Derivation.leibniz, D.partialH_h] <;>
        ring
    | some i =>
      apply CubicExt.ext <;>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          map_sub, map_add, Derivation.leibniz, D.partialS_h] <;>
        ring

lemma cubicDeriv_uElem :
    D.cubicDeriv (CubicExt.uElem (h := h)) = Pi.single none 1 := by
  funext idx
  cases idx with
  | none =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.uElem, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2,
        Derivation.map_one_eq_zero]
  | some i =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.uElem, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2,
        Derivation.map_one_eq_zero]

lemma cubicDeriv_ofBase_s (i : Fin r) :
    D.cubicDeriv (CubicExt.ofBase (K := K) (h := h) (D.s i)) = Pi.single (some i) 1 := by
  funext idx
  cases idx with
  | none =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.ofBase, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  | some j =>
    by_cases hji : j = i
    · subst hji
      apply CubicExt.ext <;>
        simp [cubicDeriv, CubicExt.ofBase, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
    · apply CubicExt.ext <;>
        simp [cubicDeriv, CubicExt.ofBase, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2, hji]

omit [CharZero K] in
/-- In `Ω¹_{CubicExt h / K}`, `d(h) = -3 u² du`. -/
lemma D_ofBase_h :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) =
      -((3 : CubicExt h) * CubicExt.uElem ^ 2) •
        KaehlerDifferential.D K (CubicExt h) CubicExt.uElem := by
  have h0 : KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem ^ 3 + CubicExt.ofBase (K := K) (h := h) h) = 0 := by
    rw [show CubicExt.uElem ^ 3 + CubicExt.ofBase (K := K) (h := h) h = 0 from CubicExt.uElem_cube_add_h,
        map_zero]
  rw [map_add, Derivation.leibniz_pow] at h0
  simp only [show (3 : ℕ) - 1 = 2 by rfl] at h0
  rw [← Nat.cast_smul_eq_nsmul (CubicExt h) 3, Nat.cast_ofNat, smul_smul] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h0

/-- Free `CubicExt h`-basis `{du, ds_0, …, ds_{r-1}}` of `Ω¹_{CubicExt h / K}`! -/
def cubicBasis :
    Module.Basis (Option (Fin r)) (CubicExt h) (KaehlerDifferential K (CubicExt h)) := by
  let fwd : KaehlerDifferential K (CubicExt h) →ₗ[CubicExt h] (Option (Fin r) → CubicExt h) :=
    D.cubicDeriv.liftKaehlerDifferential
  let bwd : (Option (Fin r) → CubicExt h) →ₗ[CubicExt h] KaehlerDifferential K (CubicExt h) :=
    { toFun := fun f =>
        f none • KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
          ∑ i : Fin r, f (some i) • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun b f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          smul_smul] }
  have hright : ∀ f, fwd (bwd f) = f := fun f => by
    funext idx
    simp only [bwd, fwd, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum,
      Derivation.liftKaehlerDifferential_comp_D, D.cubicDeriv_uElem, D.cubicDeriv_ofBase_s]
    cases idx with
    | none =>
      simp
    | some j =>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Finset.sum_apply,
        Option.some.injEq, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · simp
  have hleft : ∀ ω, bwd (fwd ω) = ω := fun ω => by
    have hmem : ω ∈ Submodule.span (CubicExt h) (Set.range (KaehlerDifferential.D K (CubicExt h))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, rfl⟩
      have hDofBase : ∀ a : A,
          KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) a) =
            (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH a)) •
              KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
            ∑ i : Fin r, CubicExt.ofBase (K := K) (D.partialS i a) •
              KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)) := fun a => by
        have hkaeh := congrArg (kaehlerMap (CubicExt.ofBase (K := K) (h := h))) (D.D_eq_sum a)
        rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at hkaeh
        simp_rw [kaehlerMap_smul, kaehlerMap_D] at hkaeh
        rw [hkaeh, D_ofBase_h (K := K) (h := h), smul_smul]
        congr 2
        ring
      have hDx : KaehlerDifferential.D K (CubicExt h) x =
          bwd (D.cubicDeriv x) := by
        conv_lhs => rw [CubicExt.mk_eq_decomp x]
        rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow]
        simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← Nat.cast_smul_eq_nsmul (CubicExt h) 2,
          Nat.cast_ofNat]
        change KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p0) +
          (CubicExt.ofBase (K := K) x.p1 • KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
            CubicExt.uElem • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p1)) +
          (CubicExt.ofBase (K := K) x.p2 • ((2 : CubicExt h) • CubicExt.uElem •
              KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) +
            CubicExt.uElem ^ 2 • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p2)) = _
        rw [hDofBase x.p0, hDofBase x.p1, hDofBase x.p2]
        have hu_coeff :
            -(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p0) +
            CubicExt.ofBase (K := K) x.p1 +
            CubicExt.uElem * (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p1)) +
            CubicExt.ofBase (K := K) x.p2 * (2 * CubicExt.uElem) +
            CubicExt.uElem ^ 2 * (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p2)) =
            D.cubicDeriv x none := by
          apply CubicExt.ext <;>
            simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
              CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
              CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
              CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
              CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2] <;> ring
        have hs_coeff : ∀ i : Fin r,
            CubicExt.ofBase (K := K) (D.partialS i x.p0) +
            CubicExt.uElem * CubicExt.ofBase (K := K) (D.partialS i x.p1) +
            CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialS i x.p2) =
            D.cubicDeriv x (some i) := fun i => by
          apply CubicExt.ext <;>
            simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
              CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
              CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
        simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, smul_add, Finset.smul_sum, smul_smul]
        rw [← hu_coeff]
        simp_rw [← hs_coeff, add_smul, Finset.sum_add_distrib]
        abel
      dsimp only [fwd]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact hDx.symm
    · simp
    · intro u v _ _ hu hv; rw [map_add, map_add, hu, hv]
    · intro b u _ hu; rw [map_smul, map_smul, hu]
  exact Module.Basis.ofEquivFun
    (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft))

lemma cubicBasis_repr_apply (ω : KaehlerDifferential K (CubicExt h)) (idx : Option (Fin r)) :
    D.cubicBasis.repr ω idx = D.cubicDeriv.liftKaehlerDifferential ω idx := by
  simp [cubicBasis]

@[simp] lemma cubicBasis_none :
    D.cubicBasis none = KaehlerDifferential.D K (CubicExt h) CubicExt.uElem := by
  apply D.cubicBasis.repr.injective
  apply Finsupp.ext; intro idx
  rw [D.cubicBasis.repr_self, D.cubicBasis_repr_apply, Derivation.liftKaehlerDifferential_comp_D,
      D.cubicDeriv_uElem, Pi.single_apply, Finsupp.single_apply]
  by_cases h : none = idx
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] lemma cubicBasis_some (i : Fin r) :
    D.cubicBasis (some i) = KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)) := by
  apply D.cubicBasis.repr.injective
  apply Finsupp.ext; intro idx
  rw [D.cubicBasis.repr_self, D.cubicBasis_repr_apply, Derivation.liftKaehlerDifferential_comp_D,
      D.cubicDeriv_ofBase_s, Pi.single_apply, Finsupp.single_apply]
  by_cases h : some i = idx
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Dual `CubicExt h`-linear functional `φ_u : Ω¹_{B/K} →ₗ[B] B` with `φ_u(du) = 1`, `φ_u(ds_i) = 0`. -/
def coordU : KaehlerDifferential K (CubicExt h) →ₗ[CubicExt h] CubicExt h :=
  D.cubicBasis.coord none

@[simp] lemma coordU_du :
    D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) = 1 := by
  rw [coordU, ← D.cubicBasis_none, D.cubicBasis.coord_apply, D.cubicBasis.repr_self,
      Finsupp.single_eq_same]

@[simp] lemma coordU_ds (i : Fin r) :
    D.coordU (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) = 0 := by
  rw [coordU, ← D.cubicBasis_some i, D.cubicBasis.coord_apply, D.cubicBasis.repr_self,
      Finsupp.single_eq_of_ne (by simp)]

lemma coordU_D_ofBase (a : A) :
    D.coordU (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) a)) =
      -(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH a) := by
  rw [coordU, D.cubicBasis.coord_apply, D.cubicBasis_repr_apply,
      Derivation.liftKaehlerDifferential_comp_D]
  apply CubicExt.ext <;>
    simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
      CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
      CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2]

/-- Pushforward of `SmoothCoordData` along any localization `f : A →ₐ[K] A'` (`IsLocalization M A'`). -/
def localize {A' : Type u} [CommRing A'] [Algebra K A']
    (M : Submonoid A) (f : A →ₐ[K] A')
    (hL : @IsLocalization A _ M A' _ f.toRingHom.toAlgebra) :
    SmoothCoordData K A' (f h) r := by
  letI : Algebra A A' := f.toRingHom.toAlgebra
  haveI : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  haveI : IsLocalization M A' := hL
  haveI : Algebra.FormallyEtale A A' := Algebra.FormallyEtale.of_isLocalization (Rₘ := A') M
  let e : A' ⊗[A] KaehlerDifferential K A ≃ₗ[A'] KaehlerDifferential K A' :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A A'
  let b' : Module.Basis (Option (Fin r)) A' (KaehlerDifferential K A') :=
    (D.basis.baseChange A').map e
  refine {
    s := fun i => f (D.s i)
    basis := b'
    basis_none := by
      simp only [b', Module.Basis.map_apply, Module.Basis.baseChange_apply, D.basis_none, e,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl
    basis_some := fun i => by
      simp only [b', Module.Basis.map_apply, Module.Basis.baseChange_apply, D.basis_some, e,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl }

end SmoothCoordData

/-! ### Part 4b: Affine Pole-Order Contracting Homotopy, `Gr_m` Acyclicity & Local `Tr_π` -/

section PoleOrderHomotopy

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
lemma zeta_cube {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  calc
    ζ ^ 3 = (ζ - 1) * (ζ ^ 2 + ζ + 1) + 1 := by ring
    _ = 1 := by rw [hζ]; ring

lemma zeta_ne_one {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 := by
  intro h; subst h
  have h3 : (3 : K) = 0 := by linear_combination hζ
  norm_num at h3

lemma one_sub_three_mul_ne_zero (m : ℕ) : (1 - 3 * (m : K)) ≠ 0 := by
  intro h
  have hZ : ((1 - 3 * (m : ℤ) : ℤ) : K) = 0 := by push_cast; exact h
  have h0 : (1 - 3 * (m : ℤ) : ℤ) = 0 := Int.cast_eq_zero.mp hZ
  omega

/-- Generic induction principle on `⋀[R]^p M` for any finite `Module.Basis ι R M`:
a submodule containing all basis wedges `ιMulti R p (b ∘ idx)` contains all of `⋀[R]^p M`. -/
lemma exteriorPower_basis_induction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : R) x, P x → P (c • x))
    (hbasis : ∀ idx : Fin p → ι, P (ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree R p] at hx
  refine Submodule.span_induction ?_ h0 (fun u v _ _ hu hv => hadd u v hu hv)
    (fun c u _ hu => hsmul c u hu) hx
  rintro _ ⟨v, rfl⟩
  -- Induct on the number `k` of remaining non-basis slots (`0, …, k - 1`)!
  suffices hstep : ∀ (k : ℕ) (hk : k ≤ p) (w : Fin p → M),
      (∀ j : Fin p, k ≤ j.1 → ∃ i : ι, w j = b i) → P (ExteriorAlgebra.ιMulti R p w) by
    exact hstep p le_rfl v (fun j hj => absurd hj (not_le_of_gt j.2))
  intro k
  induction k with
  | zero =>
    intro _ w hw
    have hidx : ∃ idx : Fin p → ι, w = b ∘ idx := by
      refine ⟨fun j => (hw j (Nat.zero_le _)).choose, ?_⟩
      funext j; exact (hw j (Nat.zero_le _)).choose_spec
    obtain ⟨idx, rfl⟩ := hidx
    exact hbasis idx
  | succ k ih =>
    intro hk w hw
    let j0 : Fin p := ⟨k, hk⟩
    have hsum : w j0 = ∑ i : ι, b.repr (w j0) i • b i := (b.sum_repr (w j0)).symm
    have hw_eq : w = Function.update w j0 (∑ i : ι, b.repr (w j0) i • b i) := by
      funext j; by_cases hj : j = j0
      · subst hj; rw [Function.update_self]; exact hsum
      · rw [Function.update_of_ne hj]
    rw [hw_eq, AlternatingMap.map_update_sum]
    have hPsum : ∀ (s : Finset ι) (f : ι → ExteriorAlgebra R M),
        (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        exact hadd _ _ (hf a (Finset.mem_insert_self _ _))
          (ihs fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hPsum Finset.univ _ fun i _ => ?_
    rw [AlternatingMap.map_update_smul]
    refine hsmul _ _ (ih (Nat.le_of_succ_le hk) (Function.update w j0 (b i)) ?_)
    intro j hj
    by_cases hjk : j.1 = k
    · have hj0 : j = j0 := Fin.ext hjk
      subst hj0; exact ⟨i, by simp⟩
    · have hjgt : k + 1 ≤ j.1 := by omega
      have hjne : j ≠ j0 := fun h => hjk (congrArg Fin.val h)
      simpa [hjne] using hw j hjgt

/-- Additive-group version of `exteriorPower_basis_induction`: any additive predicate `P` holding
on all scalar-multiples `c • ιMulti R p (b ∘ idx)` holds on all of `⋀[R]^p M`. -/
lemma exteriorPower_basis_add_induction {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (c : R) (idx : Fin p → ι), P (c • ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x := by
  have hQ : ∀ c : R, P (c • x) :=
    exteriorPower_basis_induction b p (fun y => ∀ c : R, P (c • y))
      (fun c => by rw [smul_zero]; exact h0)
      (fun y₁ y₂ hy₁ hy₂ c => by rw [smul_add]; exact hadd _ _ (hy₁ c) (hy₂ c))
      (fun d y hy c => by rw [smul_smul]; exact hy (c * d))
      (fun idx c => hgen c idx) hx
  simpa [one_smul] using hQ 1

variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

/-- Deck automorphism `ω_ζ` on `DeRhamAlg K (CubicExt h)`. -/
def deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    DeRhamAlg K (CubicExt h) →ₐ[K] DeRhamAlg K (CubicExt h) :=
  deRhamAlgMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom

/-- Deck chain automorphism `ω_ζ` on `deRhamComplex K (CubicExt h)`. -/
def deckDeRhamChain (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap (deRhamComplex K (CubicExt h)) (deRhamComplex K (CubicExt h)) :=
  deRhamComplexMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom

omit [CharZero K] in
lemma deckDeRhamAlg_cube (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg (h := h) ζ hζ (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x := by
  have h3 := CubicExt.deckAut_comp_deckAut_comp_deckAut (K := K) (h := h) ζ (zeta_cube hζ)
  have hcomp : (deckDeRhamAlg (h := h) ζ hζ).comp
      ((deckDeRhamAlg (h := h) ζ hζ).comp (deckDeRhamAlg (h := h) ζ hζ)) = AlgHom.id K _ := by
    simp only [deckDeRhamAlg, ← deRhamAlgMap_comp, h3, deRhamAlgMap_id]
  exact AlgHom.congr_fun hcomp x

omit [CharZero K] in
lemma deckDeRhamChain_cube (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (deckDeRhamChain (h := h) ζ hζ).comp
        ((deckDeRhamChain (h := h) ζ hζ).comp (deckDeRhamChain (h := h) ζ hζ)) =
      KChainMap.id (deRhamComplex K (CubicExt h)) := by
  rw [deckDeRhamChain, ← deRhamComplexMap_comp, ← deRhamComplexMap_comp,
      CubicExt.deckAut_comp_deckAut_comp_deckAut, deRhamComplexMap_id]

omit [CharZero K] in
lemma deckDeRhamAlg_smul (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (b • x) =
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b • deckDeRhamAlg ζ hζ x := by
  rw [Algebra.smul_def, map_mul, deckDeRhamAlg, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom,
      ← Algebra.smul_def]

omit [CharZero K] in
lemma deckDeRhamAlg_parity (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deRhamParity K (CubicExt h) x) =
      deRhamParity K (CubicExt h) (deckDeRhamAlg ζ hζ x) :=
  deRhamAlgMap_parity (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom x

omit [CharZero K] in
lemma deckDeRhamAlg_du (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    deckDeRhamAlg (h := h) ζ hζ
        (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) =
      ζ • ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) := by
  rw [deckDeRhamAlg, deRhamAlgMap_ι, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
      Derivation.map_smul, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul]

omit [CharZero K] in
lemma deckDeRhamAlg_D_ofBase (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : A) :
    deckDeRhamAlg (h := h) ζ hζ
        (ExteriorAlgebra.ι (CubicExt h)
          (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a))) =
      ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a)) := by
  rw [deckDeRhamAlg, deRhamAlgMap_ι, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_ofBase]

/-- `K`-linear eigenspace projector `e_μ = (1/3)(1 + μ² σ + μ σ²)` on `DeRhamAlg K (CubicExt h)`. -/
def deckProjAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) :
    DeRhamAlg K (CubicExt h) →ₗ[K] DeRhamAlg K (CubicExt h) where
  toFun x := (3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x))
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' k x := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_comm k]

omit [CharZero K] in
lemma deckProjAlg_smul_ofBase (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) (a : A)
    (z : DeRhamAlg K (CubicExt h)) :
    deckProjAlg ζ hζ μ (CubicExt.ofBase (K := K) (h := h) a • z) =
      CubicExt.ofBase (K := K) (h := h) a • deckProjAlg ζ hζ μ z := by
  dsimp only [deckProjAlg, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [deckDeRhamAlg_smul, CubicExt.deckAut_ofBase]
  rw [smul_comm (μ ^ 2) (CubicExt.ofBase (K := K) (h := h) a),
      smul_comm μ (CubicExt.ofBase (K := K) (h := h) a),
      ← smul_add, ← smul_add, smul_comm (3 : K)⁻¹ (CubicExt.ofBase (K := K) (h := h) a)]

lemma deckProjAlg_of_eq (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    {x : DeRhamAlg K (CubicExt h)} (hx : deckDeRhamAlg ζ hζ x = μ • x) :
    deckProjAlg ζ hζ μ x = x := by
  have hx2 : deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x) = μ ^ 2 • x := by
    rw [hx, map_smul, hx, smul_smul, sq]
  change (3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x
  rw [hx2, hx, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring,
      show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul]
  rw [← one_smul K x, ← add_smul, ← add_smul, smul_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  rw [show (3 : K)⁻¹ * (1 + 1 + 1) = 1 by field_simp [h3]; ring, one_smul]

omit [CharZero K] in
lemma deckProjAlg_eigen (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deckProjAlg ζ hζ μ x) = μ • deckProjAlg ζ hζ μ x := by
  change deckDeRhamAlg ζ hζ ((3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x))) =
    μ • ((3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
      μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)))
  simp only [map_smul, map_add, deckDeRhamAlg_cube, smul_add, smul_smul]
  rw [show μ * (3 : K)⁻¹ = (3 : K)⁻¹ * μ by ring,
      show μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ by
        have : μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ * μ ^ 3 := by ring
        rw [this, hμ3, mul_one],
      show μ * ((3 : K)⁻¹ * μ) = (3 : K)⁻¹ * μ ^ 2 by ring]
  abel

/-- On `b : CubicExt h`, the `ζ`-projector extracts `⟨0, b.p1, 0⟩`. -/
lemma deckProj_coeff_zeta (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, b.p1, 0⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + ζ ^ 2 • b.p0 + ζ • b.p0 = (1 + ζ ^ 2 + ζ : K) • b.p0 by
          simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 + ζ : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + (ζ ^ 2 * ζ) • b.p1 + (ζ * (ζ * ζ)) • b.p1 =
          (1 + ζ ^ 2 * ζ + ζ * (ζ * ζ) : K) • b.p1 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + ζ ^ 2 * ζ + ζ * (ζ * ζ)) = 1 by
          have : 1 + ζ ^ 2 * ζ + ζ * (ζ * ζ) = 1 + ζ ^ 3 + ζ ^ 3 := by ring
          rw [this, hζ3]; field_simp [h3]; ring,
        one_smul]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + (ζ ^ 2 * ζ ^ 2) • b.p2 + (ζ * (ζ ^ 2 * ζ ^ 2)) • b.p2 =
          (1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) : K) • b.p2 by simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) : K) = 0 by
          have : 1 + ζ ^ 2 * ζ ^ 2 + ζ * (ζ ^ 2 * ζ ^ 2) =
            1 + ζ ^ 3 * ζ + ζ ^ 3 * ζ ^ 2 := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]

/-- On `b : CubicExt h`, the `1`-projector extracts `⟨b.p0, 0, 0⟩`. -/
lemma deckProj_coeff_one (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨b.p0, 0, 0⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + b.p0 + b.p0 = (1 + 1 + 1 : K) • b.p0 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + 1 + 1) = 1 by field_simp [h3]; ring, one_smul]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + ζ • b.p1 + (ζ * ζ) • b.p1 = (1 + ζ + ζ * ζ : K) • b.p1 by
          simp only [add_smul, one_smul],
        show (1 + ζ + ζ * ζ : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + ζ ^ 2 • b.p2 + (ζ ^ 2 * ζ ^ 2) • b.p2 =
          (1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 : K) • b.p2 by simp only [add_smul, one_smul],
        show (1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 : K) = 0 by
          have : 1 + ζ ^ 2 + ζ ^ 2 * ζ ^ 2 = 1 + ζ ^ 2 + ζ ^ 3 * ζ := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]

/-- On `b : CubicExt h`, the `ζ²`-projector extracts `⟨0, 0, b.p2⟩`. -/
lemma deckProj_coeff_zetaSq (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, 0, b.p2⟩ := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hζ3 := zeta_cube hζ
  apply CubicExt.ext
  · simp only [CubicExt.smulK_p0, CubicExt.add_p0, CubicExt.deckAut_p0]
    rw [show b.p0 + ζ • b.p0 + ζ ^ 2 • b.p0 = (1 + ζ + ζ ^ 2 : K) • b.p0 by
          simp only [add_smul, one_smul],
        show (1 + ζ + ζ ^ 2 : K) = 0 by linear_combination hζ, zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p1, CubicExt.add_p1, CubicExt.deckAut_p1, smul_smul]
    rw [show b.p1 + (ζ * ζ) • b.p1 + (ζ ^ 2 * (ζ * ζ)) • b.p1 =
          (1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) : K) • b.p1 by simp only [add_smul, one_smul],
        show (1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) : K) = 0 by
          have : 1 + ζ * ζ + ζ ^ 2 * (ζ * ζ) = 1 + ζ ^ 2 + ζ ^ 3 * ζ := by ring
          rw [this, hζ3]; linear_combination hζ,
        zero_smul, smul_zero]
  · simp only [CubicExt.smulK_p2, CubicExt.add_p2, CubicExt.deckAut_p2, smul_smul]
    rw [show b.p2 + (ζ * ζ ^ 2) • b.p2 + (ζ ^ 2 * (ζ ^ 2 * ζ ^ 2)) • b.p2 =
          (1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) : K) • b.p2 by simp only [add_smul, one_smul],
        smul_smul, show (3 : K)⁻¹ * (1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2)) = 1 by
          have : 1 + ζ * ζ ^ 2 + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) = 1 + ζ ^ 3 + (ζ ^ 3) ^ 2 := by ring
          rw [this, hζ3]; field_simp [h3]; ring,
        one_smul]

lemma deckProjAlg_smul_of_fix (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (b : CubicExt h) {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨0, b.p1, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w := by
  constructor
  · change (3 : K)⁻¹ • (b • w + ζ ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw]
    rw [← smul_assoc, ← smul_assoc, ← add_smul, ← add_smul, ← smul_assoc,
        deckProj_coeff_zeta ζ hζ b]
  · change (3 : K)⁻¹ • (b • w + (1 : K) ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      (1 : K) • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, one_pow, one_smul]
    rw [← add_smul, ← add_smul, ← smul_assoc, deckProj_coeff_one ζ hζ b]

lemma deckProjAlg_smul_of_zeta (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (b : CubicExt h) {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = ζ • w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨0, 0, b.p2⟩ : CubicExt h) • w := by
  have hζ3 := zeta_cube hζ
  constructor
  · change (3 : K)⁻¹ • (b • w + ζ ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, map_smul, smul_comm (CubicExt.deckAut _ _ _)]
    rw [smul_smul, show ζ ^ 2 * ζ = 1 by rw [← pow_succ, hζ3], one_smul]
    rw [smul_smul, smul_smul, show ζ * ζ * ζ = 1 by rw [← pow_two, ← pow_succ, hζ3], one_smul]
    rw [← add_smul, ← add_smul, ← smul_assoc, deckProj_coeff_one ζ hζ b]
  · change (3 : K)⁻¹ • (b • w + (1 : K) ^ 2 • deckDeRhamAlg ζ hζ (b • w) +
      (1 : K) • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (b • w))) = _
    simp only [deckDeRhamAlg_smul, hw, map_smul, one_pow, one_smul,
      smul_comm (CubicExt.deckAut _ _ _)]
    rw [smul_smul, ← sq, ← smul_assoc, ← smul_assoc, ← add_smul, ← add_smul, ← smul_assoc,
        deckProj_coeff_zetaSq ζ hζ b]

omit [CharZero K] in
lemma deRhamAlgMap_ιMulti {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (p : ℕ) (v : Fin p → KaehlerDifferential K R) :
    deRhamAlgMap f (ExteriorAlgebra.ιMulti R p v) =
      ExteriorAlgebra.ιMulti S p (fun k => kaehlerMap f (v k)) := by
  induction p with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_apply]
  | succ k ih =>
    have h1 : ExteriorAlgebra.ιMulti R (k + 1) v =
        ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R k (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    have h2 : ExteriorAlgebra.ιMulti S (k + 1) (fun j => kaehlerMap f (v j)) =
        ExteriorAlgebra.ι S (kaehlerMap f (v 0)) *
          ExteriorAlgebra.ιMulti S k (fun j => kaehlerMap f (Fin.tail v j)) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [h1, h2, map_mul, deRhamAlgMap_ι, ih (Fin.tail v)]

section SmoothLocalAnalysis

variable {r : ℕ} (D : SmoothCoordData K A h r)

lemma coordU_kaehlerMap_deckAut (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : KaehlerDifferential K (CubicExt h)) :
    D.coordU (kaehlerMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom α) =
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) (D.coordU α) := by
  have hrep := (D.cubicBasis.sum_repr α).symm
  rw [hrep, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [kaehlerMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom]
  cases idx with
  | none =>
    rw [D.cubicBasis_none, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
        Derivation.map_smul, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul,
        D.coordU_du, map_one, mul_one, mul_smul_comm, mul_one]
  | some i =>
    rw [D.cubicBasis_some i, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_ofBase,
        D.coordU_ds i, map_zero, mul_zero, smul_zero]

lemma interiorContraction_deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : DeRhamAlg K (CubicExt h)) :
    interiorContraction D.coordU (deckDeRhamAlg ζ hζ x) =
      ζ • deckDeRhamAlg ζ hζ (interiorContraction D.coordU x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deckDeRhamAlg, deRhamAlgMap_algebraMap, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero, smul_zero]
  | ι ω =>
    rw [deckDeRhamAlg, deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
        coordU_kaehlerMap_deckAut D ζ hζ ω, ← algebraMap_smul (CubicExt h) ζ,
        Algebra.smul_def, map_mul, ← Algebra.smul_def, algebraMap_smul,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom]
    exact algebraMap_smul (CubicExt h) ζ _
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        hx, hy, ← deckDeRhamAlg_parity, smul_mul_assoc, mul_smul_comm, smul_add]

lemma projKer_deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
        (deckDeRhamAlg ζ hζ x) =
      deckDeRhamAlg ζ hζ
        (projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deckDeRhamAlg, deRhamAlgMap_algebraMap, AlgHom.commutes, AlgHom.commutes,
        deRhamAlgMap_algebraMap]
  | ι ω =>
    rw [deckDeRhamAlg, deRhamAlgMap_ι, projKer_ι, projKer_ι, map_sub, map_smul,
        deRhamAlgMap_ι, map_sub, kaehlerMap_smul, coordU_kaehlerMap_deckAut D ζ hζ ω,
        kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
        Derivation.map_smul, map_sub, map_smul]
    congr 1
    rw [← algebraMap_smul (CubicExt h) ζ ((CubicExt.deckAut ζ (zeta_cube hζ)) (D.coordU ω)),
        ← algebraMap_smul (CubicExt h) ζ (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem),
        LinearMap.map_smul, smul_smul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

lemma lieDeriv_ιMulti_cubicBasis {p : ℕ} (idx : Fin p → Option (Fin r)) :
    lieDeriv D.coordU (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) = 0 := by
  induction p with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti (CubicExt h) 0 (D.cubicBasis ∘ idx) =
        algebraMap (CubicExt h) (DeRhamAlg K (CubicExt h)) 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, lieDeriv_algebraMap, Derivation.map_one_eq_zero, map_zero, map_zero]
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hsucc, lieDeriv_mul, ih (Fin.tail idx), mul_zero, add_zero]
    have h0 : lieDeriv D.coordU (ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0))) = 0 := by
      cases hidx : idx 0 with
      | none =>
        rw [D.cubicBasis_none, lieDeriv_ι_D, D.coordU_du, Derivation.map_one_eq_zero, map_zero]
      | some i =>
        rw [D.cubicBasis_some i, lieDeriv_ι_D, D.coordU_ds i, map_zero, map_zero]
    rw [h0, zero_mul]

lemma deckDeRhamAlg_ιMulti_cubicBasis (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {p : ℕ} (idx : Fin p → Option (Fin r)) :
    (∀ k, idx k ≠ none) →
      deckDeRhamAlg ζ hζ (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) ∧
      projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
          (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) := by
  induction p with
  | zero =>
    intro _
    have h1 : ExteriorAlgebra.ιMulti (CubicExt h) 0 (D.cubicBasis ∘ idx) = 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, map_one, map_one]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hne
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    obtain ⟨ih1, ih2⟩ := ih (Fin.tail idx) (fun j => hne j.succ)
    obtain ⟨i, hi⟩ : ∃ i, idx 0 = some i := Option.ne_none_iff_exists'.mp (hne 0)
    rw [hsucc, hi, D.cubicBasis_some i, map_mul, map_mul, ih1, ih2,
        deckDeRhamAlg_D_ofBase ζ hζ (D.s i), projKer_ι, D.coordU_ds i, zero_smul, sub_zero]
    exact ⟨rfl, rfl⟩

lemma deckDeRhamAlg_ιMulti_cubicBasis_one_none (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {p : ℕ} (idx : Fin p → Option (Fin r)) (k0 : Fin p) (hk0 : idx k0 = none)
    (huniq : ∀ k, idx k = none → k = k0) :
    deckDeRhamAlg ζ hζ (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
      ζ • ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) ∧
    projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
        (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) = 0 ∧
    ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) *
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) = 0 := by
  induction p with
  | zero => exact Fin.elim0 k0
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    cases k0 using Fin.cases with
    | zero =>
      -- `k0 = 0`: `idx 0 = none`, tail has no `none`
      have hne_tail : ∀ j : Fin k, Fin.tail idx j ≠ none := fun j hj =>
        Fin.succ_ne_zero j (huniq j.succ hj)
      obtain ⟨ht1, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ (Fin.tail idx) hne_tail
      rw [hsucc, hk0, D.cubicBasis_none]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, deckDeRhamAlg_du ζ hζ, ht1, smul_mul_assoc]
      · rw [map_mul, projKer_ι, D.coordU_du, one_smul, sub_self, map_zero, zero_mul]
      · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    | succ j0 =>
      -- `k0 = j0.succ`: `idx 0 = some i`, tail has unique `none` at `j0`
      have h0ne : idx 0 ≠ none := fun h => (Fin.succ_ne_zero j0).symm (huniq 0 h)
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h0ne
      have htail_uniq : ∀ j : Fin k, Fin.tail idx j = none → j = j0 := fun j hj =>
        Fin.succ_injective _ (huniq j.succ hj)
      obtain ⟨ht1, ht2, ht3⟩ := ih (Fin.tail idx) j0 hk0 htail_uniq
      rw [hsucc, hi, D.cubicBasis_some i]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, deckDeRhamAlg_D_ofBase ζ hζ (D.s i), ht1, mul_smul_comm]
      · rw [map_mul, ht2, mul_zero]
      · rw [← mul_assoc]
        have hanti :
            ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) *
              ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) =
            -(ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) *
              ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) := by
          have h1 := deRhamParity_mul_ι_comm K (CubicExt h)
            (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem))
            (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)))
          rw [deRhamParity_ι, neg_mul] at h1
          exact neg_eq_iff_eq_neg.mp h1
        rw [hanti, neg_mul, mul_assoc, ht3, mul_zero, neg_zero]

/-- **Master Lemma A:** For every `y ∈ ⋀[B]^p Ω¹_{B/K}` in the `ζ`-eigenspace,
`u • L_u(y) - Π_s(y)` is divisible by `h` in `⋀[B]^p Ω¹_{B/K}`! -/
lemma u_mul_lieDeriv_sub_projKer_mem_h (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) {y : DeRhamAlg K (CubicExt h)}
    (hy : y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)))
    (heig : deckDeRhamAlg ζ hζ y = ζ • y) :
    ∃ z : DeRhamAlg K (CubicExt h),
      z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
      CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • z := by
  let B := CubicExt h
  let du := KaehlerDifferential.D K B CubicExt.uElem
  -- Helper scalar identities for `u * L_u(b)` in `B`:
  have hL_scalar : ∀ b : B,
      lieDeriv D.coordU (algebraMap B (DeRhamAlg K B) b) =
        algebraMap B (DeRhamAlg K B) (D.cubicDeriv b none) := fun b => by
    rw [lieDeriv_algebraMap, SmoothCoordData.coordU, D.cubicBasis.coord_apply, D.cubicBasis_repr_apply,
        Derivation.liftKaehlerDifferential_comp_D]
  have huL_p1 : ∀ a : A,
      CubicExt.uElem * D.cubicDeriv (⟨0, a, 0⟩ : B) none - (⟨0, a, 0⟩ : B) =
        CubicExt.ofBase (K := K) (h := h) h * ⟨0, 3 * D.partialH a, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [SmoothCoordData.cubicDeriv, CubicExt.uElem, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
        CubicExt.sub_p0, CubicExt.sub_p1, CubicExt.sub_p2]
    ring
  have huL_p0 : ∀ a : A,
      CubicExt.uElem * D.cubicDeriv (⟨a, 0, 0⟩ : B) none =
        CubicExt.ofBase (K := K) (h := h) h * ⟨3 * D.partialH a, 0, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [SmoothCoordData.cubicDeriv, CubicExt.uElem, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
      ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) ∧
        CubicExt.uElem (h := h) • lieDeriv D.coordU (deckProjAlg ζ hζ ζ x) -
          projKer D.coordU du (deckProjAlg ζ hζ ζ x) =
        CubicExt.ofBase (K := K) (h := h) h • z by
    obtain ⟨z, hz, heq⟩ := hgen y hy
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) heig] at heq
    exact ⟨z, hz, heq⟩
  intro x hx
  refine exteriorPower_basis_add_induction D.cubicBasis p
    (fun t => ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) ∧
      CubicExt.uElem (h := h) • lieDeriv D.coordU (deckProjAlg ζ hζ ζ t) -
        projKer D.coordU du (deckProjAlg ζ hζ ζ t) =
      CubicExt.ofBase (K := K) (h := h) h • z)
    ⟨0, Submodule.zero_mem _, by simp⟩
    (fun t₁ t₂ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
      ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by
        simp only [map_add, smul_add]
        rw [← heq₁, ← heq₂]; abel⟩)
    (fun b idx => ?_) hx
  let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
  have hw_mem : w ∈ ⋀[B]^p (KaehlerDifferential K B) :=
    ExteriorAlgebra.ιMulti_range B p (Set.mem_range_self _)
  have hLw : lieDeriv D.coordU w = 0 := lieDeriv_ιMulti_cubicBasis D idx
  have hL_bw : ∀ c : B, lieDeriv D.coordU (c • w) = D.cubicDeriv c none • w := fun c => by
    rw [Algebra.smul_def, lieDeriv_mul, hLw, mul_zero, add_zero, hL_scalar, ← Algebra.smul_def]
  -- Split into 3 cases on how many indices equal `none` (`du`): 0, 1, or ≥ 2!
  by_cases h0 : ∀ k : Fin p, idx k ≠ none
  · -- Case 0: no `du` factor
    obtain ⟨hσw, hPiw⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
    have hez := (deckProjAlg_smul_of_fix ζ hζ b hσw).1
    refine ⟨(⟨0, 3 * D.partialH b.p1, 0⟩ : B) • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
    rw [hez, hL_bw, map_smul, hPiw, smul_smul, ← sub_smul, huL_p1 b.p1, mul_smul]
  · push Not at h0
    obtain ⟨k0, hk0⟩ := h0
    by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
    · -- Case 1: unique `du` factor at `k0`
      obtain ⟨hσw, hPiw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
      have hez := (deckProjAlg_smul_of_zeta ζ hζ b hσw).1
      refine ⟨(⟨3 * D.partialH b.p0, 0, 0⟩ : B) • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
      rw [hez, hL_bw, map_smul, hPiw, smul_zero, sub_zero, smul_smul, huL_p0 b.p0, mul_smul]
    · -- Case ≥ 2: two `du` factors → `w = 0`!
      push Not at h1
      obtain ⟨k1, hk1, hne⟩ := h1
      have hw0 : w = 0 :=
        (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
          (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
      refine ⟨0, Submodule.zero_mem _, by
        change CubicExt.uElem • lieDeriv D.coordU (deckProjAlg ζ hζ ζ (b • w)) -
            projKer D.coordU du (deckProjAlg ζ hζ ζ (b • w)) = _
        simp [hw0]⟩

include D in
/-- **Master Lemma B:** For every `y ∈ ⋀[B]^p Ω¹_{B/K}` in the `ζ`-eigenspace,
`(u² • ι(du)) * y` is divisible by `h` in `⋀[B]^(p+1) Ω¹_{B/K}`! -/
lemma u_sq_du_mul_mem_h (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) {y : DeRhamAlg K (CubicExt h)}
    (hy : y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)))
    (heig : deckDeRhamAlg ζ hζ y = ζ • y) :
    ∃ z : DeRhamAlg K (CubicExt h),
      z ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) ∧
      ((CubicExt.uElem (h := h)) ^ 2 •
        ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y =
      CubicExt.ofBase (K := K) (h := h) h • z := by
  let B := CubicExt h
  let du := KaehlerDifferential.D K B CubicExt.uElem
  have hu2_p1 : ∀ a : A,
      (CubicExt.uElem (h := h)) ^ 2 * (⟨0, a, 0⟩ : B) =
        CubicExt.ofBase (K := K) (h := h) h * ⟨-a, 0, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [CubicExt.uElem, CubicExt.ofBase, pow_two,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
      ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) ∧
        ((CubicExt.uElem (h := h)) ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ x =
        CubicExt.ofBase (K := K) (h := h) h • z by
    obtain ⟨z, hz, heq⟩ := hgen y hy
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) heig] at heq
    exact ⟨z, hz, heq⟩
  intro x hx
  refine exteriorPower_basis_add_induction D.cubicBasis p
    (fun t => ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) ∧
      ((CubicExt.uElem (h := h)) ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ t =
      CubicExt.ofBase (K := K) (h := h) h • z)
    ⟨0, Submodule.zero_mem _, by simp⟩
    (fun t₁ t₂ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
      ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by
        simp only [map_add, mul_add, smul_add, heq₁, heq₂]⟩)
    (fun b idx => ?_) hx
  let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
  have hw_mem : w ∈ ⋀[B]^p (KaehlerDifferential K B) :=
    ExteriorAlgebra.ιMulti_range B p (Set.mem_range_self _)
  have hduw_mem : ExteriorAlgebra.ι B du * w ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) := by
    have hdu1 : ExteriorAlgebra.ι B du ∈ ⋀[B]^1 (KaehlerDifferential K B) := by simp
    have hmul := SetLike.GradedMul.mul_mem hdu1 hw_mem
    rwa [show 1 + p = p + 1 by omega] at hmul
  by_cases h0 : ∀ k : Fin p, idx k ≠ none
  · obtain ⟨hσw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
    have hez := (deckProjAlg_smul_of_fix ζ hζ b hσw).1
    refine ⟨(⟨-b.p1, 0, 0⟩ : B) • (ExteriorAlgebra.ι B du * w), Submodule.smul_mem _ _ hduw_mem, ?_⟩
    rw [hez, smul_mul_assoc, mul_smul_comm, smul_smul, hu2_p1 b.p1, mul_smul]
  · push Not at h0
    obtain ⟨k0, hk0⟩ := h0
    by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
    · obtain ⟨hσw, _, hduw0⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
      have hez := (deckProjAlg_smul_of_zeta ζ hζ b hσw).1
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hez, smul_mul_assoc, mul_smul_comm, hduw0, smul_zero, smul_zero, smul_zero]
    · push Not at h1
      obtain ⟨k1, hk1, hne⟩ := h1
      have hw0 : w = 0 :=
        (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
          (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
      refine ⟨0, Submodule.zero_mem _, by
        change (CubicExt.uElem ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ (b • w) = _
        simp [hw0]⟩

/-- Basis-subset projection `projSubset b T : DeRhamAlg K R →ₐ[R] DeRhamAlg K R` keeping only the
basis differentials `{b i | i ∈ T}` and killing `{b i | i ∉ T}`. -/
def projSubset {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) (T : Finset ι) :
    DeRhamAlg K R →ₐ[R] DeRhamAlg K R :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun ω => ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i)
       map_add' := fun u v => by
         simp only [map_add, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r u => by
         simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] },
     fun ω => ExteriorAlgebra.ι_sq_zero _⟩

omit [CharZero K] in
@[simp] lemma projSubset_ι {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (T : Finset ι)
    (ω : KaehlerDifferential K R) :
    projSubset b T (ExteriorAlgebra.ι R ω) =
      ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i) := by
  simp [projSubset]

omit [CharZero K] in
lemma projSubset_univ {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (x : DeRhamAlg K R) :
    projSubset b Finset.univ x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact AlgHom.commutes _ a
  | ι ω =>
    rw [projSubset_ι]
    congr 1
    exact b.sum_repr ω
  | add x y hx hy => rw [map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, hx, hy]

omit [CharZero K] in
lemma projSubset_empty {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R)) (x : DeRhamAlg K R) :
    ∃ c : R, projSubset b ∅ x = algebraMap R (DeRhamAlg K R) c := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact ⟨a, AlgHom.commutes _ a⟩
  | ι ω => exact ⟨0, by rw [projSubset_ι, Finset.sum_empty, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
    exact ⟨cx + cy, by rw [map_add, hcx, hcy, map_add]⟩
  | mul x y hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
    exact ⟨cx * cy, by rw [map_mul, hcx, hcy, map_mul]⟩

omit [CharZero K] in
lemma projKer_comp_projSubset_insert {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    {a : ι} {s : Finset ι} (ha : a ∉ s) (x : DeRhamAlg K R) :
    projKer (b.coord a) (b a) (projSubset b (insert a s) x) = projSubset b s x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | ι ω =>
    rw [projSubset_ι, projKer_ι, projSubset_ι, Finset.sum_insert ha]
    have hcoord : b.coord a (b.coord a ω • b a + ∑ i ∈ s, b.coord i ω • b i) = b.coord a ω := by
      rw [map_add, map_smul, map_sum]
      have hba : b.coord a (b a) = 1 := by simp [Module.Basis.coord_apply]
      rw [hba, smul_eq_mul, mul_one]
      have hs0 : ∑ i ∈ s, b.coord a (b.coord i ω • b i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hbi : b.coord a (b i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hia]
          rw [map_smul, hbi, smul_zero]
      rw [hs0, add_zero]
    rw [hcoord, add_sub_cancel_left]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

omit [CharZero K] in
lemma projSubset_interiorContraction_insert {R : Type u} [CommRing R] [Algebra K R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    {a : ι} {s : Finset ι} (ha : a ∉ s) (x : DeRhamAlg K R) :
    projSubset b s (interiorContraction (b.coord a) (projSubset b (insert a s) x)) =
      interiorContraction (b.coord a) (projSubset b (insert a s) x) := by
  have hfix_sub : ∀ y : DeRhamAlg K R, projSubset b s (projSubset b s y) = projSubset b s y := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
    | ι ω =>
      rw [projSubset_ι, projSubset_ι]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      rw [map_sum, Finset.sum_eq_single j]
      · have hbj : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
        rw [map_smul, hbj, smul_eq_mul, mul_one]
      · intro i _ hij
        have hbi : b.coord j (b i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hij]
        rw [map_smul, hbi, smul_zero]
      · intro h; exact absurd hj h
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hsplit_ι : ∀ y : DeRhamAlg K R,
      interiorContraction (b.coord a) (projSubset b (insert a s) y) =
        projSubset b s (interiorContraction (b.coord a) (projSubset b (insert a s) y)) := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, interiorContraction_algebraMap, map_zero]
    | ι ω =>
      rw [projSubset_ι, interiorContraction_ι, AlgHom.commutes]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, ← hu, ← hv]
    | mul u v hu hv =>
      have hpar : ∀ z : DeRhamAlg K R,
          projSubset b s (deRhamParity K R z) = deRhamParity K R (projSubset b s z) := by
        intro z
        induction z using ExteriorAlgebra.induction with
        | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        | ι ω => rw [deRhamParity_ι, map_neg, projSubset_ι, deRhamParity_ι]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul p q hp hq => rw [map_mul, map_mul, map_mul, map_mul, hp, hq]
      -- Write `u' = Π_a(u') + ι(b a) * ι_a(u')` where `Π_a(u') = projSubset b s u`!
      set u' := projSubset b (insert a s) u
      set v' := projSubset b (insert a s) v
      have hu_split : u' = projSubset b s u + ExteriorAlgebra.ι R (b a) * interiorContraction (b.coord a) u' := by
        rw [← projKer_comp_projSubset_insert b ha u]
        exact (projKer_add_wedge_contraction (b.coord a) (b a) u').symm
      have hv_split : v' = projSubset b s v + ExteriorAlgebra.ι R (b a) * interiorContraction (b.coord a) v' := by
        rw [← projKer_comp_projSubset_insert b ha v]
        exact (projKer_add_wedge_contraction (b.coord a) (b a) v').symm
      have hPa : projSubset b s (ExteriorAlgebra.ι R (b a)) = 0 := by
        rw [projSubset_ι]
        have hs0 : ∑ i ∈ s, b.coord i (b a) • b i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hia, zero_smul]
        rw [hs0, map_zero]
      have hPu' : projSubset b s u' = projSubset b s u := by
        conv_lhs => rw [hu_split]
        rw [map_add, map_mul, hPa, zero_mul, add_zero, hfix_sub]
      have hPv' : projSubset b s v' = projSubset b s v := by
        conv_lhs => rw [hv_split]
        rw [map_add, map_mul, hPa, zero_mul, add_zero, hfix_sub]
      rw [map_mul, interiorContraction_mul]
      change interiorContraction (b.coord a) u' * v' +
          deRhamParity K R u' * interiorContraction (b.coord a) v' =
        projSubset b s (interiorContraction (b.coord a) u' * v' +
          deRhamParity K R u' * interiorContraction (b.coord a) v')
      rw [map_add, map_mul, map_mul, hpar, hPu', hPv', ← hu, ← hv]
      -- Now substitute `u' = P u + ι(b a) * iu` and `v' = P v + ι(b a) * iv` on the LHS!
      set iu := interiorContraction (b.coord a) u'
      set iv := interiorContraction (b.coord a) v'
      have hcomm : iu * ExteriorAlgebra.ι R (b a) =
          ExteriorAlgebra.ι R (b a) * deRhamParity K R iu := by
        have h1 := deRhamParity_mul_ι_comm K R (deRhamParity K R iu) (b a)
        rwa [deRhamParity_apply_self] at h1
      rw [hv_split, hu_split, mul_add, map_add, map_mul, deRhamParity_ι, add_mul, ← mul_assoc,
          hcomm, neg_mul, neg_mul, add_assoc]
      have hcancel :
          ExteriorAlgebra.ι R (b a) * deRhamParity K R iu * iv +
          (deRhamParity K R (projSubset b s u) * iv +
            -(ExteriorAlgebra.ι R (b a) * deRhamParity K R iu * iv)) =
          deRhamParity K R (projSubset b s u) * iv := by abel
      rw [hcancel]
  exact (hsplit_ι x).symm

omit [CharZero K] in
/-- General injectivity lemma: if `R → S` is an injective `K`-alg hom carrying a finite basis
`bR` of `Ω¹_{R/K}` to a basis `bS` of `Ω¹_{S/K}`, then `deRhamAlgMap f` is injective! -/
lemma deRhamAlgMap_injective_of_basis {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bR : Module.Basis ι R (KaehlerDifferential K R))
    (bS : Module.Basis ι S (KaehlerDifferential K S))
    (f : R →ₐ[K] S) (hf_inj : Function.Injective f)
    (hf_b : ∀ i, kaehlerMap f (bR i) = bS i) :
    Function.Injective (deRhamAlgMap f) := by
  -- First prove `deRhamAlgMap f` commutes with `interiorContraction (bR.coord i)`!
  have hcoord : ∀ (i : ι) (ω : KaehlerDifferential K R),
      bS.coord i (kaehlerMap f ω) = f (bR.coord i ω) := fun i ω => by
    have hrep := (bR.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, hf_b j, smul_eq_mul, smul_eq_mul, map_mul]
    by_cases hji : j = i
    · subst hji; simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, Ne.symm hji]
  have hcontr : ∀ (i : ι) (x : DeRhamAlg K R),
      interiorContraction (bS.coord i) (deRhamAlgMap f x) =
        deRhamAlgMap f (interiorContraction (bR.coord i) x) := fun i x => by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
          map_zero]
    | ι ω =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
          deRhamAlgMap_algebraMap, hcoord i ω]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          hx, hy, deRhamAlgMap_parity]
  -- Augmentation `εS : DeRhamAlg K S →ₐ[S] S` sending `ι ↦ 0`
  let εS : DeRhamAlg K S →ₐ[S] S := ExteriorAlgebra.lift S ⟨0, fun _ => by simp⟩
  -- Induct on `T : Finset ι`: `projSubset bR T x = x → deRhamAlgMap f x = 0 → x = 0`!
  have hkill : ∀ (T : Finset ι) (x : DeRhamAlg K R),
      projSubset bR T x = x → deRhamAlgMap f x = 0 → x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro x hx hfx
      obtain ⟨c, hc⟩ := projSubset_empty bR x
      rw [hx] at hc
      rw [hc] at hfx ⊢
      have hε := congrArg εS hfx
      rw [map_zero, deRhamAlgMap_algebraMap, AlgHom.commutes] at hε
      change f c = 0 at hε
      rw [hf_inj (hε.trans (map_zero f).symm), map_zero]
    | insert a s ha ih =>
      intro x hx hfx
      have hsplit := (projKer_add_wedge_contraction (bR.coord a) (bR a) x).symm
      set x₀ := projKer (bR.coord a) (bR a) x
      set x₁ := interiorContraction (bR.coord a) x
      have hx₁_sub : projSubset bR s x₁ = x₁ := by
        rw [show x₁ = interiorContraction (bR.coord a) (projSubset bR (insert a s) x) by rw [hx]]
        exact projSubset_interiorContraction_insert bR ha x
      have hfx₁ : deRhamAlgMap f x₁ = 0 := by
        rw [← hcontr a x, hfx, map_zero]
      have hx₁0 : x₁ = 0 := ih x₁ hx₁_sub hfx₁
      have hx_eq : x = x₀ := by rw [hsplit, hx₁0, mul_zero, add_zero]
      have hx₀_sub : projSubset bR s x₀ = x₀ := by
        have h1 : x₀ = projSubset bR s x := by
          rw [← projKer_comp_projSubset_insert bR ha x, hx]
        rw [h1]
        -- `projSubset bR s` is idempotent:
        have hidem : ∀ y : DeRhamAlg K R, projSubset bR s (projSubset bR s y) = projSubset bR s y := by
          intro y
          induction y using ExteriorAlgebra.induction with
          | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
          | ι ω =>
            rw [projSubset_ι, projSubset_ι]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 1
            rw [map_sum, Finset.sum_eq_single j]
            · have hbj : bR.coord j (bR j) = 1 := by simp [Module.Basis.coord_apply]
              rw [map_smul, hbj, smul_eq_mul, mul_one]
            · intro i _ hij
              have hbi : bR.coord j (bR i) = 0 := by simp [Module.Basis.coord_apply, Ne.symm hij]
              rw [map_smul, hbi, smul_zero]
            · intro h; exact absurd hj h
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
        exact hidem x
      rw [hx_eq] at hfx ⊢
      exact ih x₀ hx₀_sub hfx
  rw [injective_iff_map_eq_zero]
  intro x hfx
  exact hkill Finset.univ x (projSubset_univ bR x) hfx

/-- **Master Lemma C (Smooth Local `Tr_π` Isomorphism):**
On any smooth chart `D : SmoothCoordData K A h r`, the pullback `deRhamMap ofBase p` is a
`K`-linear isomorphism `Ω^p_{A/K} ≃ₗ[K] Ω^p_{CubicExt h / K}[1]`! -/
lemma deRhamAlgMap_ofBase_injective (D : SmoothCoordData K A h r) :
    Function.Injective (deRhamAlgMap (CubicExt.ofBase (K := K) (h := h))) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  -- For `i : Fin r`, `bB.coord (some i) (kaehlerMap f ω) = f (bA.coord (some i) ω)`!
  have hcoordS : ∀ (i : Fin r) (ω : KaehlerDifferential K A),
      D.cubicBasis.coord (some i) (kaehlerMap f ω) = f (D.basis.coord (some i) ω) := fun i ω => by
    have hrep := (D.basis.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    cases idx with
    | none =>
      rw [D.basis_none, kaehlerMap_D, SmoothCoordData.D_ofBase_h (K := K) (h := h), map_smul,
          ← D.cubicBasis_none, Module.Basis.coord_apply, D.cubicBasis.repr_self,
          Finsupp.single_eq_of_ne (by simp), smul_zero, mul_zero,
          ← D.basis_none, Module.Basis.coord_apply, D.basis.repr_self,
          Finsupp.single_eq_of_ne (by simp), map_zero, mul_zero]
    | some j =>
      rw [D.basis_some j, kaehlerMap_D, ← D.cubicBasis_some j,
          Module.Basis.coord_apply, D.cubicBasis.repr_self,
          Module.Basis.coord_apply, ← D.basis_some j, D.basis.repr_self]
      by_cases hji : j = i
      · subst hji; simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne, Ne.symm hji]
  have hcontrS : ∀ (i : Fin r) (x : DeRhamAlg K A),
      interiorContraction (D.cubicBasis.coord (some i)) (deRhamAlgMap f x) =
        deRhamAlgMap f (interiorContraction (D.basis.coord (some i)) x) := fun i x => by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
          map_zero]
    | ι ω =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
          deRhamAlgMap_algebraMap, hcoordS i ω]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          hx, hy, deRhamAlgMap_parity]
  -- Base case `T = {none}`: `x = a₀ + a₁ • dh`, `f(x) = f(a₀) + (-3 u² f(a₁)) • du = 0 → x = 0`!
  let εB : DeRhamAlg K B →ₐ[B] B := ExteriorAlgebra.lift B ⟨0, fun _ => by simp⟩
  have hbase : ∀ x : DeRhamAlg K A,
      projSubset D.basis {none} x = x → deRhamAlgMap f x = 0 → x = 0 := by
    intro x hx hfx
    have hsplit := (projKer_add_wedge_contraction (D.basis.coord none) (D.basis none) x).symm
    have hx0_sub : projSubset D.basis ∅ (projKer (D.basis.coord none) (D.basis none) x) =
        projKer (D.basis.coord none) (D.basis none) x := by
      have h1 : projKer (D.basis.coord none) (D.basis none) x = projSubset D.basis ∅ x := by
        conv_lhs => rw [← hx]
        exact projKer_comp_projSubset_insert D.basis (Finset.notMem_empty none) x
      rw [h1]
      obtain ⟨c, hc⟩ := projSubset_empty D.basis x
      rw [hc, AlgHom.commutes]
    obtain ⟨a0, ha0⟩ := projSubset_empty D.basis (projKer (D.basis.coord none) (D.basis none) x)
    rw [hx0_sub] at ha0
    have hx1_sub : projSubset D.basis ∅ (interiorContraction (D.basis.coord none) x) =
        interiorContraction (D.basis.coord none) x := by
      rw [← hx]
      exact projSubset_interiorContraction_insert D.basis (Finset.notMem_empty none) x
    obtain ⟨a1, ha1⟩ := projSubset_empty D.basis (interiorContraction (D.basis.coord none) x)
    rw [hx1_sub] at ha1
    have hx_form : x = algebraMap A (DeRhamAlg K A) a0 +
        ExteriorAlgebra.ι A (D.basis none) * algebraMap A (DeRhamAlg K A) a1 := by
      rw [hsplit, ha0, ha1]
    rw [hx_form] at hfx ⊢
    -- Apply `interiorContraction D.coordU` to `hfx` to kill `a0` and isolate `-3 u² f(a1) = 0`!
    have hfx_exp : deRhamAlgMap f (algebraMap A (DeRhamAlg K A) a0 +
        ExteriorAlgebra.ι A (D.basis none) * algebraMap A (DeRhamAlg K A) a1) =
        algebraMap B (DeRhamAlg K B) (f a0) +
        algebraMap B (DeRhamAlg K B) (-(3 : B) * CubicExt.uElem ^ 2 * f a1) *
          ExteriorAlgebra.ι B (KaehlerDifferential.D K B CubicExt.uElem) := by
      rw [map_add, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
          D.basis_none, kaehlerMap_D, SmoothCoordData.D_ofBase_h (K := K) (h := h), map_smul,
          Algebra.smul_def, mul_assoc, ← Algebra.commutes (f a1), ← mul_assoc, ← map_mul]
      dsimp only [B]; congr 3; ring
    rw [hfx_exp] at hfx
    have hu := congrArg (interiorContraction D.coordU) hfx
    rw [map_zero, map_add, interiorContraction_algebraMap, zero_add, interiorContraction_mul,
        interiorContraction_algebraMap, zero_mul, zero_add, AlgHom.commutes,
        interiorContraction_ι, D.coordU_du, map_one, mul_one] at hu
    have hεu := congrArg εB hu
    rw [map_zero, AlgHom.commutes] at hεu
    change -(3 : B) * CubicExt.uElem ^ 2 * f a1 = 0 at hεu
    have ha1_zero : a1 = 0 := by
      have hp2 := congrArg CubicExt.p2 hεu
      dsimp only [f, B] at hp2
      have hfp : (CubicExt.ofBase (K := K) (h := h) a1).p0 = a1 ∧
          (CubicExt.ofBase (K := K) (h := h) a1).p1 = 0 ∧
          (CubicExt.ofBase (K := K) (h := h) a1).p2 = 0 := ⟨rfl, rfl, rfl⟩
      simp only [CubicExt.zero_p2, CubicExt.uElem, pow_two,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
        CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
        CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2,
        hfp.1, hfp.2.1, hfp.2.2,
        mul_zero, add_zero, zero_add, sub_zero, neg_zero, mul_one] at hp2
      have h3ne : (3 : K) ≠ 0 := by norm_num
      have h3a : (3 : K) • a1 = 0 := by
        rw [Algebra.smul_def, map_ofNat]
        exact neg_eq_zero.mp (by linear_combination hp2)
      have := congrArg ((3 : K)⁻¹ • ·) h3a
      rwa [smul_smul, inv_mul_cancel₀ h3ne, one_smul, smul_zero] at this
    rw [ha1_zero, map_zero, mul_zero, map_zero, zero_mul, add_zero] at hfx
    rw [ha1_zero, map_zero, mul_zero, add_zero]
    have hε0 := congrArg εB hfx
    rw [map_zero, AlgHom.commutes] at hε0
    change f a0 = 0 at hε0
    have ha0_zero : a0 = 0 := by
      have hp0 := congrArg CubicExt.p0 hε0
      simpa [f] using hp0
    rw [ha0_zero, map_zero]
  -- Induct on `S : Finset (Fin r)` over `insert none (S.image some)`!
  have hkill : ∀ (S : Finset (Fin r)) (x : DeRhamAlg K A),
      projSubset D.basis (insert none (S.image some)) x = x →
      deRhamAlgMap f x = 0 → x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx hfx
      rw [Finset.image_empty] at hx
      exact hbase x hx hfx
    | insert a s ha ih =>
      intro x hx hfx
      have hnotmem : (some a : Option (Fin r)) ∉ insert none (s.image some) := by
        simp [ha]
      have hset : insert none ((insert a s).image some) =
          insert (some a) (insert none (s.image some)) := by
        rw [Finset.image_insert, Finset.insert_comm]
      rw [hset] at hx
      have hsplit := (projKer_add_wedge_contraction (D.basis.coord (some a)) (D.basis (some a)) x).symm
      set x₀ := projKer (D.basis.coord (some a)) (D.basis (some a)) x
      set x₁ := interiorContraction (D.basis.coord (some a)) x
      have hx₁_sub : projSubset D.basis (insert none (s.image some)) x₁ = x₁ := by
        rw [show x₁ = interiorContraction (D.basis.coord (some a))
            (projSubset D.basis (insert (some a) (insert none (s.image some))) x) by rw [hx]]
        exact projSubset_interiorContraction_insert D.basis hnotmem x
      have hfx₁ : deRhamAlgMap f x₁ = 0 := by
        rw [← hcontrS a x, hfx, map_zero]
      have hx₁0 : x₁ = 0 := ih x₁ hx₁_sub hfx₁
      have hx_eq : x = x₀ := by rw [hsplit, hx₁0, mul_zero, add_zero]
      have hx₀_sub : projSubset D.basis (insert none (s.image some)) x₀ = x₀ := by
        have h1 : x₀ = projSubset D.basis (insert none (s.image some)) x := by
          rw [← projKer_comp_projSubset_insert D.basis hnotmem x, hx]
        rw [h1]
        have hidem : ∀ y : DeRhamAlg K A,
            projSubset D.basis (insert none (s.image some))
              (projSubset D.basis (insert none (s.image some)) y) =
            projSubset D.basis (insert none (s.image some)) y := by
          intro y
          induction y using ExteriorAlgebra.induction with
          | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
          | ι ω =>
            rw [projSubset_ι, projSubset_ι]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 1
            rw [map_sum, Finset.sum_eq_single j]
            · have hbj : D.basis.coord j (D.basis j) = 1 := by simp [Module.Basis.coord_apply]
              rw [map_smul, hbj, smul_eq_mul, mul_one]
            · intro i _ hij
              have hbi : D.basis.coord j (D.basis i) = 0 := by
                simp [Module.Basis.coord_apply, Ne.symm hij]
              rw [map_smul, hbi, smul_zero]
            · intro h; exact absurd hj h
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
        exact hidem x
      rw [hx_eq] at hfx ⊢
      exact ih x₀ hx₀_sub hfx
  rw [injective_iff_map_eq_zero]
  intro x hfx
  have huniv : insert (none : Option (Fin r)) ((Finset.univ : Finset (Fin r)).image some) = Finset.univ := by
    ext idx; cases idx <;> simp
  exact hkill Finset.univ x (by rw [huniv]; exact projSubset_univ D.basis x) hfx

/-- **Smooth Local `Tr_π` Isomorphism (`Ω^p_{A/K} ≃ₗ[K] Ω^p_{CubicExt h / K}[1]`):**
On any smooth chart `D : SmoothCoordData K A h r`, pullback `deRhamMap ofBase p` gives a
`K`-linear isomorphism onto the `1`-eigenspace of `deckDeRhamChain ζ hζ`! -/
def smooth_tr_equiv (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd : deRhamModule K A p →ₗ[K]
      eigenSubmodule (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) :=
    { toFun := fun α =>
        let x : (deRhamComplex K B).obj (Int.ofNat p) := deRhamMap f p α
        ⟨x, (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
            (Int.ofNat p) x).mpr (by
          rw [one_smul]
          apply Subtype.ext
          change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
              (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
          rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase])⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x) }
  have hinj : Function.Injective fwd := fun x y hxy => by
    apply Subtype.ext
    exact deRhamAlgMap_ofBase_injective D (congrArg (fun z => z.1.1) hxy)
  have hsurj : Function.Surjective fwd := by
    rintro ⟨⟨y, hy⟩, heig⟩
    have hσy : deckDeRhamAlg ζ hζ y = y := by
      have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
        (Int.ofNat p) (⟨y, hy⟩ : (deRhamComplex K B).obj (Int.ofNat p))).mp heig
      have h1' : (deckDeRhamChain ζ hζ).f (Int.ofNat p)
          (⟨y, hy⟩ : (deRhamComplex K B).obj (Int.ofNat p)) = ⟨y, hy⟩ :=
        h1.trans (one_smul K _)
      exact congrArg Subtype.val h1'
    -- Show `∃ α ∈ ⋀[A]^p, deRhamAlgMap f α = deckProjAlg ζ hζ 1 x` for all `x ∈ ⋀[B]^p`!
    suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
        ∃ α ∈ ⋀[A]^p (KaehlerDifferential K A), deRhamAlgMap f α = deckProjAlg ζ hζ 1 x by
      obtain ⟨α, hα, heq⟩ := hgen y hy
      refine ⟨⟨α, hα⟩, Subtype.ext (Subtype.ext ?_)⟩
      change deRhamAlgMap f α = y
      rw [heq, deckProjAlg_of_eq ζ hζ (one_pow 3) (by rw [one_smul]; exact hσy)]
    intro x hx
    refine exteriorPower_basis_add_induction D.cubicBasis p
      (fun t => ∃ α ∈ ⋀[A]^p (KaehlerDifferential K A), deRhamAlgMap f α = deckProjAlg ζ hζ 1 t)
      ⟨0, Submodule.zero_mem _, by simp⟩
      (fun t₁ t₂ ⟨α₁, hα₁, heq₁⟩ ⟨α₂, hα₂, heq₂⟩ =>
        ⟨α₁ + α₂, Submodule.add_mem _ hα₁ hα₂, by rw [map_add, map_add, heq₁, heq₂]⟩)
      (fun b idx => ?_) hx
    let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
    let wA := ExteriorAlgebra.ιMulti A p (D.basis ∘ idx)
    have hwA_mem : wA ∈ ⋀[A]^p (KaehlerDifferential K A) :=
      ExteriorAlgebra.ιMulti_range A p (Set.mem_range_self _)
    by_cases h0 : ∀ k : Fin p, idx k ≠ none
    · obtain ⟨hσw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
      have he1 := (deckProjAlg_smul_of_fix ζ hζ b hσw).2
      have hfwA : deRhamAlgMap f wA = w := by
        rw [deRhamAlgMap_ιMulti]
        congr 1; funext k
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (h0 k)
        simp only [Function.comp_apply, hi, D.basis_some i, D.cubicBasis_some i, kaehlerMap_D]
        rfl
      refine ⟨b.p0 • wA, Submodule.smul_mem _ _ hwA_mem, ?_⟩
      rw [he1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, hfwA, ← Algebra.smul_def]
      rfl
    · push Not at h0
      obtain ⟨k0, hk0⟩ := h0
      by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
      · obtain ⟨hσw, _, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
        have he1 := (deckProjAlg_smul_of_zeta ζ hζ b hσw).2
        -- Compute `deRhamAlgMap f wA = (-3 u²) • w` (since `dh = -3 u² du` at slot `k0`, `ds_i = ds_i` elsewhere)!
        have hfwA : deRhamAlgMap f wA = (-(3 : B) * CubicExt.uElem ^ 2) • w := by
          rw [deRhamAlgMap_ιMulti]
          have hupd : (fun k => kaehlerMap f (D.basis (idx k))) =
              Function.update (D.cubicBasis ∘ idx) k0
                ((-(3 : B) * CubicExt.uElem ^ 2) • D.cubicBasis (idx k0)) := by
            funext k
            by_cases hk : k = k0
            · subst hk
              simp only [Function.update_self, hk0, D.basis_none, D.cubicBasis_none, kaehlerMap_D]
              dsimp only [f, B]
              rw [SmoothCoordData.D_ofBase_h (K := K) (h := h), neg_mul]
            · have hkne : idx k ≠ none := fun h => hk (h1 k h)
              obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hkne
              simp only [Function.update_of_ne hk, Function.comp_apply, hi, D.basis_some i,
                D.cubicBasis_some i, kaehlerMap_D]
              rfl
          change ExteriorAlgebra.ιMulti B p (fun k => kaehlerMap f (D.basis (idx k))) = _
          rw [hupd, AlternatingMap.map_update_smul,
              show Function.update (D.cubicBasis ∘ idx) k0 (D.cubicBasis (idx k0)) = D.cubicBasis ∘ idx from
                Function.update_eq_self k0 (D.cubicBasis ∘ idx)]
        refine ⟨(-(3 : K)⁻¹ • b.p2) • wA, Submodule.smul_mem _ _ hwA_mem, ?_⟩
        rw [he1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, hfwA,
            ← Algebra.smul_def, smul_smul]
        congr 1
        have h3ne : (3 : K) ≠ 0 := by norm_num
        dsimp only [f, B]
        apply CubicExt.ext <;>
          simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
            CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
            CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
            CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2]
        rw [Algebra.smul_def]
        have hinv : algebraMap K A (3 : K)⁻¹ * (3 : A) = 1 := by
          rw [← map_ofNat (algebraMap K A) 3, ← map_mul, inv_mul_cancel₀ h3ne, map_one]
        calc
          algebraMap K A (3 : K)⁻¹ * (b.p2 * (3 : A))
            = b.p2 * (algebraMap K A (3 : K)⁻¹ * (3 : A)) := by ring
          _ = b.p2 * 1 := by rw [hinv]
          _ = b.p2 := mul_one _
      · push Not at h1
        obtain ⟨k1, hk1, hne⟩ := h1
        have hw0 : w = 0 :=
          (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
            (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
        refine ⟨0, Submodule.zero_mem _, by
          change deRhamAlgMap f 0 = deckProjAlg ζ hζ 1 (b • w)
          simp [hw0]⟩
  exact LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩

end SmoothLocalAnalysis

/-! ### Part 4c: Zariski Pole-Order Filtration, Contracting Homotopy & Affine Quasi-Iso -/

section AffinePoleOrder

variable {A Ah : Type u} [CommRing A] [CommRing Ah] [Algebra K A] [Algebra K Ah]
variable {h : A} {r : ℕ} (D : SmoothCoordData K A h r)
variable (f : A →ₐ[K] Ah) (hLoc : @IsLocalization.Away A _ h Ah _ f.toRingHom.toAlgebra)
variable (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Inverse `h⁻¹` in `CubicExt (f h)` from `IsLocalization.Away h Ah`. -/
private def hInvB : CubicExt (f h) := by
  letI : Algebra A Ah := f.toRingHom.toAlgebra
  haveI : IsLocalization.Away h Ah := hLoc
  exact CubicExt.ofBase (K := K) (IsLocalization.Away.invSelf (S := Ah) h)

omit [CharZero K] in
private lemma hB_mul_hInvB :
    CubicExt.ofBase (K := K) (f h) * hInvB f hLoc = 1 := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  rw [hInvB, ← map_mul]
  have h1 : f h * IsLocalization.Away.invSelf (S := Ah) h = 1 :=
    IsLocalization.Away.mul_invSelf h
  rw [h1, map_one]

omit [CharZero K] in
private lemma deckAut_hInvB :
    CubicExt.deckAut (K := K) (h := f h) ζ (zeta_cube hζ) (hInvB f hLoc) = hInvB f hLoc :=
  CubicExt.deckAut_ofBase _ _ _

/-- Pullback of `SmoothCoordData` along `f : A →ₐ[K] Ah`. -/
private def locSmooth : SmoothCoordData K Ah (f h) r :=
  D.localize (Submonoid.powers h) f hLoc

private lemma loc_kaehler_cubicBasis (idx : Option (Fin r)) :
    kaehlerMap (CubicExt.map f) (D.cubicBasis idx) = (locSmooth D f hLoc).cubicBasis idx := by
  cases idx with
  | none =>
    rw [D.cubicBasis_none, (locSmooth D f hLoc).cubicBasis_none, kaehlerMap_D, CubicExt.map_uElem]
  | some i =>
    rw [D.cubicBasis_some i, (locSmooth D f hLoc).cubicBasis_some i, kaehlerMap_D,
        CubicExt.map_ofBase]
    rfl

private lemma loc_interiorContraction (x : DeRhamAlg K (CubicExt h)) :
    interiorContraction (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f) (interiorContraction D.coordU x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (CubicExt h),
      (locSmooth D f hLoc).coordU (kaehlerMap (CubicExt.map f) ω) =
        CubicExt.map f (D.coordU ω) := fun ω => by
    have hrep := (D.cubicBasis.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, loc_kaehler_cubicBasis D f hLoc idx,
        smul_eq_mul, smul_eq_mul, map_mul]
    cases idx with
    | none =>
      rw [D.cubicBasis_none, (locSmooth D f hLoc).cubicBasis_none,
          D.coordU_du, (locSmooth D f hLoc).coordU_du, map_one]
    | some i =>
      rw [D.cubicBasis_some i, (locSmooth D f hLoc).cubicBasis_some i,
          D.coordU_ds i, (locSmooth D f hLoc).coordU_ds i, map_zero, mul_zero]
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
        map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap,
        hcoord ω]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        hx, hy, deRhamAlgMap_parity]

private lemma loc_projKer (x : DeRhamAlg K (CubicExt h)) :
    projKer (locSmooth D f hLoc).coordU
        (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem)
        (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f)
        (projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x) := by
  have h1 := projKer_add_wedge_contraction (locSmooth D f hLoc).coordU
    (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) (deRhamAlgMap (CubicExt.map f) x)
  have h2 := congrArg (deRhamAlgMap (CubicExt.map f))
    (projKer_add_wedge_contraction D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x)
  rw [map_add, map_mul, deRhamAlgMap_ι, kaehlerMap_D, CubicExt.map_uElem,
      ← loc_interiorContraction D f hLoc x] at h2
  exact add_right_cancel (h1.trans h2.symm)

private lemma loc_lieDeriv (x : DeRhamAlg K (CubicExt h)) :
    lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f) (lieDeriv D.coordU x) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      loc_interiorContraction, loc_interiorContraction, deRhamAlgMap_totalDiff]

include D hLoc in
/-- `deRhamAlgMap (CubicExt.map f)` is injective whenever `h` is a non-zero-divisor in `A`! -/
lemma deRhamAlgMap_cubicMap_injective
    (hreg : ∀ a : A, h * a = 0 → a = 0) :
    Function.Injective (deRhamAlgMap (CubicExt.map (h := h) f)) := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  have hM : Submonoid.powers h ≤ nonZeroDivisors A := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · induction n generalizing a with
      | zero => simpa using ha
      | succ k ih =>
        dsimp only at ha
        rw [pow_succ, mul_assoc] at ha
        exact hreg a (ih (h * a) ha)
    · induction n generalizing a with
      | zero => simpa using ha
      | succ k ih =>
        dsimp only at ha
        rw [pow_succ, ← mul_assoc] at ha
        exact ih a (hreg (a * h ^ k) (by rw [mul_comm]; exact ha))
  have hf_inj : Function.Injective f := IsLocalization.injective Ah hM
  have hmap_inj : Function.Injective (CubicExt.map (h := h) f) := fun x y hxy => by
    apply CubicExt.ext
    · exact hf_inj (congrArg CubicExt.p0 hxy)
    · exact hf_inj (congrArg CubicExt.p1 hxy)
    · exact hf_inj (congrArg CubicExt.p2 hxy)
  exact deRhamAlgMap_injective_of_basis D.cubicBasis (locSmooth D f hLoc).cubicBasis
    (CubicExt.map (h := h) f) hmap_inj (loc_kaehler_cubicBasis D f hLoc)

/-- The pole-order filtration `F_m` on the `ζ`-eigenspace of `Ω^p_{CubicExt (f h) / K}`:
`ω ∈ F_m` iff `ω = (h⁻¹)^m • loc(y)` for some `ζ`-eigenform `y ∈ Ω^p_{CubicExt h / K}[ζ]`. -/
def poleFiltration (m p : ℕ) :
    Submodule K (eigenSubmodule (deRhamComplex K (CubicExt (f h)))
      (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)) where
  carrier := { ω | ∃ y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)),
    deckDeRhamAlg ζ hζ y = ζ • y ∧
    ω.1.1 = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y }
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp, by
    change (0 : DeRhamAlg K (CubicExt (f h))) = _
    simp⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨y₁, hy₁, he₁, h1⟩ ⟨y₂, hy₂, he₂, h2⟩
    refine ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, he₁, he₂, smul_add], ?_⟩
    change ω₁.1.1 + ω₂.1.1 = _
    rw [h1, h2, map_add, smul_add]
  smul_mem' := by
    rintro k ω ⟨y, hy, he, h1⟩
    refine ⟨k • y, by
        rw [← algebraMap_smul (CubicExt h) k y]
        exact Submodule.smul_mem _ (algebraMap K (CubicExt h) k) hy,
      by rw [map_smul, he, smul_comm], ?_⟩
    change k • ω.1.1 = _
    rw [h1, map_smul, smul_comm]

omit [CharZero K] in
lemma poleFiltration_mono (m p : ℕ) :
    poleFiltration f hLoc ζ hζ m p ≤ poleFiltration f hLoc ζ hζ (m + 1) p := by
  rintro ω ⟨y, hy, he, h1⟩
  refine ⟨CubicExt.ofBase (K := K) h • y, Submodule.smul_mem _ _ hy, ?_, ?_⟩
  · rw [deckDeRhamAlg_smul, CubicExt.deckAut_ofBase, he, smul_comm]
  · conv_rhs =>
      rw [Algebra.smul_def, Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h),
          map_mul, deRhamAlgMap_algebraMap, CubicExt.map_ofBase,
          ← mul_assoc, ← map_mul, pow_succ, mul_assoc,
          mul_comm (hInvB f hLoc), hB_mul_hInvB, mul_one, ← Algebra.smul_def]
    exact h1

omit [CharZero K] in
lemma poleFiltration_le_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (p : ℕ) :
    poleFiltration f hLoc ζ hζ m₁ p ≤ poleFiltration f hLoc ζ hζ m₂ p := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (poleFiltration_mono f hLoc ζ hζ _ p)

include D in
/-- Every `ζ`-eigenform on `CubicExt (f h)` lies in `poleFiltration m p` for some `m : ℕ`! -/
lemma poleFiltration_exhaust (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)) :
    ∃ m : ℕ, ω ∈ poleFiltration f hLoc ζ hζ m p := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  let : Algebra (CubicExt h) (CubicExt (f h)) := (CubicExt.map (h := h) f).toRingHom.toAlgebra
  have hLocMap : IsLocalization (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) := by
    have hL' := CubicExt.isLocalization_map_of_isLocalization (K := K) (h := h)
      (Submonoid.powers h) f hLoc
    have hmp : Submonoid.map ((CubicExt.ofBase (K := K) (h := h)).toRingHom.toMonoidHom)
        (Submonoid.powers h) = Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h) := by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (map_pow (CubicExt.ofBase (K := K) (h := h)) h n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨h ^ n, ⟨n, rfl⟩, map_pow (CubicExt.ofBase (K := K) (h := h)) h n⟩
    convert hL' using 1
    exact hmp.symm
  have : IsLocalization (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) := hLocMap
  have hω_eig : deckDeRhamAlg ζ hζ ω.1.1 = ζ • ω.1.1 := by
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K (CubicExt (f h)))
      (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) ω.1).mp ω.2
    exact congrArg Subtype.val h1
  -- Show any `x ∈ ⋀[Bh]^p` has `∃ m y ∈ ⋀[B]^p, x = hInvB^m • loc(y)` by `exteriorPower_basis_add_induction`!
  have hall : ∀ x ∈ ⋀[CubicExt (f h)]^p (KaehlerDifferential K (CubicExt (f h))),
      ∃ (m : ℕ) (y : DeRhamAlg K (CubicExt h)),
        y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
        x = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y := by
    intro x hx
    refine exteriorPower_basis_add_induction (locSmooth D f hLoc).cubicBasis p
      (fun t => ∃ (m : ℕ) (y : DeRhamAlg K (CubicExt h)),
        y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
        t = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y)
      ⟨0, 0, Submodule.zero_mem _, by simp⟩
      (fun t₁ t₂ ⟨m₁, y₁, hy₁, h1⟩ ⟨m₂, y₂, hy₂, h2⟩ => by
        refine ⟨m₁ + m₂,
          (CubicExt.ofBase (K := K) h) ^ m₂ • y₁ + (CubicExt.ofBase (K := K) h) ^ m₁ • y₂,
          Submodule.add_mem _ (Submodule.smul_mem _ _ hy₁) (Submodule.smul_mem _ _ hy₂), ?_⟩
        have hcancel : ∀ (a b : ℕ) (z : DeRhamAlg K (CubicExt h)),
            (hInvB f hLoc) ^ (a + b) • deRhamAlgMap (CubicExt.map f) ((CubicExt.ofBase (K := K) h) ^ b • z) =
            (hInvB f hLoc) ^ a • deRhamAlgMap (CubicExt.map f) z := fun a b z => by
          rw [Algebra.smul_def ((CubicExt.ofBase (K := K) (h := h) h) ^ b),
              map_mul, deRhamAlgMap_algebraMap, map_pow (CubicExt.map f), CubicExt.map_ofBase,
              ← Algebra.smul_def, smul_smul, pow_add, mul_assoc, ← mul_pow,
              mul_comm (hInvB f hLoc), hB_mul_hInvB, one_pow, mul_one]
        rw [h1, h2, map_add, smul_add, hcancel m₁ m₂ y₁, add_comm m₁ m₂, hcancel m₂ m₁ y₂])
      (fun c idx => by
        obtain ⟨⟨b, ⟨_, ⟨m, rfl⟩⟩⟩, hbc⟩ :=
          @IsLocalization.surj (CubicExt h) _
            (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) _ _ hLocMap c
        have hc_eq : c = (hInvB f hLoc) ^ m * CubicExt.map f b := by
          have hbc' : c * (CubicExt.ofBase (K := K) (f h)) ^ m = CubicExt.map f b := by
            change c * CubicExt.map f ((CubicExt.ofBase (K := K) (h := h) h) ^ m) = CubicExt.map f b at hbc
            rwa [map_pow, CubicExt.map_ofBase] at hbc
          calc
            c = c * ((CubicExt.ofBase (K := K) (f h)) ^ m * (hInvB f hLoc) ^ m) := by
              rw [← mul_pow, hB_mul_hInvB, one_pow, mul_one]
            _ = (c * (CubicExt.ofBase (K := K) (f h)) ^ m) * (hInvB f hLoc) ^ m := by ring
            _ = (hInvB f hLoc) ^ m * CubicExt.map f b := by rw [hbc', mul_comm]
        let wB := ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)
        refine ⟨m, b • wB,
          Submodule.smul_mem _ b (ExteriorAlgebra.ιMulti_range _ p (Set.mem_range_self _)), ?_⟩
        have hloc_w : deRhamAlgMap (CubicExt.map f) wB =
            ExteriorAlgebra.ιMulti (CubicExt (f h)) p ((locSmooth D f hLoc).cubicBasis ∘ idx) := by
          rw [deRhamAlgMap_ιMulti]
          congr 1; funext k; exact loc_kaehler_cubicBasis D f hLoc (idx k)
        conv_rhs =>
          rw [Algebra.smul_def b, map_mul, deRhamAlgMap_algebraMap, hloc_w, ← Algebra.smul_def,
              smul_smul, ← hc_eq]) hx
  obtain ⟨m, y, hy, heq⟩ := hall ω.1.1 ω.1.2
  -- Project `y` to its `ζ`-eigenpart `y' := deckProjAlg ζ hζ ζ y`!
  have hloc_deck : ∀ z : DeRhamAlg K (CubicExt h),
      deckDeRhamAlg ζ hζ (deRhamAlgMap (CubicExt.map f) z) =
        deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ z) := fun z => by
    change ((deRhamAlgMap _).comp (deRhamAlgMap _)) z = ((deRhamAlgMap _).comp (deRhamAlgMap _)) z
    rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp]
    have hcomp : (CubicExt.deckAut (K := K) (h := f h) ζ (zeta_cube hζ)).toAlgHom.comp (CubicExt.map f) =
        (CubicExt.map f).comp (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom := by
      apply AlgHom.ext; intro t; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut]
    rw [hcomp]
  have hy'_mem : deckProjAlg ζ hζ ζ y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (y + ζ ^ 2 • deckDeRhamAlg ζ hζ y +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ y)) ∈ _
    have h1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hy
    have h2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom h1
    have hKsmul : ∀ (k : K) {z : DeRhamAlg K (CubicExt h)},
        z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) →
        k • z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) := fun k z hz => by
      have : k • z = algebraMap K (CubicExt h) k • z := (algebraMap_smul (CubicExt h) k z).symm
      rw [this]; exact Submodule.smul_mem _ _ hz
    exact hKsmul _ (Submodule.add_mem _ (Submodule.add_mem _ hy (hKsmul _ h1)) (hKsmul _ h2))
  refine ⟨m, deckProjAlg ζ hζ ζ y, hy'_mem, deckProjAlg_eigen ζ hζ (zeta_cube hζ) y, ?_⟩
  have hproj_eq : deckProjAlg ζ hζ ζ ω.1.1 = ω.1.1 :=
    deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hω_eig
  rw [← hproj_eq, heq]
  change (3 : K)⁻¹ • ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y +
    ζ ^ 2 • deckDeRhamAlg ζ hζ ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y) +
    ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y))) = _
  simp only [deckDeRhamAlg_smul, map_pow, hloc_deck]
  rw [deckAut_hInvB f hLoc ζ hζ, deckAut_hInvB f hLoc ζ hζ,
      smul_comm (ζ ^ 2) ((hInvB f hLoc) ^ m), smul_comm ζ ((hInvB f hLoc) ^ m),
      ← smul_add, ← smul_add, smul_comm (3 : K)⁻¹ ((hInvB f hLoc) ^ m)]
  congr 1
  change (3 : K)⁻¹ • (deRhamAlgMap (CubicExt.map f) y +
      ζ ^ 2 • deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ y) +
      ζ • deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ y))) = _
  simp only [deckProjAlg, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_add]

omit [CharZero K] in
/-- Differential of `hInvB`: `d(h⁻¹) = 3 (h⁻¹)² u² du` in `DeRhamAlg K (CubicExt (f h))`! -/
private lemma deRhamTotalDiff_hInvB :
    deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (hInvB f hLoc)) =
      ((3 : CubicExt (f h)) * (hInvB f hLoc) ^ 2 * CubicExt.uElem ^ 2) •
        ExteriorAlgebra.ι (CubicExt (f h))
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) := by
  have h1 : deRhamTotalDiff K (CubicExt (f h))
      (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h) * hInvB f hLoc)) = 0 := by
    rw [hB_mul_hInvB, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  rw [map_mul, deRhamTotalDiff_mul, AlgHom.commutes] at h1
  -- Multiply by `hInvB` on the left:
  have h2 := congrArg (algebraMap (CubicExt (f h)) _ (hInvB f hLoc) * ·) h1
  rw [mul_zero, mul_add,
      ← mul_assoc (algebraMap (CubicExt (f h)) _ (hInvB f hLoc))
        (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h))),
      ← map_mul, mul_comm (hInvB f hLoc), hB_mul_hInvB, map_one, one_mul] at h2
  have h3 : deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (hInvB f hLoc)) =
      -(algebraMap (CubicExt (f h)) _ (hInvB f hLoc) *
        (deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h))) *
          algebraMap (CubicExt (f h)) _ (hInvB f hLoc))) :=
    eq_neg_of_add_eq_zero_right h2
  rw [h3, deRhamTotalDiff_algebraMap, SmoothCoordData.D_ofBase_h (K := K) (h := f h), map_smul,
      Algebra.smul_def, ← Algebra.commutes (hInvB f hLoc)]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← neg_mul, ← map_neg, ← Algebra.smul_def]
  congr 1; ring

omit [CharZero K] in
private lemma deRhamTotalDiff_hInvB_pow (m : ℕ) :
    deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m)) =
      ((3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2) •
        ExteriorAlgebra.ι (CubicExt (f h))
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) := by
  induction m with
  | zero =>
    rw [pow_zero, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
    simp
  | succ k ih =>
    rw [pow_succ, map_mul, deRhamTotalDiff_mul, AlgHom.commutes, ih, deRhamTotalDiff_hInvB]
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, ← Algebra.commutes (hInvB f hLoc),
        ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, ← Algebra.smul_def]
    congr 1
    push_cast
    ring

include D in
/-- **Filtration Compatibility with `d`:** On the `ζ`-eigenspace, `d(F_m) ⊆ F_m`! -/
lemma poleFiltration_diff (m p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m p) :
    (eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) ω ∈
      poleFiltration f hLoc ζ hζ m (p + 1) := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_sq_du_mul_mem_h D ζ hζ p hy heig
  -- `d(hInv^m • loc(y)) = 3m hInv^(m+1) (u² du) * loc(y) + hInv^m • loc(dy)`
  -- and `(u² du) * loc(y) = loc(h • z) = h_Bh • loc(z)`, cancelling one power of `hInv`!
  have hdy_mem : deRhamTotalDiff K (CubicExt h) y ∈
      ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) :=
    deRhamTotalDiff_mem_exteriorPower K (CubicExt h) hy
  have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
      ζ • deRhamTotalDiff K (CubicExt h) y := by
    change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
    rw [deRhamAlgMap_totalDiff]
    change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
    rw [heig, map_smul]
  -- Project `z` to `ζ`-eigenspace (actually `3m • z + dy` already has `loc(3m z + dy)` = `ζ`-eigenvector,
  -- or just take `z' := deckProjAlg ζ hζ ζ z` since `h` is invariant!)
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈
      ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : ((CubicExt.uElem (h := h)) ^ 2 •
        ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlu_eig : deckDeRhamAlg ζ hζ
        (((CubicExt.uElem (h := h)) ^ 2 •
          ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y) =
        ζ • (((CubicExt.uElem (h := h)) ^ 2 •
          ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y) := by
      have hζ3 := zeta_cube hζ
      rw [map_mul, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, deckDeRhamAlg_du ζ hζ,
          heig, smul_pow, smul_assoc, smul_comm ((CubicExt.uElem (h := h)) ^ 2) ζ, smul_smul,
          show ζ ^ 2 * ζ = 1 by rw [← pow_succ, hζ3], one_smul, mul_smul_comm]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlu_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(3 * (m : K)) • deckProjAlg ζ hζ ζ z + deRhamTotalDiff K (CubicExt h) y, ?_, ?_, ?_⟩
  · refine Submodule.add_mem _ ?_ hdy_mem
    rw [← algebraMap_smul (CubicExt h) (3 * (m : K))]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_add, map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), hdy_eig, smul_add, smul_comm]
  · change deRhamTotalDiff K (CubicExt (f h)) ω.1.1 = _
    rw [h1, Algebra.smul_def ((hInvB f hLoc) ^ m), deRhamTotalDiff_mul, AlgHom.commutes,
        deRhamTotalDiff_hInvB_pow f hLoc m, ← deRhamAlgMap_totalDiff]
    have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
    rw [map_mul, Algebra.smul_def ((CubicExt.uElem (h := h)) ^ 2), map_mul, deRhamAlgMap_algebraMap,
        map_pow, CubicExt.map_uElem, deRhamAlgMap_ι, kaehlerMap_D, CubicExt.map_uElem,
        ← Algebra.smul_def, Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h),
        map_mul, deRhamAlgMap_algebraMap, CubicExt.map_ofBase, ← Algebra.smul_def] at hloc_z
    rw [map_add, map_smul, smul_add, ← Algebra.smul_def ((hInvB f hLoc) ^ m)]
    congr 1
    -- Match `(3m * hInv^(m+1) * u²) • ι(du) * loc(y)` with `hInv^m • (3m) • loc(z')`!
    have h3m_eq : (3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2 =
        algebraMap K (CubicExt (f h)) (3 * (m : K)) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2 := by
      simp [map_mul, map_ofNat, map_natCast]
    rw [h3m_eq, mul_smul, mul_smul, smul_mul_assoc, smul_mul_assoc, hloc_z,
        smul_smul, smul_smul, pow_succ, mul_assoc, mul_assoc, mul_comm (hInvB f hLoc),
        hB_mul_hInvB, mul_one, mul_smul, algebraMap_smul (CubicExt (f h)) (3 * (m : K)), smul_comm]

/-- **Zariski Pole-Order Contracting Homotopy Operator `H_m` (`m ≥ 1`):**
`H_m(ω) = (1 - 3m)⁻¹ • u • ι_u(ω)`, mapping `Ω^{p+1}[ζ] → Ω^p[ζ]` and preserving `F_m`! -/
def poleHomotopyOp (m p : ℕ) :
    eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1)) →ₗ[K]
    eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) where
  toFun ω :=
    let res : (deRhamComplex K (CubicExt (f h))).obj (Int.ofNat p) :=
      ⟨(1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1),
        by
          have hmem := interiorContraction_mem_exteriorPower (locSmooth D f hLoc).coordU ω.1.2
          have hmem2 := Submodule.smul_mem _ CubicExt.uElem hmem
          rw [← algebraMap_smul (CubicExt (f h)) (1 - 3 * (m : K))⁻¹]
          exact Submodule.smul_mem _ _ hmem2⟩
    ⟨res, by
       rw [mem_eigenSubmodule_iff]
       apply Subtype.ext
       have hω : deckDeRhamAlg ζ hζ ω.1.1 = ζ • ω.1.1 :=
         congrArg Subtype.val ((mem_eigenSubmodule_iff _ _ _ _ ω.1).mp ω.2)
       have hi : deckDeRhamAlg ζ hζ (interiorContraction (locSmooth D f hLoc).coordU ω.1.1) =
           interiorContraction (locSmooth D f hLoc).coordU ω.1.1 := by
         have h1 := interiorContraction_deckDeRhamAlg (locSmooth D f hLoc) ζ hζ ω.1.1
         rw [hω, ← algebraMap_smul (CubicExt (f h)) ζ, map_smul, algebraMap_smul] at h1
         have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
         exact smul_right_injective _ hζne h1.symm
       change deckDeRhamAlg ζ hζ
         ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1)) =
         ζ • ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1))
       rw [map_smul, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hi, smul_assoc, smul_comm (1 - 3 * (m : K))⁻¹]⟩
  map_add' x y := Subtype.ext (Subtype.ext (by
    change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (x.1.1 + y.1.1)) =
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU x.1.1) +
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU y.1.1)
    rw [map_add, smul_add, smul_add]))
  map_smul' k x := Subtype.ext (Subtype.ext (by
    change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction _ (k • x.1.1)) =
      k • ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction _ x.1.1))
    rw [← algebraMap_smul (CubicExt (f h)) k x.1.1, map_smul, algebraMap_smul,
        smul_comm CubicExt.uElem k, smul_comm (1 - 3 * (m : K))⁻¹ k]))

/-- `poleHomotopyOp m p` preserves `poleFiltration k` for EVERY `k : ℕ`! -/
lemma poleHomotopyOp_mem_filtration (m k p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1))}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ k (p + 1)) :
    poleHomotopyOp D f hLoc ζ hζ m p ω ∈ poleFiltration f hLoc ζ hζ k p := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  have hiy_mem : interiorContraction D.coordU y ∈
      ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) :=
    interiorContraction_mem_exteriorPower D.coordU hy
  have hiy_fix : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
      interiorContraction D.coordU y := by
    have h2 := interiorContraction_deckDeRhamAlg D ζ hζ y
    rw [heig, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul] at h2
    have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
    exact smul_right_injective _ hζne h2.symm
  refine ⟨(1 - 3 * (m : K))⁻¹ • (CubicExt.uElem (h := h) • interiorContraction D.coordU y), ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hiy_mem)
  · rw [map_smul, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hiy_fix, smul_assoc,
        smul_comm (1 - 3 * (m : K))⁻¹]
  · change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1) = _
    conv_rhs =>
      rw [map_smul, Algebra.smul_def (CubicExt.uElem (h := h)), map_mul,
          deRhamAlgMap_algebraMap, CubicExt.map_uElem, ← Algebra.smul_def]
    rw [h1, map_smul, loc_interiorContraction,
        smul_comm (CubicExt.uElem (h := f h)) ((hInvB f hLoc) ^ k),
        smul_comm (1 - 3 * (m : K))⁻¹ ((hInvB f hLoc) ^ k)]

/-- Core Lie-derivative identity on `CubicExt (f h)`:
`L_u((h⁻¹)^m) = 3m (h⁻¹)^{m+1} u²`, hence `u * L_u((h⁻¹)^m) = -3m (h⁻¹)^m`! -/
private lemma u_mul_lieDeriv_hInvB_pow (m : ℕ) :
    CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU
        (algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m)) =
      -(3 * (m : K)) • algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m) := by
  rw [lieDeriv_apply, interiorContraction_algebraMap, map_zero, add_zero,
      deRhamTotalDiff_hInvB_pow f hLoc m, map_smul, interiorContraction_ι,
      (locSmooth D f hLoc).coordU_du, map_one, ← Algebra.algebraMap_eq_smul_one,
      Algebra.smul_def, ← map_mul, ← algebraMap_smul (CubicExt (f h)), Algebra.smul_def, ← map_mul]
  congr 1
  have hu3 : (CubicExt.uElem (h := f h)) ^ 3 = -(CubicExt.ofBase (K := K) (f h)) :=
    CubicExt.uElem_cube
  calc
    CubicExt.uElem * (3 * (m : CubicExt (f h)) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2)
      = 3 * (m : CubicExt (f h)) * (CubicExt.uElem ^ 3 * (hInvB f hLoc)) * (hInvB f hLoc) ^ m := by
        rw [pow_succ]; ring
    _ = 3 * (m : CubicExt (f h)) * (-(CubicExt.ofBase (K := K) (f h)) * hInvB f hLoc) *
          (hInvB f hLoc) ^ m := by rw [hu3]
    _ = -(3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ m := by
        rw [neg_mul, hB_mul_hInvB]; ring
    _ = algebraMap K (CubicExt (f h)) (-(3 * (m : K))) * (hInvB f hLoc) ^ m := by
        simp [map_neg, map_mul, map_ofNat, map_natCast]

/-- **THE MASTER POLE-ORDER HOMOTOPY IDENTITY (degree `p = 0`):**
For every `m ≥ 1` and `ω ∈ F_m Ω^0[ζ]`, `H_m(d ω) - ω ∈ F_{m - 1} Ω^0[ζ]`! -/
theorem poleFiltration_homotopy_zero (m : ℕ) (hm : 1 ≤ m)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ 0}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m 0) :
    poleHomotopyOp D f hLoc ζ hζ m 0
        ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d 0 ω) - ω ∈
      poleFiltration f hLoc ζ hζ (m - 1) 0 := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_mul_lieDeriv_sub_projKer_mem_h D ζ hζ 0 hy heig
  -- Project `z` to `ζ`-eigenspace
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlhs_eig : deckDeRhamAlg ζ hζ
        (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) =
        ζ • (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) := by
      have hL_fix : deckDeRhamAlg ζ hζ (lieDeriv D.coordU y) = lieDeriv D.coordU y := by
        rw [lieDeriv_apply, map_add]
        have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
        have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
            ζ • deRhamTotalDiff K (CubicExt h) y := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
          rw [heig, map_smul]
        have h1' := interiorContraction_deckDeRhamAlg D ζ hζ (deRhamTotalDiff K (CubicExt h) y)
        rw [hdy_eig, ← algebraMap_smul (CubicExt h) ζ (deRhamTotalDiff K (CubicExt h) y),
            map_smul, algebraMap_smul] at h1'
        have h2' := interiorContraction_deckDeRhamAlg D ζ hζ y
        rw [heig, ← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul] at h2'
        have h2'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
            interiorContraction D.coordU y := smul_right_injective _ hζne h2'.symm
        have h1'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y)) =
            interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y) :=
          smul_right_injective _ hζne h1'.symm
        have h3'' : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) =
            deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y) := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
              (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ (interiorContraction D.coordU y)) = _
          rw [h2'']
        rw [h1'', h3'']
      have hp_smul : projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) (ζ • y) =
          ζ • projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y := by
        rw [← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul]
      rw [map_sub, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hL_fix,
          ← projKer_deckDeRhamAlg D ζ hζ, heig, hp_smul, smul_assoc, smul_sub]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlhs_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(1 - 3 * (m : K))⁻¹ • deckProjAlg ζ hζ ζ z, ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), smul_comm]
  · change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1)) -
      ω.1.1 = _
    have hi0 : interiorContraction (locSmooth D f hLoc).coordU ω.1.1 = 0 :=
      interiorContraction_mem_exteriorPower_zero _ ω.1.2
    have hLω : CubicExt.uElem (h := f h) •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1) =
        CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 := by
      rw [lieDeriv_apply, hi0, map_zero, add_zero]
    rw [hLω]
    have hcalc : CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 =
        (1 - 3 * (m : K)) • ω.1.1 +
          (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by
      have hsplit_ω : projKer (locSmooth D f hLoc).coordU
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) ω.1.1 = ω.1.1 := by
        have hs := projKer_add_wedge_contraction (locSmooth D f hLoc).coordU
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) ω.1.1
        rwa [hi0, mul_zero, add_zero] at hs
      have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
      rw [map_sub, Algebra.smul_def (CubicExt.uElem (h := h)), map_mul, deRhamAlgMap_algebraMap,
          CubicExt.map_uElem, ← Algebra.smul_def, ← loc_lieDeriv D f hLoc, ← loc_projKer D f hLoc,
          Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h), map_mul, deRhamAlgMap_algebraMap,
          CubicExt.map_ofBase, ← Algebra.smul_def] at hloc_z
      have hLmul : CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 =
          -(3 * (m : K)) • ω.1.1 +
            (hInvB f hLoc) ^ m • (CubicExt.uElem (h := f h) •
              lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y)) := by
        conv_lhs => rw [h1, Algebra.smul_def ((hInvB f hLoc) ^ m)]
        rw [lieDeriv_mul, smul_add, ← smul_mul_assoc, u_mul_lieDeriv_hInvB_pow D f hLoc m,
            smul_mul_assoc, ← Algebra.smul_def ((hInvB f hLoc) ^ m), ← h1,
            ← Algebra.smul_def ((hInvB f hLoc) ^ m),
            smul_comm (CubicExt.uElem (h := f h)) ((hInvB f hLoc) ^ m)]
      rw [hLmul]
      have hterm2 : (hInvB f hLoc) ^ m • (CubicExt.uElem (h := f h) •
            lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y)) =
          ω.1.1 + (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by
        have hstep : CubicExt.uElem (h := f h) •
              lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y) =
            projKer (locSmooth D f hLoc).coordU
              (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) (deRhamAlgMap (CubicExt.map f) y) +
            CubicExt.ofBase (K := K) (f h) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) :=
          eq_add_of_sub_eq' hloc_z
        rw [hstep, smul_add, ← map_smul, ← h1, hsplit_ω, smul_smul,
            show m = (m - 1) + 1 by omega, pow_succ, mul_assoc,
            mul_comm (hInvB f hLoc), hB_mul_hInvB, mul_one, Nat.add_sub_cancel]
      rw [hterm2, ← add_assoc, sub_smul, one_smul, neg_smul]
      abel
    rw [hcalc, smul_add, smul_smul, inv_mul_cancel₀ (one_sub_three_mul_ne_zero m), one_smul,
        add_sub_cancel_left, map_smul, smul_comm]

/-- **THE MASTER POLE-ORDER HOMOTOPY IDENTITY (degree `p + 1`):**
For every `m ≥ 1`, `p : ℕ`, and `ω ∈ F_m Ω^{p+1}[ζ]`,
`d(H_m ω) + H_m(d ω) - ω ∈ F_{m - 1} Ω^{p+1}[ζ]`! -/
theorem poleFiltration_homotopy_succ (m : ℕ) (hm : 1 ≤ m) (p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1))}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m (p + 1)) :
    (show eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1)) from
        (eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)
          (poleHomotopyOp D f hLoc ζ hζ m p ω)) +
      poleHomotopyOp D f hLoc ζ hζ m (p + 1)
        ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1)) ω) -
      ω ∈ poleFiltration f hLoc ζ hζ (m - 1) (p + 1) := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_mul_lieDeriv_sub_projKer_mem_h D ζ hζ (p + 1) hy heig
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlhs_eig : deckDeRhamAlg ζ hζ
        (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) =
        ζ • (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) := by
      have hL_fix : deckDeRhamAlg ζ hζ (lieDeriv D.coordU y) = lieDeriv D.coordU y := by
        rw [lieDeriv_apply, map_add]
        have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
        have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
            ζ • deRhamTotalDiff K (CubicExt h) y := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
          rw [heig, map_smul]
        have h1' := interiorContraction_deckDeRhamAlg D ζ hζ (deRhamTotalDiff K (CubicExt h) y)
        rw [hdy_eig, ← algebraMap_smul (CubicExt h) ζ (deRhamTotalDiff K (CubicExt h) y),
            map_smul, algebraMap_smul] at h1'
        have h2' := interiorContraction_deckDeRhamAlg D ζ hζ y
        rw [heig, ← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul] at h2'
        have h2'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
            interiorContraction D.coordU y := smul_right_injective _ hζne h2'.symm
        have h1'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y)) =
            interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y) :=
          smul_right_injective _ hζne h1'.symm
        have h3'' : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) =
            deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y) := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
              (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ (interiorContraction D.coordU y)) = _
          rw [h2'']
        rw [h1'', h3'']
      have hp_smul : projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) (ζ • y) =
          ζ • projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y := by
        rw [← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul]
      rw [map_sub, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hL_fix,
          ← projKer_deckDeRhamAlg D ζ hζ, heig, hp_smul, smul_assoc, smul_sub]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlhs_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(1 - 3 * (m : K))⁻¹ • deckProjAlg ζ hζ ζ z, ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), smul_comm]
  · change deRhamTotalDiff K (CubicExt (f h))
        ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1)) +
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1)) -
      ω.1.1 = _
    let Bh := CubicExt (f h)
    let du := KaehlerDifferential.D K Bh CubicExt.uElem
    -- `d(u • ι_u ω) + u • ι_u(d ω) = du * ι_u(ω) + u • L_u(ω)`!
    have hcartan :
        deRhamTotalDiff K Bh (CubicExt.uElem (h := f h) • interiorContraction (locSmooth D f hLoc).coordU ω.1.1) +
          CubicExt.uElem (h := f h) • interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K Bh ω.1.1) =
        ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1 +
          CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 := by
      rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
          ← Algebra.smul_def, lieDeriv_apply, smul_add]
      abel
    have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
    rw [map_sub, Algebra.smul_def (CubicExt.uElem (h := h)), map_mul, deRhamAlgMap_algebraMap,
        CubicExt.map_uElem, ← Algebra.smul_def, ← loc_lieDeriv D f hLoc, ← loc_projKer D f hLoc,
        Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h), map_mul, deRhamAlgMap_algebraMap,
        CubicExt.map_ofBase, ← Algebra.smul_def] at hloc_z
    have hLmul : CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 =
        -(3 * (m : K)) • ω.1.1 +
          (hInvB f hLoc) ^ m • (CubicExt.uElem (h := f h) •
            lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y)) := by
      conv_lhs => rw [h1, Algebra.smul_def ((hInvB f hLoc) ^ m)]
      rw [lieDeriv_mul, smul_add, ← smul_mul_assoc, u_mul_lieDeriv_hInvB_pow D f hLoc m,
          smul_mul_assoc, ← Algebra.smul_def ((hInvB f hLoc) ^ m), ← h1,
          ← Algebra.smul_def ((hInvB f hLoc) ^ m),
          smul_comm (CubicExt.uElem (h := f h)) ((hInvB f hLoc) ^ m)]
    have hterm2 : (hInvB f hLoc) ^ m • (CubicExt.uElem (h := f h) •
          lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y)) =
        projKer (locSmooth D f hLoc).coordU du ω.1.1 +
          (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by
      have hstep : CubicExt.uElem (h := f h) •
            lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) y) =
          projKer (locSmooth D f hLoc).coordU du (deRhamAlgMap (CubicExt.map f) y) +
          CubicExt.ofBase (K := K) (f h) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) :=
        eq_add_of_sub_eq' hloc_z
      rw [hstep, smul_add, ← map_smul, ← h1, smul_smul,
          show m = (m - 1) + 1 by omega, pow_succ, mul_assoc,
          mul_comm (hInvB f hLoc), hB_mul_hInvB, mul_one, Nat.add_sub_cancel]
    have hsum :
        ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1 +
          CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 =
        (1 - 3 * (m : K)) • ω.1.1 +
          (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by
      have hsplit := projKer_add_wedge_contraction (locSmooth D f hLoc).coordU du ω.1.1
      rw [hLmul, hterm2, sub_smul, one_smul, neg_smul]
      have hsplit' : projKer (locSmooth D f hLoc).coordU du ω.1.1 +
          ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1 = ω.1.1 := hsplit
      have hrearr :
          ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1 +
            (-((3 * (m : K)) • ω.1.1) +
              (projKer (locSmooth D f hLoc).coordU du ω.1.1 +
                (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z))) =
          (projKer (locSmooth D f hLoc).coordU du ω.1.1 +
            ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1) -
            (3 * (m : K)) • ω.1.1 +
            (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by abel
      rw [hrearr, hsplit']
    rw [map_smul, ← smul_add, hcartan, hsum, smul_add, smul_smul,
        inv_mul_cancel₀ (one_sub_three_mul_ne_zero m), one_smul, add_sub_cancel_left,
        map_smul, smul_comm]

/-- Degree-`p` object of the graded pole-order quotient `Gr_m Q^• = F_m / F_{m - 1}`. -/
abbrev gradedPoleSub (m p : ℕ) :
    Submodule K (poleFiltration f hLoc ζ hζ m p) :=
  (poleFiltration f hLoc ζ hζ (m - 1) p).comap (poleFiltration f hLoc ζ hζ m p).subtype

include D in
/-- Differential `d` on the graded pole-order quotient `Gr_m Q^• = F_m / F_{m - 1}` (`m ≥ 1`). -/
def gradedPoleDiff (m p : ℕ) :
    ((poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p) →ₗ[K]
    ((poleFiltration f hLoc ζ hζ m (p + 1)) ⧸ gradedPoleSub f hLoc ζ hζ m (p + 1)) :=
  let dMap : poleFiltration f hLoc ζ hζ m p →ₗ[K] poleFiltration f hLoc ζ hζ m (p + 1) :=
    { toFun := fun x =>
        ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) x.1,
          poleFiltration_diff D f hLoc ζ hζ m p x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x.1) }
  Submodule.mapQ (gradedPoleSub f hLoc ζ hζ m p) (gradedPoleSub f hLoc ζ hζ m (p + 1)) dMap
    (fun _x hx' => poleFiltration_diff D f hLoc ζ hζ (m - 1) p hx')

include D in
/-- The graded pole-order quotient complex `Gr_m Q^• = F_m / F_{m - 1}` (`m ≥ 1`). -/
def gradedPoleComplex (m : ℕ) (_hm : 1 ≤ m) : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => (poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p)
    (fun p => gradedPoleDiff D f hLoc ζ hζ m p)
    (fun p => by
      refine LinearMap.ext fun q => ?_
      induction q using Submodule.Quotient.induction_on with | H x =>
      let y2 : poleFiltration f hLoc ζ hζ m (p + 2) :=
        ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1))
            ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) x.1),
          poleFiltration_diff D f hLoc ζ hζ m (p + 1) (poleFiltration_diff D f hLoc ζ hζ m p x.2)⟩
      change Submodule.Quotient.mk y2 = 0
      have hdd : y2.1 = 0 :=
        LinearMap.congr_fun
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d_comp_d (Int.ofNat p)) x.1
      rw [Submodule.Quotient.mk_eq_zero]
      change y2.1 ∈ poleFiltration f hLoc ζ hζ (m - 1) (p + 2)
      rw [hdd]; exact Submodule.zero_mem _)

include D in
/-- Induced contracting homotopy `H_pole` on `Gr_m Q^•` (`m ≥ 1`). -/
def gradedPoleHomotopy (m : ℕ) (_hm : 1 ≤ m) (p : ℕ) :
    ((poleFiltration f hLoc ζ hζ m (p + 1)) ⧸ gradedPoleSub f hLoc ζ hζ m (p + 1)) →ₗ[K]
    ((poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p) :=
  let hMap : poleFiltration f hLoc ζ hζ m (p + 1) →ₗ[K] poleFiltration f hLoc ζ hζ m p :=
    { toFun := fun x =>
        ⟨poleHomotopyOp D f hLoc ζ hζ m p x.1,
          poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m p x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x.1) }
  Submodule.mapQ (gradedPoleSub f hLoc ζ hζ m (p + 1)) (gradedPoleSub f hLoc ζ hζ m p) hMap
    (fun _x hx' => poleHomotopyOp_mem_filtration D f hLoc ζ hζ m (m - 1) p hx')

include D in
/-- **Explicit Contracting Homotopy on `Gr_m Q^•` (`m ≥ 1`):**
`H_pole ∘ d = id` in degree `0`, and `d ∘ H_pole + H_pole ∘ d = id` in every degree `p + 1`! -/
theorem gradedPoleHomotopy_eq_id (m : ℕ) (hm : 1 ≤ m) :
    (gradedPoleHomotopy D f hLoc ζ hζ m hm 0).comp
        (gradedPoleDiff D f hLoc ζ hζ m 0) = LinearMap.id ∧
    ∀ p : ℕ,
      (gradedPoleDiff D f hLoc ζ hζ m p).comp
          (gradedPoleHomotopy D f hLoc ζ hζ m hm p) +
        (gradedPoleHomotopy D f hLoc ζ hζ m hm (p + 1)).comp
          (gradedPoleDiff D f hLoc ζ hζ m (p + 1)) = LinearMap.id := by
  constructor
  · refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with | H x =>
    let lhs : poleFiltration f hLoc ζ hζ m 0 :=
      ⟨poleHomotopyOp D f hLoc ζ hζ m 0
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d 0 x.1),
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m 0 (poleFiltration_diff D f hLoc ζ hζ m 0 x.2)⟩
    change Submodule.Quotient.mk lhs = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    exact poleFiltration_homotopy_zero D f hLoc ζ hζ m hm x.2
  · intro p
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with | H x =>
    let t1 : poleFiltration f hLoc ζ hζ m (p + 1) :=
      ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)
          (poleHomotopyOp D f hLoc ζ hζ m p x.1),
        poleFiltration_diff D f hLoc ζ hζ m p (poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m p x.2)⟩
    let t2 : poleFiltration f hLoc ζ hζ m (p + 1) :=
      ⟨poleHomotopyOp D f hLoc ζ hζ m (p + 1)
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1)) x.1),
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m (p + 1)
          (poleFiltration_diff D f hLoc ζ hζ m (p + 1) x.2)⟩
    change Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) t1 +
        Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) t2 =
      Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) x
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    exact poleFiltration_homotopy_succ D f hLoc ζ hζ m hm p x.2

include D hLoc in
/-- **Affine Cyclic-Cover Pole-Order Quasi-Isomorphism:**
For any smooth chart `D : SmoothCoordData K A h r` with `h` a non-zero-divisor in `A` and
localization `f : A →ₐ[K] Ah` inverting `h`, the restriction map on the `ζ`-eigenspace
`Ω•_{CubicExt h / K}[ζ] → Ω•_{CubicExt (f h) / K}[ζ]` is a **quasi-isomorphism**! -/
theorem affine_cyclic_pole_isQuasiIso
    (hreg : ∀ a : A, h * a = 0 → a = 0) :
    (eigenChainMap
      (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
      (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
      (deRhamComplexMap (CubicExt.map (h := h) f))
      (by
        dsimp only [deckDeRhamChain]
        rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
        congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut])
      ζ).IsQuasiIso := by
  let φ := eigenChainMap
    (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
    (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
    (deRhamComplexMap (CubicExt.map (h := h) f))
    (by
      dsimp only [deckDeRhamChain]
      rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
      congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut]) ζ
  let C₁ := eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ
  let C₂ := eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ
  let E₁ (p : ℕ) := eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)
  let E₂ (p : ℕ) := eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)
  let d₁ (p : ℕ) : E₁ p →ₗ[K] E₁ (p + 1) := C₁.d (Int.ofNat p)
  let d₂ (p : ℕ) : E₂ p →ₗ[K] E₂ (p + 1) := C₂.d (Int.ofNat p)
  have hd₂_comp : ∀ (p : ℕ) (x : E₂ p), d₂ (p + 1) (d₂ p x) = 0 := fun p x =>
    LinearMap.congr_fun (C₂.d_comp_d (Int.ofNat p)) x
  have hinj_alg := deRhamAlgMap_cubicMap_injective D f hLoc hreg
  have hinj_φ : ∀ p : ℕ, Function.Injective (φ.f (Int.ofNat p)) := fun p x y hxy =>
    Subtype.ext (Subtype.ext (hinj_alg (congrArg (fun z => z.1.1) hxy)))
  have hF0_iff : ∀ (p : ℕ) (ω : E₂ p),
      ω ∈ poleFiltration f hLoc ζ hζ 0 p ↔ ∃ y : E₁ p, φ.f (Int.ofNat p) y = ω := by
    intro p ω
    constructor
    · rintro ⟨y, hy, heig, h1⟩
      let y' : (deRhamComplex K (CubicExt h)).obj (Int.ofNat p) := ⟨y, hy⟩
      refine ⟨⟨y', (mem_eigenSubmodule_iff (deRhamComplex K (CubicExt h))
          (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) y').mpr (Subtype.ext heig)⟩,
        Subtype.ext (Subtype.ext ?_)⟩
      change deRhamAlgMap (CubicExt.map f) y = ω.1.1
      rw [h1, pow_zero, one_smul]
    · rintro ⟨y, rfl⟩
      refine ⟨y.1.1, y.1.2,
        congrArg Subtype.val ((mem_eigenSubmodule_iff _ _ _ _ y.1).mp y.2), ?_⟩
      rw [pow_zero, one_smul]; rfl
  -- Downward induction lemma 1a (`p = 0`): every `0`-cocycle in `F_m` already lies in `F_0`!
  have hred_cocycle_zero : ∀ (m : ℕ) (ω : E₂ 0),
      d₂ 0 ω = 0 → ω ∈ poleFiltration f hLoc ζ hζ m 0 →
      ω ∈ poleFiltration f hLoc ζ hζ 0 0 := by
    intro m
    induction m with
    | zero => intro ω _ hmem; exact hmem
    | succ k ih =>
      intro ω hω hmem
      have hdrop : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 ω) - ω ∈
          poleFiltration f hLoc ζ hζ k 0 :=
        poleFiltration_homotopy_zero D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) hmem
      have hz : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 ω) = 0 := by
        rw [hω]; exact map_zero _
      rw [hz, zero_sub] at hdrop
      have hmemk : ω ∈ poleFiltration f hLoc ζ hζ k 0 := by
        simpa using Submodule.neg_mem _ hdrop
      exact ih ω hω hmemk
  -- Downward induction lemma 1b (`p = p' + 1`): every cocycle in `F_m` is cohomologous to one in `F_0`!
  have hred_cocycle_succ : ∀ (p' m : ℕ) (ω : E₂ (p' + 1)),
      d₂ (p' + 1) ω = 0 → ω ∈ poleFiltration f hLoc ζ hζ m (p' + 1) →
      ∃ ω₀ : E₂ (p' + 1), ω₀ ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) ∧
        d₂ (p' + 1) ω₀ = 0 ∧ ∃ η : E₂ p', ω - ω₀ = d₂ p' η := by
    intro p' m
    induction m with
    | zero =>
      intro ω hω hmem
      exact ⟨ω, hmem, hω, 0, by rw [sub_self, map_zero]⟩
    | succ k ih =>
      intro ω hω hmem
      let η₁ : E₂ p' := poleHomotopyOp D f hLoc ζ hζ (k + 1) p' ω
      have hdrop : d₂ p' η₁ + poleHomotopyOp D f hLoc ζ hζ (k + 1) (p' + 1) (d₂ (p' + 1) ω) - ω ∈
          poleFiltration f hLoc ζ hζ k (p' + 1) :=
        poleFiltration_homotopy_succ D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) p' hmem
      have hz : poleHomotopyOp D f hLoc ζ hζ (k + 1) (p' + 1) (d₂ (p' + 1) ω) = 0 := by
        rw [hω]; exact map_zero _
      rw [hz, add_zero] at hdrop
      let ω₁ : E₂ (p' + 1) := ω - d₂ p' η₁
      have hω₁_mem : ω₁ ∈ poleFiltration f hLoc ζ hζ k (p' + 1) := by
        have : ω₁ = -(d₂ p' η₁ - ω) := by dsimp only [ω₁]; abel
        rw [this]; exact Submodule.neg_mem _ hdrop
      have hω₁_cyc : d₂ (p' + 1) ω₁ = 0 := by
        dsimp only [ω₁]; rw [map_sub, hω, hd₂_comp p' η₁, sub_self]
      obtain ⟨ω₀, hω₀_mem, hω₀_cyc, η₂, hdiff⟩ := ih ω₁ hω₁_cyc hω₁_mem
      refine ⟨ω₀, hω₀_mem, hω₀_cyc, η₁ + η₂, ?_⟩
      rw [map_add]
      have : ω - ω₀ = (ω - ω₁) + (ω₁ - ω₀) := by abel
      rw [this, hdiff]; dsimp only [ω₁]; abel
  -- Key downward induction lemma 2 (for injectivity): if `η ∈ F_m` has `d η ∈ F_0`, then `∃ η₀ ∈ F_0, d η₀ = d η`!
  have hred_coboundary : ∀ (p' m : ℕ) (η : E₂ p'),
      η ∈ poleFiltration f hLoc ζ hζ m p' →
      d₂ p' η ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) →
      ∃ η₀ : E₂ p', η₀ ∈ poleFiltration f hLoc ζ hζ 0 p' ∧
        d₂ p' η₀ = d₂ p' η := by
    intro p' m
    induction m with
    | zero => intro η hη _; exact ⟨η, hη, rfl⟩
    | succ k ih =>
      intro η hη hdη
      have hdηk : d₂ p' η ∈ poleFiltration f hLoc ζ hζ k (p' + 1) :=
        poleFiltration_le_of_le f hLoc ζ hζ (Nat.zero_le k) (p' + 1) hdη
      have hH_dη : poleHomotopyOp D f hLoc ζ hζ (k + 1) p' (d₂ p' η) ∈
          poleFiltration f hLoc ζ hζ k p' :=
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ (k + 1) k p' hdηk
      cases p' with
      | zero =>
        have hdrop : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) - η ∈
            poleFiltration f hLoc ζ hζ k 0 :=
          poleFiltration_homotopy_zero D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) hη
        have hηk : η ∈ poleFiltration f hLoc ζ hζ k 0 := by
          have : η = poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) -
              (poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) - η) := by abel
          rw [this]; exact Submodule.sub_mem _ hH_dη hdrop
        exact ih η hηk hdη
      | succ p'' =>
        have hdrop : d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η) +
              poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) - η ∈
            poleFiltration f hLoc ζ hζ k (p'' + 1) :=
          poleFiltration_homotopy_succ D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) p'' hη
        let η' : E₂ (p'' + 1) := η - d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η)
        have hη'k : η' ∈ poleFiltration f hLoc ζ hζ k (p'' + 1) := by
          have : η' = poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) -
              (d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η) +
                poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) - η) := by
            dsimp only [η']; abel
          rw [this]; exact Submodule.sub_mem _ hH_dη hdrop
        have hdη' : d₂ (p'' + 1) η' = d₂ (p'' + 1) η := by
          dsimp only [η']
          rw [map_sub, hd₂_comp p'' _, sub_zero]
        obtain ⟨η₀, hη₀_mem, hη₀_d⟩ := ih η' hη'k (by rw [hdη']; exact hdη)
        exact ⟨η₀, hη₀_mem, hη₀_d.trans hdη'⟩
  -- Now prove bijectivity of `φ.mapH n` for all `n : ℤ`!
  intro n
  cases n with
  | negSucc k =>
    have h1 : Subsingleton (C₁.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (Subtype.ext rfl); rw [this]⟩
    have h2 : Subsingleton (C₂.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (Subtype.ext rfl); rw [this]⟩
    exact ⟨fun _ _ _ => h1.elim _ _, fun _ => ⟨0, h2.elim _ _⟩⟩
  | ofNat p =>
    refine ⟨?_, ?_⟩
    · -- Injectivity on `H^p`:
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a, ha⟩
      have hda : C₁.d (Int.ofNat p) a = 0 := ha
      change φ.mapH (Int.ofNat p) (C₁.mkH (Int.ofNat p) a hda) = 0 at hc
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hc
      change C₁.mkH (Int.ofNat p) a hda = 0
      rw [KComplex.mkH_eq_zero_iff]
      cases p with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hφa : φ.f 0 a = 0 := by
          have : C₂.dEq (sub_add_cancel (0 : ℤ) 1) y = 0 := by
            have : y = 0 := Subtype.ext rfl
            rw [this, map_zero]
          exact hy.symm.trans this
        have ha0 : a = 0 := hinj_φ 0 (hφa.trans (map_zero _).symm)
        refine ⟨0, by rw [map_zero, ha0]⟩
      | succ p' =>
        have hc' : φ.f (Int.ofNat (p' + 1)) a ∈ C₂.boundaries (Int.ofNat p' + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨η, hη⟩ := hc'
        obtain ⟨m, hηm⟩ := poleFiltration_exhaust D f hLoc ζ hζ p' η
        have hdη0 : d₂ p' η ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) := by
          have hη' : d₂ p' η = φ.f (Int.ofNat (p' + 1)) a := hη
          rw [hη']
          exact (hF0_iff (p' + 1) (φ.f (Int.ofNat (p' + 1)) a)).mpr ⟨a, rfl⟩
        obtain ⟨η₀, hη₀_mem, hη₀_d⟩ := hred_coboundary p' m η hηm hdη0
        obtain ⟨α, hα⟩ := (hF0_iff p' η₀).mp hη₀_mem
        let α' : C₁.obj (Int.ofNat p') := α
        refine (KComplex.mem_boundaries_succ_iff C₁ p' a).mpr ⟨α', hinj_φ (p' + 1) ?_⟩
        have hcomm : φ.f (Int.ofNat (p' + 1)) (C₁.d (Int.ofNat p') α') = d₂ p' (φ.f (Int.ofNat p') α') :=
          (φ.comm_apply (Int.ofNat p') α').symm
        change φ.f (Int.ofNat (p' + 1)) (C₁.d (Int.ofNat p') α') = φ.f (Int.ofNat (p' + 1)) a
        rw [hcomm, show φ.f (Int.ofNat p') α' = η₀ from hα, hη₀_d]
        exact hη
    · -- Surjectivity on `H^p`:
      intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨ω, hω⟩
      obtain ⟨m, hωm⟩ := poleFiltration_exhaust D f hLoc ζ hζ p ω
      cases p with
      | zero =>
        have hω0 : ω ∈ poleFiltration f hLoc ζ hζ 0 0 := hred_cocycle_zero m ω hω hωm
        obtain ⟨a, ha⟩ := (hF0_iff 0 ω).mp hω0
        let a' : C₁.obj (Int.ofNat 0) := a
        have hda : C₁.d (Int.ofNat 0) a' = 0 := by
          apply hinj_φ 1
          have hcomm : φ.f (Int.ofNat 1) (C₁.d (Int.ofNat 0) a') = d₂ 0 (φ.f (Int.ofNat 0) a') :=
            (φ.comm_apply (Int.ofNat 0) a').symm
          rw [hcomm, show φ.f (Int.ofNat 0) a' = ω from ha, show d₂ 0 ω = 0 from hω, map_zero]
          rfl
        refine ⟨C₁.mkH (Int.ofNat 0) a' hda, ?_⟩
        change φ.mapH (Int.ofNat 0) (C₁.mkH (Int.ofNat 0) a' hda) = Submodule.Quotient.mk ⟨ω, hω⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change φ.f (Int.ofNat 0) a' - ω ∈ C₂.boundaries (Int.ofNat 0)
        rw [show φ.f (Int.ofNat 0) a' = ω from ha, sub_self]; exact Submodule.zero_mem _
      | succ p' =>
        obtain ⟨ω₀, hω₀_mem, hω₀_cyc, η, hdiff⟩ := hred_cocycle_succ p' m ω hω hωm
        obtain ⟨a, ha⟩ := (hF0_iff (p' + 1) ω₀).mp hω₀_mem
        let a' : C₁.obj (Int.ofNat (p' + 1)) := a
        have hda : C₁.d (Int.ofNat (p' + 1)) a' = 0 := by
          apply hinj_φ (p' + 2)
          have hcomm : φ.f (Int.ofNat (p' + 2)) (C₁.d (Int.ofNat (p' + 1)) a') =
              d₂ (p' + 1) (φ.f (Int.ofNat (p' + 1)) a') :=
            (φ.comm_apply (Int.ofNat (p' + 1)) a').symm
          rw [hcomm, show φ.f (Int.ofNat (p' + 1)) a' = ω₀ from ha, hω₀_cyc, map_zero]
          rfl
        refine ⟨C₁.mkH (Int.ofNat (p' + 1)) a' hda, ?_⟩
        change φ.mapH (Int.ofNat (p' + 1)) (C₁.mkH (Int.ofNat (p' + 1)) a' hda) =
          Submodule.Quotient.mk ⟨ω, hω⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change φ.f (Int.ofNat (p' + 1)) a' - ω ∈ C₂.boundaries (Int.ofNat p' + 1)
        rw [show φ.f (Int.ofNat (p' + 1)) a' = ω₀ from ha, KComplex.mem_boundaries_succ_iff]
        refine ⟨-η, ?_⟩
        let ω' : E₂ (p' + 1) := ω
        have hdiff' : ω' - ω₀ = d₂ p' η := hdiff
        change d₂ p' (-η) = ω₀ - ω'
        rw [map_neg, ← hdiff', neg_sub]

end AffinePoleOrder

/-! ### Part 4d: Étale Case (`IsUnit h`), Local `Tr_π` & Twisted Connection `∇_{1/3}` -/

section EtaleCyclicCase

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

/-- When `h` and `3` are units in `A`, `CubicExt h = A[u]/(u³ + h)` is **formally étale**
over `A` (elementary Hensel lift in 30 lines!). -/
theorem CubicExt.formallyEtale_of_isUnit {A : Type u} [CommRing A] {h : A}
    (h3A : IsUnit (3 : A)) (hu : IsUnit h) :
    Algebra.FormallyEtale A (CubicExt h) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro C _ _ I hI
  have hI_sq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := fun x hx y hy => by
    have hmem : x * y ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hx hy
    rwa [hI, Ideal.mem_bot] at hmem
  have h3_unit : IsUnit (3 : C) := by
    simpa [map_ofNat] using h3A.map (algebraMap A C)
  have hhC_unit : IsUnit (algebraMap A C h) := hu.map (algebraMap A C)
  -- Helper: any `c ∈ C` with `c³ + h = 0` determines an `A`-alg hom `CubicExt h →ₐ[A] C`!
  have hmk_alg : ∀ (c : C) (hc : c ^ 3 + algebraMap A C h = 0),
      ∃ f : CubicExt h →ₐ[A] C, f CubicExt.uElem = c := fun c hc => by
    have hc3 : c ^ 3 = -algebraMap A C h := eq_neg_of_add_eq_zero_left hc
    have hc4 : c ^ 4 = -(algebraMap A C h * c) := by rw [pow_succ, hc3]; ring
    refine ⟨{
      toFun := fun x => algebraMap A C x.p0 + algebraMap A C x.p1 * c + algebraMap A C x.p2 * c ^ 2
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp only [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add]; ring
      map_mul' := fun x y => by
        simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul]
        have hexp :
            (algebraMap A C x.p0 + algebraMap A C x.p1 * c + algebraMap A C x.p2 * c ^ 2) *
              (algebraMap A C y.p0 + algebraMap A C y.p1 * c + algebraMap A C y.p2 * c ^ 2) =
            (algebraMap A C x.p0 * algebraMap A C y.p0 +
              c ^ 3 * (algebraMap A C x.p1 * algebraMap A C y.p2 + algebraMap A C x.p2 * algebraMap A C y.p1)) +
            (algebraMap A C x.p0 * algebraMap A C y.p1 + algebraMap A C x.p1 * algebraMap A C y.p0) * c +
              c ^ 4 * (algebraMap A C x.p2 * algebraMap A C y.p2) +
            (algebraMap A C x.p0 * algebraMap A C y.p2 + algebraMap A C x.p1 * algebraMap A C y.p1 +
              algebraMap A C x.p2 * algebraMap A C y.p0) * c ^ 2 := by ring
        rw [hexp, hc3, hc4]; ring
      commutes' := fun a => by
        change algebraMap A C a + algebraMap A C 0 * c + algebraMap A C 0 * c ^ 2 = algebraMap A C a
        simp }, by simp [CubicExt.uElem]⟩
  constructor
  · -- Injectivity of `(mkₐ A I).comp`
    intro f₁ f₂ hf
    let c₁ := f₁ CubicExt.uElem
    let c₂ := f₂ CubicExt.uElem
    have hc1 : c₁ ^ 3 + algebraMap A C h = 0 := by
      have := congrArg f₁ (CubicExt.uElem_cube_add_h (h := h))
      rw [map_add, map_pow, map_zero, AlgHom.commutes] at this
      exact this
    have hc2 : c₂ ^ 3 + algebraMap A C h = 0 := by
      have := congrArg f₂ (CubicExt.uElem_cube_add_h (h := h))
      rw [map_add, map_pow, map_zero, AlgHom.commutes] at this
      exact this
    have hdiff_mem : c₁ - c₂ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hf CubicExt.uElem
    have hdiff_sq : (c₁ - c₂) ^ 2 = 0 := by rw [sq]; exact hI_sq _ hdiff_mem _ hdiff_mem
    have hcube : 3 * c₂ ^ 2 * (c₁ - c₂) = 0 := by
      calc
        3 * c₂ ^ 2 * (c₁ - c₂)
          = (c₂ + (c₁ - c₂)) ^ 3 - c₂ ^ 3 - (3 * c₂ + (c₁ - c₂)) * (c₁ - c₂) ^ 2 := by ring
        _ = (c₁ ^ 3 + algebraMap A C h) - (c₂ ^ 3 + algebraMap A C h) -
              (3 * c₂ + (c₁ - c₂)) * 0 := by rw [hdiff_sq]; ring
        _ = 0 := by rw [hc1, hc2]; ring
    have hc2_unit : IsUnit c₂ := by
      have hcu : IsUnit (c₂ ^ 3) := by
        rw [eq_neg_of_add_eq_zero_left hc2]; exact hhC_unit.neg
      exact (isUnit_pow_iff (by norm_num : 3 ≠ 0)).mp hcu
    have h3c2_unit : IsUnit (3 * c₂ ^ 2) := h3_unit.mul (hc2_unit.pow 2)
    have hc_eq : c₁ = c₂ := sub_eq_zero.mp (h3c2_unit.mul_right_eq_zero.mp hcube)
    ext x
    rw [CubicExt.mk_eq_decomp x]
    simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    rw [show f₁ CubicExt.uElem = c₁ from rfl, show f₂ CubicExt.uElem = c₂ from rfl, hc_eq]
  · -- Surjectivity of `(mkₐ A I).comp`: Hensel lift `c = c₀ + δ`!
    intro g
    obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (g CubicExt.uElem)
    let ε : C := c₀ ^ 3 + algebraMap A C h
    have hε_mem : ε ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hg := congrArg g (CubicExt.uElem_cube_add_h (h := h))
      change Ideal.Quotient.mk I (c₀ ^ 3 + algebraMap A C h) = 0
      rw [map_add, map_pow, hc₀]
      have : Ideal.Quotient.mk I (algebraMap A C h) = g (algebraMap A (CubicExt h) h) := by
        rw [AlgHom.commutes]; rfl
      rw [this, ← map_pow, ← map_add, hg, map_zero]
    have hε_sq : ε ^ 2 = 0 := by rw [sq]; exact hI_sq _ hε_mem _ hε_mem
    -- `-h` is a unit, so `c₀^3 = -h + ε` is a unit, hence `c₀` and `3 c₀^2` are units!
    have hnegh_unit : IsUnit (-algebraMap A C h) := hhC_unit.neg
    let u_nh : Cˣ := hnegh_unit.unit
    have hc₀3_unit : IsUnit (c₀ ^ 3) := by
      refine IsUnit.of_mul_eq_one ((↑u_nh⁻¹ : C) * (1 - (↑u_nh⁻¹ : C) * ε)) ?_
      have hc₀3 : c₀ ^ 3 = (u_nh : C) + ε := by
        change c₀ ^ 3 = -algebraMap A C h + (c₀ ^ 3 + algebraMap A C h); ring
      rw [hc₀3]
      calc
        ((u_nh : C) + ε) * ((↑u_nh⁻¹ : C) * (1 - (↑u_nh⁻¹ : C) * ε))
          = ((u_nh : C) * (↑u_nh⁻¹ : C)) * (1 - (↑u_nh⁻¹ : C) * ε) +
            (↑u_nh⁻¹ : C) * ε - (↑u_nh⁻¹ : C) ^ 2 * ε ^ 2 := by ring
        _ = 1 * (1 - (↑u_nh⁻¹ : C) * ε) + (↑u_nh⁻¹ : C) * ε - (↑u_nh⁻¹ : C) ^ 2 * 0 := by
          rw [Units.mul_inv, hε_sq]
        _ = 1 := by ring
    have hc₀_unit : IsUnit c₀ := (isUnit_pow_iff (by norm_num : 3 ≠ 0)).mp hc₀3_unit
    let u3 : Cˣ := (h3_unit.mul (hc₀_unit.pow 2)).unit
    let δ : C := -((↑u3⁻¹ : C) * ε)
    have hδ_mem : δ ∈ I := I.neg_mem (I.mul_mem_left _ hε_mem)
    have hδ_sq : δ ^ 2 = 0 := by rw [sq]; exact hI_sq _ hδ_mem _ hδ_mem
    have h3δ : 3 * c₀ ^ 2 * δ = -ε := by
      have hu3_val : (u3 : C) = 3 * c₀ ^ 2 := rfl
      calc
        3 * c₀ ^ 2 * δ = -(((u3 : C) * (↑u3⁻¹ : C)) * ε) := by rw [hu3_val]; dsimp only [δ]; ring
        _ = -(1 * ε) := by rw [Units.mul_inv]
        _ = -ε := by ring
    have hc_eq : (c₀ + δ) ^ 3 + algebraMap A C h = 0 := by
      calc
        (c₀ + δ) ^ 3 + algebraMap A C h
          = ε + 3 * c₀ ^ 2 * δ + (3 * c₀ + δ) * δ ^ 2 := by dsimp only [ε]; ring
        _ = ε + (-ε) + (3 * c₀ + δ) * 0 := by rw [h3δ, hδ_sq]
        _ = 0 := by ring
    obtain ⟨f, hf_u⟩ := hmk_alg (c₀ + δ) hc_eq
    refine ⟨f, ?_⟩
    ext x
    rw [CubicExt.mk_eq_decomp x]
    simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    have hu_eq : ((Ideal.Quotient.mkₐ A I).comp f) CubicExt.uElem = g CubicExt.uElem := by
      change Ideal.Quotient.mk I (f CubicExt.uElem) = g CubicExt.uElem
      rw [hf_u, map_add, hc₀, Ideal.Quotient.eq_zero_iff_mem.mpr hδ_mem, add_zero]
    rw [hu_eq]

/-- Free rank-3 `A`-linear decomposition of `Ω^p_{CubicExt h / K}` when `IsUnit h`:
`Ω^p_{A/K} × Ω^p_{A/K} × Ω^p_{A/K} ≃ₗ[A] Ω^p_{CubicExt h / K}` sending
`(ω₀, ω₁, ω₂) ↦ ofBase ω₀ + u • ofBase ω₁ + u² • ofBase ω₂`! -/
def etaleDeRhamTripleEquiv (hu : IsUnit h) (p : ℕ) :
    (deRhamModule K A p × deRhamModule K A p × deRhamModule K A p) ≃ₗ[A]
      deRhamModule K (CubicExt h) p := by
  have h3A : IsUnit (3 : A) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa [map_ofNat] using h3K.map (algebraMap K A)
  haveI : Algebra.FormallyEtale A (CubicExt h) := CubicExt.formallyEtale_of_isUnit h3A hu
  let eTriple : (deRhamModule K A p × deRhamModule K A p × deRhamModule K A p) ≃ₗ[A]
      (CubicExt h ⊗[A] deRhamModule K A p) :=
    LinearEquiv.ofLinearMap
      { toFun := fun t =>
          (1 : CubicExt h) ⊗ₜ[A] t.1 +
          CubicExt.uElem ⊗ₜ[A] t.2.1 +
          (CubicExt.uElem ^ 2) ⊗ₜ[A] t.2.2
        map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]; abel
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, TensorProduct.tmul_smul,
            smul_add] }
      (TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun ω => (b.p0 • ω, b.p1 • ω, b.p2 • ω)
              map_add' := fun ω₁ ω₂ =>
                Prod.ext (smul_add _ _ _) (Prod.ext (smul_add _ _ _) (smul_add _ _ _))
              map_smul' := fun a ω =>
                Prod.ext (smul_comm _ _ _) (Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)) }
          map_add' := fun b₁ b₂ => LinearMap.ext fun ω =>
            Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) (add_smul _ _ _))
          map_smul' := fun a b => LinearMap.ext fun ω => by
            have hp0 : (a • b).p0 = a * b.p0 := by
              change (CubicExt.ofBaseRingHom a * b).p0 = a * b.p0
              simp [CubicExt.ofBaseRingHom]
            have hp1 : (a • b).p1 = a * b.p1 := by
              change (CubicExt.ofBaseRingHom a * b).p1 = a * b.p1
              simp [CubicExt.ofBaseRingHom]
            have hp2 : (a • b).p2 = a * b.p2 := by
              change (CubicExt.ofBaseRingHom a * b).p2 = a * b.p2
              simp [CubicExt.ofBaseRingHom]
            exact Prod.ext (by change (a • b).p0 • ω = a • b.p0 • ω; rw [hp0, mul_smul])
              (Prod.ext (by change (a • b).p1 • ω = a • b.p1 • ω; rw [hp1, mul_smul])
                (by change (a • b).p2 • ω = a • b.p2 • ω; rw [hp2, mul_smul])) })
      (by
        apply TensorProduct.ext'
        intro b ω
        simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
        congr 1
        conv_rhs => rw [CubicExt.mk_eq_decomp b]
        simp only [Algebra.smul_def, mul_comm, one_mul])
      (by
        refine LinearMap.ext fun ⟨ω₀, ω₁, ω₂⟩ => ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, TensorProduct.lift.tmul, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2,
          CubicExt.uElem, pow_two, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          one_smul, zero_smul, mul_zero, mul_one, sub_zero, add_zero, zero_add, Prod.mk_add_mk])
  exact eTriple.trans ((deRhamModuleBaseChange K A (CubicExt h) p).restrictScalars A)

lemma etaleDeRhamTripleEquiv_apply (hu : IsUnit h) (p : ℕ)
    (ω₀ ω₁ ω₂ : deRhamModule K A p) :
    etaleDeRhamTripleEquiv (K := K) hu p (ω₀, ω₁, ω₂) =
      deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₀ +
      CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₁ +
      ((CubicExt.uElem (h := h)) ^ 2) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₂ := by
  have h3A : IsUnit (3 : A) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa [map_ofNat] using h3K.map (algebraMap K A)
  have : Algebra.FormallyEtale A (CubicExt h) := CubicExt.formallyEtale_of_isUnit h3A hu
  change deRhamModuleBaseChangeFwd K A (CubicExt h) p
      ((1 : CubicExt h) ⊗ₜ[A] ω₀ + CubicExt.uElem ⊗ₜ[A] ω₁ + (CubicExt.uElem ^ 2) ⊗ₜ[A] ω₂) = _
  rw [map_add, map_add, deRhamModuleBaseChangeFwd_tmul, deRhamModuleBaseChangeFwd_tmul,
      deRhamModuleBaseChangeFwd_tmul, one_smul]
  rfl

/-- **Étale Local `Tr_π` Isomorphism (`Ω^p_{A/K} ≃ₗ[K] Ω^p_{CubicExt h / K}[1]`):**
When `IsUnit h`, pullback `deRhamMap ofBase p` is a `K`-linear isomorphism onto the `1`-eigenspace! -/
def etale_tr_equiv (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd : deRhamModule K A p →ₗ[K]
      eigenSubmodule (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) :=
    { toFun := fun α =>
        let x : (deRhamComplex K B).obj (Int.ofNat p) := deRhamMap f p α
        ⟨x, (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
            (Int.ofNat p) x).mpr (by
          rw [one_smul]
          apply Subtype.ext
          change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
              (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
          rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase])⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x) }
  have hdeck_triple : ∀ (ω₀ ω₁ ω₂ : deRhamModule K A p),
      (deckDeRhamChain ζ hζ).f (Int.ofNat p) (etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂)) =
        etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) := fun ω₀ ω₁ ω₂ => by
    rw [etaleDeRhamTripleEquiv_apply, etaleDeRhamTripleEquiv_apply]
    apply Subtype.ext
    have hfix : ∀ α : deRhamModule K A p, deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 :=
      fun α => by
        change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
            (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
        rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
    change deckDeRhamAlg ζ hζ
      ((deRhamMap f p ω₀).1 + CubicExt.uElem • (deRhamMap f p ω₁).1 +
        CubicExt.uElem ^ 2 • (deRhamMap f p ω₂).1) =
      (deRhamMap f p ω₀).1 + CubicExt.uElem • (deRhamMap f p (ζ • ω₁)).1 +
        CubicExt.uElem ^ 2 • (deRhamMap f p (ζ ^ 2 • ω₂)).1
    simp only [map_add, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, hfix, smul_pow,
      map_smul, Submodule.coe_smul_of_tower, smul_assoc, smul_comm ζ (CubicExt.uElem (h := h)),
      smul_comm (ζ ^ 2) ((CubicExt.uElem (h := h)) ^ 2)]
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : etaleDeRhamTripleEquiv hu p (x, 0, 0) = etaleDeRhamTripleEquiv hu p (y, 0, 0) := by
      simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, add_zero]
      exact congrArg Subtype.val hxy
    exact congrArg Prod.fst ((etaleDeRhamTripleEquiv hu p).injective h1)
  · rintro ⟨ω, heig⟩
    obtain ⟨⟨ω₀, ω₁, ω₂⟩, hω⟩ := (etaleDeRhamTripleEquiv hu p).surjective ω
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
      (Int.ofNat p) ω).mp heig
    rw [one_smul, ← hω, hdeck_triple] at h1
    have htup := (etaleDeRhamTripleEquiv hu p).injective h1
    have hω1 : ζ • ω₁ = ω₁ := congrArg (fun t => t.2.1) htup
    have hω2 : ζ ^ 2 • ω₂ = ω₂ := congrArg (fun t => t.2.2) htup
    have hζne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hζ)
    have hζ2ne : ζ ^ 2 - 1 ≠ 0 := by
      intro h0
      have hsq : ζ ^ 2 = 1 := sub_eq_zero.mp h0
      have : ζ + 2 = 0 := by linear_combination hζ - hsq
      have hζv : ζ = -2 := eq_neg_of_add_eq_zero_left this
      rw [hζv] at hsq; norm_num at hsq
    have h10 : ω₁ = 0 := by
      have : (ζ - 1) • ω₁ = 0 := by
        rw [← algebraMap_smul A (ζ - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, hω1, sub_self]
      have := congrArg ((ζ - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζne, one_smul, smul_zero] at this
    have h20 : ω₂ = 0 := by
      have : (ζ ^ 2 - 1) • ω₂ = 0 := by
        rw [← algebraMap_smul A (ζ ^ 2 - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, hω2, sub_self]
      have := congrArg ((ζ ^ 2 - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζ2ne, one_smul, smul_zero] at this
    refine ⟨ω₀, Subtype.ext ?_⟩
    change (fwd ω₀).1 = ω
    rw [← hω, h10, h20, etaleDeRhamTripleEquiv_apply]
    simp only [fwd, f, LinearMap.coe_mk, AddHom.coe_mk, map_zero, smul_zero, add_zero]
    rfl

/-- Twisted differential `∇_{1/3}(ω) = dω + (1/3) (h⁻¹ dh) ∧ ω` on `Ω•_{A/K}` when `IsUnit h`. -/
def twistedDiff (hu : IsUnit h) (p : ℕ) :
    deRhamModule K A p →ₗ[K] deRhamModule K A (p + 1) where
  toFun ω :=
    ⟨deRhamTotalDiff K A ω.1 +
      (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1),
     by
       refine Submodule.add_mem _ (deRhamTotalDiff_mem_exteriorPower K A ω.2) ?_
       rw [← algebraMap_smul A (3 : K)⁻¹]
       refine Submodule.smul_mem _ _ ?_
       have h1 : (↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h) ∈
           ⋀[A]^1 (KaehlerDifferential K A) :=
         Submodule.smul_mem _ _ (by simp)
       have hmul := (deRhamWedge K A 1 p ⟨_, h1⟩ ω).2
       rw [deRhamWedge_coe, Nat.add_comm 1 p] at hmul
       exact hmul⟩
  map_add' x y := Subtype.ext (by
    change deRhamTotalDiff K A (x.1 + y.1) +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * (x.1 + y.1)) =
      (deRhamTotalDiff K A x.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * x.1)) +
      (deRhamTotalDiff K A y.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * y.1))
    rw [map_add, mul_add, smul_add]; abel)
  map_smul' k x := Subtype.ext (by
    change deRhamTotalDiff K A (k • x.1) +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * (k • x.1)) =
      k • (deRhamTotalDiff K A x.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * x.1))
    rw [map_smul, mul_smul_comm, smul_comm (3 : K)⁻¹ k, smul_add])

/-- On `CubicExt h` with `IsUnit h`, `d(u) = (1/3) (h⁻¹ u) • d(h)`! -/
lemma D_uElem_eq_of_isUnit (hu : IsUnit h) :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem (h := h)) =
      (3 : K)⁻¹ • (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) •
        KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) := by
  rw [SmoothCoordData.D_ofBase_h (K := K) (h := h), smul_smul,
      ← algebraMap_smul (CubicExt h) (3 : K)⁻¹, smul_smul]
  have hcoeff : algebraMap K (CubicExt h) (3 : K)⁻¹ *
      (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) *
        -((3 : CubicExt h) * (CubicExt.uElem (h := h)) ^ 2)) = 1 := by
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have h3 : algebraMap K (CubicExt h) (3 : K)⁻¹ * (3 : CubicExt h) = 1 := by
      rw [← map_ofNat (algebraMap K (CubicExt h)) 3, ← map_mul, inv_mul_cancel₀ h3ne, map_one]
    have hu3 : (CubicExt.uElem (h := h)) ^ 3 = -(CubicExt.ofBase (K := K) (h := h) h) := CubicExt.uElem_cube
    have hhh : CubicExt.ofBase (K := K) (h := h) h * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) = 1 := by
      rw [← map_mul, show h * (↑hu.unit⁻¹ : A) = 1 from hu.unit.mul_inv, map_one]
    calc
      algebraMap K (CubicExt h) (3 : K)⁻¹ *
          (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) *
            -((3 : CubicExt h) * (CubicExt.uElem (h := h)) ^ 2))
        = (algebraMap K (CubicExt h) (3 : K)⁻¹ * (3 : CubicExt h)) *
          (-((CubicExt.uElem (h := h)) ^ 3) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) := by ring
      _ = 1 * (CubicExt.ofBase (K := K) (h := h) h * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) := by
          rw [h3, hu3, neg_neg]
      _ = 1 := by rw [one_mul, hhh]
  rw [hcoeff, one_smul]

lemma twistedDiff_comp_eq_zero (hu : IsUnit h) (p : ℕ) :
    (twistedDiff (K := K) hu (p + 1)).comp (twistedDiff (K := K) hu p) = 0 := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  -- Check via the injective embedding `ω ↦ u • deRhamMap f p ω` into `deRhamComplex K B`!
  have hcomm : ∀ (q : ℕ) (ω : deRhamModule K A q),
      deRhamDiff K B q (CubicExt.uElem (h := h) • deRhamMap f q ω) =
        CubicExt.uElem (h := h) • deRhamMap f (q + 1) (twistedDiff hu q ω) := fun q ω => by
    apply Subtype.ext
    change deRhamTotalDiff K B (CubicExt.uElem (h := h) • (deRhamMap f q ω).1) =
      CubicExt.uElem (h := h) • deRhamAlgMap f
        (deRhamTotalDiff K A ω.1 +
          (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1))
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
        ← Algebra.smul_def, D_uElem_eq_of_isUnit hu,
        ← algebraMap_smul B (3 : K)⁻¹, LinearMap.map_smul, LinearMap.map_smul,
        algebraMap_smul B (3 : K)⁻¹,
        map_add, map_smul, map_mul, deRhamAlgMap_totalDiff,
        Algebra.smul_def (↑hu.unit⁻¹ : A), map_mul, deRhamAlgMap_algebraMap,
        deRhamAlgMap_ι, kaehlerMap_D, ← Algebra.smul_def, smul_add]
    rw [add_comm]
    congr 1
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul,
        smul_comm (3 : K)⁻¹ (CubicExt.uElem (h := h))]
    rfl
  refine LinearMap.ext fun ω => ?_
  have h0 : CubicExt.uElem (h := h) • deRhamMap f (p + 2) (twistedDiff hu (p + 1) (twistedDiff hu p ω)) = 0 := by
    rw [← hcomm (p + 1), ← hcomm p,
        show deRhamDiff K B (p + 1) (deRhamDiff K B p _) = 0 from
          LinearMap.congr_fun (deRhamDiff_comp_eq_zero K B p) _]
  have h1 : etaleDeRhamTripleEquiv hu (p + 2) (0, twistedDiff hu (p + 1) (twistedDiff hu p ω), 0) =
      etaleDeRhamTripleEquiv hu (p + 2) (0, 0, 0) := by
    simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, zero_add, add_zero]
    exact h0
  exact congrArg (fun t => t.2.1) ((etaleDeRhamTripleEquiv hu (p + 2)).injective h1)

/-- The twisted de Rham complex `(Ω•_{A/K}, ∇_{1/3} = d + (1/3) (dh/h) ∧ -)` when `IsUnit h`. -/
def twistedDeRhamComplex (hu : IsUnit h) : KComplex.{u, u} K :=
  KComplex.ofNat (fun p => deRhamModule K A p) (twistedDiff hu) (twistedDiff_comp_eq_zero hu)

/-- **Étale Twisted de Rham Chain Isomorphism (`(Ω•_{A/K}, ∇_{1/3}) ≃ Ω•_{CubicExt h / K}[ζ]`):**
Sending `ω ↦ u • deRhamMap ofBase p ω` gives a literal degreewise isomorphism of cochain complexes! -/
def etale_twisted_equiv (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd : deRhamModule K A p →ₗ[K]
      eigenSubmodule (deRhamComplex K B) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
    { toFun := fun α =>
        let x : (deRhamComplex K B).obj (Int.ofNat p) := CubicExt.uElem (h := h) • deRhamMap f p α
        ⟨x, (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) ζ
            (Int.ofNat p) x).mpr (by
          apply Subtype.ext
          have hfix : deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 := by
            change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
                (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
            rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
          change deckDeRhamAlg ζ hζ (CubicExt.uElem (h := h) • (deRhamMap f p α).1) =
            ζ • (CubicExt.uElem (h := h) • (deRhamMap f p α).1)
          rw [deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hfix, smul_assoc])⟩
      map_add' := fun x y => Subtype.ext (by
        change CubicExt.uElem (h := h) • deRhamMap f p (x + y) =
          CubicExt.uElem (h := h) • deRhamMap f p x + CubicExt.uElem (h := h) • deRhamMap f p y
        rw [map_add, smul_add])
      map_smul' := fun k x => Subtype.ext (by
        change CubicExt.uElem (h := h) • deRhamMap f p (k • x) =
          k • (CubicExt.uElem (h := h) • deRhamMap f p x)
        rw [map_smul, smul_comm]) }
  have hdeck_triple : ∀ (ω₀ ω₁ ω₂ : deRhamModule K A p),
      (deckDeRhamChain ζ hζ).f (Int.ofNat p) (etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂)) =
        etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) := fun ω₀ ω₁ ω₂ => by
    rw [etaleDeRhamTripleEquiv_apply, etaleDeRhamTripleEquiv_apply]
    apply Subtype.ext
    have hfix : ∀ α : deRhamModule K A p, deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 :=
      fun α => by
        change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
            (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
        rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
    change deckDeRhamAlg ζ hζ
      ((deRhamMap f p ω₀).1 + CubicExt.uElem (h := h) • (deRhamMap f p ω₁).1 +
        (CubicExt.uElem (h := h)) ^ 2 • (deRhamMap f p ω₂).1) =
      (deRhamMap f p ω₀).1 + CubicExt.uElem (h := h) • (deRhamMap f p (ζ • ω₁)).1 +
        (CubicExt.uElem (h := h)) ^ 2 • (deRhamMap f p (ζ ^ 2 • ω₂)).1
    simp only [map_add, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, hfix, smul_pow,
      map_smul, Submodule.coe_smul_of_tower, smul_assoc, smul_comm ζ (CubicExt.uElem (h := h)),
      smul_comm (ζ ^ 2) ((CubicExt.uElem (h := h)) ^ 2)]
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : etaleDeRhamTripleEquiv hu p (0, x, 0) = etaleDeRhamTripleEquiv hu p (0, y, 0) := by
      simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, zero_add, add_zero]
      exact congrArg Subtype.val hxy
    exact congrArg (fun t => t.2.1) ((etaleDeRhamTripleEquiv hu p).injective h1)
  · rintro ⟨ω, heig⟩
    obtain ⟨⟨ω₀, ω₁, ω₂⟩, hω⟩ := (etaleDeRhamTripleEquiv hu p).surjective ω
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) ζ
      (Int.ofNat p) ω).mp heig
    rw [← hω, hdeck_triple] at h1
    have hω_smul : (ζ • etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂) : deRhamModule K B p) =
        etaleDeRhamTripleEquiv hu p (ζ • ω₀, ζ • ω₁, ζ • ω₂) := by
      rw [← algebraMap_smul A ζ, ← map_smul]; rfl
    have h1' : etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) =
        etaleDeRhamTripleEquiv hu p (ζ • ω₀, ζ • ω₁, ζ • ω₂) := h1.trans hω_smul
    have htup := (etaleDeRhamTripleEquiv hu p).injective h1'
    have hω0 : ω₀ = ζ • ω₀ := congrArg Prod.fst htup
    have hω2 : ζ ^ 2 • ω₂ = ζ • ω₂ := congrArg (fun t => t.2.2) htup
    have hζne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hζ)
    have hζ0ne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
    have h00 : ω₀ = 0 := by
      have : (ζ - 1) • ω₀ = 0 := by
        rw [← algebraMap_smul A (ζ - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, ← hω0, sub_self]
      have := congrArg ((ζ - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζne, one_smul, smul_zero] at this
    have h20 : ω₂ = 0 := by
      have : (ζ * (ζ - 1)) • ω₂ = 0 := by
        rw [mul_sub, mul_one, ← sq, ← algebraMap_smul A (ζ ^ 2 - ζ), map_sub, sub_smul,
            algebraMap_smul, algebraMap_smul, hω2, sub_self]
      have := congrArg ((ζ * (ζ - 1))⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hζ0ne hζne), one_smul, smul_zero] at this
    refine ⟨ω₁, Subtype.ext ?_⟩
    change (fwd ω₁).1 = ω
    rw [← hω, h00, h20, etaleDeRhamTripleEquiv_apply]
    simp only [fwd, f, LinearMap.coe_mk, AddHom.coe_mk, map_zero, smul_zero, zero_add, add_zero]
    rfl

/-- The chain map `twistedDeRhamComplex hu → eigenComplex (deRhamComplex K (CubicExt h)) ω_ζ ζ`
is a quasi-isomorphism (in fact a degreewise isomorphism)! -/
def etaleTwistedChainMap (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap (twistedDeRhamComplex (K := K) hu)
      (eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ) where
  f n := match n with
    | Int.ofNat p => (etale_twisted_equiv hu ζ hζ p).toLinearMap
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun ω => Subtype.ext (Subtype.ext (by
        let B := CubicExt h
        let f := CubicExt.ofBase (K := K) (h := h)
        change deRhamTotalDiff K B (CubicExt.uElem (h := h) • (deRhamMap f p ω).1) =
          CubicExt.uElem (h := h) • deRhamAlgMap f
            (deRhamTotalDiff K A ω.1 +
              (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1))
        rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
            ← Algebra.smul_def, D_uElem_eq_of_isUnit hu,
            ← algebraMap_smul B (3 : K)⁻¹, LinearMap.map_smul, LinearMap.map_smul,
            algebraMap_smul B (3 : K)⁻¹,
            map_add, map_smul, map_mul, deRhamAlgMap_totalDiff,
            Algebra.smul_def (↑hu.unit⁻¹ : A), map_mul, deRhamAlgMap_algebraMap,
            deRhamAlgMap_ι, kaehlerMap_D, ← Algebra.smul_def, smul_add]
        rw [add_comm]
        congr 1
        rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul,
            smul_comm (3 : K)⁻¹ (CubicExt.uElem (h := h))]
        rfl))
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (Subtype.ext (by
        change (0 : DeRhamAlg K (CubicExt h)) = ((etale_twisted_equiv hu ζ hζ 0) 0).1.1
        rw [map_zero]; rfl))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl

theorem etaleTwistedChainMap_isQuasiIso (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (etaleTwistedChainMap (K := K) hu ζ hζ).IsQuasiIso := by
  -- Inverse chain map `eigenComplex → twistedDeRhamComplex`!
  let fwd := etaleTwistedChainMap (K := K) hu ζ hζ
  let bwd : KChainMap
      (eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ)
      (twistedDeRhamComplex (K := K) hu) :=
    { f := fun n => match n with
        | Int.ofNat p => (etale_twisted_equiv hu ζ hζ p).symm.toLinearMap
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat p => LinearMap.ext fun y => by
            let y' : eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) := y
            let dy' : eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1)) :=
              (eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) y'
            apply (etale_twisted_equiv hu ζ hζ (p + 1)).injective
            change etale_twisted_equiv hu ζ hζ (p + 1)
                (twistedDiff hu p ((etale_twisted_equiv hu ζ hζ p).symm y')) =
              etale_twisted_equiv hu ζ hζ (p + 1)
                ((etale_twisted_equiv hu ζ hζ (p + 1)).symm dy')
            rw [(etale_twisted_equiv hu ζ hζ (p + 1)).apply_symm_apply dy']
            have hcomm : (eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)
                  (etale_twisted_equiv hu ζ hζ p ((etale_twisted_equiv hu ζ hζ p).symm y')) =
                etale_twisted_equiv hu ζ hζ (p + 1)
                  (twistedDiff hu p ((etale_twisted_equiv hu ζ hζ p).symm y')) :=
              LinearMap.congr_fun (fwd.comm (Int.ofNat p)) ((etale_twisted_equiv hu ζ hζ p).symm y')
            rw [(etale_twisted_equiv hu ζ hζ p).apply_symm_apply y'] at hcomm
            exact hcomm.symm
        | Int.negSucc 0 => LinearMap.ext fun _ => by
            change (0 : deRhamModule K A 0) = (etale_twisted_equiv hu ζ hζ 0).symm 0
            rw [map_zero]
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  have hfb : fwd.comp bwd = KChainMap.id _ := by
    apply KChainMap.ext; intro n; cases n with
    | ofNat p => ext y; exact (etale_twisted_equiv hu ζ hζ p).apply_symm_apply y
    | negSucc _ => ext _; exact Subtype.ext rfl
  have hbf : bwd.comp fwd = KChainMap.id _ := by
    apply KChainMap.ext; intro n; cases n with
    | ofNat p => ext x; exact (etale_twisted_equiv hu ζ hζ p).symm_apply_apply x
    | negSucc _ => ext _; rfl
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨bwd.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm y
    rw [hbf, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]
    exact congrArg (bwd.mapH n) hxy
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp fwd bwd n).symm z
    rw [hfb, KChainMap.mapH_id, LinearMap.id_apply] at hz
    exact hz

end EtaleCyclicCase

end PoleOrderHomotopy

end AffineHomotopy

/-! ## Part 5: Global Projective Geometry (`ℙ³`, `CyclicThreefold`, `W_16`, `Tr_π` & Global Quasi-Iso) -/

section GlobalCyclicHomotopy

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

/-! ### Part 5a: Generic `Proj` Basic-Open Bridge & Projective 3-Space `ℙ³_R` -/

section ProjBridge

/-- Any bijective graded endomorphism `φ : 𝒜 →+*ᵍ 𝒜` preserves the irrelevant ideal
(`𝒜₊ ≤ 𝒜₊.map φ`), enabling `Proj.map φ` cleanly with zero extra options. -/
theorem irrelevant_le_map_of_graded_bij {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : Function.Bijective φ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := hφ.2 y
  refine Ideal.mem_map_of_mem φ.toRingHom ?_
  have hy' : GradedRing.proj 𝒜 0 (φ x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 (φ x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant 𝒜
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose 𝒜 (φ x) 0 =
      ⟨φ (DirectSum.decompose 𝒜 x 0 : A), φ.map_mem (DirectSum.decompose 𝒜 x 0).2⟩ := by
    have hsum : φ x = ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
        φ (DirectSum.decompose 𝒜 x d : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact map_sum φ _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => 𝒜 i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose 𝒜 (φ x) 0 =
        ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv 𝒜) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]
      rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose 𝒜 x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 :=
        congrArg Subtype.val ((DFinsupp.notMem_support_iff (f := DirectSum.decompose 𝒜 x)).mp h0)
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 : 𝒜 0).1 =
        φ (DirectSum.decompose 𝒜 x 0 : A)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : A)) 0 : 𝒜 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      rw [hsum0]; rfl
  have h0eq : φ (DirectSum.decompose 𝒜 x 0 : A) = 0 := by
    have hval : (DirectSum.decompose 𝒜 (φ x) 0 : A) = φ (DirectSum.decompose 𝒜 x 0 : A) :=
      congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 := hφ.1 (h0eq.trans (map_zero φ).symm)
  simpa [GradedRing.proj_apply] using hx0

/-- Diamond-free wrapper around `HomogeneousLocalization.Away 𝒜 f` equipped with the `R`-algebra
structure induced by `e₀ : R ≃+* 𝒜 0`. -/
def ProjSecAway {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (_e₀ : R ≃+* 𝒜 0) (f : A) : Type u :=
  HomogeneousLocalization.Away 𝒜 f

instance ProjSecAway.commRing {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    CommRing (ProjSecAway e₀ f) :=
  inferInstanceAs (CommRing (HomogeneousLocalization.Away 𝒜 f))

instance ProjSecAway.algebra {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    Algebra R (ProjSecAway e₀ f) :=
  ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp e₀.toRingHom).toAlgebra

/-- Typed constructor into `ProjSecAway e₀ f` (preserves `ProjSecAway` at implicit transparency). -/
def ProjSecAway.mk {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) : ProjSecAway e₀ f :=
  HomogeneousLocalization.Away.mk 𝒜 hf n a ha

/-- Ring hom `ProjSecAway e₀ f →+* Localization.Away f` via `HomogeneousLocalization.val`. -/
def ProjSecAway.valHom {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    ProjSecAway e₀ f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

lemma ProjSecAway.val_one {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    HomogeneousLocalization.val (1 : ProjSecAway e₀ f) = 1 :=
  map_one (ProjSecAway.valHom e₀ f)

lemma ProjSecAway.val_zero {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) :
    HomogeneousLocalization.val (0 : ProjSecAway e₀ f) = 0 :=
  map_zero (ProjSecAway.valHom e₀ f)

lemma ProjSecAway.val_add {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x y : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (x + y) =
      HomogeneousLocalization.val x + HomogeneousLocalization.val y :=
  map_add (ProjSecAway.valHom e₀ f) x y

lemma ProjSecAway.val_mul {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x y : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (x * y) =
      HomogeneousLocalization.val x * HomogeneousLocalization.val y :=
  map_mul (ProjSecAway.valHom e₀ f) x y

lemma ProjSecAway.val_neg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x : ProjSecAway e₀ f) :
    HomogeneousLocalization.val (-x) = -HomogeneousLocalization.val x :=
  map_neg (ProjSecAway.valHom e₀ f) x

lemma ProjSecAway.val_pow {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) (x : ProjSecAway e₀ f) (n : ℕ) :
    HomogeneousLocalization.val (x ^ n) = HomogeneousLocalization.val x ^ n :=
  map_pow (ProjSecAway.valHom e₀ f) x n

lemma ProjSecAway.val_sum {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) {ι : Type*} (s : Finset ι)
    (g : ι → ProjSecAway e₀ f) :
    HomogeneousLocalization.val (∑ i ∈ s, g i) =
      ∑ i ∈ s, HomogeneousLocalization.val (g i) :=
  map_sum (ProjSecAway.valHom e₀ f) g s

lemma ProjSecAway.val_prod {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) (f : A) {ι : Type*} (s : Finset ι)
    (g : ι → ProjSecAway e₀ f) :
    HomogeneousLocalization.val (∏ i ∈ s, g i) =
      ∏ i ∈ s, HomogeneousLocalization.val (g i) :=
  map_prod (ProjSecAway.valHom e₀ f) g s

/-- Structure morphism `sProj e₀ : Proj 𝒜 ⟶ Spec R` induced by `e₀ : R ≃+* 𝒜 0`. -/
def sProj {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0) :
    Proj 𝒜 ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₀.toRingHom)

/-- Helper: `fromZeroRingHom ≫ awayToSection = (ΓSpecIso _).inv ≫ (toSpecZero 𝒜).appLE ⊤ (basicOpen 𝒜 f) _`. -/
private lemma fromZeroRingHom_comp_awayToSection {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
  have h1 : (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
      Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f))) := by
    have h2 := Proj.awayι_toSpecZero 𝒜 f hf hm
    rw [Proj.awayι, Category.assoc, Iso.inv_comp_eq, Proj.basicOpenIsoSpec_hom] at h2
    exact h2
  have happ := congrArg (fun φ : (Proj.basicOpen 𝒜 f).toScheme ⟶ Spec (CommRingCat.of (𝒜 0)) =>
      φ.appTop) h1
  have hL : ((Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜).appTop =
      (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) ≫
        (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hR : (Proj.basicOpenToSpec 𝒜 f ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)))).appTop =
          (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
            (Scheme.ΓSpecIso _).inv by
          rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality],
        Category.assoc, Category.assoc,
        show (Proj.basicOpenToSpec 𝒜 f).appTop = (Proj.basicOpenToSpec 𝒜 f).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Iso.inv_hom_id_assoc]
  rw [hL, hR, ← Category.assoc, ← Category.assoc] at happ
  have happ' := (cancel_mono (Proj.basicOpen 𝒜 f).topIso.inv).mp happ
  rw [Iso.eq_inv_comp]
  simpa only [Category.assoc] using happ'.symm

/-- Canonical `R`-algebra isomorphism `ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f)`
for any homogeneous `f ∈ 𝒜 m` of positive degree `0 < m`. -/
def projBasicOpenSecEquiv {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f) where
  toFun z := (Proj.basicOpenIsoAway 𝒜 f hf hm).hom.hom z
  invFun s := (Proj.basicOpenIsoAway 𝒜 f hf hm).inv.hom s
  left_inv z := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).hom ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).inv).hom z = z
    rw [Iso.hom_inv_id]; rfl
  right_inv s := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).inv ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).hom).hom s = s
    rw [Iso.inv_hom_id]; rfl
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _
  commutes' r := by
    change (CommRingCat.ofHom e₀.toRingHom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f).hom r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _)).hom r
    rw [fromZeroRingHom_comp_awayToSection hf hm]
    have hcomm : (CommRingCat.ofHom e₀.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv) ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
      rw [Scheme.ΓSpecIso_inv_naturality, Category.assoc]
      congr 1
    exact congrArg (fun ψ => ψ.hom r) hcomm

/-- `R`-algebra localization map `ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x` for `x = f * g`. -/
def projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m' : ℕ} {f g x : A} (hg : g ∈ 𝒜 m') (hx : x = f * g) :
    ProjSecAway e₀ f →ₐ[R] ProjSecAway e₀ x where
  toRingHom := HomogeneousLocalization.awayMap 𝒜 hg hx
  commutes' r := HomogeneousLocalization.awayMap_fromZeroRingHom 𝒜 hg hx (e₀ r)

lemma val_projAwayMapAlg {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    HomogeneousLocalization.val
        (projAwayMapAlg e₀ hg hx (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
      Localization.mk (a * g ^ n) (⟨x ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x) := by
  change (HomogeneousLocalization.awayMap 𝒜 hg hx
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val = _
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]

lemma projBasicOpenSecEquiv_res {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (hxf : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀ f) :
    secRes (sProj e₀) hxf (projBasicOpenSecEquiv e₀ hf hm z) =
      projBasicOpenSecEquiv e₀ (hx ▸ SetLike.mul_mem_graded hf hg)
        (Nat.lt_of_lt_of_le hm (Nat.le_add_right m m'))
        (projAwayMapAlg e₀ hg hx z) := by
  have h := Proj.awayMap_awayToSection 𝒜 hg hx
  have hpt := congrArg (fun φ => φ.hom z) h.symm
  exact hpt

/-- `R`-algebra map induced by a graded ring hom `φ : 𝒜 →+*ᵍ ℬ` commuting with `e₀`. -/
def projAwayMapGraded {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (f : A) :
    ProjSecAway e₀A f →ₐ[R] ProjSecAway e₀B (φ f) where
  toRingHom := HomogeneousLocalization.Away.map φ f
  commutes' r := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map φ (Submonoid.powers_le.mpr (Submonoid.mem_powers (φ f)))
        (HomogeneousLocalization.mk ⟨0, e₀A r, 1, Submonoid.one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0, e₀B r, 1, Submonoid.one_mem _⟩).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact hφe r
    · ext; exact map_one φ

lemma val_projAwayMapGraded {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    HomogeneousLocalization.val
        (projAwayMapGraded e₀A e₀B φ hφe f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
      Localization.mk (φ a) (⟨φ f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (φ f)) := by
  change (HomogeneousLocalization.Away.map φ f
      (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val = _
  rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

lemma projBasicOpenSecEquiv_map {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (hs : Proj.map φ hφ ≫ sProj e₀A = sProj e₀B)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hle : Proj.basicOpen ℬ (φ f) ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀A f) :
    secPullback hs hle (projBasicOpenSecEquiv e₀A hf hm z) =
      projBasicOpenSecEquiv e₀B (φ.map_mem hf) hm (projAwayMapGraded e₀A e₀B φ hφe f z) := by
  have h := Proj.awayToSection_comp_appLE φ hφ hf
  exact congrArg (fun ψ => ψ.hom z) h

private def awayEquivOfEq {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst h; exact RingEquiv.refl _

private lemma awayι_eq_cast {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {m : ℕ} (hm : 0 < m)
    {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (h : x = y) :
    Proj.awayι 𝒜 y hy hm =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) h).toRingHom) ≫
        Proj.awayι 𝒜 x hx hm := by
  subst h; simp [awayEquivOfEq, Spec.map_id]

private lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

private lemma awayι_comp_map_of_eq {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} (hm : 0 < m) {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hxy : φ x = y) :
    Proj.awayι 𝒜 y hy hm ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) hxy).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ x)) ≫
        Proj.awayι 𝒜 x hx hm := by
  have h := Proj.awayι_comp_map φ hφ hm x hx
  subst hxy
  simpa [awayEquivOfEq, Spec.map_id] using h

private lemma away_cast_map_mk {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] (φ : 𝒜 →+*ᵍ 𝒜)
    {d : ℕ} {f y : A} (hf : f ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (hfy : φ f = y)
    {n : ℕ} (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := 𝒜) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk 𝒜 hy n (φ a) (φ.map_mem ha) := by
  subst hfy
  apply HomogeneousLocalization.val_injective
  simp [awayEquivOfEq, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

end ProjBridge

/-! ### Part 5b: Projective 3-Space `ℙ³_R` over Any `CommRing R` -/

section ProjectiveSpaceP3

variable (R : Type u) [CommRing R]

/-- Standard homogeneous grading on `R[x₀, x₁, x₂, x₃]`. -/
abbrev P3Grad := MvPolynomial.homogeneousSubmodule (Fin 4) R

/-- Canonical `GradedRing` instance on `P3Grad R`. -/
instance p3GradedRing (R : Type u) [CommRing R] : GradedRing (P3Grad R) :=
  MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)

lemma mem_P3Grad_X (i : Fin 4) : MvPolynomial.X i ∈ P3Grad R 1 :=
  MvPolynomial.isHomogeneous_X R i

lemma mem_P3Grad_of_isHomog {d : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous d) :
    p ∈ P3Grad R d := hp

/-- Projective 3-space `ℙ³_R = Proj R[x₀, x₁, x₂, x₃]`. -/
abbrev P3 : Scheme.{u} := Proj (P3Grad R)

/-- Canonical ring isomorphism `R ≃+* (P3Grad R 0)`. -/
def p3ZeroEquiv : R ≃+* P3Grad R 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 4) c⟩
  invFun x := x.1.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    ext m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · change (MvPolynomial.C (x.1.coeff 0)).coeff m = x.1.coeff m
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      symm
      by_contra hne
      have hdeg := x.2 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i =>
        if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  map_mul' c d := Subtype.ext (map_mul MvPolynomial.C c d)
  map_add' c d := Subtype.ext (map_add MvPolynomial.C c d)

/-- Structure morphism `sP3 R : ℙ³_R ⟶ Spec R`. -/
def sP3 : P3 R ⟶ Spec (CommRingCat.of R) :=
  sProj (p3ZeroEquiv R)

instance : (P3 R).IsSeparated := inferInstance

/-- Standard coordinate affine open `D_+(x_i) ⊂ ℙ³_R`. -/
def p3Open (i : Fin 4) : (P3 R).Opens :=
  Proj.basicOpen (P3Grad R) (MvPolynomial.X i)

lemma isAffineOpen_p3Open (i : Fin 4) : IsAffineOpen (p3Open R i) :=
  Proj.isAffineOpen_basicOpen (P3Grad R) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one

lemma iSup_p3Open_eq_top : ⨆ i : Fin 4, p3Open R i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' (P3Grad R) (fun i : Fin 4 => MvPolynomial.X i)
    (fun i => ⟨1, MvPolynomial.isHomogeneous_X R i⟩) ?_
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad R 0) (MvPolynomial (Fin 4) R) (p3ZeroEquiv R c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu => exact mul_mem (hu trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Standard 4-open affine cover `{D_+(x_i)}` of `ℙ³_R`. -/
def p3StdCover : FinAffineCover (P3 R) where
  m := 4
  open_ := p3Open R
  isAffine := isAffineOpen_p3Open R
  covers := iSup_p3Open_eq_top R

/-- Principal basic open `D_+(F) ⊂ ℙ³_R` for any `F ∈ R[x₀, x₁, x₂, x₃]`. -/
def p3OpenH (F : MvPolynomial (Fin 4) R) : (P3 R).Opens :=
  Proj.basicOpen (P3Grad R) F

lemma isAffineOpen_p3OpenH {d : ℕ} (hd : 0 < d) {F : MvPolynomial (Fin 4) R}
    (hF : F.IsHomogeneous d) : IsAffineOpen (p3OpenH R F) :=
  Proj.isAffineOpen_basicOpen (P3Grad R) F hF hd

/-- Involution `σ : (x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, -x₃)` on `R[x₀, x₁, x₂, x₃]`. -/
def sigmaP3Poly : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
    (MvPolynomial.aeval fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg])
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hi : i.val < 2
      · simp only [hi, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [hi, ↓reduceIte, map_neg, MvPolynomial.aeval_X, neg_neg])

lemma sigmaP3Poly_monomial (m : Fin 4 →₀ ℕ) (c : R) :
    sigmaP3Poly R (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c) := by
  have hdef : ∀ p, sigmaP3Poly R p =
      MvPolynomial.aeval (fun i : Fin 4 => if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i) p :=
    fun _ => rfl
  rw [hdef, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬((2 : Fin 4).val < 2) by decide, show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_four, map_mul, map_pow, map_neg, MvPolynomial.C_1, pow_add]
  ring

lemma sigmaP3Poly_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous n) :
    (sigmaP3Poly R p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [sigmaP3Poly_monomial]
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  split_ifs at he with hme
  · subst hme; exact hp (MvPolynomial.mem_support_iff.mp hm)
  · exact absurd rfl he

/-- Graded automorphism `σ` of `P3Grad R`. -/
def sigmaP3Graded : P3Grad R →+*ᵍ P3Grad R where
  __ := (sigmaP3Poly R).toRingHom
  map_mem hx := sigmaP3Poly_isHomogeneous R hx

lemma sigmaP3Graded_bijective : Function.Bijective (sigmaP3Graded R) :=
  (sigmaP3Poly R).bijective

/-- Involution `σ : ℙ³_R ⟶ ℙ³_R` (`(x₀ : x₁ : x₂ : x₃) ↦ (x₀ : x₁ : -x₂ : -x₃)`). -/
def sigmaP3 : P3 R ⟶ P3 R :=
  Proj.map (sigmaP3Graded R) (irrelevant_le_map_of_graded_bij (sigmaP3Graded R) (sigmaP3Graded_bijective R))

lemma sigmaP3_sq : sigmaP3 R ≫ sigmaP3 R = 𝟙 (P3 R) := by
  have hcomp : (sigmaP3Graded R).comp (sigmaP3Graded R) = GradedRingHom.id (P3Grad R) := by
    apply GradedRingHom.ext; intro p
    exact (sigmaP3Poly R).left_inv p
  rw [sigmaP3, ← Proj.map_comp]
  have hcongr : ∀ {f g : P3Grad R →+*ᵍ P3Grad R} (h : f = g) hf hg, Proj.map f hf = Proj.map g hg := by
    intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma sigmaP3_comp_sP3 : sigmaP3 R ≫ sP3 R = sP3 R := by
  rw [sP3, sProj]
  let hcover : (P3 R).OpenCover :=
    { I₀ := Fin 4
      X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away (P3Grad R) (MvPolynomial.X i)))
      f := fun i => Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => Proj.instIsOpenImmersionAwayι (P3Grad R) (MvPolynomial.X i)
          (mem_P3Grad_X R i) Nat.zero_lt_one⟩
        have hx : x ∈ ⨆ i : Fin 4, p3Open R i := by rw [iSup_p3Open_eq_top R]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have hrange : (Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one).opensRange =
            p3Open R i := Proj.opensRange_awayι (P3Grad R) _ _ _
        rw [← hrange] at hi
        exact ⟨i, hi⟩ }
  apply hcover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one ≫
      (sigmaP3 R ≫ Proj.toSpecZero (P3Grad R) ≫ Spec.map (CommRingCat.ofHom (p3ZeroEquiv R).toRingHom)) =
    Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one ≫
      (Proj.toSpecZero (P3Grad R) ≫ Spec.map (CommRingCat.ofHom (p3ZeroEquiv R).toRingHom))
  have hsym : sigmaP3Graded R (sigmaP3Graded R (MvPolynomial.X i)) = MvPolynomial.X i :=
    (sigmaP3Poly R).left_inv (MvPolynomial.X i)
  have hL := awayι_comp_map_of_eq (P3Grad R) (sigmaP3Graded R)
    (irrelevant_le_map_of_graded_bij (sigmaP3Graded R) (sigmaP3Graded_bijective R))
    Nat.zero_lt_one ((sigmaP3Graded R).map_mem (mem_P3Grad_X R i)) (mem_P3Grad_X R i) hsym
  rw [← Category.assoc, sigmaP3, hL, Category.assoc, Category.assoc,
      Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change (awayEquivOfEq (𝒜 := P3Grad R) hsym).toRingHom
    (HomogeneousLocalization.Away.map (sigmaP3Graded R) (sigmaP3Graded R (MvPolynomial.X i))
      (HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (MvPolynomial.X i))) (p3ZeroEquiv R c))) =
    HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers (MvPolynomial.X i)) (p3ZeroEquiv R c)
  have hmap : HomogeneousLocalization.Away.map (sigmaP3Graded R) (sigmaP3Graded R (MvPolynomial.X i))
      (HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (MvPolynomial.X i))) (p3ZeroEquiv R c)) =
      HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (sigmaP3Graded R (MvPolynomial.X i)))) (p3ZeroEquiv R c) := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map (sigmaP3Graded R) _
      (HomogeneousLocalization.mk ⟨0, p3ZeroEquiv R c, 1, one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0, p3ZeroEquiv R c, 1, one_mem _⟩).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    have hC : sigmaP3Graded R (p3ZeroEquiv R c : MvPolynomial (Fin 4) R) = (p3ZeroEquiv R c : MvPolynomial (Fin 4) R) := by
      change sigmaP3Poly R (algebraMap R _ c) = MvPolynomial.C c
      rw [AlgEquiv.commutes]; rfl
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have h1 : ((1 : P3Grad R 0) : MvPolynomial (Fin 4) R) = 1 := rfl
    simp only [OneMemClass.coe_one, one_mul, h1, map_one, hC]
  have hcast : ∀ {a b : MvPolynomial (Fin 4) R} (hab : a = b),
      (awayEquivOfEq (𝒜 := P3Grad R) hab).toRingHom
        (HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers a) (p3ZeroEquiv R c)) =
      HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers b) (p3ZeroEquiv R c) := by
    intro a b hab; subst hab; rfl
  rw [hmap, hcast hsym]

/-- Dehomogenization of `R[x₀, x₁, x₂, x₃]` on the affine chart `x_i = 1` into `R[t₀, t₁, t₂]`,
sending `x_i ↦ 1` and `x_{i.succAbove k} ↦ t_k`. -/
def chartVar (i j : Fin 4) : MvPolynomial (Fin 3) R :=
  if h : j = i then 1
  else MvPolynomial.X (if hlt : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩)

lemma chartVar_self (i : Fin 4) : chartVar R i i = 1 := by simp [chartVar]

lemma chartVar_succAbove (i : Fin 4) (k : Fin 3) :
    chartVar R i (i.succAbove k) = MvPolynomial.X k := by
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  simp only [chartVar, hne, ↓reduceDIte]
  congr 1; ext
  by_cases h : k.castSucc < i
  · have h1 : (i.succAbove k).1 = k.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : (i.succAbove k).1 < i.1 := by rw [h1]; exact h
    rw [dif_pos hlt]; exact h1
  · have hle : i ≤ k.castSucc := not_lt.mp h
    have h1 : (i.succAbove k).1 = k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have hlt : ¬ (i.succAbove k).1 < i.1 := by rw [h1]; exact not_lt.mpr (by have : i.1 ≤ k.1 := hle; omega)
    rw [dif_neg hlt]; change (i.succAbove k).1 - 1 = k.1; omega

/-- Dehomogenization `R`-algebra hom `R[x₀, x₁, x₂, x₃] →ₐ[R] R[t₀, t₁, t₂]` at `x_i = 1`. -/
def dehomogPoly (i : Fin 4) : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (chartVar R i)

lemma dehomogPoly_X_self (i : Fin 4) : dehomogPoly R i (MvPolynomial.X i) = 1 := by
  simp [dehomogPoly, chartVar_self]

lemma dehomogPoly_X_succAbove (i : Fin 4) (k : Fin 3) :
    dehomogPoly R i (MvPolynomial.X (i.succAbove k)) = MvPolynomial.X k := by
  simp [dehomogPoly, chartVar_succAbove]

/-- Chain rule for dehomogenization: `∂_{t_k} (dehomog_i P) = dehomog_i (∂_{i.succAbove k} P)`! -/
lemma pderiv_dehomogPoly (i : Fin 4) (k : Fin 3) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial.pderiv k (dehomogPoly R i P) =
      dehomogPoly R i (MvPolynomial.pderiv (i.succAbove k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogPoly]
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u j hu =>
    simp only [map_mul, Derivation.leibniz, hu, smul_eq_mul, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst j
      have hne : i ≠ i.succAbove k := (Fin.succAbove_ne i k).symm
      simp [dehomogPoly_X_self, Pi.single_eq_of_ne hne]
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hji
      by_cases hkk : k' = k
      · subst k'
        simp [dehomogPoly_X_succAbove, MvPolynomial.pderiv_X]
      · have hne : i.succAbove k' ≠ i.succAbove k := fun h => hkk (Fin.succAbove_right_injective h)
        simp [dehomogPoly_X_succAbove, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hkk,
          Pi.single_eq_of_ne hne]

/-- Canonical `R`-algebra isomorphism `ProjSecAway (p3ZeroEquiv R) (X i) ≃ₐ[R] R[t₀, t₁, t₂]`. -/
def p3AwayEquivPoly (i : Fin 4) :
    ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) ≃ₐ[R] MvPolynomial (Fin 3) R := by
  let locToPoly : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 4) R) →+* MvPolynomial (Fin 3) R :=
    IsLocalization.Away.lift (MvPolynomial.X i)
      (by rw [show (dehomogPoly R i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self R i]; exact isUnit_one)
  let fwd : ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) →ₐ[R] MvPolynomial (Fin 3) R :=
    { toRingHom := locToPoly.comp (ProjSecAway.valHom (p3ZeroEquiv R) (MvPolynomial.X i))
      commutes' := fun c => by
        change locToPoly (algebraMap (MvPolynomial (Fin 4) R) _ (MvPolynomial.C c)) = MvPolynomial.C c
        rw [IsLocalization.Away.lift_eq]
        exact (dehomogPoly R i).commutes c }
  let bwd : MvPolynomial (Fin 3) R →ₐ[R] ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) :=
    MvPolynomial.aeval fun k : Fin 3 =>
      ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) 1
        (MvPolynomial.X (i.succAbove k)) (by simpa using mem_P3Grad_X R (i.succAbove k))
  have hloc_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) R) (ha : a ∈ P3Grad R (n • 1)),
      locToPoly (ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha).val =
        dehomogPoly R i a := fun n a ha => by
    dsimp only [locToPoly, ProjSecAway.mk]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
        IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [bwd]
    rw [MvPolynomial.aeval_X]
    exact (hloc_mk 1 _ _).trans (dehomogPoly_X_succAbove R i k)
  · apply AlgHom.ext; intro z
    obtain ⟨n, a, ha, hz⟩ := z.mk_surjective (P3Grad R) (mem_P3Grad_X R i)
    have hz' : z = ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha := hz.symm
    rw [hz', AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (locToPoly (ProjSecAway.mk (p3ZeroEquiv R) (mem_P3Grad_X R i) n a ha).val) = _
    rw [hloc_mk]
    apply HomogeneousLocalization.val_injective
    let L := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 4) R)
    let toL : ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) →ₐ[R] L :=
      { toRingHom := ProjSecAway.valHom (p3ZeroEquiv R) (MvPolynomial.X i)
        commutes' := fun _ => rfl }
    let homogVal : MvPolynomial (Fin 4) R →ₐ[R] L :=
      MvPolynomial.aeval fun j : Fin 4 =>
        (Localization.mk (MvPolynomial.X j)
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i)) : L)
    have hcomp_eq : toL.comp (bwd.comp (dehomogPoly R i)) = homogVal := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      dsimp only [homogVal]
      rw [MvPolynomial.aeval_X]
      by_cases hji : j = i
      · subst hji
        rw [dehomogPoly_X_self, map_one, map_one]
        change (1 : L) = Localization.mk (MvPolynomial.X j)
          (⟨MvPolynomial.X j, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X j))
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        rw [dehomogPoly_X_succAbove]
        change (bwd (MvPolynomial.X k)).val = _
        dsimp only [bwd]
        rw [MvPolynomial.aeval_X]
        change (HomogeneousLocalization.Away.mk (P3Grad R) (mem_P3Grad_X R i) 1
          (MvPolynomial.X (i.succAbove k)) _).val = _
        rw [HomogeneousLocalization.Away.val_mk]
        simp only [pow_one]
    have hhomog_mul : ∀ (m : ℕ) (p : MvPolynomial (Fin 4) R), p ∈ P3Grad R m →
        homogVal p * algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ m) =
          algebraMap (MvPolynomial (Fin 4) R) L p := by
      intro m p hp
      have hmon : ∀ (d : Fin 4 →₀ ℕ) (c : R), Finsupp.weight (1 : Fin 4 → ℕ) d = m →
          homogVal (MvPolynomial.monomial d c) *
              algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ m) =
            algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c) := fun d c hd => by
        let invX : L := Localization.mk 1
          (⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i))
        have hinv_mul : invX * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X i) = 1 := by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [invX]
          rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp⟩
        have hgen : ∀ j : Fin 4, homogVal (MvPolynomial.X j) =
            invX * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X j) := fun j => by
          rw [← Localization.mk_one_eq_algebraMap]
          dsimp only [homogVal, invX]
          rw [MvPolynomial.aeval_X, Localization.mk_mul, one_mul, mul_one]
        have heval : homogVal (MvPolynomial.monomial d c) =
            invX ^ m * algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c) := by
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod, map_prod]
          have hC : homogVal (MvPolynomial.C c) = algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.C c) := by
            simp only [homogVal, MvPolynomial.aeval_C]
            exact IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 4) R) L c
          rw [hC]
          have hprod : ∏ j : Fin 4, homogVal (MvPolynomial.X j ^ d j) =
              invX ^ m * ∏ j : Fin 4, algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.X j ^ d j) := by
            simp_rw [map_pow, hgen, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hsum : ∑ j : Fin 4, d j = m := by
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
              simpa using hd
            rw [hsum]
          rw [hprod]; ring
        rw [heval, mul_assoc, mul_comm (algebraMap (MvPolynomial (Fin 4) R) L (MvPolynomial.monomial d c)),
            ← mul_assoc, map_pow, ← mul_pow, hinv_mul, one_pow, one_mul]
      conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
      conv_rhs => rw [p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => hmon d (p.coeff d) (hp (MvPolynomial.mem_support_iff.mp hd))
    have hval_lhs : (bwd (dehomogPoly R i a)).val = homogVal a :=
      congrArg (fun φ : MvPolynomial (Fin 4) R →ₐ[R] L => φ a) hcomp_eq
    rw [hval_lhs]
    have ha_n : a ∈ P3Grad R n := by simpa [smul_eq_mul, mul_one] using ha
    have hunit : IsUnit (algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i)).pow n
    apply hunit.mul_right_cancel
    rw [hhomog_mul n a ha_n]
    change algebraMap (MvPolynomial (Fin 4) R) L a =
      (HomogeneousLocalization.Away.mk (P3Grad R) (mem_P3Grad_X R i) n a ha).val *
        algebraMap (MvPolynomial (Fin 4) R) L ((MvPolynomial.X i) ^ n)
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]; ring⟩

/-- Affine chart isomorphism `Sec (sP3 R) (p3Open R i) ≃ₐ[R] R[t₀, t₁, t₂]`. -/
def p3ChartEquiv (i : Fin 4) : Sec (sP3 R) (p3Open R i) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  (projBasicOpenSecEquiv (p3ZeroEquiv R) (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one).symm.trans
    (p3AwayEquivPoly R i)

end ProjectiveSpaceP3

/-! ### Part 5c: Smooth Weighted Cyclic Threefold `CyclicThreefold K H hH`, `π`, `ω_T`, `σ_T` -/

section CyclicThreefoldScheme

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

/-- Weighted homogeneous grading on `CubicExt H = K[x₀, x₁, x₂, x₃, u] / (u³ + H)`
with `deg x_i = 1`, `deg u = 2`. -/
def cyclicGrading (d : ℕ) : AddSubgroup (CubicExt (A := MvPolynomial (Fin 4) K) H) where
  carrier := { x |
    x.p0.IsHomogeneous d ∧
    (if 2 ≤ d then x.p1.IsHomogeneous (d - 2) else x.p1 = 0) ∧
    (if 4 ≤ d then x.p2.IsHomogeneous (d - 4) else x.p2 = 0) }
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
  add_mem' {x y} hx hy := by
    refine ⟨hx.1.add hy.1, ?_, ?_⟩
    · have h1x := hx.2.1; have h1y := hy.2.1
      split_ifs at h1x h1y ⊢
      · exact h1x.add h1y
      · change x.p1 + y.p1 = 0; rw [h1x, h1y, add_zero]
    · have h2x := hx.2.2; have h2y := hy.2.2
      split_ifs at h2x h2y ⊢
      · exact h2x.add h2y
      · change x.p2 + y.p2 = 0; rw [h2x, h2y, add_zero]
  neg_mem' {x} hx := by
    refine ⟨hx.1.neg, ?_, ?_⟩
    · have h1x := hx.2.1
      split_ifs at h1x ⊢
      · exact h1x.neg
      · change -x.p1 = 0; rw [h1x, neg_zero]
    · have h2x := hx.2.2
      split_ifs at h2x ⊢
      · exact h2x.neg
      · change -x.p2 = 0; rw [h2x, neg_zero]

include hH in
/-- `SetLike.GradedMonoid` instance for `cyclicGrading K H`. -/
@[instance_reducible]
def cyclicGradedMonoid : SetLike.GradedMonoid (cyclicGrading K H) where
  one_mem := by
    refine ⟨MvPolynomial.isHomogeneous_one _ _, ?_, ?_⟩ <;> simp
  mul_mem {i j x y} hx hy := by
    have hp0 : (x * y).p0 = x.p0 * y.p0 - H * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
    have hp1 : (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - H * (x.p2 * y.p2) := rfl
    have hp2 : (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl
    have hmul_p : ∀ {a b : ℕ} {p q : MvPolynomial (Fin 4) K},
        (if a ≤ i then p.IsHomogeneous (i - a) else p = 0) →
        (if b ≤ j then q.IsHomogeneous (j - b) else q = 0) →
        if a + b ≤ i + j then (p * q).IsHomogeneous (i + j - (a + b)) else p * q = 0 := by
      intro a b p q hp hq
      by_cases hai : a ≤ i
      · by_cases hbj : b ≤ j
        · simp only [hai, hbj, ↓reduceIte] at hp hq
          have hab : a + b ≤ i + j := by omega
          simp only [hab, ↓reduceIte]
          have h := hp.mul hq
          rwa [show (i - a) + (j - b) = i + j - (a + b) by omega] at h
        · simp only [hbj, ↓reduceIte] at hq
          rw [hq, mul_zero]; split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
      · simp only [hai, ↓reduceIte] at hp
        rw [hp, zero_mul]; split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp0]
      have h00 : (x.p0 * y.p0).IsHomogeneous (i + j) := hx.1.mul hy.1
      have h12 := hmul_p (a := 2) (b := 4) hx.2.1 hy.2.2
      have h21 := hmul_p (a := 4) (b := 2) hx.2.2 hy.2.1
      by_cases h6 : 6 ≤ i + j
      · simp only [show 2 + 4 ≤ i + j by omega, show 4 + 2 ≤ i + j by omega, ↓reduceIte] at h12 h21
        have hsum : (H * (x.p1 * y.p2 + x.p2 * y.p1)).IsHomogeneous (i + j) := by
          have := hH.mul (h12.add h21)
          rwa [show 6 + (i + j - 6) = i + j by omega] at this
        exact h00.sub hsum
      · simp only [show ¬(2 + 4 ≤ i + j) by omega, show ¬(4 + 2 ≤ i + j) by omega, ↓reduceIte] at h12 h21
        rw [h12, h21, add_zero, mul_zero, sub_zero]; exact h00
    · rw [hp1]
      have h01 := hmul_p (a := 0) (b := 2) (by simpa using hx.1) hy.2.1
      have h10 := hmul_p (a := 2) (b := 0) hx.2.1 (by simpa using hy.1)
      have h22 := hmul_p (a := 4) (b := 4) hx.2.2 hy.2.2
      by_cases h2 : 2 ≤ i + j
      · simp only [h2, ↓reduceIte]
        simp only [show 0 + 2 ≤ i + j by omega, show 2 + 0 ≤ i + j by omega, ↓reduceIte] at h01 h10
        have hlin : (x.p0 * y.p1 + x.p1 * y.p0).IsHomogeneous (i + j - 2) := h01.add h10
        by_cases h8 : 8 ≤ i + j
        · simp only [show 4 + 4 ≤ i + j by omega, ↓reduceIte] at h22
          have hH22 : (H * (x.p2 * y.p2)).IsHomogeneous (i + j - 2) := by
            have := hH.mul h22
            rwa [show 6 + (i + j - 8) = i + j - 2 by omega] at this
          exact hlin.sub hH22
        · simp only [show ¬(4 + 4 ≤ i + j) by omega, ↓reduceIte] at h22
          rw [h22, mul_zero, sub_zero]; exact hlin
      · simp only [h2, ↓reduceIte]
        simp only [show ¬(0 + 2 ≤ i + j) by omega, show ¬(2 + 0 ≤ i + j) by omega,
          show ¬(4 + 4 ≤ i + j) by omega, ↓reduceIte] at h01 h10 h22
        rw [h01, h10, h22, add_zero, mul_zero, sub_zero]
    · rw [hp2]
      have h02 := hmul_p (a := 0) (b := 4) (by simpa using hx.1) hy.2.2
      have h11 := hmul_p (a := 2) (b := 2) hx.2.1 hy.2.1
      have h20 := hmul_p (a := 4) (b := 0) hx.2.2 (by simpa using hy.1)
      by_cases h4 : 4 ≤ i + j
      · simp only [h4, ↓reduceIte]
        simp only [show 0 + 4 ≤ i + j by omega, show 2 + 2 ≤ i + j by omega,
          show 4 + 0 ≤ i + j by omega, ↓reduceIte] at h02 h11 h20
        exact (h02.add h11).add h20
      · simp only [h4, ↓reduceIte]
        simp only [show ¬(0 + 4 ≤ i + j) by omega, show ¬(2 + 2 ≤ i + j) by omega,
          show ¬(4 + 0 ≤ i + j) by omega, ↓reduceIte] at h02 h11 h20
        rw [h02, h11, h20, add_zero, add_zero]

include hH in
/-- Explicit `GradedRing` instance on `CubicExt H` for any degree-6 homogeneous `H`. -/
@[instance_reducible]
def cyclicGradedRing : GradedRing (cyclicGrading K H) := by
  letI : SetLike.GradedMonoid (cyclicGrading K H) := cyclicGradedMonoid K H hH
  classical
  let comp (x : CubicExt (A := MvPolynomial (Fin 4) K) H) (d : ℕ) : cyclicGrading K H d :=
    ⟨⟨MvPolynomial.homogeneousComponent d x.p0,
      if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0,
      if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0⟩,
     ⟨MvPolynomial.homogeneousComponent_isHomogeneous d x.p0,
      by by_cases h2 : 2 ≤ d <;> simp only [h2, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ x.p1,
      by by_cases h4 : 4 ≤ d <;> simp only [h4, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ x.p2⟩⟩
  let decomp (x : CubicExt (A := MvPolynomial (Fin 4) K) H) :
      DirectSum ℕ (fun d => cyclicGrading K H d) :=
    DirectSum.mk (fun d => cyclicGrading K H d)
      (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
      (fun d => comp x d.1)
  refine
    { toGradedMonoid := cyclicGradedMonoid K H hH
      decompose' := decomp
      left_inv := fun x => by
        have hfin : ∀ (p : MvPolynomial (Fin 4) K) (N : ℕ), p.totalDegree < N →
            ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d p = p := by
          intro p N hN
          have hsum := MvPolynomial.sum_homogeneousComponent p
          conv_rhs => rw [← hsum]
          symm
          refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hd; omega)) ?_
          intro d _ hnot
          exact MvPolynomial.homogeneousComponent_eq_zero d p (by
            have := Finset.mem_range.not.mp hnot; omega)
        change (DirectSum.coeAddMonoidHom (cyclicGrading K H)) (decomp x) = x
        have hsum_coe : (DirectSum.coeAddMonoidHom (cyclicGrading K H))
            (DirectSum.mk (fun d => cyclicGrading K H d)
              (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
              (fun d => comp x d.1)) =
            ∑ d ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5),
              (comp x d : CubicExt H) := by
          have hmk : DirectSum.mk (fun d => cyclicGrading K H d)
              (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
              (fun d => comp x d.1) =
              ∑ d ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5),
                DirectSum.of (fun d => cyclicGrading K H d) d (comp x d) := by
            apply DirectSum.ext; intro i
            change DFinsupp.mk (β := fun d => cyclicGrading K H d)
                (Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5))
                (fun d => comp x d.1) i = _
            have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → DirectSum ℕ (fun d => cyclicGrading K H d)),
                (∑ d ∈ s, f d) i = ∑ d ∈ s, f d i := fun s f => by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
            rw [DFinsupp.mk_apply, hsum_apply]
            by_cases hi : i ∈ Finset.range (x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5)
            · rw [dif_pos hi, Finset.sum_eq_single i]
              · exact (DirectSum.of_eq_same (β := fun d => cyclicGrading K H d) i (comp x i)).symm
              · intro d _ hdi
                exact DirectSum.of_eq_of_ne (β := fun d => cyclicGrading K H d) d i (comp x d) hdi.symm
              · intro hnot; exact absurd hi hnot
            · rw [dif_neg hi]
              symm
              refine Finset.sum_eq_zero fun d hd =>
                DirectSum.of_eq_of_ne (β := fun d => cyclicGrading K H d) d i (comp x d)
                  (fun h => hi (h ▸ hd))
          rw [hmk, map_sum]
          refine Finset.sum_congr rfl fun d _ => DirectSum.coeAddMonoidHom_of _ _ _
        dsimp only [decomp]
        rw [hsum_coe]
        let N := x.p0.totalDegree + x.p1.totalDegree + x.p2.totalDegree + 5
        have hp0_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p0 =
            ∑ d ∈ Finset.range N, MvPolynomial.homogeneousComponent d x.p0 := by
          induction (Finset.range N) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p0, ih]
        have hp1_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p1 =
            ∑ d ∈ Finset.range N, if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0 := by
          induction (Finset.range N) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p1, ih]
        have hp2_sum : (∑ d ∈ Finset.range N, (comp x d : CubicExt H)).p2 =
            ∑ d ∈ Finset.range N, if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0 := by
          induction (Finset.range N) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, CubicExt.add_p2, ih]
        apply CubicExt.ext
        · rw [hp0_sum]; exact hfin x.p0 N (by omega)
        · rw [hp1_sum]
          have hsplit : N = 2 + (N - 2) := by omega
          rw [hsplit, Finset.sum_range_add]
          have hhead : ∑ d ∈ Finset.range 2, (if 2 ≤ d then MvPolynomial.homogeneousComponent (d - 2) x.p1 else 0) = 0 := by
            simp [Finset.sum_range_succ]
          rw [hhead, zero_add]
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
          exact hfin x.p1 (N - 2) (by omega)
        · rw [hp2_sum]
          have hsplit : N = 4 + (N - 4) := by omega
          rw [hsplit, Finset.sum_range_add]
          have hhead : ∑ d ∈ Finset.range 4, (if 4 ≤ d then MvPolynomial.homogeneousComponent (d - 4) x.p2 else 0) = 0 := by
            simp [Finset.sum_range_succ]
          rw [hhead, zero_add]
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
          exact hfin x.p2 (N - 4) (by omega)
      right_inv := fun g => by
        have hmk_apply : ∀ (s : Finset ℕ) (f : ∀ j : s, cyclicGrading K H j.1) (d : ℕ),
            DirectSum.mk (fun d => cyclicGrading K H d) s f d =
              if hd : d ∈ s then f ⟨d, hd⟩ else 0 := fun s f d => DFinsupp.mk_apply
        induction g using DirectSum.induction_on with
        | zero =>
          apply DirectSum.ext; intro d; apply Subtype.ext
          change (decomp 0 d : CubicExt H) = 0
          dsimp only [decomp]
          rw [hmk_apply]
          split_ifs <;> [apply CubicExt.ext <;> simp [comp]; rfl]
        | of i x =>
          apply DirectSum.ext; intro d; apply Subtype.ext
          rw [DirectSum.coeAddMonoidHom_of]
          have hcomp_eq : ∀ (n m : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous m →
              MvPolynomial.homogeneousComponent n p = if n = m then p else 0 :=
            fun n m p hp => MvPolynomial.homogeneousComponent_of_mem hp
          have hd_val : (decomp (x : CubicExt H) d : CubicExt H) =
              if d ∈ Finset.range ((x : CubicExt H).p0.totalDegree + (x : CubicExt H).p1.totalDegree +
                  (x : CubicExt H).p2.totalDegree + 5) then (comp (x : CubicExt H) d : CubicExt H) else 0 := by
            dsimp only [decomp]
            rw [hmk_apply]
            split_ifs <;> rfl
          rw [hd_val]
          by_cases hdi : d = i
          · subst hdi
            by_cases hx0 : (x : CubicExt H) = 0
            · rw [show x = 0 from Subtype.ext hx0, map_zero]
              split_ifs <;> [apply CubicExt.ext <;> simp [comp]; rfl]
            · have hmem_range : d ∈ Finset.range ((x : CubicExt H).p0.totalDegree +
                  (x : CubicExt H).p1.totalDegree + (x : CubicExt H).p2.totalDegree + 5) := by
                rw [Finset.mem_range]
                have hdeg_bound : ∀ {m : ℕ} {p : MvPolynomial (Fin 4) K}, p.IsHomogeneous m → p ≠ 0 →
                    m ≤ p.totalDegree := fun {m p} hp hne => by
                  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
                  have hw := hp (MvPolynomial.mem_support_iff.mp he)
                  have hle := MvPolynomial.le_totalDegree he
                  rw [Finsupp.weight_apply, Finsupp.sum] at hw
                  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
                  exact hw.symm.trans_le hle
                by_cases hp0 : (x : CubicExt H).p0 ≠ 0
                · have := hdeg_bound x.2.1 hp0; omega
                · push Not at hp0
                  by_cases hp1 : (x : CubicExt H).p1 ≠ 0
                  · have h1 := x.2.2.1
                    by_cases h2 : 2 ≤ d
                    · simp only [h2, ↓reduceIte] at h1
                      have := hdeg_bound h1 hp1; omega
                    · simp only [h2, ↓reduceIte] at h1; exact absurd h1 hp1
                  · push Not at hp1
                    by_cases hp2 : (x : CubicExt H).p2 ≠ 0
                    · have h2 := x.2.2.2
                      by_cases h4 : 4 ≤ d
                      · simp only [h4, ↓reduceIte] at h2
                        have := hdeg_bound h2 hp2; omega
                      · simp only [h4, ↓reduceIte] at h2; exact absurd h2 hp2
                    · push Not at hp2
                      exact absurd (CubicExt.ext hp0 hp1 hp2) hx0
              rw [if_pos hmem_range, DirectSum.of_eq_same]
              apply CubicExt.ext
              · exact hcomp_eq d d _ x.2.1 |>.trans (if_pos rfl)
              · have h1 := x.2.2.1
                dsimp only [comp]; split_ifs at h1 ⊢
                · exact (hcomp_eq (d - 2) (d - 2) _ h1).trans (if_pos rfl)
                · exact h1.symm
              · have h2 := x.2.2.2
                dsimp only [comp]; split_ifs at h2 ⊢
                · exact (hcomp_eq (d - 4) (d - 4) _ h2).trans (if_pos rfl)
                · exact h2.symm
          · have hof : DirectSum.of (fun k => cyclicGrading K H k) i x d = 0 :=
              DirectSum.of_eq_of_ne (β := fun k => cyclicGrading K H k) i d x hdi
            rw [hof]
            split_ifs with hmem
            · apply CubicExt.ext
              · exact (hcomp_eq d i _ x.2.1).trans (if_neg hdi)
              · have h1 := x.2.2.1
                dsimp only [comp]; split_ifs at h1 ⊢
                · exact (hcomp_eq (d - 2) (i - 2) _ h1).trans (if_neg (by omega))
                · simp [h1]
                · rfl
                · rfl
              · have h2 := x.2.2.2
                dsimp only [comp]; split_ifs at h2 ⊢
                · exact (hcomp_eq (d - 4) (i - 4) _ h2).trans (if_neg (by omega))
                · simp [h2]
                · rfl
                · rfl
            · rfl
        | add g₁ g₂ ih₁ ih₂ =>
          apply DirectSum.ext; intro d; apply Subtype.ext
          have hcomp_add : ∀ y z, (comp (y + z) d : CubicExt H) = (comp y d : CubicExt H) + (comp z d : CubicExt H) := by
            intro y z; apply CubicExt.ext <;> dsimp only [comp]
            · exact map_add _ y.p0 z.p0
            · by_cases h2 : 2 ≤ d <;> simp [h2, map_add]
            · by_cases h4 : 4 ≤ d <;> simp [h4, map_add]
          have hdecomp_eq : ∀ y : CubicExt H, ∀ d', (decomp y d' : CubicExt H) = (comp y d' : CubicExt H) := by
            intro y d'
            dsimp only [decomp]
            rw [hmk_apply]
            by_cases hd' : d' ∈ Finset.range (y.p0.totalDegree + y.p1.totalDegree + y.p2.totalDegree + 5)
            · simp [hd']
            · simp only [hd', ↓reduceDIte, ZeroMemClass.coe_zero]
              have hgt : y.p0.totalDegree + y.p1.totalDegree + y.p2.totalDegree + 5 ≤ d' :=
                Nat.le_of_not_lt (Finset.mem_range.not.mp hd')
              symm; apply CubicExt.ext <;> dsimp only [comp]
              · exact MvPolynomial.homogeneousComponent_eq_zero d' y.p0 (by omega)
              · split_ifs
                · exact MvPolynomial.homogeneousComponent_eq_zero (d' - 2) y.p1 (by omega)
                · rfl
              · split_ifs
                · exact MvPolynomial.homogeneousComponent_eq_zero (d' - 4) y.p2 (by omega)
                · rfl
          have h1 := congrArg (fun t => (t d : CubicExt H)) ih₁
          have h2 := congrArg (fun t => (t d : CubicExt H)) ih₂
          rw [map_add, hdecomp_eq, hcomp_add, ← hdecomp_eq, ← hdecomp_eq, h1, h2]
          rfl }

/-- Smooth weighted-projective cyclic threefold `T = Proj (K[x₀..x₃, u] / (u³ + H))`. -/
abbrev CyclicThreefold : Scheme.{u} :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj (cyclicGrading K H)

/-- Ring isomorphism `K ≃+* (cyclicGrading K H 0)`. -/
def tkZeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] : K ≃+* cyclicGrading K H 0 where
  toFun c := ⟨⟨MvPolynomial.C c, 0, 0⟩, by
    refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩ <;> simp⟩
  invFun x := x.1.p0.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    apply CubicExt.ext
    · ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.coeff_C]
      · change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        symm
        by_contra hne
        have hdeg := x.2.1 hne
        rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
        exact hm (Finsupp.ext fun i =>
          if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
    · have hp1 := x.2.2.1
      simp only [show ¬(2 ≤ 0) by decide, ↓reduceIte] at hp1
      exact hp1.symm
    · have hp2 := x.2.2.2
      simp only [show ¬(4 ≤ 0) by decide, ↓reduceIte] at hp2
      exact hp2.symm
  map_mul' c d := Subtype.ext (by
    apply CubicExt.ext <;> simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
  map_add' c d := Subtype.ext (by
    apply CubicExt.ext <;> simp)

/-- Structure morphism `sT : CyclicThreefold K H hH ⟶ Spec K`. -/
def sT : CyclicThreefold K H hH ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  sProj (tkZeroEquiv K H)

instance : (CyclicThreefold K H hH).IsSeparated := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact inferInstanceAs (Proj (cyclicGrading K H)).IsSeparated

/-- Graded ring hom `ofBase : P3Grad K →+*ᵍ cyclicGrading K H`. -/
def ofBaseGraded : P3Grad K →+*ᵍ cyclicGrading K H where
  __ := (CubicExt.ofBase (K := K) (h := H)).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx, ?_, ?_⟩
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]

lemma ofBase_mem_cyclicGrading {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : P ∈ P3Grad K d) :
    ofBaseGraded K H P ∈ cyclicGrading K H d :=
  (ofBaseGraded K H).map_mem hP

lemma ofBaseGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] (c : K) :
    ofBaseGraded K H (p3ZeroEquiv K c : MvPolynomial (Fin 4) K) = (tkZeroEquiv K H c : CubicExt H) :=
  rfl

lemma uElem_mem_cyclicGrading :
    CubicExt.uElem (h := H) ∈ cyclicGrading K H 2 := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · simp [CubicExt.uElem, MvPolynomial.isHomogeneous_one]
  · simp [CubicExt.uElem]

/-- Standard coordinate affine open `D_+(ofBase x_i) ⊂ CyclicThreefold K H hH`. -/
def tkOpen4 (i : Fin 4) : (CyclicThreefold K H hH).Opens :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))

private lemma ofBase_homog_mem_of_X_mem (I : Ideal (CubicExt (A := MvPolynomial (Fin 4) K) H))
    (hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CubicExt.ofBase (K := K) (h := H) p ∈ I := by
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem I fun m hm => ?_
  have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
  have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte]; omega
    · simp only [hji, ↓reduceIte, tsub_zero, add_zero]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

private lemma irrelevant_le_of_mem_X_and_u
    (I : Ideal (CubicExt (A := MvPolynomial (Fin 4) K) H))
    (hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ I)
    (hu : CubicExt.uElem (h := H) ∈ I) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (HomogeneousIdeal.irrelevant (cyclicGrading K H)).toIdeal ≤ I := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  classical
  intro x hx
  have h0 : (DirectSum.decompose (cyclicGrading K H) x 0 : CubicExt H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (cyclicGrading K H) x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose (cyclicGrading K H) x).support,
      (DirectSum.decompose (cyclicGrading K H) x d : CubicExt H) :=
    (DirectSum.sum_support_decompose (cyclicGrading K H) x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CubicExt H := (DirectSum.decompose (cyclicGrading K H) x d : CubicExt H)
  have hy_mem : y ∈ cyclicGrading K H d := (DirectSum.decompose (cyclicGrading K H) x d).2
  have hy_decomp : y = CubicExt.ofBase (K := K) (h := H) y.p0 +
      CubicExt.ofBase (K := K) (h := H) y.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) (h := H) y.p2 * CubicExt.uElem ^ 2 := by
    apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem K H I hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left I _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left I _ hu

lemma isAffineOpen_tkOpen4 (i : Fin 4) : IsAffineOpen (tkOpen4 K H hH i) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) _
    (ofBase_mem_cyclicGrading K H (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one

lemma iSup_tkOpen4_eq_top : ⨆ i : Fin 4, tkOpen4 K H hH i = ⊤ := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    change CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal
    by_contra hnot'
    exact hnot i (by simpa [tkOpen4, Proj.mem_basicOpen, ofBaseGraded, CubicExt.ofBase] using hnot')
  have hH_mem : CubicExt.ofBase (K := K) (h := H) H ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem K H x.asHomogeneousIdeal.toIdeal hX (by omega) H hH
  have hu3 : (CubicExt.uElem (h := H)) ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [CubicExt.uElem_cube]
    exact neg_mem hH_mem
  have hu : CubicExt.uElem (h := H) ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u K H hH x.asHomogeneousIdeal.toIdeal hX hu)

/-- Standard 4-open affine cover `{D_+(ofBase x_i)}` of `CyclicThreefold K H hH`. -/
def tkStdCover : FinAffineCover (CyclicThreefold K H hH) where
  m := 4
  open_ := tkOpen4 K H hH
  isAffine := isAffineOpen_tkOpen4 K H hH
  covers := iSup_tkOpen4_eq_top K H hH

/-- Scheme `OpenCover` of `CyclicThreefold K H hH` by the 4 `Proj.awayι` charts. -/
abbrev tkOpen4Cover : (CyclicThreefold K H hH).OpenCover :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  { I₀ := Fin 4
    X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i))))
    f := fun i => Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun _ => by change IsOpenImmersion (Proj.awayι (cyclicGrading K H) _ _ _); infer_instance⟩
      have hx : x ∈ ⨆ i : Fin 4, tkOpen4 K H hH i := by rw [iSup_tkOpen4_eq_top K H hH]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      have hrange : (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one).opensRange =
          tkOpen4 K H hH i :=
        Proj.opensRange_awayι (cyclicGrading K H) _ _ _
      rw [← hrange] at hi
      exact ⟨i, hi⟩ }

/-- Degree-3 branched covering morphism `π : CyclicThreefold K H hH ⟶ ℙ³_K`, constructed by
gluing over `tkOpen4Cover` (zero extra options). -/
def piTK : CyclicThreefold K H hH ⟶ P3 K :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (tkOpen4Cover K H hH).glueMorphisms
    (fun (i : Fin 4) =>
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one)
    (fun (i j : Fin 4) => by
      let iso := Proj.pullbackAwayιIso (cyclicGrading K H)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one rfl
      change Limits.pullback.fst (Proj.awayι (cyclicGrading K H) _ _ _) (Proj.awayι (cyclicGrading K H) _ _ _) ≫ _ =
        Limits.pullback.snd (Proj.awayι (cyclicGrading K H) _ _ _) (Proj.awayι (cyclicGrading K H) _ _ _) ≫ _
      rw [← cancel_epi iso.inv,
          Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
          ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      let gL : HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * MvPolynomial.X j) →+*
          HomogeneousLocalization.Away (cyclicGrading K H)
            (ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j)) :=
        (awayEquivOfEq (𝒜 := cyclicGrading K H)
          (map_mul (ofBaseGraded K H) (MvPolynomial.X i) (MvPolynomial.X j))).toRingHom.comp
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i * MvPolynomial.X j))
      have hL : CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) rfl) =
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K)
            (mem_P3Grad_X K j) rfl) ≫
          CommRingCat.ofHom gL := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro z
        obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
        apply HomogeneousLocalization.val_injective
        have hmul_eq : ofBaseGraded K H (MvPolynomial.X i * MvPolynomial.X j) =
            ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j) :=
          map_mul (ofBaseGraded K H) _ _
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gL]
        rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
            HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk]
        have hcast_mk : ∀ {x y : CubicExt H} (hxy : x = y) {m : ℕ} (hx : x ∈ cyclicGrading K H m)
            (hy : y ∈ cyclicGrading K H m) (k : ℕ) (b : CubicExt H) (hb : b ∈ cyclicGrading K H (k • m)),
            (awayEquivOfEq (𝒜 := cyclicGrading K H) hxy).toRingHom (HomogeneousLocalization.Away.mk (cyclicGrading K H) hx k b hb) =
              HomogeneousLocalization.Away.mk (cyclicGrading K H) hy k b hb := by
          intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
        rw [hcast_mk hmul_eq
              ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_X K j)))
              (SetLike.mul_mem_graded (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
                (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j))),
            HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
        simp only [map_mul, map_pow]
      have hR : CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) (mul_comm _ _)) =
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K)
            (mem_P3Grad_X K i) (mul_comm _ _)) ≫
          CommRingCat.ofHom gL := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro z
        obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K j)
        apply HomogeneousLocalization.val_injective
        have hmul_eq : ofBaseGraded K H (MvPolynomial.X i * MvPolynomial.X j) =
            ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j) :=
          map_mul (ofBaseGraded K H) _ _
        have hcast_mk : ∀ {x y : CubicExt H} (hxy : x = y) {m : ℕ} (hx : x ∈ cyclicGrading K H m)
            (hy : y ∈ cyclicGrading K H m) (k : ℕ) (b : CubicExt H) (hb : b ∈ cyclicGrading K H (k • m)),
            (awayEquivOfEq (𝒜 := cyclicGrading K H) hxy).toRingHom (HomogeneousLocalization.Away.mk (cyclicGrading K H) hx k b hb) =
              HomogeneousLocalization.Away.mk (cyclicGrading K H) hy k b hb := by
          intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gL]
        rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
            HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
            hcast_mk hmul_eq
              ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_X K j)))
              (SetLike.mul_mem_graded (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
                (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j))),
            HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
        simp only [map_mul, map_pow]
      change Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) rfl)) ≫ _ =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) (mul_comm _ _))) ≫ _
      rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc,
          Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι])

lemma awayι_comp_piTK (i : Fin 4) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one ≫
        piTK K H hH =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one :=
  (tkOpen4Cover K H hH).ι_glueMorphisms _ _ i

lemma piTK_comp_sP3 : piTK K H hH ≫ sP3 K = sT K H hH := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (piTK K H hH ≫ sP3 K) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ sT K H hH
  rw [← Category.assoc, awayι_comp_piTK K H hH i, sP3, sT, sProj, sProj,
      Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- Graded deck automorphism `ω_T` of `cyclicGrading K H` (`u ↦ ζ • u`). -/
def omegaGraded (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    cyclicGrading K H →+*ᵍ cyclicGrading K H where
  __ := (CubicExt.deckAut (K := K) (h := H) ζ (zeta_cube hζ)).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h2 : 2 ≤ d
      · simp only [h2, ↓reduceIte] at hx1 ⊢
        change (ζ • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have h := (MvPolynomial.isHomogeneous_C (Fin 4) ζ).mul hx1
        rw [zero_add] at h
        exact h
      · simp only [h2, ↓reduceIte] at hx1 ⊢
        change ζ • x.p1 = 0; rw [hx1, smul_zero]
    · have hx2 := hx.2.2
      by_cases h4 : 4 ≤ d
      · simp only [h4, ↓reduceIte] at hx2 ⊢
        change (ζ ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have h := (MvPolynomial.isHomogeneous_C (Fin 4) (ζ ^ 2)).mul hx2
        rw [zero_add] at h
        exact h
      · simp only [h4, ↓reduceIte] at hx2 ⊢
        change ζ ^ 2 • x.p2 = 0; rw [hx2, smul_zero]

lemma omegaGraded_ofBaseGraded (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : MvPolynomial (Fin 4) K) :
    omegaGraded K H ζ hζ (ofBaseGraded K H p) = ofBaseGraded K H p := by
  apply CubicExt.ext
  · rfl
  · exact smul_zero ζ
  · exact smul_zero (ζ ^ 2)

lemma omegaGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (c : K) :
    omegaGraded K H ζ hζ (tkZeroEquiv K H c : CubicExt H) = (tkZeroEquiv K H c : CubicExt H) :=
  omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.C c)

lemma omegaGraded_bijective (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Bijective (omegaGraded K H ζ hζ) :=
  (CubicExt.deckAut (K := K) (h := H) ζ (zeta_cube hζ)).bijective

/-- Deck automorphism `ω_T : CyclicThreefold K H hH ⟶ CyclicThreefold K H hH` (`u ↦ ζ • u`). -/
def omegaTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    CyclicThreefold K H hH ⟶ CyclicThreefold K H hH :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.map (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))

lemma omegaTK_pow_three (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ =
      𝟙 (CyclicThreefold K H hH) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hζ3 := zeta_cube hζ
  have hcomp : (omegaGraded K H ζ hζ).comp ((omegaGraded K H ζ hζ).comp (omegaGraded K H ζ hζ)) =
      GradedRingHom.id (cyclicGrading K H) := by
    apply GradedRingHom.ext; intro x
    apply CubicExt.ext
    · rfl
    · change ζ • (ζ • (ζ • x.p1)) = x.p1
      rw [smul_smul, smul_smul, show ζ * ζ * ζ = ζ ^ 3 by ring, hζ3, one_smul]
    · change ζ ^ 2 • (ζ ^ 2 • (ζ ^ 2 • x.p2)) = x.p2
      rw [smul_smul, smul_smul, show ζ ^ 2 * ζ ^ 2 * ζ ^ 2 = (ζ ^ 3) ^ 2 by ring, hζ3, one_pow, one_smul]
  rw [omegaTK, ← Proj.map_comp, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma omegaTK_comp_piTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ piTK K H hH = piTK K H hH := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (omegaTK K H hH ζ hζ ≫ piTK K H hH) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ piTK K H hH
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i)
  have hL := awayι_comp_map_of_eq (cyclicGrading K H) (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    Nat.zero_lt_one (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hfix
  rw [← Category.assoc, omegaTK, hL, Category.assoc, Category.assoc, awayι_comp_piTK K H hH i,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 1; congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  have h1 : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
      (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        n (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
  rw [h1]
  change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
      (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) _ _) = _
  rw [away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hfix]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, omegaGraded_ofBaseGraded]

lemma omegaTK_comp_sT (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ sT K H hH = sT K H hH := by
  rw [← piTK_comp_sP3 K H hH, ← Category.assoc, omegaTK_comp_piTK K H hH ζ hζ]

/-- Involution `σ_T` on `CubicExt H` when `σ(H) = H`: `(x₀, x₁, x₂, x₃, u) ↦ (x₀, x₁, -x₂, -x₃, u)`. -/
def sigmaCubicAut (hσH : sigmaP3Poly K H = H) :
    CubicExt (A := MvPolynomial (Fin 4) K) H ≃ₐ[K] CubicExt (A := MvPolynomial (Fin 4) K) H where
  toFun x := ⟨sigmaP3Poly K x.p0, sigmaP3Poly K x.p1, sigmaP3Poly K x.p2⟩
  invFun x := ⟨sigmaP3Poly K x.p0, sigmaP3Poly K x.p1, sigmaP3Poly K x.p2⟩
  left_inv x := CubicExt.ext ((sigmaP3Poly K).left_inv x.p0)
    ((sigmaP3Poly K).left_inv x.p1) ((sigmaP3Poly K).left_inv x.p2)
  right_inv x := CubicExt.ext ((sigmaP3Poly K).right_inv x.p0)
    ((sigmaP3Poly K).right_inv x.p1) ((sigmaP3Poly K).right_inv x.p2)
  map_add' x y := CubicExt.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := by
    apply CubicExt.ext <;>
      simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul, hσH]
  commutes' c := by
    apply CubicExt.ext
    · exact (sigmaP3Poly K).commutes c
    · exact map_zero (sigmaP3Poly K)
    · exact map_zero (sigmaP3Poly K)

/-- Graded involution `σ_T` of `cyclicGrading K H` when `σ(H) = H`. -/
def sigmaGraded (hσH : sigmaP3Poly K H = H) :
    cyclicGrading K H →+*ᵍ cyclicGrading K H where
  __ := (sigmaCubicAut K H hσH).toRingHom
  map_mem {d x} hx := by
    refine ⟨sigmaP3Poly_isHomogeneous K hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      split_ifs at hx1 ⊢
      · exact sigmaP3Poly_isHomogeneous K hx1
      · change sigmaP3Poly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2
      split_ifs at hx2 ⊢
      · exact sigmaP3Poly_isHomogeneous K hx2
      · change sigmaP3Poly K x.p2 = 0; rw [hx2, map_zero]

lemma sigmaGraded_bijective (hσH : sigmaP3Poly K H = H) :
    Function.Bijective (sigmaGraded K H hσH) :=
  (sigmaCubicAut K H hσH).bijective

/-- Involution `σ_T : CyclicThreefold K H hH ⟶ CyclicThreefold K H hH` when `σ(H) = H`. -/
def sigmaTK (hσH : sigmaP3Poly K H = H) :
    CyclicThreefold K H hH ⟶ CyclicThreefold K H hH :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.map (sigmaGraded K H hσH)
    (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))

lemma sigmaTK_sq (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sigmaTK K H hH hσH = 𝟙 (CyclicThreefold K H hH) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hcomp : (sigmaGraded K H hσH).comp (sigmaGraded K H hσH) = GradedRingHom.id (cyclicGrading K H) := by
    apply GradedRingHom.ext; intro x
    exact (sigmaCubicAut K H hσH).left_inv x
  rw [sigmaTK, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma omegaTK_comm_sigmaTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H) :
    omegaTK K H hH ζ hζ ≫ sigmaTK K H hH hσH = sigmaTK K H hH hσH ≫ omegaTK K H hH ζ hζ := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hcomp : (omegaGraded K H ζ hζ).comp (sigmaGraded K H hσH) =
      (sigmaGraded K H hσH).comp (omegaGraded K H ζ hζ) := by
    apply GradedRingHom.ext; intro x
    apply CubicExt.ext
    · rfl
    · exact (map_smul (sigmaP3Poly K) ζ x.p1).symm
    · exact (map_smul (sigmaP3Poly K) (ζ ^ 2) x.p2).symm
  rw [omegaTK, sigmaTK, ← Proj.map_comp, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact hcongr hcomp _ _

lemma sigmaTK_comp_piTK (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ piTK K H hH = piTK K H hH ≫ sigmaP3 K := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply (tkOpen4Cover K H hH).hom_ext
  intro (i : Fin 4)
  change Proj.awayι (cyclicGrading K H) _ _ _ ≫ (sigmaTK K H hH hσH ≫ piTK K H hH) =
    Proj.awayι (cyclicGrading K H) _ _ _ ≫ (piTK K H hH ≫ sigmaP3 K)
  have hX_s : sigmaP3Graded K (MvPolynomial.X i) = if i.val < 2 then MvPolynomial.X i else -MvPolynomial.X i := by
    change sigmaP3Poly K (MvPolynomial.X i) = _; simp [sigmaP3Poly]
  have ha_comm : ∀ a : MvPolynomial (Fin 4) K,
      sigmaGraded K H hσH (ofBaseGraded K H a) = ofBaseGraded K H (sigmaP3Graded K a) := fun a => by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, sigmaP3Graded, CubicExt.ofBase]
  have hX_T : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
      if i.val < 2 then ofBaseGraded K H (MvPolynomial.X i)
      else -ofBaseGraded K H (MvPolynomial.X i) := by
    rw [ha_comm, hX_s]
    split_ifs <;> [rfl; exact map_neg (ofBaseGraded K H) _]
  by_cases hi : i.val < 2
  · have hP : sigmaP3Graded K (MvPolynomial.X i) = MvPolynomial.X i := by rw [hX_s, if_pos hi]
    have hT : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
        ofBaseGraded K H (MvPolynomial.X i) := by rw [hX_T, if_pos hi]
    have hL1 := awayι_comp_map_of_eq (cyclicGrading K H) (sigmaGraded K H hσH)
      (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))
      Nat.zero_lt_one (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT
    have hR1 := awayι_comp_map_of_eq (P3Grad K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      Nat.zero_lt_one (mem_P3Grad_X K i) (mem_P3Grad_X K i) hP
    rw [← Category.assoc, sigmaTK, hL1, Category.assoc, Category.assoc, awayι_comp_piTK K H hH i,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    conv_rhs =>
      rw [← Category.assoc, awayι_comp_piTK K H hH i, Category.assoc, sigmaP3, hR1,
          ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 1; congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have hLval : (awayEquivOfEq (𝒜 := cyclicGrading K H) hT)
        (HomogeneousLocalization.Away.map (sigmaGraded K H hσH)
          (ofBaseGraded K H (MvPolynomial.X i))
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha))) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
          (sigmaGraded K H hσH (ofBaseGraded K H a)) ((sigmaGraded K H hσH).map_mem ((ofBaseGraded K H).map_mem ha)) := by
      have h1 : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
            (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha) := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      rw [h1]
      exact away_cast_map_mk (cyclicGrading K H) (sigmaGraded K H hσH)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT
        (ofBaseGraded K H a) ((ofBaseGraded K H).map_mem ha)
    have hRval : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
        ((awayEquivOfEq (𝒜 := P3Grad K) hP)
          (HomogeneousLocalization.Away.map (sigmaP3Graded K) (MvPolynomial.X i)
            (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha))) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) n
          (ofBaseGraded K H (sigmaP3Graded K a)) ((ofBaseGraded K H).map_mem ((sigmaP3Graded K).map_mem ha)) := by
      rw [away_cast_map_mk (P3Grad K) (sigmaP3Graded K) (mem_P3Grad_X K i)
        (mem_P3Grad_X K i) hP a ha]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
    change (awayEquivOfEq (𝒜 := cyclicGrading K H) hT) _ =
      HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i) ((awayEquivOfEq (𝒜 := P3Grad K) hP) _)
    rw [hLval, hRval]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, ha_comm a]
  · have hP : sigmaP3Graded K (MvPolynomial.X i) = -MvPolynomial.X i := by rw [hX_s, if_neg hi]
    have hP' : sigmaP3Graded K (-MvPolynomial.X i) = MvPolynomial.X i := by
      rw [map_neg, hP, neg_neg]
    have hT : sigmaGraded K H hσH (ofBaseGraded K H (MvPolynomial.X i)) =
        -ofBaseGraded K H (MvPolynomial.X i) := by rw [hX_T, if_neg hi]
    have hT' : sigmaGraded K H hσH (-ofBaseGraded K H (MvPolynomial.X i)) =
        ofBaseGraded K H (MvPolynomial.X i) := by
      rw [map_neg, hT, neg_neg]
    have hneg_mem_T : (-1 : CubicExt H) ∈ cyclicGrading K H 0 :=
      neg_mem (SetLike.one_mem_graded (A := cyclicGrading K H))
    have hneg_mem_P : (-1 : MvPolynomial (Fin 4) K) ∈ P3Grad K 0 :=
      neg_mem (SetLike.one_mem_graded (A := P3Grad K))
    have hneg_eq_T : -ofBaseGraded K H (MvPolynomial.X i) =
        ofBaseGraded K H (MvPolynomial.X i) * (-1) := by ring
    have hneg_eq_P : -MvPolynomial.X i = MvPolynomial.X i * (-1 : MvPolynomial (Fin 4) K) := by ring
    have haway_neg_T : Proj.awayι (cyclicGrading K H) (-ofBaseGraded K H (MvPolynomial.X i))
          (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H) hneg_mem_T hneg_eq_T)) ≫
          Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one :=
      (Proj.SpecMap_awayMap_awayι (cyclicGrading K H)
        (f_deg := ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (hm := Nat.zero_lt_one) (g_deg := hneg_mem_T) (hx := hneg_eq_T)).symm
    have haway_neg_P : Proj.awayι (P3Grad K) (-MvPolynomial.X i)
          (neg_mem (mem_P3Grad_X K i)) Nat.zero_lt_one =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K) hneg_mem_P hneg_eq_P)) ≫
          Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one :=
      (Proj.SpecMap_awayMap_awayι (P3Grad K)
        (f_deg := mem_P3Grad_X K i)
        (hm := Nat.zero_lt_one) (g_deg := hneg_mem_P) (hx := hneg_eq_P)).symm
    have hL1 := awayι_comp_map_of_eq (cyclicGrading K H) (sigmaGraded K H hσH)
      (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))
      Nat.zero_lt_one (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT'
    have hR1 := awayι_comp_map_of_eq (P3Grad K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      Nat.zero_lt_one (neg_mem (mem_P3Grad_X K i)) (mem_P3Grad_X K i) hP'
    rw [← Category.assoc, sigmaTK, hL1, Category.assoc, Category.assoc, haway_neg_T, Category.assoc,
        awayι_comp_piTK K H hH i, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    conv_rhs =>
      rw [← Category.assoc, awayι_comp_piTK K H hH i, Category.assoc, sigmaP3, hR1,
          haway_neg_P, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 1; congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    have hL_step : HomogeneousLocalization.awayMap (cyclicGrading K H) hneg_mem_T hneg_eq_T
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha)) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))) n
          (ofBaseGraded K H a * (-1 : CubicExt H) ^ n) (by
            simpa [add_zero] using SetLike.mul_mem_graded ((ofBaseGraded K H).map_mem ha)
              (SetLike.pow_mem_graded n hneg_mem_T)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
          HomogeneousLocalization.Away.val_mk]
    have hR_step : HomogeneousLocalization.awayMap (P3Grad K) hneg_mem_P hneg_eq_P
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) n a ha) =
        HomogeneousLocalization.Away.mk (P3Grad K) (neg_mem (mem_P3Grad_X K i)) n
          (a * (-1 : MvPolynomial (Fin 4) K) ^ n) (by
            simpa [add_zero] using SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hneg_mem_P)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
    rw [hL_step, hR_step]
    change awayEquivOfEq (𝒜 := cyclicGrading K H) hT' _ =
      HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
        (awayEquivOfEq (𝒜 := P3Grad K) hP' _)
    rw [away_cast_map_mk (cyclicGrading K H) (sigmaGraded K H hσH)
        (neg_mem (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) hT' _ _,
      away_cast_map_mk (P3Grad K) (sigmaP3Graded K)
        (neg_mem (mem_P3Grad_X K i)) (mem_P3Grad_X K i) hP' _ _]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk,
      map_mul, map_pow, map_neg, map_one, ha_comm a]

lemma sigmaTK_comp_sT (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sT K H hH = sT K H hH := by
  rw [← piTK_comp_sP3 K H hH, ← Category.assoc, sigmaTK_comp_piTK K H hH hσH,
      Category.assoc, sigmaP3_comp_sP3 K]

/-- `ℙ³_R` is separated (as a `Proj` over `Spec R`). -/
instance isSeparated_P3 (R : Type u) [CommRing R] : (P3 R).IsSeparated :=
  inferInstanceAs (Proj (P3Grad R)).IsSeparated

private lemma awayι_congr_deg {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f : A}
    (h₁ : f ∈ 𝒜 m₁) (h₂ : f ∈ 𝒜 m₂) (hp₁ : 0 < m₁) (hp₂ : 0 < m₂) :
    Proj.awayι 𝒜 f h₁ hp₁ = Proj.awayι 𝒜 f h₂ hp₂ := by
  subst hm; rfl

private lemma awayι_comp_pi_abstract {A B : Type u} [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σB B] [AddSubgroupClass σB B]
    (𝒜 : ℕ → σA) (ℬ : ℕ → σB) [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (π : Proj ℬ ⟶ Proj 𝒜)
    {n : ℕ} (s : Fin n → A) (hs : ∀ i, s i ∈ 𝒜 1)
    (hcov : ⨆ i : Fin n, Proj.basicOpen ℬ (φ (s i)) = ⊤)
    (hpi_s : ∀ i : Fin n, Proj.awayι ℬ (φ (s i)) (φ.map_mem (hs i)) Nat.zero_lt_one ≫ π =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i))) ≫
        Proj.awayι 𝒜 (s i) (hs i) Nat.zero_lt_one)
    {d : ℕ} (hd : 0 < d) (F : A) (hF : F ∈ 𝒜 d) :
    Proj.awayι ℬ (φ F) (φ.map_mem hF) hd ≫ π =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F)) ≫
        Proj.awayι 𝒜 F hF hd := by
  let U := Proj.basicOpen ℬ (φ F)
  let eF := Proj.basicOpenIsoSpec ℬ (φ F) (φ.map_mem hF) hd
  rw [Proj.awayι, Category.assoc, Iso.inv_comp_eq]
  let hle : ∀ i : Fin n, Proj.basicOpen ℬ (φ F * φ (s i)) ≤ U :=
    fun i => Proj.basicOpen_mono ℬ _ _ ⟨φ (s i), rfl⟩
  let covU : U.toScheme.OpenCover :=
    { I₀ := Fin n
      X := fun i => (Proj.basicOpen ℬ (φ F * φ (s i))).toScheme
      f := fun i => (Proj ℬ).homOfLE (hle i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun _ => inferInstance⟩
        have hx : x.1 ∈ ⨆ i : Fin n, Proj.basicOpen ℬ (φ (s i)) := by rw [hcov]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have hmem : x.1 ∈ Proj.basicOpen ℬ (φ F * φ (s i)) := by
          rw [Proj.basicOpen_mul]; exact ⟨x.2, hi⟩
        refine ⟨i, ⟨⟨x.1, hmem⟩, ?_⟩⟩
        apply U.ι.isOpenEmbedding.injective
        change ((Proj ℬ).homOfLE (hle i) ≫ U.ι).base ⟨x.1, hmem⟩ = U.ι.base x
        rw [Scheme.homOfLE_ι]; rfl }
  apply covU.hom_ext
  intro (i : Fin n)
  let eFX := Proj.basicOpenIsoSpec ℬ (φ F * φ (s i))
    (SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i)))
    (Nat.lt_of_lt_of_le hd (Nat.le_add_right d 1))
  rw [← cancel_epi eFX.inv]
  change eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ U.ι ≫ π) =
    eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ eF.hom ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F)) ≫
      Proj.awayι 𝒜 F hF hd)
  have hLHS : eFX.inv ≫ ((Proj ℬ).homOfLE (hle i) ≫ U.ι ≫ π) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem hF) (mul_comm _ _))) ≫
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i))) ≫
      Proj.awayι 𝒜 (s i) (hs i) Nat.zero_lt_one := by
    rw [← Category.assoc ((Proj ℬ).homOfLE (hle i)), Scheme.homOfLE_ι]
    have haway : eFX.inv ≫ (Proj.basicOpen ℬ (φ F * φ (s i))).ι =
        Proj.awayι ℬ (φ F * φ (s i))
          (show φ F * φ (s i) ∈ ℬ (1 + d) by
            have hm := SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i))
            rwa [Nat.add_comm] at hm)
          (by omega : 0 < 1 + d) :=
      awayι_congr_deg ℬ (Nat.add_comm d 1) _ _ _ _
    rw [← Category.assoc, haway]
    have hsp := Proj.SpecMap_awayMap_awayι ℬ
      (f_deg := φ.map_mem (hs i)) (hm := Nat.zero_lt_one)
      (g_deg := φ.map_mem hF) (hx := mul_comm (φ F) (φ (s i)))
    rw [← hsp, Category.assoc]
    congr 1
    exact hpi_s i
  have hRHS_step : eFX.inv ≫ (Proj ℬ).homOfLE (hle i) ≫ eF.hom =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem (hs i)) rfl)) := by
    rw [Iso.inv_comp_eq]
    exact (Proj.basicOpenToSpec_SpecMap_awayMap ℬ (g_deg := φ.map_mem (hs i)) (hx := rfl)).symm
  rw [hLHS, ← Spec.map_comp_assoc]
  conv_rhs =>
    rw [← Category.assoc eFX.inv, ← Category.assoc (eFX.inv ≫ _), Category.assoc eFX.inv,
        hRHS_step, ← Spec.map_comp_assoc]
  have hmul_eq : φ (F * s i) = φ F * φ (s i) := map_mul φ F (s i)
  let gFX : HomogeneousLocalization.Away 𝒜 (F * s i) →+*
      HomogeneousLocalization.Away ℬ (φ F * φ (s i)) :=
    (awayEquivOfEq (𝒜 := ℬ) hmul_eq).toRingHom.comp (HomogeneousLocalization.Away.map φ (F * s i))
  have hcast_mk : ∀ {x y : B} (hxy : x = y) {m : ℕ} (hx : x ∈ ℬ m)
      (hy : y ∈ ℬ m) (k : ℕ) (b : B) (hb : b ∈ ℬ (k • m)),
      (awayEquivOfEq (𝒜 := ℬ) hxy).toRingHom (HomogeneousLocalization.Away.mk ℬ hx k b hb) =
        HomogeneousLocalization.Away.mk ℬ hy k b hb := by
    intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
  have hFX_mem : φ F * φ (s i) ∈ ℬ (d + 1) := SetLike.mul_mem_graded (φ.map_mem hF) (φ.map_mem (hs i))
  have hFX_mem' : φ F * φ (s i) ∈ ℬ (1 + d) := by rwa [Nat.add_comm] at hFX_mem
  have hL : CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (s i)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem hF) (mul_comm _ _)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF (mul_comm _ _)) ≫
      CommRingCat.ofHom gFX := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective 𝒜 (hs i)
    apply HomogeneousLocalization.val_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gFX]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
        hcast_mk hmul_eq (φ.map_mem (by
          have := SetLike.mul_mem_graded hF (hs i); rwa [Nat.add_comm] at this)) hFX_mem',
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
    rfl
  have hR : CommRingCat.ofHom (HomogeneousLocalization.Away.map φ F) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ (φ.map_mem (hs i)) rfl) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (hs i) rfl) ≫
      CommRingCat.ofHom gFX := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective 𝒜 hF
    apply HomogeneousLocalization.val_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gFX]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
        hcast_mk hmul_eq (φ.map_mem (SetLike.mul_mem_graded hF (hs i))) hFX_mem,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
    rfl
  rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc]
  have hp1 := Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hs i) (hm := Nat.zero_lt_one)
    (g_deg := hF) (hx := mul_comm F (s i))
  have hp2 := Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hF) (hm := hd)
    (g_deg := hs i) (hx := rfl)
  rw [hp1, hp2]
  congr 1

/-- General basic-open compatibility `awayι (ofBase F) ≫ piTK = Spec.map (Away.map ofBaseGraded F) ≫ awayι F`
for ANY homogeneous polynomial `F ∈ P3Grad K d` of positive degree `0 < d`. -/
lemma awayι_comp_piTK_general {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Proj.awayι (cyclicGrading K H) (ofBaseGraded K H F) ((ofBaseGraded K H).map_mem hF) hd ≫
        piTK K H hH =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) ≫
        Proj.awayι (P3Grad K) F hF hd := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact awayι_comp_pi_abstract (P3Grad K) (cyclicGrading K H) (ofBaseGraded K H) (piTK K H hH)
    (fun i : Fin 4 => MvPolynomial.X i) (mem_P3Grad_X K) (iSup_tkOpen4_eq_top K H hH)
    (awayι_comp_piTK K H hH) hd F hF

/-- Helper: membership of `(Proj.awayι 𝒜 s).base y` in `Proj.basicOpen 𝒜 F`. -/
private lemma awayι_mem_basicOpen_iff {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) {d : ℕ} (hd : 0 < d) {F : A} (hF : F ∈ 𝒜 d)
    (y : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 s))) :
    (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 F ↔
      HomogeneousLocalization.Away.isLocalizationElem hs hF ∉ y.asIdeal := by
  have hinj : Function.Injective (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base :=
    (Proj.awayι 𝒜 s hs Nat.zero_lt_one).isOpenEmbedding.injective
  have hmem_s : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 s := by
    rw [← Proj.opensRange_awayι 𝒜 s hs Nat.zero_lt_one]
    exact ⟨y, rfl⟩
  have h1 : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 F ↔
      (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈ Proj.basicOpen 𝒜 (s * F) := by
    rw [Proj.basicOpen_mul]
    exact ⟨fun h => ⟨hmem_s, h⟩, fun h => h.2⟩
  rw [h1, ← Proj.opensRange_awayι 𝒜 (s * F) (SetLike.mul_mem_graded hs hF) (by omega)]
  change (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈
      Set.range (Proj.awayι 𝒜 (s * F) (SetLike.mul_mem_graded hs hF) (by omega)).base ↔ _
  rw [← Proj.SpecMap_awayMap_awayι 𝒜 (f_deg := hs) (hm := Nat.zero_lt_one) (g_deg := hF) (hx := rfl)]
  have hrange : (Proj.awayι 𝒜 s hs Nat.zero_lt_one).base y ∈
      Set.range ((Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF rfl)) ≫
        Proj.awayι 𝒜 s hs Nat.zero_lt_one).base) ↔
      y ∈ Set.range (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hF rfl))).base := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hinj hw⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, rfl⟩
  rw [hrange]
  letI : Algebra (HomogeneousLocalization.Away 𝒜 s) (HomogeneousLocalization.Away 𝒜 (s * F)) :=
    (HomogeneousLocalization.awayMap 𝒜 hF rfl).toAlgebra
  haveI : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hs hF)
      (HomogeneousLocalization.Away 𝒜 (s * F)) :=
    HomogeneousLocalization.Away.isLocalization_mul hs hF rfl one_ne_zero
  have hcomap := PrimeSpectrum.localization_away_comap_range
    (HomogeneousLocalization.Away 𝒜 (s * F))
    (HomogeneousLocalization.Away.isLocalizationElem hs hF)
  change y ∈ Set.range (PrimeSpectrum.comap (HomogeneousLocalization.awayMap 𝒜 hF rfl)) ↔ _
  rw [show HomogeneousLocalization.awayMap 𝒜 hF rfl =
      algebraMap (HomogeneousLocalization.Away 𝒜 s) (HomogeneousLocalization.Away 𝒜 (s * F)) from rfl,
      hcomap]
  rfl

/-- Preimage of ANY basic open `D_+(F) ⊂ ℙ³_K` under `π : CyclicThreefold K H hH ⟶ ℙ³_K` is
`D_+(ofBase F) ⊂ CyclicThreefold K H hH`! -/
lemma piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  ext x
  have hx : x ∈ ⨆ i : Fin 4, tkOpen4 K H hH i := by rw [iSup_tkOpen4_eq_top K H hH]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  rw [tkOpen4, ← Proj.opensRange_awayι (cyclicGrading K H) _
      (ofBase_mem_cyclicGrading K H (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one] at hi
  obtain ⟨y, rfl⟩ := hi
  change (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) _ _ _).base y) ∈ Proj.basicOpen (P3Grad K) F ↔
    (Proj.awayι (cyclicGrading K H) _ _ _).base y ∈ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
  have hpi : (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y) =
      (Proj.awayι (P3Grad K) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X K i) Nat.zero_lt_one).base
        ((Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)))).base y) :=
    congrArg (fun f : Spec _ ⟶ P3 K => f.base y) (awayι_comp_piTK K H hH i)
  change (piTK K H hH).base ((Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y) ∈
      Proj.basicOpen (P3Grad K) F ↔
    (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      ((ofBaseGraded K H).map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one).base y ∈
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
  have hL := awayι_mem_basicOpen_iff (mem_P3Grad_X K i) hd hF
    ((Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)))).base y)
  have hR := awayι_mem_basicOpen_iff (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
    hd (ofBase_mem_cyclicGrading K H hF) y
  rw [hpi, hL]
  refine Iff.trans ?_ hR.symm
  change HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hF ∉
      Ideal.comap (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) y.asIdeal ↔ _
  rw [Ideal.mem_comap]
  have helem : HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hF) =
      HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
        (ofBase_mem_cyclicGrading K H hF) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.map_mk,
      HomogeneousLocalization.Away.val_mk]
  rw [helem]

lemma isAffineOpen_piTK_preimage_basicOpen {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K)
    (hF : F ∈ P3Grad K d) :
    IsAffineOpen (piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [piTK_preimage_basicOpen K H hH hd F hF]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
    ((ofBaseGraded K H).map_mem hF) hd

/-- Under `projBasicOpenSecEquiv`, pullback along `π : T ⟶ ℙ³` on `D_+(F) → D_+(ofBase F)`
is literally `projAwayMapGraded (ofBaseGraded K H) F`! -/
lemma projBasicOpenSecEquiv_piTK {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d)
    (z : ProjSecAway (p3ZeroEquiv K) F) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    secPullback (piTK_comp_sP3 K H hH) (le_of_eq (piTK_preimage_basicOpen K H hH hd F hF).symm)
        (projBasicOpenSecEquiv (p3ZeroEquiv K) hF hd z) =
      projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hF) hd
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
          (ofBaseGraded_zeroEquiv K H) F z) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have haway := awayι_comp_piTK_general K H hH hd F hF
  have hle : Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F) ≤
      piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F :=
    le_of_eq (piTK_preimage_basicOpen K H hH hd F hF).symm
  rw [Proj.awayι, Proj.awayι, Category.assoc,
      show (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).ι ≫ piTK K H hH =
        (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
          (Proj.basicOpen (P3Grad K) F).ι by simp] at haway
  have hres : (Proj.basicOpenIsoSpec (cyclicGrading K H) (ofBaseGraded K H F)
        ((ofBaseGraded K H).map_mem hF) hd).inv ≫
      (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) ≫
        (Proj.basicOpenIsoSpec (P3Grad K) F hF hd).inv :=
    (cancel_mono (Proj.basicOpen (P3Grad K) F).ι).mp (by simpa only [Category.assoc] using haway)
  have hsq : (piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
      Proj.basicOpenToSpec (P3Grad K) F =
      Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F)) := by
    rw [← Proj.basicOpenIsoSpec_hom (P3Grad K) F hF hd,
        ← Proj.basicOpenIsoSpec_hom (cyclicGrading K H) (ofBaseGraded K H F)
          ((ofBaseGraded K H).map_mem hF) hd,
        ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    exact hres
  have happ := congrArg (fun φ : (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).toScheme ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away (P3Grad K) F)) => φ.appTop) hsq
  have hL : ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
      Proj.basicOpenToSpec (P3Grad K) F).appTop =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (P3Grad K) F ≫
        (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Proj.basicOpenToSpec (P3Grad K) F).appTop = (Proj.basicOpenToSpec (P3Grad K) F).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Category.assoc]
    congr 2
    change (Proj.basicOpen (P3Grad K) F).topIso.inv ≫
        ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle).appTop =
      (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv
    have hres_app : ((piTK K H hH).resLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle).appTop =
        (Proj.basicOpen (P3Grad K) F).topIso.hom ≫
          (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
            (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle ≫
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv :=
      Scheme.Hom.resLE_app_top (piTK K H hH) hle
    rw [hres_app, Iso.inv_hom_id_assoc]
  have hR : (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F))).appTop =
      (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
        Proj.awayToSection (cyclicGrading K H) (ofBaseGraded K H F) ≫
        (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv := by
    rw [Scheme.Hom.comp_appTop,
        show (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F))).appTop =
          (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
            (Scheme.ΓSpecIso _).inv by
          rw [← Category.assoc, Iso.eq_comp_inv, Scheme.ΓSpecIso_naturality],
        Category.assoc, Category.assoc,
        show (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F)).appTop =
          (Proj.basicOpenToSpec (cyclicGrading K H) (ofBaseGraded K H F)).app ⊤ from rfl,
        Proj.basicOpenToSpec_app_top]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hL, hR] at happ
  have happ1 := (cancel_epi (Scheme.ΓSpecIso _).hom).mp happ
  have happ2 : Proj.awayToSection (P3Grad K) F ≫
        (piTK K H hH).appLE (Proj.basicOpen (P3Grad K) F)
          (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)) hle =
      CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) F) ≫
        Proj.awayToSection (cyclicGrading K H) (ofBaseGraded K H F) :=
    (cancel_mono (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)).topIso.inv).mp
      (by simpa only [← Category.assoc] using happ1)
  exact congrArg (fun ψ => ψ.hom z) happ2

/-! ### Part 5d: Universal `CubicExt` Chart Iso on `D_+(x_i · G)` -/

section UniversalChartIso

/-- `H / x_i^6 = (H · G^6) / (x_i · G)^6` in `ProjSecAway (p3ZeroEquiv K) (x_i · G)`. -/
def hInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
  HomogeneousLocalization.Away.mk (P3Grad K)
    (show MvPolynomial.X i * G ∈ P3Grad K (1 + e) from
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K i) hG)
    6 (H * G ^ 6)
    (by
      have hG6 : G ^ 6 ∈ P3Grad K (6 * e) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded 6 hG
      have hprod := SetLike.mul_mem_graded hH hG6
      simpa [smul_eq_mul, mul_add, mul_one] using hprod)

/-- `u / x_i^2 = (u · G^2) / (x_i · G)^2` in `ProjSecAway (tkZeroEquiv K H) (ofBase (x_i · G))`. -/
def uInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  HomogeneousLocalization.Away.mk (cyclicGrading K H)
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K i) hG))
    2 (CubicExt.uElem (h := H) * ofBaseGraded K H (G ^ 2))
    (by
      have hG2 : ofBaseGraded K H (G ^ 2) ∈ cyclicGrading K H (2 * e) := by
        have : G ^ 2 ∈ P3Grad K (2 * e) := by
          simpa [smul_eq_mul] using SetLike.pow_mem_graded 2 hG
        exact (ofBaseGraded K H).map_mem this
      have hprod := SetLike.mul_mem_graded (uElem_mem_cyclicGrading K H) hG2
      simpa [smul_eq_mul, mul_add, mul_one] using hprod)

lemma uInAway_cube (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (uInAway K H hH i G hG) ^ 3 =
      -(projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
        (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) (hInAway K H hH i G hG)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_pow, ProjSecAway.val_neg]
  dsimp only [uInAway, hInAway]
  rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow, Localization.neg_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow,
    map_mul, map_pow, mul_pow, CubicExt.uElem_cube]
  rw [show algebraMap (MvPolynomial (Fin 4) K) (CubicExt H) H = ofBaseGraded K H H from rfl]
  ring

/-- Forward `K`-algebra map `CubicExt (hInAway i G) →ₐ[K] ProjSecAway (tkZeroEquiv K H) (ofBase (x_i · G))`. -/
def tkAwayXiGMap (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG) →ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let π := projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
    (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G)
  let u := uInAway K H hH i G hG
  { toFun := fun x => π x.p0 + π x.p1 * u + π x.p2 * u ^ 2
    map_one' := by simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
    map_mul' := fun x y => by
      have hu3 : u ^ 3 = -(π (hInAway K H hH i G hG)) := uInAway_cube K H hH i G hG
      have hu4 : u ^ 4 = -(π (hInAway K H hH i G hG)) * u := by
        calc u ^ 4 = u ^ 3 * u := by ring
          _ = -(π (hInAway K H hH i G hG)) * u := by rw [hu3]
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul]
      symm
      calc (π x.p0 + π x.p1 * u + π x.p2 * u ^ 2) * (π y.p0 + π y.p1 * u + π y.p2 * u ^ 2)
          = (π x.p0 * π y.p0 + (π x.p1 * π y.p2 + π x.p2 * π y.p1) * u ^ 3) +
            (π x.p0 * π y.p1 + π x.p1 * π y.p0) * u + π x.p2 * π y.p2 * u ^ 4 +
            (π x.p0 * π y.p2 + π x.p1 * π y.p1 + π x.p2 * π y.p0) * u ^ 2 := by ring
        _ = (π x.p0 * π y.p0 - π (hInAway K H hH i G hG) * (π x.p1 * π y.p2 + π x.p2 * π y.p1)) +
            (π x.p0 * π y.p1 + π x.p1 * π y.p0 - π (hInAway K H hH i G hG) * (π x.p2 * π y.p2)) * u +
            (π x.p0 * π y.p2 + π x.p1 * π y.p1 + π x.p2 * π y.p0) * u ^ 2 := by
            rw [hu3, hu4]; ring
    map_zero' := by simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
    map_add' := fun x y => by
      simp only [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add]; ring
    commutes' := fun c => by
      change π (algebraMap K _ c) + π 0 * u + π 0 * u ^ 2 = algebraMap K _ c
      simp [AlgHom.commutes] }

/-- **Universal `CubicExt` Chart Isomorphism on `D_+(x_i · G)`:**
For EVERY `i : Fin 4` and homogeneous `G ∈ P3Grad K e`, the sections of `CyclicThreefold K H hH`
over `π⁻¹ D_+(x_i · G)` are canonically isomorphic to `CubicExt (H / x_i^6)`. -/
def tkAwayXiGEquivCubicExt (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG) ≃ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine AlgEquiv.ofBijective (tkAwayXiGMap K H hH i G hG) ⟨?_, ?_⟩
  · -- Injectivity via `IsLocalization.Away.lift` into `CubicExt (A := Localization.Away (X i * G))`!
    let B := Localization.Away (MvPolynomial.X i * G)
    let hB : B := algebraMap (MvPolynomial (Fin 4) K) B H
    let toB : CubicExt (A := MvPolynomial (Fin 4) K) H →+* CubicExt (A := B) hB :=
      (CubicExt.map (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) B)).toRingHom
    have htoB : ∀ p : MvPolynomial (Fin 4) K,
        toB (ofBaseGraded K H p) = CubicExt.ofBase (K := K) (h := hB) (algebraMap _ B p) := fun p => by
      apply CubicExt.ext
      · rfl
      · exact map_zero (algebraMap (MvPolynomial (Fin 4) K) B)
      · exact map_zero (algebraMap (MvPolynomial (Fin 4) K) B)
    have hu_unit : IsUnit (toB (ofBaseGraded K H (MvPolynomial.X i * G))) := by
      have h1 : IsUnit (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i * G)) :=
        IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i * G)
      obtain ⟨v, hv⟩ := h1
      refine isUnit_iff_exists_inv.mpr ⟨CubicExt.ofBase (K := K) (h := hB) (v⁻¹ : Bˣ).1, ?_⟩
      rw [htoB, ← map_mul, ← hv, Units.mul_inv, map_one]
    let L : Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)) →+* CubicExt (A := B) hB :=
      IsLocalization.Away.lift (ofBaseGraded K H (MvPolynomial.X i * G)) hu_unit
    have hL_mk : ∀ (x : CubicExt (A := MvPolynomial (Fin 4) K) H) (n : ℕ),
        L (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩) =
          ⟨Localization.mk x.p0 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
           Localization.mk x.p1 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
           Localization.mk x.p2 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩⟩ := by
      intro x n
      have hmul : L (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩) *
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) = toB x := by
        have hlift_eq : ∀ y : CubicExt H,
            L (algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) y) = toB y :=
          fun y => IsLocalization.Away.lift_eq (S := Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)))
            (ofBaseGraded K H (MvPolynomial.X i * G)) hu_unit y
        rw [← hlift_eq ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n), ← map_mul]
        have hmk : (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩ :
              Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) *
            algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)))
              ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) =
            algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) x := by
          change Localization.mk x (⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩ :
                Submonoid.powers (ofBaseGraded K H (MvPolynomial.X i * G))) *
              Localization.mk ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) 1 =
            Localization.mk x 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]; ring⟩
        rw [hmk, hlift_eq]
      have hrhs : (⟨Localization.mk x.p0 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
            Localization.mk x.p1 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
            Localization.mk x.p2 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩⟩ : CubicExt (A := B) hB) *
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) = toB x := by
        have hpow : toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) =
            CubicExt.ofBase (K := K) (h := hB) (algebraMap _ B ((MvPolynomial.X i * G) ^ n)) := by
          rw [map_pow, htoB, ← map_pow, ← map_pow]
        rw [hpow]
        have hob0 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p0 = a := fun _ => rfl
        have hob1 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p1 = 0 := fun _ => rfl
        have hob2 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p2 = 0 := fun _ => rfl
        have hcancelB : ∀ p : MvPolynomial (Fin 4) K,
            (Localization.mk p ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩ : B) *
              algebraMap (MvPolynomial (Fin 4) K) B ((MvPolynomial.X i * G) ^ n) =
              algebraMap (MvPolynomial (Fin 4) K) B p := fun p => by
          change (Localization.mk p (⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X i * G)) : B) *
              Localization.mk ((MvPolynomial.X i * G) ^ n) 1 =
            Localization.mk p 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Subtype.coe_mk]; ring⟩
        apply CubicExt.ext <;>
          simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hob0, hob1, hob2,
            mul_zero, add_zero, zero_add, sub_zero, hcancelB] <;> rfl
      have hunit_eq : toB (ofBaseGraded K H (MvPolynomial.X i * G)) ^ n =
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) := (map_pow toB _ n).symm
      exact (hu_unit.pow n).mul_right_cancel (by rw [hunit_eq]; exact hmul.trans hrhs.symm)
    have hL_pi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
        L ((projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X i * G) a).val) =
          CubicExt.ofBase (K := K) (h := hB) a.val := by
      intro a
      obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk, hL_mk]
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, Localization.mk_zero]
    let ξ : B := Localization.mk G ⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩
    have hξX : ξ * algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i) = 1 := by
      rw [← Localization.mk_one, show algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i) =
        Localization.mk (MvPolynomial.X i) 1 from rfl, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp; ring⟩
    have hL_u : L (uInAway K H hH i G hG).val =
        CubicExt.ofBase (K := K) (h := hB) (ξ ^ 2) * CubicExt.uElem (h := hB) := by
      simp only [uInAway, HomogeneousLocalization.Away.val_mk]
      rw [hL_mk]
      have hξ2 : ξ ^ 2 = (Localization.mk (G ^ 2) ⟨(MvPolynomial.X i * G) ^ 2, ⟨2, rfl⟩⟩ : B) := by
        dsimp only [ξ]
        rw [Localization.mk_pow]
        rfl
      rw [hξ2]
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p0, CubicExt.mul_p1,
          CubicExt.mul_p2, Localization.mk_zero]
    intro x y hxy
    have hLxy := congrArg (fun z : ProjSecAway (tkZeroEquiv K H) _ => L z.val) hxy
    have hLeval : ∀ z : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG),
        L (tkAwayXiGMap K H hH i G hG z).val =
          ⟨z.p0.val, z.p1.val * ξ ^ 2, z.p2.val * ξ ^ 4⟩ := fun z => by
      have hmap : tkAwayXiGMap K H hH i G hG z =
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p0 +
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p1 * uInAway K H hH i G hG +
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p2 * uInAway K H hH i G hG ^ 2 := rfl
      rw [hmap, ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul,
          ProjSecAway.val_pow, map_add L, map_add L, map_mul L, map_mul L, map_pow L,
          hL_pi, hL_pi, hL_pi, hL_u]
      have hob0 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p0 = a := fun _ => rfl
      have hob1 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p1 = 0 := fun _ => rfl
      have hob2 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p2 = 0 := fun _ => rfl
      apply CubicExt.ext <;>
        simp only [pow_two, CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hob0, hob1, hob2,
          CubicExt.uElem, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul] <;> ring
    rw [hLeval x, hLeval y] at hLxy
    have hp0 : x.p0.val = y.p0.val := congrArg CubicExt.p0 hLxy
    have hp1 : x.p1.val * ξ ^ 2 = y.p1.val * ξ ^ 2 := congrArg CubicExt.p1 hLxy
    have hp2 : x.p2.val * ξ ^ 4 = y.p2.val * ξ ^ 4 := congrArg CubicExt.p2 hLxy
    have hp1' : x.p1.val = y.p1.val := by
      have h := congrArg (· * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 2) hp1
      have hcancel : ξ ^ 2 * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 2 = 1 := by
        rw [← mul_pow, hξX, one_pow]
      simpa [mul_assoc, hcancel] using h
    have hp2' : x.p2.val = y.p2.val := by
      have h := congrArg (· * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 4) hp2
      have hcancel : ξ ^ 4 * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 4 = 1 := by
        rw [← mul_pow, hξX, one_pow]
      simpa [mul_assoc, hcancel] using h
    exact CubicExt.ext (HomogeneousLocalization.val_injective _ hp0)
      (HomogeneousLocalization.val_injective _ hp1')
      (HomogeneousLocalization.val_injective _ hp2')
  · -- Surjectivity: `x / (X_i * G)^n = (x.p0 / (X_i * G)^n) + (x.p1 * X_i^2 / (X_i * G)^n) * uInAway + ...`!
    intro z
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) ((ofBaseGraded K H).map_mem hXG)
    have hdeg0 : x.p0 ∈ P3Grad K (n • (1 + e)) := hx.1
    let a0 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n x.p0 hdeg0
    have hdeg1 : x.p1 * (MvPolynomial.X i) ^ 2 ∈ P3Grad K (n • (1 + e)) := by
      have hx1 := hx.2.1
      split_ifs at hx1 with h2
      · have hX2 : (MvPolynomial.X i) ^ 2 ∈ P3Grad K 2 := by
          simpa using SetLike.pow_mem_graded 2 (mem_P3Grad_X K i)
        have hmul := SetLike.mul_mem_graded hx1 hX2
        rw [smul_eq_mul] at h2 hmul ⊢
        rw [Nat.sub_add_cancel h2] at hmul
        exact hmul
      · rw [hx1, zero_mul]; exact zero_mem _
    let a1 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n (x.p1 * (MvPolynomial.X i) ^ 2) hdeg1
    have hdeg2 : x.p2 * (MvPolynomial.X i) ^ 4 ∈ P3Grad K (n • (1 + e)) := by
      have hx2 := hx.2.2
      split_ifs at hx2 with h4
      · have hX4 : (MvPolynomial.X i) ^ 4 ∈ P3Grad K 4 := by
          simpa using SetLike.pow_mem_graded 4 (mem_P3Grad_X K i)
        have hmul := SetLike.mul_mem_graded hx2 hX4
        rw [smul_eq_mul] at h4 hmul ⊢
        rw [Nat.sub_add_cancel h4] at hmul
        exact hmul
      · rw [hx2, zero_mul]; exact zero_mem _
    let a2 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n (x.p2 * (MvPolynomial.X i) ^ 4) hdeg2
    refine ⟨⟨a0, a1, a2⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hmap : tkAwayXiGMap K H hH i G hG ⟨a0, a1, a2⟩ =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a0 +
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a1 * uInAway K H hH i G hG +
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a2 * uInAway K H hH i G hG ^ 2 := rfl
    rw [hmap, ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul,
        ProjSecAway.val_pow]
    dsimp only [uInAway, a0, a1, a2]
    rw [val_projAwayMapGraded, val_projAwayMapGraded, val_projAwayMapGraded,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
    let B := Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))
    let g := ofBaseGraded K H (MvPolynomial.X i * G)
    have hu : IsUnit (algebraMap (CubicExt H) B g) := IsLocalization.Away.algebraMap_isUnit g
    apply (hu.pow (n + 4)).mul_right_cancel
    have hmk_mul : ∀ (y : CubicExt H) (k : ℕ) (hk : k ≤ n + 4) (s : Submonoid.powers g)
        (hs : (s : CubicExt H) = g ^ k),
        (Localization.mk y s : B) * algebraMap (CubicExt H) B g ^ (n + 4) =
          algebraMap (CubicExt H) B (y * g ^ (n + 4 - k)) := fun y k hk s hs => by
      rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one, hs]
      have hpow : g ^ k * g ^ (n + 4 - k) = g ^ (n + 4) := by rw [← pow_add, Nat.add_sub_of_le hk]
      calc y * g ^ (n + 4) = y * (g ^ k * g ^ (n + 4 - k)) := by rw [hpow]
        _ = g ^ k * (y * g ^ (n + 4 - k)) := by ring
    rw [add_mul, add_mul]
    rw [hmk_mul _ n (by omega) _ rfl,
        hmk_mul _ (n + 2) (by omega) _ (by simp only [Submonoid.coe_mul, ← pow_add]; rfl),
        hmk_mul _ (n + 4) (by omega) _ (by
          simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_mul, ← pow_add]; rfl),
        hmk_mul _ n (by omega) _ rfl,
        ← map_add, ← map_add]
    congr 1
    have hx_decomp : x = ofBaseGraded K H x.p0 +
        ofBaseGraded K H x.p1 * CubicExt.uElem +
        ofBaseGraded K H x.p2 * CubicExt.uElem ^ 2 := by
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, CubicExt.uElem, pow_two,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
    have hg_eq : g = ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H G := map_mul _ _ _
    conv_rhs => rw [hx_decomp]
    rw [show n + 4 - n = 4 by omega, show n + 4 - (n + 2) = 2 by omega,
        show n + 4 - (n + 4) = 0 by omega, pow_zero, mul_one, hg_eq]
    simp only [map_mul, map_pow]
    ring

lemma tkAwayXiGEquivCubicExt_ofBase (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.ofBase (K := K) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hob0 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p0 = a := rfl
  have hob1 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p1 = 0 := rfl
  have hob2 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p2 = 0 := rfl
  change projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p0 +
      projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p1 * _ +
      projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p2 * _ = _
  rw [hob0, hob1, hob2, map_zero, zero_mul, add_zero, zero_mul, add_zero]

lemma tkAwayXiGEquivCubicExt_deckAut (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
        (tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ)
        (ofBaseGraded K H (MvPolynomial.X i * G))
        (tkAwayXiGEquivCubicExt K H hH i G hG x) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)
  let ω : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) →ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
    { toRingHom := (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom.comp
        (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ)
          (ofBaseGraded K H (MvPolynomial.X i * G)))
      commutes' := fun c => by
        have h1 := (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ)
          (ofBaseGraded K H (MvPolynomial.X i * G))).commutes c
        have hcast : ∀ {a b : CubicExt H} (hab : a = b),
            awayEquivOfEq (𝒜 := cyclicGrading K H) hab
              (HomogeneousLocalization.fromZeroRingHom (cyclicGrading K H) (Submonoid.powers a) (tkZeroEquiv K H c)) =
            HomogeneousLocalization.fromZeroRingHom (cyclicGrading K H) (Submonoid.powers b) (tkZeroEquiv K H c) := by
          intro a b hab; subst hab; rfl
        exact (congrArg (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix) h1).trans (hcast hfix) }
  suffices h : tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      ω (tkAwayXiGEquivCubicExt K H hH i G hG x) by
    have h2 := congrArg (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm) h
    have hcancel : ∀ {a b : CubicExt H} (hab : a = b)
        (z : HomogeneousLocalization.Away (cyclicGrading K H) a),
        awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm
          (awayEquivOfEq (𝒜 := cyclicGrading K H) hab z) = z := by
      intro a b hab; subst hab; intro z; rfl
    exact h2.trans (hcancel hfix _)
  have hω_pi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
      ω (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a := fun a => by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K) hXG
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H hXG)
          n (ofBaseGraded K H p) (ofBase_mem_cyclicGrading K H hp) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]
    rw [h1]
    change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
      (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i * G))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) n
          (ofBaseGraded K H p) (ofBase_mem_cyclicGrading K H hp))) = _
    rw [away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
      (ofBase_mem_cyclicGrading K H hXG) (ofBase_mem_cyclicGrading K H hXG) hfix]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, omegaGraded_ofBaseGraded]
  have hω_u : ω (uInAway K H hH i G hG) = ζ • uInAway K H hH i G hG := by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    let u0 : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
      uInAway K H hH i G hG
    have hL : ω u0 = HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) 2
        (omegaGraded K H ζ hζ (CubicExt.uElem (h := H) * ofBaseGraded K H (G ^ 2)))
        ((omegaGraded K H ζ hζ).map_mem (by
          have h1 := SetLike.mul_mem_graded (uElem_mem_cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (SetLike.pow_mem_graded 2 hG))
          simpa [smul_eq_mul, mul_add] using h1)) := by
      change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
        (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i * G))
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) 2 _ _)) = _
      exact away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
        (ofBase_mem_cyclicGrading K H hXG) (ofBase_mem_cyclicGrading K H hXG) hfix _ _
    apply HomogeneousLocalization.val_injective
    change (ω u0).val =
      (algebraMap K (ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G))) ζ * u0).val
    rw [hL, ProjSecAway.val_mul, HomogeneousLocalization.Away.val_mk]
    dsimp only [u0, uInAway]
    rw [HomogeneousLocalization.Away.val_mk]
    have halg : (algebraMap K (ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G))) ζ).val =
        Localization.mk (CubicExt.ofBase (K := K) (MvPolynomial.C ζ)) 1 := rfl
    rw [halg, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    congr 1
    have ha0 : (algebraMap K (CubicExt H) ζ).p0 = MvPolynomial.C ζ := rfl
    have ha1 : (algebraMap K (CubicExt H) ζ).p1 = 0 := rfl
    have ha2 : (algebraMap K (CubicExt H) ζ).p2 = 0 := rfl
    apply CubicExt.ext <;>
      simp [omegaGraded, CubicExt.deckAut, CubicExt.uElem, ofBaseGraded, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, MvPolynomial.smul_eq_C_mul, ha0, ha1, ha2]
  change tkAwayXiGMap K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x) =
    ω (tkAwayXiGMap K H hH i G hG x)
  have hmap : ∀ z : CubicExt (hInAway K H hH i G hG), tkAwayXiGMap K H hH i G hG z =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p2 * uInAway K H hH i G hG ^ 2 :=
    fun _ => rfl
  rw [hmap, hmap, map_add ω, map_add ω, map_mul ω, map_mul ω, map_pow ω, hω_pi, hω_pi, hω_pi, hω_u]
  have hp1 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p1 = ζ • x.p1 := rfl
  have hp2 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p2 = ζ ^ 2 • x.p2 := rfl
  have hp0 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p0 = x.p0 := rfl
  rw [hp0, hp1, hp2, map_smul, map_smul, smul_pow, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm]

/-- Cast a `CubicExt h₁` to `CubicExt h₂` along `h₁ = h₂`. -/
@[simp] def CubicExt.cast {A : Type u} [CommRing A] {h₁ h₂ : A} (x : CubicExt h₁) (_ : h₁ = h₂) : CubicExt h₂ :=
  ⟨x.p0, x.p1, x.p2⟩

/-- Compatibility of `tkAwayXiGEquivCubicExt` with further localization `G ↦ G * H`! -/
lemma tkAwayXiGEquivCubicExt_awayMap_H (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (tkAwayXiGEquivCubicExt K H hH i G hG x) =
      tkAwayXiGEquivCubicExt K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH))
        ((CubicExt.map (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm) x).cast
          (by
            apply HomogeneousLocalization.val_injective
            dsimp only [hInAway]
            rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Subtype.coe_mk]; ring⟩)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) _
      (tkAwayXiGMap K H hH i G hG x) =
    tkAwayXiGMap K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)) _
  have hpi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
      projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
          (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
              ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
            rw [← map_mul, mul_assoc])
          (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X i * G) a) =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (G * H))
          (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm a) := fun a => by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K) hXG
    apply HomogeneousLocalization.val_injective
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem hXG)
          n (ofBaseGraded K H p) ((ofBaseGraded K H).map_mem hp) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]
      rfl
    have h2 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm
        (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (P3Grad K)
          (SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)))
          n (p * H ^ n) (by
            have hHn : H ^ n ∈ P3Grad K (n • 6) := SetLike.pow_mem_graded n (mem_P3Grad_of_isHomog K hH)
            have := SetLike.mul_mem_graded hp hHn
            simpa [smul_eq_mul, mul_add, add_assoc] using this) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [h1, h2, val_projAwayMapAlg, val_projAwayMapGraded]
    have hnum : ofBaseGraded K H p * ofBaseGraded K H H ^ n = ofBaseGraded K H (p * H ^ n) := by
      rw [map_mul, map_pow]
    exact congrArg (fun num => Localization.mk num _) hnum
  have hu : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (uInAway K H hH i G hG) =
      uInAway K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)) := by
    apply HomogeneousLocalization.val_injective
    dsimp only [uInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk, map_mul, map_pow,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, map_mul, map_pow]
    suffices h : ((ofBaseGraded K H) (MvPolynomial.X i) * ((ofBaseGraded K H) G * (ofBaseGraded K H) H)) ^ 2 *
          (CubicExt.uElem * (ofBaseGraded K H) G ^ 2 * (ofBaseGraded K H) H ^ 2) =
        ((ofBaseGraded K H) (MvPolynomial.X i) * ((ofBaseGraded K H) G * (ofBaseGraded K H) H)) ^ 2 *
          (CubicExt.uElem * ((ofBaseGraded K H) G * (ofBaseGraded K H) H) ^ 2) from h
    ring
  let φ := projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
    (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
        ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
      rw [← map_mul, mul_assoc])
  change φ (tkAwayXiGMap K H hH i G hG x) = _
  have hmapL : tkAwayXiGMap K H hH i G hG x =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p2 * uInAway K H hH i G hG ^ 2 := rfl
  rw [hmapL, map_add φ, map_add φ, map_mul φ, map_mul φ, map_pow φ, hpi, hpi, hpi, hu]
  rfl

/-- `ProjSecAway (p3ZeroEquiv K) (x_i · (G · H))` is `IsLocalization.Away (hInAway i G)`
over `ProjSecAway (p3ZeroEquiv K) (x_i · G)`! -/
theorem isLocalization_away_hInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
    IsLocalization.Away (hInAway K H hH i G hG)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) := by
  letI : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
  have hH' : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  have hXGH : MvPolynomial.X i * (G * H) ∈ P3Grad K (1 + (e + 6)) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded hG hH')
  constructor; constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    let invH : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H)) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXGH 1 ((MvPolynomial.X i) ^ 7 * G)
        (by
          have hX7 : (MvPolynomial.X i) ^ 7 ∈ P3Grad K 7 := by
            simpa using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)
          have hmul := SetLike.mul_mem_graded hX7 hG
          simpa [one_smul, show 7 + e = 1 + (e + 6) by omega] using hmul)
    refine (isUnit_iff_exists_inv.mpr ⟨invH, ?_⟩).pow n
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_one]
    change (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm (hInAway K H hH i G hG)).val *
        invH.val = 1
    dsimp only [hInAway, invH]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  · intro z
    obtain ⟨n, a, ha, hz⟩ := z.mk_surjective (P3Grad K) hXGH
    have haG : a * G ^ (6 * n) ∈ P3Grad K ((7 * n) • (1 + e)) := by
      have hG6n : G ^ (6 * n) ∈ P3Grad K (6 * n * e) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded (6 * n) hG
      have hmul := SetLike.mul_mem_graded ha hG6n
      simpa [smul_eq_mul, show n * (1 + (e + 6)) + 6 * n * e = 7 * n * (1 + e) by ring] using hmul
    refine ⟨⟨HomogeneousLocalization.Away.mk (P3Grad K) hXG (7 * n) (a * G ^ (6 * n)) haG,
      ⟨(hInAway K H hH i G hG) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hz_val : z.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXGH n a ha).val :=
      congrArg HomogeneousLocalization.val hz.symm
    change (z * projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm ((hInAway K H hH i G hG) ^ n)).val =
      (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm
        (HomogeneousLocalization.Away.mk (P3Grad K) hXG (7 * n) (a * G ^ (6 * n)) haG)).val
    rw [ProjSecAway.val_mul, hz_val, map_pow, ProjSecAway.val_pow]
    dsimp only [hInAway]
    rw [val_projAwayMapAlg, val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      Submonoid.mk_mul_mk, Subtype.coe_mk]; ring⟩
  · intro x y hxy
    obtain ⟨nx, ax, hax, hx⟩ := x.mk_surjective (P3Grad K) hXG
    obtain ⟨ny, ay, hay, hy⟩ := y.mk_surjective (P3Grad K) hXG
    have hx_val : x.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXG nx ax hax).val :=
      congrArg HomogeneousLocalization.val hx.symm
    have hy_val : y.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXG ny ay hay).val :=
      congrArg HomogeneousLocalization.val hy.symm
    have hval := congrArg HomogeneousLocalization.val hxy
    change (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm x).val =
      (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm y).val at hval
    rw [← hx, ← hy, val_projAwayMapAlg, val_projAwayMapAlg, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨c, k, rfl⟩, hc⟩ := hval
    refine ⟨⟨(hInAway K H hH i G hG) ^ (k + nx + ny), ⟨k + nx + ny, rfl⟩⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    change ((hInAway K H hH i G hG) ^ (k + nx + ny) * x).val =
      ((hInAway K H hH i G hG) ^ (k + nx + ny) * y).val
    rw [ProjSecAway.val_mul, ProjSecAway.val_mul, hx_val, hy_val, ProjSecAway.val_pow]
    simp only [hInAway, HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨(MvPolynomial.X i * G) ^ k, ⟨k, rfl⟩⟩, ?_⟩
    have hc' : (MvPolynomial.X i * G) ^ (k + ny) * H ^ (k + nx + ny) * ax =
        (MvPolynomial.X i * G) ^ (k + nx) * H ^ (k + nx + ny) * ay := by
      have h1 : (MvPolynomial.X i * (G * H)) ^ k *
          ((MvPolynomial.X i * (G * H)) ^ ny * (ax * H ^ nx)) =
        (MvPolynomial.X i * G) ^ (k + ny) * H ^ (k + nx + ny) * ax := by
        rw [show MvPolynomial.X i * (G * H) = (MvPolynomial.X i * G) * H by ring]
        simp only [mul_pow, pow_add]; ring
      have h2 : (MvPolynomial.X i * (G * H)) ^ k *
          ((MvPolynomial.X i * (G * H)) ^ nx * (ay * H ^ ny)) =
        (MvPolynomial.X i * G) ^ (k + nx) * H ^ (k + nx + ny) * ay := by
        rw [show MvPolynomial.X i * (G * H) = (MvPolynomial.X i * G) * H by ring]
        simp only [mul_pow, pow_add]; ring
      rw [← h1, ← h2]
      simpa using hc
    set m := k + nx + ny
    have hL : (MvPolynomial.X i * G) ^ k *
          ((MvPolynomial.X i * G) ^ (6 * m) * (MvPolynomial.X i * G) ^ ny *
            ((H * G ^ 6) ^ m * ax)) =
        ((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) *
          ((MvPolynomial.X i * G) ^ (k + ny) * H ^ m * ax) := by
      rw [show (H * G ^ 6) ^ m = H ^ m * G ^ (6 * m) by rw [mul_pow, ← pow_mul],
          show (MvPolynomial.X i * G) ^ (k + ny) = (MvPolynomial.X i * G) ^ k * (MvPolynomial.X i * G) ^ ny by rw [pow_add]]
      ring
    have hR : (MvPolynomial.X i * G) ^ k *
          ((MvPolynomial.X i * G) ^ (6 * m) * (MvPolynomial.X i * G) ^ nx *
            ((H * G ^ 6) ^ m * ay)) =
        ((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) *
          ((MvPolynomial.X i * G) ^ (k + nx) * H ^ m * ay) := by
      rw [show (H * G ^ 6) ^ m = H ^ m * G ^ (6 * m) by rw [mul_pow, ← pow_mul],
          show (MvPolynomial.X i * G) ^ (k + nx) = (MvPolynomial.X i * G) ^ k * (MvPolynomial.X i * G) ^ nx by rw [pow_add]]
      ring
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, Subtype.coe_mk, ← pow_mul]
    exact hL.trans ((congrArg (((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) * ·) hc').trans hR.symm)

end UniversalChartIso

end CyclicThreefoldScheme

/-! ### Part 5e: Smooth Sextic, 16-Open Cover `W_16`, `SmoothCoordData`, Global `Tr_π` & Global Quasi-Iso -/

section GlobalTheorems

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

/-- Smoothness hypothesis for a homogeneous degree-6 sextic `H ∈ K[x₀, x₁, x₂, x₃]`:
the Jacobian ideal `(∂₀ H, ∂₁ H, ∂₂ H, ∂₃ H)` contains all `D`-th powers of coordinates. -/
structure SmoothSextic (K : Type u) [Field K] (H : MvPolynomial (Fin 4) K) : Prop where
  isHomog : H.IsHomogeneous 6
  jac_irrel : ∃ D : ℕ, ∀ j : Fin 4,
    (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)

lemma pderiv_isHomog_five (hH : H.IsHomogeneous 6) (j : Fin 4) :
    (MvPolynomial.pderiv j H).IsHomogeneous 5 := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : H.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have h6 := hH hne
  rw [Finsupp.weight_apply, Finsupp.sum] at h6 ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h6 ⊢
  have hsum : ∑ i ∈ (m + Finsupp.single j 1).support, (m + Finsupp.single j 1 : Fin 4 →₀ ℕ) i =
      (∑ i ∈ m.support, m i) + 1 := by
    have hfin : ∀ s : Fin 4 →₀ ℕ, ∑ i ∈ s.support, s i = ∑ i : Fin 4, s i := fun s =>
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    rw [hfin, hfin]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    simp
  omega

/-- Euler's identity for homogeneous polynomials in `K[x₀, x₁, x₂, x₃]`. -/
lemma euler_identity_poly {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k P = (d : K) • P := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ k : Fin 4,
      (MvPolynomial.X k * MvPolynomial.pderiv k P).coeff m = (m k : K) * P.coeff m := fun k => by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with hmk
    · have hm_pos : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmk)
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]; omega
        · simp only [hkj, ↓reduceIte, tsub_zero, add_zero]
      rw [hadd]
      have hm1 : (m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k + 1 = m k := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [show (((m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k : K) + 1) =
            ((((m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k + 1 : ℕ) : K)) by push_cast; rfl,
          hm1, mul_comm]
    · have hm0 : m k = 0 := Finsupp.notMem_support_iff.mp hmk
      simp [hm0]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hPm : P.coeff m = 0
  · simp [hPm]
  · have hdeg := hP hPm
    rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum : ∑ k : Fin 4, m k = d := by
      rw [← hdeg]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.notMem_support_iff.mp hk)
    rw [← Nat.cast_sum, hsum]

/-- Pair `(i, j) ∈ Fin 4 × Fin 4` indexing the `a`-th open of the 16-open cover `W_16`. -/
def w16Pair (a : Fin 16) : Fin 4 × Fin 4 :=
  (finProdFinEquiv (m := 4) (n := 4)).symm a

/-- Factor `G_{i,j}` of the 16-open cover `W_{i,j} = D_+(x_i · G_{i,j})`: `H` if `i = j`, `∂_j H` if `i ≠ j`. -/
def w16Factor (H : MvPolynomial (Fin 4) K) (p : Fin 4 × Fin 4) : MvPolynomial (Fin 4) K :=
  if p.1 = p.2 then H else MvPolynomial.pderiv p.2 H

def w16FactorDeg (p : Fin 4 × Fin 4) : ℕ :=
  if p.1 = p.2 then 6 else 5

lemma w16Factor_mem (hH : H.IsHomogeneous 6) (p : Fin 4 × Fin 4) :
    w16Factor H p ∈ P3Grad K (w16FactorDeg p) := by
  unfold w16Factor w16FactorDeg
  split_ifs
  · exact hH
  · exact pderiv_isHomog_five hH p.2

/-- Polynomial `x_i · G_{i,j}` defining the `a`-th open of the 16-open cover `W_16`. -/
def w16Poly (H : MvPolynomial (Fin 4) K) (a : Fin 16) : MvPolynomial (Fin 4) K :=
  let p := w16Pair a
  MvPolynomial.X p.1 * w16Factor H p

def w16PolyDeg (a : Fin 16) : ℕ :=
  1 + w16FactorDeg (w16Pair a)

lemma w16PolyDeg_pos (a : Fin 16) : 0 < w16PolyDeg a := by
  unfold w16PolyDeg; omega

lemma w16Poly_mem (hH : H.IsHomogeneous 6) (a : Fin 16) :
    w16Poly H a ∈ P3Grad K (w16PolyDeg a) :=
  SetLike.mul_mem_graded (mem_P3Grad_X K (w16Pair a).1)
    (w16Factor_mem hH (w16Pair a))

private lemma smoothCover16_covers (hS : SmoothSextic K H) :
    (⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a)) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hx_cov : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_cov
  have hi_not : MvPolynomial.X i ∉ x.asHomogeneousIdeal.toIdeal := by
    simpa [p3Open, Proj.mem_basicOpen] using hi
  have hfactor_mem : ∀ j : Fin 4, w16Factor H (i, j) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro j
    have ha := hnot (finProdFinEquiv (m := 4) (n := 4) (i, j))
    simp only [Proj.mem_basicOpen, not_not, w16Poly, w16Pair, Equiv.symm_apply_apply] at ha
    exact (x.isPrime.mem_or_mem ha).resolve_left hi_not
  have hH_mem : H ∈ x.asHomogeneousIdeal.toIdeal := by
    simpa [w16Factor] using hfactor_mem i
  have hpd_ne : ∀ j : Fin 4, j ≠ i → MvPolynomial.pderiv j H ∈ x.asHomogeneousIdeal.toIdeal := by
    intro j hji
    have h := hfactor_mem j
    simpa [w16Factor, Ne.symm hji] using h
  have hpd_i : MvPolynomial.pderiv i H ∈ x.asHomogeneousIdeal.toIdeal := by
    have heul := euler_identity_poly H hS.isHomog
    have hsum_mem : ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k H ∈
        x.asHomogeneousIdeal.toIdeal := by
      rw [heul, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hH_mem
    have hrest_mem : ∑ k ∈ Finset.univ.erase i, MvPolynomial.X k * MvPolynomial.pderiv k H ∈
        x.asHomogeneousIdeal.toIdeal :=
      Ideal.sum_mem _ fun k hk =>
        Ideal.mul_mem_left _ _ (hpd_ne k (Finset.ne_of_mem_erase hk))
    have hXi_pd : MvPolynomial.X i * MvPolynomial.pderiv i H ∈ x.asHomogeneousIdeal.toIdeal := by
      have hsplit : ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k H =
          MvPolynomial.X i * MvPolynomial.pderiv i H +
            ∑ k ∈ Finset.univ.erase i, MvPolynomial.X k * MvPolynomial.pderiv k H :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hsub := Ideal.sub_mem _ hsum_mem hrest_mem
      rw [hsplit, add_sub_cancel_right] at hsub
      exact hsub
    exact (x.isPrime.mem_or_mem hXi_pd).resolve_left hi_not
  have hspan : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) ≤
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact hpd_i
    · exact hpd_ne j hji
  obtain ⟨D, hD⟩ := hS.jac_irrel
  exact hi_not (x.isPrime.mem_of_pow_mem D (hspan (hD i)))

/-- The 16-open smooth/étale affine cover `W_{i,j}` of `ℙ³_K` associated to a smooth sextic `H`. -/
abbrev smoothCover16 (hS : SmoothSextic K H) : FinAffineCover (P3 K) :=
  { m := 16
    open_ := fun a => Proj.basicOpen (P3Grad K) (w16Poly H a)
    isAffine := fun a => Proj.isAffineOpen_basicOpen (P3Grad K) (w16Poly H a)
      (w16Poly_mem hS.isHomog a) (w16PolyDeg_pos a)
    covers := smoothCover16_covers hS }

private lemma smoothCover16T_isAffine (hS : SmoothSextic K H) (a : Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    IsAffineOpen (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
    ((ofBaseGraded K H).map_mem (w16Poly_mem hS.isHomog a)) (w16PolyDeg_pos a)

private lemma smoothCover16T_covers (hS : SmoothSextic K H) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (⨆ a : Fin 16, Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) = ⊤ := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hcov : (piTK K H hS.isHomog).base x ∈ ⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a) := by
    rw [smoothCover16_covers hS]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hcov
  refine ⟨a, ?_⟩
  rw [← piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos a) (w16Poly H a) (w16Poly_mem hS.isHomog a)]
  exact ha

/-- Pullback of `smoothCover16` to `CyclicThreefold K H hS.isHomog`: `π⁻¹ W_{i,j} = D_+(ofBase (w16Poly a))`. -/
abbrev smoothCover16T (hS : SmoothSextic K H) : FinAffineCover (CyclicThreefold K H hS.isHomog) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  { m := 16
    open_ := fun a => Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
    isAffine := smoothCover16T_isAffine hS
    covers := smoothCover16T_covers hS }

/-- The open affine subscheme `π⁻¹ U_H = D_+(ofBase H) ⊂ CyclicThreefold K H hH`. -/
def openTH (hH : H.IsHomogeneous 6) : (CyclicThreefold K H hH).Opens :=
  piTK K H hH ⁻¹ᵁ p3OpenH K H

lemma openTH_eq_basicOpen (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    openTH hH = Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
  piTK_preimage_basicOpen K H hH (by omega) H hH

lemma isAffineOpen_openTH (hH : H.IsHomogeneous 6) : IsAffineOpen (openTH hH) :=
  isAffineOpen_piTK_preimage_basicOpen K H hH (by omega) H hH

instance isAffine_openTH (hH : H.IsHomogeneous 6) : IsAffine (openTH hH).toScheme :=
  isAffineOpen_openTH hH

/-- Structure morphism `sTH : (openTH hH).toScheme ⟶ Spec K`. -/
def sTH (hH : H.IsHomogeneous 6) : (openTH hH).toScheme ⟶ Spec (CommRingCat.of K) :=
  (openTH hH).ι ≫ sT K H hH

private lemma smoothCover16TH_isAffine (hS : SmoothSextic K H) (a : Fin 16) :
    IsAffineOpen ((openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [← (openTH hS.isHomog).ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      openTH_eq_basicOpen hS.isHomog]
  change IsAffineOpen (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) ⊓
    Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)))
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) _
    (SetLike.mul_mem_graded ((ofBaseGraded K H).map_mem hS.isHomog)
      ((ofBaseGraded K H).map_mem (w16Poly_mem hS.isHomog a)))
    (by have := w16PolyDeg_pos a; omega)

private lemma smoothCover16TH_covers (hS : SmoothSextic K H) :
    (⨆ a : Fin 16, (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : (openTH hS.isHomog).ι.base x ∈ ⨆ a : Fin 16, (smoothCover16T hS).open_ a := by
    rw [smoothCover16T_covers hS]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
  exact ⟨a, ha⟩

/-- The 16-open affine cover of `openTH hS.isHomog` obtained by restricting `smoothCover16T`. -/
abbrev smoothCover16TH (hS : SmoothSextic K H) : FinAffineCover (openTH hS.isHomog).toScheme :=
  { m := 16
    open_ := fun a => (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a
    isAffine := smoothCover16TH_isAffine hS
    covers := smoothCover16TH_covers hS }

/-- Product polynomial `G_α` such that `∏_{k} w16Poly (α k) = X_i · G_α` where `i = (α 0).1`. -/
def w16InterTail (H : MvPolynomial (Fin 4) K) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    MvPolynomial (Fin 4) K :=
  w16Factor H (w16Pair (α 0)) * ∏ k : Fin q, w16Poly H (α k.succ)

def w16InterTailDeg {q : ℕ} (α : Fin (q + 1) → Fin 16) : ℕ :=
  w16FactorDeg (w16Pair (α 0)) + ∑ k : Fin q, w16PolyDeg (α k.succ)

lemma w16InterTail_mem (hH : H.IsHomogeneous 6) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    w16InterTail H α ∈ P3Grad K (w16InterTailDeg α) := by
  unfold w16InterTail w16InterTailDeg
  refine SetLike.mul_mem_graded (w16Factor_mem hH _) ?_
  have hprod : ∀ (s : Finset (Fin q)),
      ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact SetLike.mul_mem_graded (w16Poly_mem hH _) ih
  exact hprod Finset.univ

private lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (U : Fin (n + 1 + 1) → α) :
    (⨅ k : Fin (n + 1 + 1), U k) = U 0 ⊓ ⨅ k : Fin (n + 1), U k.succ := by
  refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun k => iInf_le U k.succ)) ?_
  refine le_iInf fun k => Fin.cases inf_le_left (fun k' => inf_le_right.trans (iInf_le (fun j => U j.succ) k')) k

lemma smoothCover16_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16 hS).inter α =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) := by
  have hprod_inter : ∀ {n : ℕ} (f : Fin (n + 1) → MvPolynomial (Fin 4) K),
      (⨅ k : Fin (n + 1), Proj.basicOpen (P3Grad K) (f k)) =
        Proj.basicOpen (P3Grad K) (∏ k : Fin (n + 1), f k) := by
    intro n
    induction n with
    | zero =>
      intro f
      simp
    | succ n' ih =>
      intro f
      rw [fin_iInf_succ, ih (fun k => f k.succ), ← Proj.basicOpen_mul, ← Fin.prod_univ_succ]
  change (⨅ k : Fin (q + 1), Proj.basicOpen (P3Grad K) (w16Poly H (α k))) = _
  rw [hprod_inter (fun k => w16Poly H (α k)), Fin.prod_univ_succ]
  simp only [w16Poly, w16InterTail, mul_assoc]

lemma smoothCover16T_inter_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (smoothCover16T hS).inter α =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hpre_iInf : ∀ {n : ℕ} (U : Fin (n + 1) → (P3 K).Opens),
      piTK K H hS.isHomog ⁻¹ᵁ (⨅ k : Fin (n + 1), U k) = ⨅ k : Fin (n + 1), piTK K H hS.isHomog ⁻¹ᵁ U k := by
    intro n
    induction n with
    | zero => intro U; simp
    | succ n' ih =>
      intro U
      rw [fin_iInf_succ, fin_iInf_succ, ← ih (fun k => U k.succ)]
      rfl
  have h1 : (smoothCover16T hS).inter α = piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).inter α := by
    change (⨅ k : Fin (q + 1), Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H (α k)))) =
      piTK K H hS.isHomog ⁻¹ᵁ (⨅ k : Fin (q + 1), Proj.basicOpen (P3Grad K) (w16Poly H (α k)))
    rw [hpre_iInf]
    refine iInf_congr fun k => ?_
    exact (piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos (α k)) (w16Poly H (α k))
      (w16Poly_mem hS.isHomog (α k))).symm
  rw [h1, smoothCover16_inter_eq hS α,
      piTK_preimage_basicOpen K H hS.isHomog (by omega)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
        (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))]

/-- Standard free basis `{dX₀, dX₁, dX₂}` of `Ω¹_{K[t₀,t₁,t₂]/K}`. -/
def poly3KaehlerBasis (K : Type u) [Field K] :
    Module.Basis (Fin 3) (MvPolynomial (Fin 3) K) (KaehlerDifferential K (MvPolynomial (Fin 3) K)) :=
  KaehlerDifferential.mvPolynomialBasis K (Fin 3)

lemma poly3KaehlerBasis_apply (K : Type u) [Field K] (k : Fin 3) :
    poly3KaehlerBasis K k = KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k) :=
  KaehlerDifferential.mvPolynomialBasis_apply K (Fin 3) k

lemma poly3KaehlerBasis_D (K : Type u) [Field K] (p : MvPolynomial (Fin 3) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p =
      ∑ k : Fin 3, MvPolynomial.pderiv k p •
        KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k) := by
  conv_lhs => rw [← (poly3KaehlerBasis K).sum_repr (KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [poly3KaehlerBasis_apply]
  exact congrArg (· • _) (KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin 3) p k)

/-- Construct `SmoothCoordData K A (f h₀) 2` on ANY localization `f : K[t₀,t₁,t₂] →ₐ[K] A`
(`IsLocalization.Away g`) whenever `f (∂_{k₀} h₀)` is a unit in `A`! -/
def smoothCoordData_of_localization {A : Type u} [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A)
    (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A)
    (h₀ : MvPolynomial (Fin 3) K) (k₀ : Fin 3)
    (hu : IsUnit (f (MvPolynomial.pderiv k₀ h₀))) :
    SmoothCoordData K A (f h₀) 2 := by
  let R := MvPolynomial (Fin 3) K
  letI : Algebra R A := f.toRingHom.toAlgebra
  haveI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  haveI : IsLocalization.Away g A := hloc
  haveI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  let eBC : A ⊗[R] KaehlerDifferential K R ≃ₗ[A] KaehlerDifferential K A :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A
  let b3 : Module.Basis (Fin 3) A (KaehlerDifferential K A) :=
    ((poly3KaehlerBasis K).baseChange A).map eBC
  have hb3_apply : ∀ k : Fin 3, b3 k = KaehlerDifferential.D K A (f (MvPolynomial.X k)) := fun k => by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, poly3KaehlerBasis_apply]
    change eBC (1 ⊗ₜ[R] KaehlerDifferential.D K R (MvPolynomial.X k)) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  have hDh0 : KaehlerDifferential.D K A (f h₀) =
      ∑ k : Fin 3, f (MvPolynomial.pderiv k h₀) • b3 k := by
    have h1 := congrArg (KaehlerDifferential.map K K R A) (poly3KaehlerBasis_D K h₀)
    rw [KaehlerDifferential.map_D, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smulₛₗ, KaehlerDifferential.map_D, hb3_apply]
    rfl
  let idxEquiv : Option (Fin 2) ≃ Fin 3 :=
    Equiv.ofBijective (fun o => match o with | none => k₀ | some r => k₀.succAbove r)
      ⟨fun a b h => by
        cases a <;> cases b
        · rfl
        · exact absurd h.symm (Fin.succAbove_ne k₀ _)
        · exact absurd h (Fin.succAbove_ne k₀ _)
        · exact congrArg some (Fin.succAbove_right_injective h),
       fun k => by
        by_cases hk : k = k₀
        · exact ⟨none, hk.symm⟩
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
          exact ⟨some r, rfl⟩⟩
  let bOld : Module.Basis (Option (Fin 2)) A (KaehlerDifferential K A) := b3.reindex idxEquiv.symm
  have hbOld_none : bOld none = b3 k₀ := by
    rw [Module.Basis.reindex_apply]; rfl
  have hbOld_some : ∀ r : Fin 2, bOld (some r) = b3 (k₀.succAbove r) := fun r => by
    rw [Module.Basis.reindex_apply]; rfl
  have hDh0' : KaehlerDifferential.D K A (f h₀) =
      f (MvPolynomial.pderiv k₀ h₀) • bOld none +
        ∑ r : Fin 2, f (MvPolynomial.pderiv (k₀.succAbove r) h₀) • bOld (some r) := by
    rw [hDh0, ← Equiv.sum_comp idxEquiv, Fintype.sum_option]
    simp only [hbOld_none, hbOld_some]
    rfl
  let uinv : A := (hu.unit⁻¹ : Aˣ).1
  have hu_mul : f (MvPolynomial.pderiv k₀ h₀) * uinv = 1 := hu.mul_val_inv
  have hu_mul' : uinv * f (MvPolynomial.pderiv k₀ h₀) = 1 := hu.val_inv_mul
  let T : KaehlerDifferential K A →ₗ[A] KaehlerDifferential K A :=
    bOld.constr A (fun o => match o with
      | none => KaehlerDifferential.D K A (f h₀)
      | some r => bOld (some r))
  let Tinv : KaehlerDifferential K A →ₗ[A] KaehlerDifferential K A :=
    bOld.constr A (fun o => match o with
      | none => uinv • (bOld none - ∑ r : Fin 2, f (MvPolynomial.pderiv (k₀.succAbove r) h₀) • bOld (some r))
      | some r => bOld (some r))
  have hTTinv : T.comp Tinv = LinearMap.id := by
    apply bOld.ext; intro o; cases o with
    | none =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Tinv, Module.Basis.constr_basis,
        map_smul, map_sub, map_sum, T, hDh0']
      rw [add_sub_cancel_right, smul_smul, hu_mul', one_smul]
    | some r =>
      simp [T, Tinv]
  have hTinvT : Tinv.comp T = LinearMap.id := by
    apply bOld.ext; intro o; cases o with
    | none =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Module.Basis.constr_basis, hDh0',
        map_add, map_smul, map_sum, Tinv]
      rw [smul_smul, hu_mul, one_smul, sub_add_cancel]
    | some r =>
      simp [T, Tinv]
  let eCh : KaehlerDifferential K A ≃ₗ[A] KaehlerDifferential K A :=
    LinearEquiv.ofLinearMap T Tinv hTTinv hTinvT
  exact
    { s := fun r => f (MvPolynomial.X (k₀.succAbove r))
      basis := bOld.map eCh
      basis_none := by
        rw [Module.Basis.map_apply]
        change T (bOld none) = _
        rw [Module.Basis.constr_basis]
      basis_some := fun r => by
        rw [Module.Basis.map_apply]
        change T (bOld (some r)) = _
        rw [Module.Basis.constr_basis]
        dsimp only
        rw [hbOld_some, hb3_apply] }

/-- On any intersection `W_α` of `smoothCover16` where `(α 0) = (i, j)` with `i ≠ j`,
`ProjSecAway (p3ZeroEquiv K) (X_i · w16InterTail H α)` carries a `SmoothCoordData K _ (hInAway ...) 2`! -/
def smoothChartData_w16 (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (hne : (w16Pair (α 0)).1 ≠ (w16Pair (α 0)).2) :
    SmoothCoordData K
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α)) 2 := by
  let i := (w16Pair (α 0)).1
  let j := (w16Pair (α 0)).2
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  -- Map `MvPolynomial (Fin 3) K ≃ₐ[K] Away (X i) →ₐ[K] Away (X i * G)`!
  let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
  have hchart_dehomog : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
        HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P
          (by simpa [smul_eq_mul, mul_one] using hP) := by
    intro d P hP
    have hrhs : p3AwayEquivPoly K i
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P
          (by simpa [smul_eq_mul, mul_one] using hP)) = dehomogPoly K i P := by
      change IsLocalization.Away.lift (MvPolynomial.X i)
          (by rw [show (dehomogPoly K i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K i]; exact isUnit_one)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P _).val = dehomogPoly K i P
      rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
          IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
    rw [← hrhs]
    exact (p3AwayEquivPoly K i).symm_apply_apply _
  have hf_H : f (dehomogPoly K i H) = hInAway K H hS.isHomog i G hG := by
    change projAwayMapAlg (p3ZeroEquiv K) hG rfl ((p3AwayEquivPoly K i).symm (dehomogPoly K i H)) = _
    rw [hchart_dehomog H hS.isHomog]
    apply HomogeneousLocalization.val_injective
    dsimp only [hInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  have hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away (dehomogPoly K i G)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
    letI : Algebra (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
      (HomogeneousLocalization.awayMap (P3Grad K) hG rfl).toAlgebra
    have hloc1 : IsLocalization.Away
        (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
      HomogeneousLocalization.Away.isLocalization_mul (mem_P3Grad_X K i) hG rfl one_ne_zero
    have hg_eq : (p3AwayEquivPoly K i).symm (dehomogPoly K i G) =
        HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG := by
      rw [hchart_dehomog G hG]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
    letI := f.toRingHom.toAlgebra
    have h_alg : ∀ r : MvPolynomial (Fin 3) K,
        algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) r =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm r) := fun _ => rfl
    constructor; constructor
    · rintro ⟨_, n, rfl⟩
      rw [map_pow, h_alg, hg_eq]
      exact (IsLocalization.Away.algebraMap_isUnit (S := HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G))
        (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)).pow n
    · intro z
      have hz_surj := @IsLocalization.surj _ _
        (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 z
      obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := hz_surj
      refine ⟨⟨p3AwayEquivPoly K i a, ⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
      have hLHS : algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            ((dehomogPoly K i G) ^ n) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl
            (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG ^ n) := by
        rw [h_alg, map_pow, hg_eq]; rfl
      have hRHS : algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            (p3AwayEquivPoly K i a) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl a := by
        let a' : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i) := a
        rw [h_alg]
        exact congrArg (HomogeneousLocalization.awayMap (P3Grad K) hG rfl)
          ((p3AwayEquivPoly K i).symm_apply_apply a')
      change z * algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            ((dehomogPoly K i G) ^ n) =
        algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
          (p3AwayEquivPoly K i a)
      rw [hLHS, hRHS]
      exact ha
    · intro x y hxy
      have hxy' : HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm x) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm y) := hxy
      have hex := @IsLocalization.exists_of_eq _ _
        (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 _ _ hxy'
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := hex
      refine ⟨⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩, ?_⟩
      apply (p3AwayEquivPoly K i).symm.injective
      change (p3AwayEquivPoly K i).symm ((dehomogPoly K i G) ^ n * x) =
        (p3AwayEquivPoly K i).symm ((dehomogPoly K i G) ^ n * y)
      rw [map_mul, map_mul, map_pow, hg_eq]
      exact hn
  let k₀ : Fin 3 := (Fin.exists_succAbove_eq (Ne.symm hne)).choose
  have hk₀ : i.succAbove k₀ = j := (Fin.exists_succAbove_eq (Ne.symm hne)).choose_spec
  have hpd_unit : IsUnit (f (MvPolynomial.pderiv k₀ (dehomogPoly K i H))) := by
    rw [pderiv_dehomogPoly K i k₀ H, hk₀]
    change IsUnit (projAwayMapAlg (p3ZeroEquiv K) hG rfl
      ((p3AwayEquivPoly K i).symm (dehomogPoly K i (MvPolynomial.pderiv j H))))
    rw [hchart_dehomog (MvPolynomial.pderiv j H) (pderiv_isHomog_five hS.isHomog j)]
    -- In `Away (X i * G)`, `(∂_j H) * G^5 / (X i * G)^5` is a unit because `∂_j H` divides `G`!
    have hG_eq : G = MvPolynomial.pderiv j H * ∏ k : Fin q, w16Poly H (α k.succ) := by
      simp only [G, w16InterTail, w16Factor, i, j, hne, ↓reduceIte]
    let tail := ∏ k : Fin q, w16Poly H (α k.succ)
    have htail_deg : tail ∈ P3Grad K (∑ k : Fin q, w16PolyDeg (α k.succ)) := by
      have hprod : ∀ (s : Finset (Fin q)),
          ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact SetLike.mul_mem_graded (w16Poly_mem hS.isHomog _) ih
      exact hprod Finset.univ
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + w16InterTailDeg α) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    have hdeg_inv : (MvPolynomial.X i) ^ 6 * tail ∈ P3Grad K (1 + w16InterTailDeg α) := by
      have hX6 : (MvPolynomial.X i) ^ 6 ∈ P3Grad K 6 := by
        simpa using SetLike.pow_mem_graded 6 (mem_P3Grad_X K i)
      have hmul := SetLike.mul_mem_graded hX6 htail_deg
      have heq : 6 + ∑ k : Fin q, w16PolyDeg (α k.succ) = 1 + w16InterTailDeg α := by
        simp only [w16InterTailDeg, w16FactorDeg, i, j, hne, ↓reduceIte]; omega
      simpa [heq] using hmul
    let invPD : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG 1 ((MvPolynomial.X i) ^ 6 * tail)
        (by simpa [one_smul] using hdeg_inv)
    refine isUnit_iff_exists_inv.mpr ⟨invPD, ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_one]
    dsimp only [invPD]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, Submonoid.mk_mul_mk, pow_one, mul_one]
    conv_rhs => rw [show (MvPolynomial.X i * G) ^ 5 * (MvPolynomial.X i * G) =
        (MvPolynomial.X i * G) ^ 5 * (MvPolynomial.X i * (MvPolynomial.pderiv j H * tail)) by
      rw [← hG_eq]]
    ring
  have hD := smoothCoordData_of_localization f (dehomogPoly K i G) hloc (dehomogPoly K i H) k₀ hpd_unit
  rw [hf_H] at hD
  exact hD

/-- When `i = j` in `W_α`, `hInAway i G` is ALREADY a unit in `ProjSecAway (p3ZeroEquiv K) (X_i · G)`! -/
lemma isUnit_hInAway_of_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2) :
    IsUnit (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α)) := by
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  have hG_eq : G = H * ∏ k : Fin q, w16Poly H (α k.succ) := by
    simp only [G, w16InterTail, w16Factor, heq, ↓reduceIte]
  let tail := ∏ k : Fin q, w16Poly H (α k.succ)
  have htail_deg : tail ∈ P3Grad K (∑ k : Fin q, w16PolyDeg (α k.succ)) := by
    have hprod : ∀ (s : Finset (Fin q)),
        ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact SetLike.mul_mem_graded (w16Poly_mem hS.isHomog _) ih
    exact hprod Finset.univ
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + w16InterTailDeg α) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  have hdeg_inv : (MvPolynomial.X i) ^ 7 * tail ∈ P3Grad K (1 + w16InterTailDeg α) := by
    have hX7 : (MvPolynomial.X i) ^ 7 ∈ P3Grad K 7 := by
      simpa using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)
    have hmul := SetLike.mul_mem_graded hX7 htail_deg
    have hdeq : 7 + ∑ k : Fin q, w16PolyDeg (α k.succ) = 1 + w16InterTailDeg α := by
      simp only [w16InterTailDeg, w16FactorDeg, heq, ↓reduceIte]; omega
    simpa [hdeq] using hmul
  let invH : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    HomogeneousLocalization.Away.mk (P3Grad K) hXG 1 ((MvPolynomial.X i) ^ 7 * tail)
      (by simpa [one_smul] using hdeg_inv)
  refine isUnit_iff_exists_inv.mpr ⟨invH, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, invH]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, Submonoid.mk_mul_mk, pow_one, mul_one]
  conv_rhs => rw [show (MvPolynomial.X i * G) ^ 6 * (MvPolynomial.X i * G) =
      (MvPolynomial.X i * G) ^ 6 * (MvPolynomial.X i * (H * tail)) by rw [← hG_eq]]
  ring

/-! #### Order-3 Reynolds Decomposition & Eigenspace Cohomology -/

section Order3Eigen

variable {C D : KComplex.{u, v} K}

/-- Order-3 Reynolds projector onto the `μ`-eigenspace (`μ³ = 1`, `μ ∈ {1, ζ, ζ²}`):
`P_μ := (1/3) • (id + μ² • ω + μ • ω²)`. -/
def reynoldsProj (ω : KChainMap C C) (μ : K) : KChainMap C C where
  f n := (3 : K)⁻¹ • (LinearMap.id + (μ ^ 2) • ω.f n + μ • (ω.comp ω).f n)
  comm n := by
    ext x
    have h1 := LinearMap.congr_fun (ω.comm n) x
    have h2 := LinearMap.congr_fun ((ω.comp ω).comm n) x
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h1, h2]

lemma reynoldsProj_apply (ω : KChainMap C C) (μ : K) (n : ℤ) (x : C.obj n) :
    (reynoldsProj ω μ).f n x = (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) := rfl

lemma reynoldsProj_mem_eigen (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) (x : C.obj n) :
    (reynoldsProj ω μ).f n x ∈ eigenSubmodule C ω μ n := by
  rw [mem_eigenSubmodule_iff, reynoldsProj_apply, map_smul, map_add, map_add, map_smul, map_smul]
  have h3 : ω.f n (ω.f n (ω.f n x)) = x := by
    have h := LinearMap.congr_fun (congrArg (fun φ => φ.f n) hω3) x
    simpa [KChainMap.comp, KChainMap.id] using h
  rw [h3]
  simp only [smul_add, smul_smul]
  rw [show μ * (3 : K)⁻¹ = (3 : K)⁻¹ * μ by ring,
      show μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ * μ ^ 3 by ring, hμ3, mul_one,
      show μ * ((3 : K)⁻¹ * μ) = (3 : K)⁻¹ * μ ^ 2 by ring]
  abel

/-- Chain map `C → eigenComplex C ω μ` given by `reynoldsProj ω μ`. -/
def reynoldsToEigen (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) : KChainMap C (eigenComplex C ω μ) where
  f n :=
    { toFun := fun x => ⟨(reynoldsProj ω μ).f n x, reynoldsProj_mem_eigen ω hω3 μ hμ3 n x⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm n := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ((reynoldsProj ω μ).comm n) x)

lemma reynoldsToEigen_comp_incl (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) :
    (reynoldsToEigen ω hω3 μ hμ3).comp (eigenIncl C ω μ) = KChainMap.id (eigenComplex C ω μ) := by
  apply KChainMap.ext; intro n; apply LinearMap.ext; rintro ⟨x, hx⟩
  apply Subtype.ext
  have hx1 : ω.f n x = μ • x := (mem_eigenSubmodule_iff C ω μ n x).mp hx
  have hx2 : ω.f n (ω.f n x) = μ ^ 2 • x := by rw [hx1, map_smul, hx1, smul_smul, sq]
  change (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) = x
  rw [hx2, hx1, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring, show μ * μ ^ 2 = μ ^ 3 by ring,
      hμ3, one_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hsum : x + x + x = (3 : K) • x := by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-- For an order-3 chain endomorphism `ω` (`ω³ = id`) and `μ³ = 1`, `H^n(C[μ]) ≃ₗ[K] ker(ω^* - μ)`! -/
def eigenComplex_H_equiv_ker (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) :
    (eigenComplex C ω μ).H n ≃ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) := by
  let fwd : (eigenComplex C ω μ).H n →ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) :=
    { toFun := fun z =>
        ⟨(eigenIncl C ω μ).mapH n z, by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          obtain ⟨⟨⟨x, hx⟩, hdx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          have hx1 : ω.f n x = μ • x := (mem_eigenSubmodule_iff C ω μ n x).mp hx
          have hcyc_x : x ∈ C.cycles n := by
            rw [KComplex.cycles, LinearMap.mem_ker]
            exact congrArg Subtype.val hdx
          have hcyc : ω.f n x ∈ C.cycles n := by
            rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
                LinearMap.comp_apply, LinearMap.mem_ker.mp hcyc_x, map_zero]
          change Submodule.Quotient.mk (⟨ω.f n x, hcyc⟩ : C.cycles n) =
            μ • Submodule.Quotient.mk (⟨x, hcyc_x⟩ : C.cycles n)
          rw [← Submodule.Quotient.mk_smul]
          exact congrArg (Submodule.Quotient.mk (p := C.boundariesInCycles n)) (Subtype.ext hx1)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let bwd : LinearMap.ker (ω.mapH n - μ • LinearMap.id) →ₗ[K] (eigenComplex C ω μ).H n :=
    (reynoldsToEigen ω hω3 μ hμ3).mapH n ∘ₗ Submodule.subtype _
  have hleft : ∀ z, bwd (fwd z) = z := fun z => by
    change ((reynoldsToEigen ω hω3 μ hμ3).mapH n ∘ₗ (eigenIncl C ω μ).mapH n) z = z
    rw [← KChainMap.mapH_comp, reynoldsToEigen_comp_incl ω hω3 μ hμ3, KChainMap.mapH_id, LinearMap.id_apply]
  have hright : ∀ y, fwd (bwd y) = y := fun ⟨y, hy⟩ => by
    apply Subtype.ext
    have hy1 : ω.mapH n y = μ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have hy2 : ω.mapH n (ω.mapH n y) = μ ^ 2 • y := by rw [hy1, map_smul, hy1, smul_smul, sq]
    change (eigenIncl C ω μ).mapH n ((reynoldsToEigen ω hω3 μ hμ3).mapH n y) = y
    rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp]
    have hcomp : (eigenIncl C ω μ).comp (reynoldsToEigen ω hω3 μ hμ3) = reynoldsProj ω μ := rfl
    rw [hcomp]
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hrey : (reynoldsProj ω μ).mapH n (Submodule.Quotient.mk ⟨x, hx⟩) =
        (3 : K)⁻¹ • (Submodule.Quotient.mk ⟨x, hx⟩ +
          μ ^ 2 • ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩) +
          μ • ω.mapH n (ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩))) := by
      have h1 : ω.f n x ∈ C.cycles n := by
        rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
            LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
      have h2 : ω.f n (ω.f n x) ∈ C.cycles n := by
        rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
            LinearMap.comp_apply, LinearMap.mem_ker.mp h1, map_zero]
      have hsum_cyc : (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) ∈ C.cycles n :=
        Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hx (Submodule.smul_mem _ _ h1))
          (Submodule.smul_mem _ _ h2))
      have hm1 : ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨ω.f n x, h1⟩ := rfl
      have hm2 : ω.mapH n (ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩)) =
          Submodule.Quotient.mk ⟨ω.f n (ω.f n x), h2⟩ := rfl
      change Submodule.Quotient.mk (⟨(3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)), hsum_cyc⟩ :
          C.cycles n) = _
      rw [hm2, hm1, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
      rfl
    rw [hrey, hy2, hy1, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring,
        show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul]
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hsum : ∀ v : C.H n, v + v + v = (3 : K) • v := fun v => by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

end Order3Eigen

/-! #### Section-Ring Isomorphism Helpers & Global `Tr_π` -/

section GlobalTrace

private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

/-- Canonical `K`-algebra isomorphism `Sec sX U ≃ₐ[K] Sec sX V` from an equality of opens `U = V`. -/
def secEquivOfEq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U = V) : Sec sX U ≃ₐ[K] Sec sX V :=
  AlgEquiv.ofAlgHom (secRes sX (le_of_eq h.symm)) (secRes sX (le_of_eq h))
    (by ext x; change (secRes sX (le_of_eq h.symm)).comp (secRes sX (le_of_eq h)) x = x; rw [secRes_comp, secRes_id]; rfl)
    (by ext x; change (secRes sX (le_of_eq h)).comp (secRes sX (le_of_eq h.symm)) x = x; rw [secRes_comp, secRes_id]; rfl)

private lemma openImmersion_le_preimage_image {X : Scheme.{u}} (U : X.Opens) (W : U.toScheme.Opens) :
    W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) :=
  fun x hx => ⟨x, hx, rfl⟩

/-- Canonical `K`-algebra isomorphism `Sec sX V ≃ₐ[K] Sec (U.ι ≫ sX) W` induced by an open
immersion `U.ι` whenever `U.ι ''ᵁ W = V`. -/
def secEquivOfOpenImmersion {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (W : U.toScheme.Opens) (V : X.Opens) (h : U.ι ''ᵁ W = V) :
    Sec sX V ≃ₐ[K] Sec (U.ι ≫ sX) W := by
  have hle : W ≤ U.ι ⁻¹ᵁ V := by
    rw [← h]; exact openImmersion_le_preimage_image U W
  let fwd : Sec sX V →ₐ[K] Sec (U.ι ≫ sX) W := secPullback (f := U.ι) rfl hle
  have hbij : Function.Bijective fwd := by
    have heq : fwd.toRingHom =
        ((X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom : Γ(X, V) →+* Γ(U.toScheme, W)) := by
      ext x
      change (U.ι.appLE V W hle).hom x = ((X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom) x
      rw [Scheme.Hom.appIso_hom' U.ι W, Scheme.Hom.map_appLE]
    have : IsIso (X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom) := inferInstance
    rw [show (fwd : Sec sX V → Sec (U.ι ≫ sX) W) =
        (X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom from congrArg DFunLike.coe heq]
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  exact AlgEquiv.ofBijective fwd hbij

variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- `K`-algebra isomorphism `ProjSecAway (p3ZeroEquiv K) (X_i · G_α) ≃ₐ[K] Sec (sP3 K) (W_α)`. -/
def w16BaseSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) ≃ₐ[K]
      Sec (sP3 K) ((smoothCover16 hS).inter α) :=
  (projBasicOpenSecEquiv (p3ZeroEquiv K)
    (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))
    (by omega)).trans
    (secEquivOfEq (sP3 K) (smoothCover16_inter_eq hS α).symm)

/-- `K`-algebra isomorphism `CubicExt (hInAway ...) ≃ₐ[K] Sec (sT K H hS.isHomog) (π⁻¹ W_α)`. -/
def w16CovSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α)) ≃ₐ[K]
      Sec (sT K H hS.isHomog) ((smoothCover16T hS).inter α) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
    (w16InterTail_mem hS.isHomog α)).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
        (w16InterTail_mem hS.isHomog α))) (by omega)).trans
      (secEquivOfEq (sT K H hS.isHomog) (smoothCover16T_inter_eq hS α).symm))

lemma smoothCover16T_inter_le_pi_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16T hS).inter α ≤ piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).inter α := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16T_inter_eq hS α, smoothCover16_inter_eq hS α,
      piTK_preimage_basicOpen K H hS.isHomog (by omega) _
        (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))]

lemma smoothCover16T_inter_le_omega_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16T hS).inter α ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).inter α := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16T_inter_eq hS α, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

lemma w16CovSecEquiv_ofBase {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (a : ProjSecAway (p3ZeroEquiv K)
      (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :
    w16CovSecEquiv hS α (CubicExt.ofBase (K := K) a) =
      secPullback (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T_inter_le_pi_preimage hS α)
        (w16BaseSecEquiv hS α a) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hpi := projBasicOpenSecEquiv_piTK K H hS.isHomog (by omega)
    (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
    (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α)) a
  have hres := congrArg (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) hpi.symm
  have hlhs : w16CovSecEquiv hS α (CubicExt.ofBase (K := K) a) =
      secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))
        (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
            (w16InterTail_mem hS.isHomog α))) (by omega)
          (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
            (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α) a)) := by
    change secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))
      (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
          (w16InterTail_mem hS.isHomog α))) (by omega)
        (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
          (w16InterTail_mem hS.isHomog α) (CubicExt.ofBase (K := K) a))) = _
    rw [tkAwayXiGEquivCubicExt_ofBase]
  let y : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :=
    projBasicOpenSecEquiv (p3ZeroEquiv K)
      (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α)) (by omega) a
  have h1 : (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))).comp
      (secPullback (piTK_comp_sP3 K H hS.isHomog)
        (piTK_preimage_basicOpen K H hS.isHomog (by omega) _
          (SetLike.mul_mem_graded (mem_P3Grad_X K _) (w16InterTail_mem hS.isHomog α))).ge) =
      (secPullback (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T_inter_le_pi_preimage hS α)).comp
        (secRes (sP3 K) (le_of_eq (smoothCover16_inter_eq hS α))) := by
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact (hlhs.trans hres).trans (congrArg (fun φ => φ y) h1)

lemma w16CovSecEquiv_deckAut {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α))) :
    w16CovSecEquiv hS α (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
        (w16CovSecEquiv hS α x) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (w16Pair (α 0)).1)
    (w16InterTail_mem hS.isHomog α))
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α) (CubicExt.deckAut ζ (zeta_cube hζ) x))
  rw [tkAwayXiGEquivCubicExt_deckAut] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α) x)
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α) (CubicExt.deckAut ζ (zeta_cube hζ) x))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α) x)
  have hle_ω : Proj.basicOpen (cyclicGrading K H)
        (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y2 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y1 :=
    hmap.trans hcast
  have hres := congrArg (secRes (sT K H hS.isHomog)
    (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
  have hres2 : (secRes (sT K H hS.isHomog)
      (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α)) :=
    secRes_comp _ _ _
  have hcomm_res : (secRes (sT K H hS.isHomog)
      (le_of_eq ((smoothCover16T_inter_eq hS α).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) := by
    rw [secRes_comp_secPullback, secPullback_comp_secRes]
  exact ((congrArg (fun φ => φ y1) hres2).symm.trans hres.symm).trans (congrArg (fun φ => φ y2) hcomm_res)

private lemma smoothCover16T_le_pi_preimage (a : Fin (smoothCover16T hS).m) :
    (smoothCover16T hS).open_ a ≤ piTK K H hS.isHomog ⁻¹ᵁ (smoothCover16 hS).open_ (id a) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)) ≤
    piTK K H hS.isHomog ⁻¹ᵁ Proj.basicOpen (P3Grad K) (w16Poly H a)
  rw [piTK_preimage_basicOpen K H hS.isHomog (w16PolyDeg_pos a) (w16Poly H a) (w16Poly_mem hS.isHomog a)]

private lemma smoothCover16T_le_omega_preimage (a : Fin (smoothCover16T hS).m) :
    (smoothCover16T hS).open_ a ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).open_ (id a) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)) ≤
    omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

/-- Pullback chain map `π^*` on the 16-open cover `smoothCover16 → smoothCover16T`. -/
def piW16ChainMap :
    KChainMap (cechDeRhamComplex (sP3 K) (smoothCover16 hS))
      (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)) :=
  pullbackChainMap (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T hS) (smoothCover16 hS) id
    (smoothCover16T_le_pi_preimage hS)

/-- Deck automorphism chain map `ω_T^*` on `smoothCover16T`. -/
def omegaW16ChainMap :
    KChainMap (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)) :=
  pullbackChainMap (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS) (smoothCover16T hS) id
    (smoothCover16T_le_omega_preimage hS ζ hζ)

lemma omegaW16ChainMap_pow_three :
    (omegaW16ChainMap hS ζ hζ).comp ((omegaW16ChainMap hS ζ hζ).comp (omegaW16ChainMap hS ζ hζ)) =
      KChainMap.id (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)) := by
  have hρ := smoothCover16T_le_omega_preimage hS ζ hζ
  have hcomp1 := pullbackChainMap_comp
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (smoothCover16T hS) (smoothCover16T hS) (smoothCover16T hS) id hρ id hρ
  have hcomp2 := pullbackChainMap_comp
    (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (by rw [Category.assoc, omegaTK_comp_sT, omegaTK_comp_sT] :
      (omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ) ≫ sT K H hS.isHomog = sT K H hS.isHomog)
    (smoothCover16T hS) (smoothCover16T hS) (smoothCover16T hS) id hρ (id ∘ id) (fun i =>
      (hρ i).trans (Scheme.Hom.preimage_mono _ (hρ (id i))))
  rw [omegaW16ChainMap, hcomp1, hcomp2]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    change deRhamMap (secPullback (f := omegaTK K H hS.isHomog ζ hζ ≫
        omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ) _ _) p (c p q h α) = c p q h α
    have hsec : secPullback (f := omegaTK K H hS.isHomog ζ hζ ≫
          omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ)
        (U := (smoothCover16T hS).inter α) (V := (smoothCover16T hS).inter α)
        (by rw [Category.assoc, Category.assoc, omegaTK_comp_sT, omegaTK_comp_sT, omegaTK_comp_sT])
        (by rw [omegaTK_pow_three K H hS.isHomog ζ hζ]; exact le_refl _) = AlgHom.id K _ := by
      have h3 := omegaTK_pow_three K H hS.isHomog ζ hζ
      ext x
      have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ CyclicThreefold K H hS.isHomog}
          (hfg : f = g) (hsf : f ≫ sT K H hS.isHomog = sT K H hS.isHomog)
          (hsg : g ≫ sT K H hS.isHomog = sT K H hS.isHomog)
          (hle_f : (smoothCover16T hS).inter α ≤ f ⁻¹ᵁ (smoothCover16T hS).inter α)
          (hle_g : (smoothCover16T hS).inter α ≤ g ⁻¹ᵁ (smoothCover16T hS).inter α),
          secPullback hsf hle_f x = secPullback hsg hle_g x := by
        intro f g hfg; subst hfg; intro _ _ _ _; rfl
      rw [hcongr h3 _ (Category.id_comp _) _ (le_refl _)]
      exact congrArg (fun φ => φ x) (secPullback_id ((smoothCover16T hS).inter α) (le_refl _))
    rw [hsec, deRhamMap_id, LinearMap.id_apply]

lemma omegaW16ChainMap_comp_piW16 :
    (omegaW16ChainMap hS ζ hζ).comp (piW16ChainMap hS) = piW16ChainMap hS := by
  have hcomp := pullbackChainMap_comp
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (piTK_comp_sP3 K H hS.isHomog)
    (smoothCover16T hS) (smoothCover16T hS) (smoothCover16 hS)
    id (smoothCover16T_le_omega_preimage hS ζ hζ)
    id (smoothCover16T_le_pi_preimage hS)
  rw [omegaW16ChainMap, piW16ChainMap, hcomp]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ P3 K}
        (hfg : f = g) (hsf : f ≫ sP3 K = sT K H hS.isHomog) (hsg : g ≫ sP3 K = sT K H hS.isHomog)
        (hle_f : (smoothCover16T hS).inter α ≤ f ⁻¹ᵁ (smoothCover16 hS).inter α)
        (hle_g : (smoothCover16T hS).inter α ≤ g ⁻¹ᵁ (smoothCover16 hS).inter α),
        deRhamMap (secPullback hsf hle_f) p (c p q h α) =
          deRhamMap (secPullback hsg hle_g) p (c p q h α) := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr (omegaTK_comp_piTK K H hS.isHomog ζ hζ) _ _ _ _

private lemma deRham_eigen1_bijective_of_algEquiv {A₀ B₀ A₁ B₁ : Type u}
    [CommRing A₀] [CommRing B₀] [CommRing A₁] [CommRing B₁]
    [Algebra K A₀] [Algebra K B₀] [Algebra K A₁] [Algebra K B₁]
    (eA : A₀ ≃ₐ[K] A₁) (eB : B₀ ≃ₐ[K] B₁)
    (π₀ : A₀ →ₐ[K] B₀) (π₁ : A₁ →ₐ[K] B₁) (ω₀ : B₀ →ₐ[K] B₀) (ω₁ : B₁ →ₐ[K] B₁)
    (hpi : eB.toAlgHom.comp π₀ = π₁.comp eA.toAlgHom)
    (hω : eB.toAlgHom.comp ω₀ = ω₁.comp eB.toAlgHom)
    (p : ℕ)
    (hmem₀ : ∀ a : deRhamModule K A₀ p, deRhamMap π₀ p a ∈ eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p))
    (hmem₁ : ∀ a : deRhamModule K A₁ p, deRhamMap π₁ p a ∈ eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p))
    (hbij₀ : Function.Bijective (fun a : deRhamModule K A₀ p => (⟨deRhamMap π₀ p a, hmem₀ a⟩ :
      eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p)))) :
    Function.Bijective (fun a : deRhamModule K A₁ p => (⟨deRhamMap π₁ p a, hmem₁ a⟩ :
      eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p))) := by
  have hdeRham_bij : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
      (e : R ≃ₐ[K] S), Function.Bijective (deRhamMap e.toAlgHom p) := by
    intro R S _ _ _ _ e
    refine ⟨fun x y hxy => ?_, fun z => ⟨deRhamMap e.symm.toAlgHom p z, ?_⟩⟩
    · have h1 := congrArg (deRhamMap e.symm.toAlgHom p) hxy
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp] at h1
      have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K R := by ext a; exact e.symm_apply_apply a
      rw [hid, deRhamMap_id, LinearMap.id_apply, LinearMap.id_apply] at h1
      exact h1
    · rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K S := by ext a; exact e.apply_symm_apply a
      rw [hid, deRhamMap_id, LinearMap.id_apply]
  have hdeRham_eA_bij := hdeRham_bij eA
  have hdeRham_eB_bij := hdeRham_bij eB
  constructor
  · intro x y hxy
    have hval : deRhamMap π₁ p x = deRhamMap π₁ p y := congrArg Subtype.val hxy
    obtain ⟨x0, rfl⟩ := hdeRham_eA_bij.2 x
    obtain ⟨y0, rfl⟩ := hdeRham_eA_bij.2 y
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp, ← hpi,
        deRhamMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hval
    have heq0 := hdeRham_eB_bij.1 hval
    have heq1 : (⟨deRhamMap π₀ p x0, hmem₀ x0⟩ :
        eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p)) =
      ⟨deRhamMap π₀ p y0, hmem₀ y0⟩ := Subtype.ext heq0
    rw [hbij₀.1 heq1]
  · rintro ⟨z, hz⟩
    obtain ⟨z0, rfl⟩ := hdeRham_eB_bij.2 z
    have hz1 : deRhamMap ω₁ p (deRhamMap eB.toAlgHom p z0) = deRhamMap eB.toAlgHom p z0 := by
      have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p) _).mp hz
      change deRhamMap ω₁ p (deRhamMap eB.toAlgHom p z0) = (1 : K) • deRhamMap eB.toAlgHom p z0 at h1
      rwa [one_smul] at h1
    have hz0_eig : (z0 : (deRhamComplex K B₀).obj (Int.ofNat p)) ∈
        eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p) := by
      refine (mem_eigenSubmodule_iff (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p) z0).mpr ?_
      change deRhamMap ω₀ p z0 = (1 : K) • z0
      rw [one_smul]
      apply hdeRham_eB_bij.1
      change deRhamMap eB.toAlgHom p (deRhamMap ω₀ p z0) = deRhamMap eB.toAlgHom p z0
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, hω, deRhamMap_comp, LinearMap.comp_apply]
      exact hz1
    obtain ⟨a0, ha0⟩ := hbij₀.2 ⟨z0, hz0_eig⟩
    have ha0' : deRhamMap π₀ p a0 = z0 := congrArg Subtype.val ha0
    refine ⟨deRhamMap eA.toAlgHom p a0, Subtype.ext ?_⟩
    change deRhamMap π₁ p (deRhamMap eA.toAlgHom p a0) = deRhamMap eB.toAlgHom p z0
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← hpi, deRhamMap_comp, LinearMap.comp_apply, ha0']

/-- On EVERY intersection `W_α` of `smoothCover16`, `π^* : Ω^p(W_α) → Ω^p(π⁻¹ W_α)[1]` is bijective! -/
lemma piW16_local_eigen1_bijective {q : ℕ} (α : Fin (q + 1) → Fin 16) (p : ℕ) :
    let π_α := secPullback (piTK_comp_sP3 K H hS.isHomog) (smoothCover16T_inter_le_pi_preimage hS α)
    let ω_α := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
    Function.Bijective (fun η : deRhamSec (sP3 K) ((smoothCover16 hS).inter α) p =>
      (⟨deRhamMap π_α p η, (mem_eigenSubmodule_iff (deRhamComplex K _) (deRhamComplexMap ω_α) 1
        (Int.ofNat p) (deRhamMap π_α p η)).mpr (by
          change deRhamMap ω_α p (deRhamMap π_α p η) = (1 : K) • deRhamMap π_α p η
          rw [one_smul, ← LinearMap.comp_apply, ← deRhamMap_comp]
          have hsec : ω_α.comp π_α = π_α := by
            ext x
            have h1 := secPullback_comp (omegaTK_comp_sT K H hS.isHomog ζ hζ)
              (piTK_comp_sP3 K H hS.isHomog)
              (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
              (smoothCover16T_inter_le_pi_preimage hS α)
            have h2 := congrArg (fun φ => φ x) h1
            change (ω_α.comp π_α) x = π_α x
            rw [h2]
            have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ P3 K}
                (hfg : f = g) (hsf : f ≫ sP3 K = sT K H hS.isHomog)
                (hsg : g ≫ sP3 K = sT K H hS.isHomog)
                (hle_f : (smoothCover16T hS).inter α ≤ f ⁻¹ᵁ (smoothCover16 hS).inter α)
                (hle_g : (smoothCover16T hS).inter α ≤ g ⁻¹ᵁ (smoothCover16 hS).inter α),
                secPullback hsf hle_f x = secPullback hsg hle_g x := by
              intro f g hfg; subst hfg; intro _ _ _ _; rfl
            exact hcongr (omegaTK_comp_piTK K H hS.isHomog ζ hζ) _ _ _ _
          rw [hsec])⟩ : eigenSubmodule (deRhamComplex K _) (deRhamComplexMap ω_α) 1 (Int.ofNat p))) := by
  intro π_α ω_α
  let A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
  let h := hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
    (w16InterTail_mem hS.isHomog α)
  let eLoc : deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) :=
    if heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2 then
      etale_tr_equiv (isUnit_hInAway_of_eq hS α heq) ζ hζ p
    else
      smooth_tr_equiv (smoothChartData_w16 hS α heq) ζ hζ p
  have heLoc_val : ∀ a : deRhamModule K A p, (eLoc a).1 = deRhamMap (CubicExt.ofBase (K := K) (h := h)) p a := by
    intro a; dsimp only [eLoc]; split_ifs <;> rfl
  refine deRham_eigen1_bijective_of_algEquiv (w16BaseSecEquiv hS α) (w16CovSecEquiv hS α)
    (CubicExt.ofBase (K := K) (h := h)) π_α (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom ω_α
    (AlgHom.ext fun a => w16CovSecEquiv_ofBase hS α a)
    (AlgHom.ext fun x => w16CovSecEquiv_deckAut hS ζ hζ α x)
    p
    (fun a => by rw [← heLoc_val a]; exact (eLoc a).2)
    _
    ?_
  refine ⟨fun x y hxy => eLoc.injective (Subtype.ext (by
      rw [heLoc_val, heLoc_val]; exact congrArg Subtype.val hxy)),
    fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨a, ha⟩ := eLoc.surjective ⟨z, hz⟩
  exact ⟨a, Subtype.ext ((heLoc_val a).symm.trans (congrArg Subtype.val ha))⟩

private lemma opensInter_le_preimage {X Y : Scheme.{u}} (U : FinAffineCover X) (V : FinAffineCover Y)
    (f : X ⟶ Y) (ρ : Fin U.m → Fin V.m) (hρ : ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    {q : ℕ} (α : Fin (q + 1) → Fin U.m) : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  intro k
  exact hρ (α k) (hx k)

private lemma pullbackChainMap_eigen1_bijective {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {π : X ⟶ Y} {ω : X ⟶ X} (hπs : π ≫ sY = sX) (hωs : ω ≫ sX = sX)
    (hωπ : ω ≫ π = π)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (ρInv : Fin U.m → Fin V.m)
    (hleft : ∀ i, ρInv (ρ i) = i) (hright : ∀ j, ρ (ρInv j) = j)
    (hπ : ∀ i : Fin V.m, V.open_ i ≤ π ⁻¹ᵁ U.open_ (ρ i))
    (hω : ∀ i : Fin V.m, V.open_ i ≤ ω ⁻¹ᵁ V.open_ i)
    (hωπ_chain : (pullbackChainMap hωs V V id hω).comp (pullbackChainMap hπs V U ρ hπ) =
      pullbackChainMap hπs V U ρ hπ)
    (hloc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m) (p : ℕ),
      let π_α := secPullback hπs (opensInter_le_preimage V U π ρ hπ α)
      let ω_α := secPullback hωs (opensInter_le_preimage V V ω id hω α)
      ∀ hmem : ∀ η : deRhamSec sY (U.inter (ρ ∘ α)) p,
          deRhamMap π_α p η ∈ eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
            (deRhamComplexMap ω_α) 1 (Int.ofNat p),
        Function.Bijective (fun η : deRhamSec sY (U.inter (ρ ∘ α)) p =>
          (⟨deRhamMap π_α p η, hmem η⟩ :
            eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
              (deRhamComplexMap ω_α) 1 (Int.ofNat p))))
    (n : ℤ) :
    Function.Bijective (fun c : (cechDeRhamComplex sY U).obj n =>
      (⟨(pullbackChainMap hπs V U ρ hπ).f n c,
        (mem_eigenSubmodule_iff _ (pullbackChainMap hωs V V id hω) 1 n _).mpr (by
          rw [one_smul]
          exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) hωπ_chain) c)⟩ :
        (eigenComplex (cechDeRhamComplex sX V) (pullbackChainMap hωs V V id hω) 1).obj n)) := by
  cases n with
  | negSucc _ =>
    refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
      fun y => ⟨(PUnit.unit : PUnit), Subtype.ext (show (_ : PUnit) = (y.1 : PUnit) from rfl)⟩⟩
  | ofNat m =>
    have hmem_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m) (p : ℕ) (η : deRhamSec sY (U.inter (ρ ∘ α)) p),
        deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p η ∈
          eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
            (deRhamComplexMap (secPullback hωs (opensInter_le_preimage V V ω id hω α))) 1 (Int.ofNat p) := by
      intro q α p η
      refine (mem_eigenSubmodule_iff _ _ 1 (Int.ofNat p) _).mpr ?_
      change deRhamMap (secPullback hωs _) p (deRhamMap (secPullback hπs _) p η) =
        (1 : K) • deRhamMap (secPullback hπs _) p η
      rw [one_smul, ← LinearMap.comp_apply, ← deRhamMap_comp, secPullback_comp]
      have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
          (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
          secPullback hsf hle_f = secPullback hsg hle_g := by
        intro f g hfg; subst hfg; intro _ _ _ _; rfl
      rw [hcongr hωπ _ _ _ _]
    constructor
    · intro x y hxy
      let x' : (cechDeRhamBicomplex sY U).totObj m := x
      let y' : (cechDeRhamBicomplex sY U).totObj m := y
      change x' = y'
      have hpoint : ∀ (p q : ℕ) (h : PLift (p + q = m)) (α : Fin (q + 1) → Fin V.m),
          x' p q h (ρ ∘ α) = y' p q h (ρ ∘ α) := fun p q h α => by
        apply (hloc q α p (hmem_loc q α p)).1
        apply Subtype.ext
        have hxy' : (((pullbackChainMap hπs V U ρ hπ).f (Int.ofNat m) x :
              (cechDeRhamBicomplex sX V).totObj m)) =
            ((pullbackChainMap hπs V U ρ hπ).f (Int.ofNat m) y :
              (cechDeRhamBicomplex sX V).totObj m) := congrArg Subtype.val hxy
        exact congrFun (congrFun (congrFun (congrFun hxy' p) q) h) α
      funext p q h β
      have haux : ∀ (β' : Fin (q + 1) → Fin U.m) (hβ : β' = β),
          x' p q h β' = y' p q h β' → x' p q h β = y' p q h β := by
        intro β' hβ; subst hβ; exact id
      exact haux (ρ ∘ (ρInv ∘ β)) (funext fun k => hright (β k)) (hpoint p q h (ρInv ∘ β))
    · rintro ⟨c, hc⟩
      let c' : (cechDeRhamBicomplex sX V).totObj m := c
      have hc1 : (((pullbackChainMap hωs V V id hω).f (Int.ofNat m) c :
            (cechDeRhamBicomplex sX V).totObj m)) = c' := by
        have h0 := (mem_eigenSubmodule_iff _ (pullbackChainMap hωs V V id hω) 1 (Int.ofNat m) c).mp hc
        simpa using h0
      have hpre : ∀ (p q : ℕ) (h : PLift (p + q = m)) (α : Fin (q + 1) → Fin V.m),
          ∃ η : deRhamSec sY (U.inter (ρ ∘ α)) p,
            deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p η = c' p q h α := by
        intro p q h α
        have hceig : (c' p q h α : (deRhamComplex K (Sec sX (V.inter α))).obj (Int.ofNat p)) ∈
            eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
              (deRhamComplexMap (secPullback hωs (opensInter_le_preimage V V ω id hω α))) 1 (Int.ofNat p) := by
          refine (mem_eigenSubmodule_iff _ _ 1 (Int.ofNat p) _).mpr ?_
          change deRhamMap (secPullback hωs _) p (c' p q h α) = (1 : K) • c' p q h α
          rw [one_smul]
          exact congrFun (congrFun (congrFun (congrFun hc1 p) q) h) α
        obtain ⟨η, hη⟩ := (hloc q α p (hmem_loc q α p)).2 ⟨c' p q h α, hceig⟩
        exact ⟨η, congrArg Subtype.val hη⟩
      let x : (cechDeRhamBicomplex sY U).totObj m := fun p q h β =>
        deRhamSecRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm))) p
          (hpre p q h (ρInv ∘ β)).choose
      refine ⟨x, Subtype.ext ?_⟩
      change (fun p q h α => deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p
        (x p q h (ρ ∘ α))) = c'
      funext p q h α
      dsimp only [x]
      have hres_eq : ∀ (α₁ α₂ : Fin (q + 1) → Fin V.m) (hα : α₁ = α₂)
          (hle : U.inter (ρ ∘ α₂) ≤ U.inter (ρ ∘ α₁)),
          deRhamSecRes sY hle p (hpre p q h α₁).choose = (hpre p q h α₂).choose := by
        intro α₁ α₂ hα; subst hα; intro hle; exact LinearMap.congr_fun (deRhamSecRes_id sY _ p) _
      rw [hres_eq (ρInv ∘ (ρ ∘ α)) α (funext fun k => hleft (α k)) _]
      exact (hpre p q h α).choose_spec

/-- `π^*` regarded as a chain map into the `1`-eigenspace of `ω_T^*` on `smoothCover16T`. -/
private def piW16EigenMap :
    KChainMap (cechDeRhamComplex (sP3 K) (smoothCover16 hS))
      (eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
        (omegaW16ChainMap hS ζ hζ) 1) where
  f n :=
    { toFun := fun c =>
        ⟨(piW16ChainMap hS).f n c,
          (mem_eigenSubmodule_iff _ (omegaW16ChainMap hS ζ hζ) 1 n ((piW16ChainMap hS).f n c)).mpr (by
            rw [one_smul]
            exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) (omegaW16ChainMap_comp_piW16 hS ζ hζ)) c)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm n := LinearMap.ext fun c => Subtype.ext (LinearMap.congr_fun ((piW16ChainMap hS).comm n) c)

private lemma piW16EigenMap_bijective (n : ℤ) :
    Function.Bijective ((piW16EigenMap hS ζ hζ).f n) :=
  pullbackChainMap_eigen1_bijective (piTK_comp_sP3 K H hS.isHomog)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_comp_piTK K H hS.isHomog ζ hζ)
    (smoothCover16 hS) (smoothCover16T hS) id id (fun _ => rfl) (fun _ => rfl)
    (smoothCover16T_le_pi_preimage hS)
    (smoothCover16T_le_omega_preimage hS ζ hζ)
    (omegaW16ChainMap_comp_piW16 hS ζ hζ)
    (fun q α p _ => piW16_local_eigen1_bijective hS ζ hζ α p) n

private def piW16EigenEquiv (n : ℤ) :
    (cechDeRhamComplex (sP3 K) (smoothCover16 hS)).obj n ≃ₗ[K]
      (eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
        (omegaW16ChainMap hS ζ hζ) 1).obj n :=
  LinearEquiv.ofBijective ((piW16EigenMap hS ζ hζ).f n) (piW16EigenMap_bijective hS ζ hζ n)

/-- Chain-level trace `trPiChain : cechDeRhamComplex sT (W_16^T) → cechDeRhamComplex sP3 (W_16)`,
averaging over `⟨ω_T⟩` and inverting `π^*` on the `1`-eigenspace! -/
def trPiChain :
    KChainMap (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sP3 K) (smoothCover16 hS)) :=
  let π_inv : KChainMap
      (eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
        (omegaW16ChainMap hS ζ hζ) 1)
      (cechDeRhamComplex (sP3 K) (smoothCover16 hS)) :=
    { f := fun n => (piW16EigenEquiv hS ζ hζ n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => by
        apply (piW16EigenMap_bijective hS ζ hζ (n + 1)).1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 : (piW16EigenMap hS ζ hζ).f (n + 1)
              ((cechDeRhamComplex (sP3 K) (smoothCover16 hS)).d n ((piW16EigenEquiv hS ζ hζ n).symm y)) =
            (eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
              (omegaW16ChainMap hS ζ hζ) 1).d n
              ((piW16EigenMap hS ζ hζ).f n ((piW16EigenEquiv hS ζ hζ n).symm y)) :=
          (LinearMap.congr_fun ((piW16EigenMap hS ζ hζ).comm n) _).symm
        have h2 : (piW16EigenMap hS ζ hζ).f n ((piW16EigenEquiv hS ζ hζ n).symm y) = y :=
          (piW16EigenEquiv hS ζ hζ n).apply_symm_apply y
        have h3 : (piW16EigenMap hS ζ hζ).f (n + 1)
              ((piW16EigenEquiv hS ζ hζ (n + 1)).symm
                ((eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
                  (omegaW16ChainMap hS ζ hζ) 1).d n y)) =
            (eigenComplex (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
              (omegaW16ChainMap hS ζ hζ) 1).d n y :=
          (piW16EigenEquiv hS ζ hζ (n + 1)).apply_symm_apply _
        rw [h1, h2, h3] }
  π_inv.comp (reynoldsToEigen (omegaW16ChainMap hS ζ hζ) (omegaW16ChainMap_pow_three hS ζ hζ) 1 (one_pow 3))

lemma trPiChain_comp_piW16 :
    (trPiChain hS ζ hζ).comp (piW16ChainMap hS) =
      KChainMap.id (cechDeRhamComplex (sP3 K) (smoothCover16 hS)) := by
  apply KChainMap.ext; intro n; apply LinearMap.ext; intro c
  change (piW16EigenEquiv hS ζ hζ n).symm
    ((reynoldsToEigen (omegaW16ChainMap hS ζ hζ) (omegaW16ChainMap_pow_three hS ζ hζ) 1 (one_pow 3)).f n
      ((piW16ChainMap hS).f n c)) = c
  apply (piW16EigenEquiv hS ζ hζ n).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have h1 : (omegaW16ChainMap hS ζ hζ).f n ((piW16ChainMap hS).f n c) = (piW16ChainMap hS).f n c :=
    LinearMap.congr_fun (congrArg (fun φ => φ.f n) (omegaW16ChainMap_comp_piW16 hS ζ hζ)) c
  change (3 : K)⁻¹ • ((piW16ChainMap hS).f n c + (1 : K) ^ 2 • (omegaW16ChainMap hS ζ hζ).f n ((piW16ChainMap hS).f n c) +
      (1 : K) • (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n ((piW16ChainMap hS).f n c))) =
    (piW16ChainMap hS).f n c
  rw [h1, h1, one_pow, one_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hsum : ∀ v : (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)).obj n,
      v + v + v = (3 : K) • v := fun v => by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]

lemma piW16_comp_trPiChain :
    (piW16ChainMap hS).comp (trPiChain hS ζ hζ) =
      reynoldsProj (omegaW16ChainMap hS ζ hζ) 1 := by
  apply KChainMap.ext; intro n; apply LinearMap.ext; intro c
  change ((piW16EigenEquiv hS ζ hζ n) ((piW16EigenEquiv hS ζ hζ n).symm
    ((reynoldsToEigen (omegaW16ChainMap hS ζ hζ) (omegaW16ChainMap_pow_three hS ζ hζ) 1 (one_pow 3)).f n c))).1 = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **Global Algebraic Trace `Tr_π : H^n_{dR}(T/K) →ₗ[K] H^n_{dR}(ℙ³/K)`** averaging over the
3 deck sheets `⟨ω_T⟩` so that `Tr_π ∘ π^* = id`! -/
def trPi (n : ℤ) :
    H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n →ₗ[K]
      H_dR (sP3 K) ⟨p3StdCover K⟩ n :=
  (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (smoothCover16 hS) n).toLinearMap ∘ₗ
    (trPiChain hS ζ hζ).mapH n ∘ₗ
    (H_dR_equiv (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ (smoothCover16T hS) n).symm.toLinearMap

theorem trPi_comp_pullback (n : ℤ) :
    (trPi hS ζ hζ n).comp
        (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) = LinearMap.id := by
  rw [H_dR_pullback_eq_pullbackChainMap (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ (smoothCover16T hS) (smoothCover16 hS)
      id (smoothCover16T_le_pi_preimage hS) n]
  ext x
  simp only [trPi, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun
    (congrArg (fun φ => φ.mapH n) (trPiChain_comp_piW16 hS ζ hζ))
    ((H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (smoothCover16 hS) n).symm x)
  rw [KChainMap.mapH_comp, KChainMap.mapH_id] at h
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  change H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (smoothCover16 hS) n
    ((trPiChain hS ζ hζ).mapH n ((piW16ChainMap hS).mapH n _)) = x
  rw [h, LinearEquiv.apply_symm_apply]

lemma pullback_comp_trPi (n : ℤ) (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n) :
    let ωH := H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n
    H_dR_pullback (piTK_comp_sP3 K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n
        (trPi hS ζ hζ n x) =
      (3 : K)⁻¹ • (x + ωH x + ωH (ωH x)) := by
  intro ωH
  rw [H_dR_pullback_eq_pullbackChainMap (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ (smoothCover16T hS) (smoothCover16 hS)
      id (smoothCover16T_le_pi_preimage hS) n]
  simp only [trPi, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun
    (congrArg (fun φ => φ.mapH n) (piW16_comp_trPiChain hS ζ hζ))
    ((H_dR_equiv (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ (smoothCover16T hS) n).symm x)
  rw [KChainMap.mapH_comp] at h
  simp only [LinearMap.comp_apply] at h
  change H_dR_equiv (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ (smoothCover16T hS) n
    ((piW16ChainMap hS).mapH n ((trPiChain hS ζ hζ).mapH n _)) = _
  rw [h]
  set e := H_dR_equiv (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ (smoothCover16T hS) n
  have hωH : ωH = e.toLinearMap ∘ₗ (omegaW16ChainMap hS ζ hζ).mapH n ∘ₗ e.symm.toLinearMap :=
    H_dR_pullback_eq_pullbackChainMap (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ (smoothCover16T hS) (smoothCover16T hS)
      id (smoothCover16T_le_omega_preimage hS ζ hζ) n
  obtain ⟨⟨c, hc⟩, hc_eq⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
  have hrey : (reynoldsProj (omegaW16ChainMap hS ζ hζ) 1).mapH n (Submodule.Quotient.mk ⟨c, hc⟩) =
      (3 : K)⁻¹ • (Submodule.Quotient.mk ⟨c, hc⟩ +
        (omegaW16ChainMap hS ζ hζ).mapH n (Submodule.Quotient.mk ⟨c, hc⟩) +
        (omegaW16ChainMap hS ζ hζ).mapH n ((omegaW16ChainMap hS ζ hζ).mapH n (Submodule.Quotient.mk ⟨c, hc⟩))) := by
    have h1 : (omegaW16ChainMap hS ζ hζ).f n c ∈
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)).cycles n := by
      rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, (omegaW16ChainMap hS ζ hζ).comm n,
          LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero]
    have h2 : (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c) ∈
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)).cycles n := by
      rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, (omegaW16ChainMap hS ζ hζ).comm n,
          LinearMap.comp_apply, LinearMap.mem_ker.mp h1, map_zero]
    have hcyc : (3 : K)⁻¹ • (c + (1 : K) ^ 2 • (omegaW16ChainMap hS ζ hζ).f n c +
        (1 : K) • (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c)) ∈
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)).cycles n :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hc (Submodule.smul_mem _ _ h1))
        (Submodule.smul_mem _ _ h2))
    have hm1 : (omegaW16ChainMap hS ζ hζ).mapH n (Submodule.Quotient.mk ⟨c, hc⟩) =
        Submodule.Quotient.mk ⟨(omegaW16ChainMap hS ζ hζ).f n c, h1⟩ := rfl
    have hm2 : (omegaW16ChainMap hS ζ hζ).mapH n
        ((omegaW16ChainMap hS ζ hζ).mapH n (Submodule.Quotient.mk ⟨c, hc⟩)) =
        Submodule.Quotient.mk ⟨(omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c), h2⟩ := rfl
    change Submodule.Quotient.mk (⟨(3 : K)⁻¹ • (c + (1 : K) ^ 2 • (omegaW16ChainMap hS ζ hζ).f n c +
        (1 : K) • (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c)), hcyc⟩ :
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS)).cycles n) = _
    rw [hm2, hm1, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
    exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (by
      change (3 : K)⁻¹ • (c + (1 : K) ^ 2 • (omegaW16ChainMap hS ζ hζ).f n c +
          (1 : K) • (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c)) =
        (3 : K)⁻¹ • (c + (omegaW16ChainMap hS ζ hζ).f n c +
          (omegaW16ChainMap hS ζ hζ).f n ((omegaW16ChainMap hS ζ hζ).f n c))
      simp only [one_pow, one_smul]))
  rw [← hc_eq, hrey, map_smul, map_add, map_add, hc_eq, e.apply_symm_apply]
  simp only [hωH, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem trPi_comp_omega (n : ℤ) (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n) :
    trPi hS ζ hζ n
        (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) =
      trPi hS ζ hζ n x := by
  -- Cancel the injective map `π^*`!
  have hinj : Function.Injective (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) := fun a b hab => by
    have h := congrArg (trPi hS ζ hζ n) hab
    have ha := LinearMap.congr_fun (trPi_comp_pullback hS ζ hζ n) a
    have hb := LinearMap.congr_fun (trPi_comp_pullback hS ζ hζ n) b
    simpa [LinearMap.comp_apply] using ha.symm.trans (h.trans hb)
  apply hinj
  rw [pullback_comp_trPi hS ζ hζ n, pullback_comp_trPi hS ζ hζ n]
  let ωH := H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n
  have hω3 : ωH (ωH (ωH x)) = x := by
    have h1 := LinearMap.congr_fun (H_dR_pullback_comp (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (omegaTK_comp_sT K H hS.isHomog ζ hζ) ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩
      ⟨tkStdCover K H hS.isHomog⟩ n) x
    have h2 := LinearMap.congr_fun (H_dR_pullback_comp (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (by rw [Category.assoc, omegaTK_comp_sT, omegaTK_comp_sT] :
        (omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ) ≫ sT K H hS.isHomog = sT K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n) x
    have h3 : H_dR_pullback (f := omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ ≫
          omegaTK K H hS.isHomog ζ hζ)
        (by rw [Category.assoc, Category.assoc, omegaTK_comp_sT, omegaTK_comp_sT, omegaTK_comp_sT])
        ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x = x := by
      have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ CyclicThreefold K H hS.isHomog}
          (hfg : f = g) (hsf : f ≫ sT K H hS.isHomog = sT K H hS.isHomog)
          (hsg : g ≫ sT K H hS.isHomog = sT K H hS.isHomog),
          H_dR_pullback hsf ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x =
            H_dR_pullback hsg ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x := by
        intro f g hfg; subst hfg; intro _ _; rfl
      rw [hcongr (omegaTK_pow_three K H hS.isHomog ζ hζ) _ (Category.id_comp _),
          H_dR_pullback_id, LinearMap.id_apply]
    change ωH (ωH (ωH x)) = x
    rw [show ωH (ωH x) = H_dR_pullback (f := omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ)
        (by rw [Category.assoc, omegaTK_comp_sT, omegaTK_comp_sT])
        ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x from h1.symm]
    exact h2.symm.trans h3
  change (3 : K)⁻¹ • (ωH x + ωH (ωH x) + ωH (ωH (ωH x))) = (3 : K)⁻¹ • (x + ωH x + ωH (ωH x))
  rw [hω3]; congr 1; abel

theorem trPi_comp_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n) :
    trPi hS ζ hζ n
        (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) =
      H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ n (trPi hS ζ hζ n x) := by
  have hinj : Function.Injective (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) := fun a b hab => by
    have h := congrArg (trPi hS ζ hζ n) hab
    have ha := LinearMap.congr_fun (trPi_comp_pullback hS ζ hζ n) a
    have hb := LinearMap.congr_fun (trPi_comp_pullback hS ζ hζ n) b
    simpa [LinearMap.comp_apply] using ha.symm.trans (h.trans hb)
  apply hinj
  let ωH := H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n
  let σTH := H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
    ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n
  let σPH := H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ n
  let πH := H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
    ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n
  have hωσ : ∀ z, ωH (σTH z) = σTH (ωH z) := fun z => by
    have h1 := LinearMap.congr_fun (H_dR_pullback_comp
      (omegaTK_comp_sT K H hS.isHomog ζ hζ) (sigmaTK_comp_sT K H hS.isHomog hσH)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n) z
    have h2 := LinearMap.congr_fun (H_dR_pullback_comp
      (sigmaTK_comp_sT K H hS.isHomog hσH) (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n) z
    have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ CyclicThreefold K H hS.isHomog}
        (hfg : f = g) (hsf : f ≫ sT K H hS.isHomog = sT K H hS.isHomog)
        (hsg : g ≫ sT K H hS.isHomog = sT K H hS.isHomog),
        H_dR_pullback hsf ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n z =
          H_dR_pullback hsg ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n z := by
      intro f g hfg; subst hfg; intro _ _; rfl
    exact h1.symm.trans ((hcongr (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH) _ _).trans h2)
  have hπσ : ∀ y, πH (σPH y) = σTH (πH y) := fun y => by
    have h1 := LinearMap.congr_fun (H_dR_pullback_comp
      (piTK_comp_sP3 K H hS.isHomog) (sigmaP3_comp_sP3 K)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ n) y
    have h2 := LinearMap.congr_fun (H_dR_pullback_comp
      (sigmaTK_comp_sT K H hS.isHomog hσH) (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) y
    have hcongr : ∀ {f g : CyclicThreefold K H hS.isHomog ⟶ P3 K}
        (hfg : f = g) (hsf : f ≫ sP3 K = sT K H hS.isHomog)
        (hsg : g ≫ sP3 K = sT K H hS.isHomog),
        H_dR_pullback hsf ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n y =
          H_dR_pullback hsg ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n y := by
      intro f g hfg; subst hfg; intro _ _; rfl
    exact h1.symm.trans ((hcongr (sigmaTK_comp_piTK K H hS.isHomog hσH).symm _ _).trans h2)
  change πH (trPi hS ζ hζ n (σTH x)) = πH (σPH (trPi hS ζ hζ n x))
  rw [hπσ, pullback_comp_trPi hS ζ hζ n, pullback_comp_trPi hS ζ hζ n,
      map_smul, map_add, map_add]
  change (3 : K)⁻¹ • (σTH x + ωH (σTH x) + ωH (ωH (σTH x))) =
    (3 : K)⁻¹ • (σTH x + σTH (ωH x) + σTH (ωH (ωH x)))
  rw [hωσ x, hωσ (ωH x)]

end GlobalTrace

/-! #### Global `σ`-Equivariant Quasi-Isomorphism `H^n_{dR}(T/K)[ζ] ≃ₗ[K] H^n(Ω•(π⁻¹ U_H)[ζ])` -/

section GlobalQuasiIso

variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Deck automorphism `ω_{TH}` restricted to the affine open `π⁻¹ U_H`. -/
def omegaTH : (openTH hS.isHomog).toScheme ⟶ (openTH hS.isHomog).toScheme :=
  (omegaTK K H hS.isHomog ζ hζ).resLE (openTH hS.isHomog) (openTH hS.isHomog) (by
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])

lemma omegaTH_comp_ι :
    omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι = (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ := by
  simp [omegaTH]

lemma omegaTH_comp_sTH :
    omegaTH hS ζ hζ ≫ sTH hS.isHomog = sTH hS.isHomog := by
  rw [sTH, ← Category.assoc, omegaTH_comp_ι, Category.assoc, omegaTK_comp_sT]

lemma omegaTH_pow_three :
    omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ = 𝟙 (openTH hS.isHomog).toScheme := by
  apply (cancel_mono (openTH hS.isHomog).ι).mp
  calc
    (omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ) ≫ (openTH hS.isHomog).ι
        = omegaTH hS ζ hζ ≫ omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [Category.assoc, Category.assoc, omegaTH_comp_ι]
    _ = omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [← Category.assoc (omegaTH hS ζ hζ) (openTH hS.isHomog).ι, omegaTH_comp_ι, Category.assoc]
    _ = (openTH hS.isHomog).ι ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ ≫ omegaTK K H hS.isHomog ζ hζ := by
            rw [← Category.assoc (omegaTH hS ζ hζ) (openTH hS.isHomog).ι, omegaTH_comp_ι, Category.assoc]
    _ = 𝟙 (openTH hS.isHomog).toScheme ≫ (openTH hS.isHomog).ι := by
            rw [omegaTK_pow_three, Category.comp_id, Category.id_comp]

/-- Involution `σ_{TH}` restricted to `π⁻¹ U_H` when `σ(H) = H`. -/
def sigmaTH (hσH : sigmaP3Poly K H = H) :
    (openTH hS.isHomog).toScheme ⟶ (openTH hS.isHomog).toScheme :=
  (sigmaTK K H hS.isHomog hσH).resLE (openTH hS.isHomog) (openTH hS.isHomog) (by
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen]
    have hfix : sigmaGraded K H hσH (ofBaseGraded K H H) = ofBaseGraded K H H := by
      apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH]
    rw [hfix])

lemma sigmaTH_comp_ι (hσH : sigmaP3Poly K H = H) :
    sigmaTH hS hσH ≫ (openTH hS.isHomog).ι = (openTH hS.isHomog).ι ≫ sigmaTK K H hS.isHomog hσH := by
  simp [sigmaTH]

lemma sigmaTH_comp_sTH (hσH : sigmaP3Poly K H = H) :
    sigmaTH hS hσH ≫ sTH hS.isHomog = sTH hS.isHomog := by
  rw [sTH, ← Category.assoc, sigmaTH_comp_ι, Category.assoc, sigmaTK_comp_sT]

/-- `K`-algebra automorphism `ω_{openTH}` on `Sec (sT K H hS.isHomog) (openTH hS.isHomog)`. -/
def omegaOpenTHAlg :
    Sec (sT K H hS.isHomog) (openTH hS.isHomog) →ₐ[K] Sec (sT K H hS.isHomog) (openTH hS.isHomog) :=
  secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) (by
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])

/-- `K`-algebra automorphism `σ_{openTH}` on `Sec (sT K H hS.isHomog) (openTH hS.isHomog)`. -/
def sigmaOpenTHAlg (hσH : sigmaP3Poly K H = H) :
    Sec (sT K H hS.isHomog) (openTH hS.isHomog) →ₐ[K] Sec (sT K H hS.isHomog) (openTH hS.isHomog) :=
  secPullback (sigmaTK_comp_sT K H hS.isHomog hσH) (by
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen]
    have hfix : sigmaGraded K H hσH (ofBaseGraded K H H) = ofBaseGraded K H H := by
      apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH]
    rw [hfix])

private lemma smoothCover16TH_inter_eq_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α = (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).inter α := by
  have hpre_iInf : ∀ {n : ℕ} (U : Fin (n + 1) → (CyclicThreefold K H hS.isHomog).Opens),
      (openTH hS.isHomog).ι ⁻¹ᵁ (⨅ k : Fin (n + 1), U k) =
        ⨅ k : Fin (n + 1), (openTH hS.isHomog).ι ⁻¹ᵁ U k := by
    intro n
    induction n with
    | zero => intro U; simp
    | succ n' ih =>
      intro U
      rw [fin_iInf_succ, fin_iInf_succ, ← ih (fun k => U k.succ)]
      rfl
  exact (hpre_iInf (fun k => (smoothCover16T hS).open_ (α k))).symm

/-- Helper: `openTH.ι ''ᵁ (smoothCover16TH hS).inter α = D_+(ofBase (X_i · (G_α · H)))`! -/
lemma smoothCover16TH_inter_image_eq {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (openTH hS.isHomog).ι ''ᵁ (smoothCover16TH hS).inter α =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H))) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [smoothCover16TH_inter_eq_preimage hS α, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, openTH_eq_basicOpen hS.isHomog, smoothCover16T_inter_eq hS α,
      inf_comm, ← Proj.basicOpen_mul, ← map_mul, mul_assoc]

/-- `K`-algebra isomorphism `CubicExt (hInAway i (G_α · H)) ≃ₐ[K] Sec (sTH) ((smoothCover16TH).inter α)`. -/
def w16CovHSecEquiv {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H)))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog))) ≃ₐ[K]
      Sec (sTH hS.isHomog) ((smoothCover16TH hS).inter α) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  (tkAwayXiGEquivCubicExt K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
    (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog))).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K _)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)).trans
      (secEquivOfOpenImmersion (sT K H hS.isHomog) (openTH hS.isHomog)
        ((smoothCover16TH hS).inter α) _ (smoothCover16TH_inter_image_eq hS α)))

private lemma smoothCover16TH_le_omega_preimage (a : Fin (smoothCover16TH hS).m) :
    (smoothCover16TH hS).open_ a ≤ omegaTH hS ζ hζ ⁻¹ᵁ (smoothCover16TH hS).open_ (id a) := by
  intro x hx
  change (omegaTH hS ζ hζ).base x ∈ (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).open_ a
  change ((omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι).base x) ∈ (smoothCover16T hS).open_ a
  rw [omegaTH_comp_ι]
  change ((openTH hS.isHomog).ι.base x) ∈ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ (smoothCover16T hS).open_ a
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  change ((openTH hS.isHomog).ι.base x) ∈
    omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))
  rw [omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]
  exact hx

/-- `ω_T^*` chain map on `smoothCover16TH`. -/
def omegaW16THChainMap :
    KChainMap (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS) (smoothCover16TH hS) id
    (smoothCover16TH_le_omega_preimage hS ζ hζ)

private lemma pullbackChainMap_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (hω3 : ω ≫ ω ≫ ω = 𝟙 X)
    (U : FinAffineCover X) (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i) :
    let φ := pullbackChainMap hωs U U id hU
    φ.comp (φ.comp φ) = KChainMap.id (cechDeRhamComplex sX U) := by
  intro φ
  have hcomp1 := pullbackChainMap_comp hωs hωs U U U id hU id hU
  have hcomp2 := pullbackChainMap_comp hωs
    (by rw [Category.assoc, hωs, hωs] : (ω ≫ ω) ≫ sX = sX)
    U U U id hU (id ∘ id) (fun i => (hU i).trans (Scheme.Hom.preimage_mono _ (hU (id i))))
  change (pullbackChainMap hωs U U id hU).comp
      ((pullbackChainMap hωs U U id hU).comp (pullbackChainMap hωs U U id hU)) = _
  rw [hcomp1, hcomp2]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hsec : secPullback (f := ω ≫ ω ≫ ω) (U := U.inter α) (V := U.inter α)
        (by rw [Category.assoc, Category.assoc, hωs, hωs, hωs])
        (by rw [hω3]; exact le_refl _) = AlgHom.id K _ := by
      ext x
      have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX)
          (hle_f : U.inter α ≤ f ⁻¹ᵁ U.inter α) (hle_g : U.inter α ≤ g ⁻¹ᵁ U.inter α),
          secPullback hsf hle_f x = secPullback hsg hle_g x := by
        intro f g hfg; subst hfg; intro _ _ _ _; rfl
      rw [hcongr hω3 _ (Category.id_comp _) _ (le_refl _)]
      exact congrArg (fun ψ => ψ x) (secPullback_id (U.inter α) (le_refl _))
    change deRhamMap (secPullback (f := ω ≫ ω ≫ ω) _ _) p (c p q h α) = c p q h α
    rw [hsec, deRhamMap_id, LinearMap.id_apply]

lemma omegaW16THChainMap_pow_three :
    (omegaW16THChainMap hS ζ hζ).comp ((omegaW16THChainMap hS ζ hζ).comp (omegaW16THChainMap hS ζ hζ)) =
      KChainMap.id (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap_pow_three_eq_id (omegaTH_comp_sTH hS ζ hζ) (omegaTH_pow_three hS ζ hζ)
    (smoothCover16TH hS) (smoothCover16TH_le_omega_preimage hS ζ hζ)

/-- Restriction chain map `j^* : cechDeRhamComplex sT (W_16^T) → cechDeRhamComplex sTH (W_16^{TH})`. -/
def resOpenTHW16ChainMap :
    KChainMap (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)) :=
  pullbackChainMap (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl (smoothCover16TH hS)
    (smoothCover16T hS) id (fun _ => le_refl _)

private lemma pullbackChainMap_comm_of_hom_eq {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (hωj : ωX ≫ j = j ≫ ωY)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i) :
    (pullbackChainMap hωXs V V id hωX).comp (pullbackChainMap hjs V U ρ hj) =
      (pullbackChainMap hjs V U ρ hj).comp (pullbackChainMap hωYs U U id hωY) := by
  have h1 := pullbackChainMap_comp hωXs hjs V V U id hωX ρ hj
  have h2 := pullbackChainMap_comp hjs hωYs V U U ρ hj id hωY
  rw [h1, h2]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
        (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
        deRhamMap (secPullback hsf hle_f) p (c p q h (ρ ∘ α)) =
          deRhamMap (secPullback hsg hle_g) p (c p q h (ρ ∘ α)) := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr hωj _ _ _ _

private lemma resOpenTHW16_comm_omega :
    (omegaW16THChainMap hS ζ hζ).comp (resOpenTHW16ChainMap hS) =
      (resOpenTHW16ChainMap hS).comp (omegaW16ChainMap hS ζ hζ) :=
  pullbackChainMap_comm_of_hom_eq (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ) (omegaTH_comp_ι hS ζ hζ)
    (smoothCover16T hS) (smoothCover16TH hS) id (fun _ => le_refl _)
    (smoothCover16T_le_omega_preimage hS ζ hζ) (smoothCover16TH_le_omega_preimage hS ζ hζ)

private lemma eigenChainMap_algEquiv_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (ωA : A →ₐ[K] A) (ωB : B →ₐ[K] B)
    (hcomm : e.toAlgHom.comp ωA = ωB.comp e.toAlgHom) (μ : K)
    (hchain : (deRhamComplexMap ωB).comp (deRhamComplexMap e.toAlgHom) =
      (deRhamComplexMap e.toAlgHom).comp (deRhamComplexMap ωA)) :
    (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
      (deRhamComplexMap e.toAlgHom) hchain μ).IsQuasiIso := by
  let fwd := eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
    (deRhamComplexMap e.toAlgHom) hchain μ
  let bwd := eigenChainMap (ωC := deRhamComplexMap ωB) (ωD := deRhamComplexMap ωA)
    (deRhamComplexMap e.symm.toAlgHom) (by
      apply KChainMap.ext; intro n; cases n with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat p =>
        change (deRhamMap ωA p).comp (deRhamMap e.symm.toAlgHom p) =
          (deRhamMap e.symm.toAlgHom p).comp (deRhamMap ωB p)
        rw [← deRhamMap_comp, ← deRhamMap_comp]; congr 1
        ext y; apply e.injective
        have h := congrArg (fun φ => φ (e.symm y)) hcomm
        simpa using h) μ
  have hba : bwd.comp fwd = KChainMap.id _ := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K A p := ω
      change deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω') = ω'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext z; exact e.symm_apply_apply z
      rw [h1, deRhamMap_id, LinearMap.id_apply]
  have hab : fwd.comp bwd = KChainMap.id _ := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K B p := ω
      change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω') = ω'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by ext z; exact e.apply_symm_apply z
      rw [h1, deRhamMap_id, LinearMap.id_apply]
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨bwd.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (bwd.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp fwd bwd n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz
    exact hz

private lemma smoothCover16TH_inter_le_omega_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α ≤ omegaTH hS ζ hζ ⁻¹ᵁ (smoothCover16TH hS).inter α := by
  rw [smoothCover16TH_inter_eq_preimage hS α]
  intro x hx
  change ((omegaTH hS ζ hζ ≫ (openTH hS.isHomog).ι).base x) ∈ (smoothCover16T hS).inter α
  rw [omegaTH_comp_ι]
  exact smoothCover16T_inter_le_omega_preimage hS ζ hζ α hx

private lemma smoothCover16TH_inter_le_j_preimage {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ (smoothCover16T hS).inter α :=
  le_of_eq (smoothCover16TH_inter_eq_preimage hS α)

private lemma w16CovHSecEquiv_deckAut {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H)))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog)))) :
    w16CovHSecEquiv hS α (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      secPullback (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
        (w16CovHSecEquiv hS α x) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * (G * H))
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
    (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
      (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
      (CubicExt.deckAut ζ (zeta_cube hζ) x))
  rw [tkAwayXiGEquivCubicExt_deckAut] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
      (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)) x)
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
        (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
        (CubicExt.deckAut ζ (zeta_cube hζ) x))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
        (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)) x)
  have hle_ω : Proj.basicOpen (cyclicGrading K H)
        (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X i * (G * H))) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y2 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y1 :=
    hmap.trans hcast
  have hle_img : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))) := by
    rw [← smoothCover16TH_inter_image_eq hS α]
    exact openImmersion_le_preimage_image (openTH hS.isHomog) ((smoothCover16TH hS).inter α)
  have hle_img_ω : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
      Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) := by
    rw [congrArg (Proj.basicOpen (cyclicGrading K H)) hfix]; exact hle_img
  have hpull := congrArg (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω) hcast'
  have hpullR : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      secPullback (f := (openTH hS.isHomog).ι) rfl hle_img :=
    secPullback_comp_secRes _ _ _
  have hpullL : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      (secPullback (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)).comp
      (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img) := by
    have hL1 := secPullback_comp (f := (openTH hS.isHomog).ι) (g := omegaTK K H hS.isHomog ζ hζ)
      (sX := sTH hS.isHomog) rfl (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_img_ω hle_ω
    have hR1 := secPullback_comp (f := omegaTH hS ζ hζ) (g := (openTH hS.isHomog).ι)
      (omegaTH_comp_sTH hS ζ hζ) (sY := sTH hS.isHomog) rfl
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α) hle_img
    have hcongr : ∀ {f1 f2 : (openTH hS.isHomog).toScheme ⟶ CyclicThreefold K H hS.isHomog}
        (hfg : f1 = f2) (hsf : f1 ≫ sT K H hS.isHomog = sTH hS.isHomog)
        (hsg : f2 ≫ sT K H hS.isHomog = sTH hS.isHomog)
        (hle1 : (smoothCover16TH hS).inter α ≤
          f1 ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))))
        (hle2 : (smoothCover16TH hS).inter α ≤
          f2 ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H)))),
        secPullback hsf hle1 = secPullback hsg hle2 := by
      intro f1 f2 hfg; subst hfg; intro _ _ _ _; rfl
    exact hL1.trans ((hcongr (omegaTH_comp_ι hS ζ hζ).symm _ _ _ _).trans hR1.symm)
  exact ((congrArg (fun φ => φ y1) hpullR).symm.trans hpull.symm).trans (congrArg (fun φ => φ y2) hpullL)

private lemma eigenChainMap_isQuasiIso_of_algEquiv_square {A₁ B₁ A₂ B₂ : Type u}
    [CommRing A₁] [CommRing B₁] [CommRing A₂] [CommRing B₂]
    [Algebra K A₁] [Algebra K B₁] [Algebra K A₂] [Algebra K B₂]
    (e1 : A₁ ≃ₐ[K] B₁) (e2 : A₂ ≃ₐ[K] B₂)
    (f : A₁ →ₐ[K] A₂) (g : B₁ →ₐ[K] B₂)
    (ωA1 : A₁ →ₐ[K] A₁) (ωA2 : A₂ →ₐ[K] A₂) (ωB1 : B₁ →ₐ[K] B₁) (ωB2 : B₂ →ₐ[K] B₂)
    (hfg : e2.toAlgHom.comp f = g.comp e1.toAlgHom)
    (hω1 : e1.toAlgHom.comp ωA1 = ωB1.comp e1.toAlgHom)
    (hω2 : e2.toAlgHom.comp ωA2 = ωB2.comp e2.toAlgHom)
    (μ : K)
    (hf_comm : (deRhamComplexMap ωA2).comp (deRhamComplexMap f) = (deRhamComplexMap f).comp (deRhamComplexMap ωA1))
    (hg_comm : (deRhamComplexMap ωB2).comp (deRhamComplexMap g) = (deRhamComplexMap g).comp (deRhamComplexMap ωB1))
    (hf_qis : (eigenChainMap (ωC := deRhamComplexMap ωA1) (ωD := deRhamComplexMap ωA2)
      (deRhamComplexMap f) hf_comm μ).IsQuasiIso) :
    (eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωB2)
      (deRhamComplexMap g) hg_comm μ).IsQuasiIso := by
  have he1_alg : e1.symm.toAlgHom.comp ωB1 = ωA1.comp e1.symm.toAlgHom := by
    ext y; apply e1.injective
    have h := congrArg (fun φ => φ (e1.symm y)) hω1
    simpa using h.symm
  have he1_comm : (deRhamComplexMap ωA1).comp (deRhamComplexMap e1.symm.toAlgHom) =
      (deRhamComplexMap e1.symm.toAlgHom).comp (deRhamComplexMap ωB1) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap ωA1 p).comp (deRhamMap e1.symm.toAlgHom p) =
        (deRhamMap e1.symm.toAlgHom p).comp (deRhamMap ωB1 p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, he1_alg]
  have he2_comm : (deRhamComplexMap ωB2).comp (deRhamComplexMap e2.toAlgHom) =
      (deRhamComplexMap e2.toAlgHom).comp (deRhamComplexMap ωA2) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap ωB2 p).comp (deRhamMap e2.toAlgHom p) =
        (deRhamMap e2.toAlgHom p).comp (deRhamMap ωA2 p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, hω2]
  have he1_qis := eigenChainMap_algEquiv_isQuasiIso e1.symm ωB1 ωA1 he1_alg μ he1_comm
  have he2_qis := eigenChainMap_algEquiv_isQuasiIso e2 ωA2 ωB2 hω2 μ he2_comm
  let e1Inv := eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωA1)
    (deRhamComplexMap e1.symm.toAlgHom) he1_comm μ
  let e2Chain := eigenChainMap (ωC := deRhamComplexMap ωA2) (ωD := deRhamComplexMap ωB2)
    (deRhamComplexMap e2.toAlgHom) he2_comm μ
  let fChain := eigenChainMap (ωC := deRhamComplexMap ωA1) (ωD := deRhamComplexMap ωA2)
    (deRhamComplexMap f) hf_comm μ
  have hfact : eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωB2)
      (deRhamComplexMap g) hg_comm μ = (e2Chain.comp fChain).comp e1Inv := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K B₁ p := ω
      change deRhamMap g p ω' = deRhamMap e2.toAlgHom p (deRhamMap f p (deRhamMap e1.symm.toAlgHom p ω'))
      have h1 : e1.toAlgHom.comp e1.symm.toAlgHom = AlgHom.id K B₁ := by ext z; exact e1.apply_symm_apply z
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, hfg,
          ← LinearMap.comp_apply, ← deRhamMap_comp, AlgHom.comp_assoc, h1, AlgHom.comp_id]
  rw [hfact]
  exact (he2_qis.comp hf_qis).comp he1_qis

private lemma resOpenTHW16_local_eigen_isQuasiIso (q : ℕ) (α : Fin (q + 1) → Fin 16) :
    let ω1_loc := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
    let ω2_loc := secPullback (omegaTH_comp_sTH hS ζ hζ)
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
    let j_loc := secPullback (f := (openTH hS.isHomog).ι) rfl
      (smoothCover16TH_inter_le_j_preimage hS α)
    ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
        (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
      (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
        (deRhamComplexMap j_loc) hchain ζ).IsQuasiIso := by
  intro ω1_loc ω2_loc j_loc hchain
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  let A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)
  let B := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))
  let f : A →ₐ[K] B := projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hS.isHomog) (mul_assoc (MvPolynomial.X i) G H).symm
  let hA := hInAway K H hS.isHomog i G hG
  let hB := hInAway K H hS.isHomog i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
  have hfH : f hA = hB := by
    apply HomogeneousLocalization.val_injective
    dsimp only [f, hA, hB, hInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; ring⟩
  let e1 := w16CovSecEquiv hS α
  let eCast : CubicExt (f hA) ≃ₐ[K] CubicExt hB :=
    { toFun := fun z => z.cast hfH
      invFun := fun z => z.cast hfH.symm
      left_inv := fun _ => CubicExt.ext rfl rfl rfl
      right_inv := fun _ => CubicExt.ext rfl rfl rfl
      map_mul' := fun x y => CubicExt.ext (by simp [CubicExt.cast, CubicExt.mul_p0, hfH])
        (by simp [CubicExt.cast, CubicExt.mul_p1, hfH]) rfl
      map_add' := fun _ _ => CubicExt.ext rfl rfl rfl
      commutes' := fun _ => CubicExt.ext rfl rfl rfl }
  let e2 := eCast.trans (w16CovHSecEquiv hS α)
  let fCub : CubicExt hA →ₐ[K] CubicExt (f hA) := CubicExt.map f
  have hmul_ob : ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
      ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H := by
    rw [← map_mul, mul_assoc]
  have hj_comm : e2.toAlgHom.comp fCub = j_loc.comp e1.toAlgHom := by
    ext x
    have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG))
      (by omega) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
      hmul_ob
      (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)
    have haway := tkAwayXiGEquivCubicExt_awayMap_H K H hS.isHomog i G hG x
    have hle_img : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
        Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))) := by
      rw [← smoothCover16TH_inter_image_eq hS α]
      exact openImmersion_le_preimage_image _ _
    have hlhs : e2 (fCub x) =
        secPullback (f := (openTH hS.isHomog).ι) rfl hle_img
          (projBasicOpenSecEquiv (tkZeroEquiv K H)
            ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
              (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)
            (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
              hmul_ob
              (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x))) := by
      change secPullback (f := (openTH hS.isHomog).ι) rfl hle_img (projBasicOpenSecEquiv _ _ _
          (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H) _ ((CubicExt.map f x).cast hfH))) = _
      exact congrArg (fun z => secPullback (f := (openTH hS.isHomog).ι) rfl hle_img
        (projBasicOpenSecEquiv _ _ _ z)) haway.symm
    let y : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X i * G))) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)) (by omega)
        (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)
    have hres' : (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
            (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
            hmul_ob
            (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)) :
          Sec (sT K H hS.isHomog) _) =
        secRes (sT K H hS.isHomog)
          (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩) y :=
      hres.symm
    have hcomm_j : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img).comp
        (secRes (sT K H hS.isHomog)
          (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩)) =
        j_loc.comp (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) := by
      dsimp only [j_loc]
      rw [secPullback_comp_secRes, secPullback_comp_secRes]
    exact (hlhs.trans (congrArg (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img) hres')).trans
      (congrArg (fun φ => φ y) hcomm_j)
  have hω1_comm : e1.toAlgHom.comp (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      ω1_loc.comp e1.toAlgHom := by
    ext x; exact w16CovSecEquiv_deckAut hS ζ hζ α x
  have hω2_comm : e2.toAlgHom.comp (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      ω2_loc.comp e2.toAlgHom := by
    ext x
    change w16CovHSecEquiv hS α ((CubicExt.deckAut ζ (zeta_cube hζ) x).cast hfH) =
      ω2_loc (w16CovHSecEquiv hS α (x.cast hfH))
    exact w16CovHSecEquiv_deckAut hS ζ hζ α (x.cast hfH)
  have hfCub_comm : (deckDeRhamChain (h := f hA) ζ hζ).comp (deRhamComplexMap fCub) =
      (deRhamComplexMap fCub).comp (deckDeRhamChain (h := hA) ζ hζ) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap _ p).comp (deRhamMap fCub p) = (deRhamMap fCub p).comp (deRhamMap _ p)
      rw [← deRhamMap_comp, ← deRhamMap_comp]; congr 1
      ext x <;> simp [fCub, CubicExt.map, CubicExt.deckAut, map_smul]
  have hfCub_qis : (eigenChainMap (ωC := deckDeRhamChain (h := hA) ζ hζ)
      (ωD := deckDeRhamChain (h := f hA) ζ hζ) (deRhamComplexMap fCub) hfCub_comm ζ).IsQuasiIso := by
    have hloc := isLocalization_away_hInAway K H hS.isHomog i G hG
    by_cases heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2
    · have hu : IsUnit hA := isUnit_hInAway_of_eq hS α heq
      have hf_bij : Function.Bijective f := by
        let _ : Algebra A B := f.toRingHom.toAlgebra
        have _ : IsLocalization (Submonoid.powers hA) B := hloc
        refine ⟨fun a₁ a₂ heq' => ?_, fun b => ?_⟩
        · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers hA) B).mp heq'
          exact (hu.pow n).mul_left_cancel hn
        · obtain ⟨⟨a, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers hA) b
          obtain ⟨u, hu_eq⟩ := hu.pow n
          refine ⟨a * (u⁻¹ : Aˣ), ?_⟩
          apply ((hu.pow n).map f.toRingHom).mul_right_cancel
          change f (a * (u⁻¹ : Aˣ)) * f (hA ^ n) = b * f (hA ^ n)
          have hu_inv : a * (u⁻¹ : Aˣ) * hA ^ n = a := by
            rw [mul_assoc, ← hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          rw [← map_mul, hu_inv]
          exact hb.symm
      let ef : A ≃ₐ[K] B := AlgEquiv.ofBijective f hf_bij
      let efCub : CubicExt hA ≃ₐ[K] CubicExt (f hA) :=
        AlgEquiv.ofBijective fCub ⟨fun x y hxy => CubicExt.ext
          (ef.injective (congrArg CubicExt.p0 hxy))
          (ef.injective (congrArg CubicExt.p1 hxy))
          (ef.injective (congrArg CubicExt.p2 hxy)),
          fun y => ⟨⟨ef.symm y.p0, ef.symm y.p1, ef.symm y.p2⟩,
            CubicExt.ext (ef.apply_symm_apply y.p0) (ef.apply_symm_apply y.p1)
              (ef.apply_symm_apply y.p2)⟩⟩
      exact eigenChainMap_algEquiv_isQuasiIso efCub
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
        (by ext z <;> simp [efCub, fCub, CubicExt.map, CubicExt.deckAut, map_smul])
        ζ hfCub_comm
    · let D := smoothChartData_w16 hS α heq
      have hreg : ∀ a : A, hA * a = 0 → a = 0 := by
        intro a ha
        have hH_ne : H ≠ 0 := by
          intro hH0
          obtain ⟨Deg, hDeg⟩ := hS.jac_irrel
          have hmem := hDeg 0
          have hbot : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) = ⊥ := by
            rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; simp [hH0]
          rw [hbot, Ideal.mem_bot] at hmem
          have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 0 Deg)) hmem
          rw [MvPolynomial.coeff_X_pow] at hc
          simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
          exact one_ne_zero hc
        by_cases hXG0 : MvPolynomial.X i * G = 0
        · apply HomogeneousLocalization.val_injective
          obtain ⟨n, p, hp, ha_eq⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
          rw [← ha_eq, HomogeneousLocalization.Away.val_mk, ProjSecAway.val_zero, ← Localization.mk_zero 1,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨⟨0, ⟨1, by simp [hXG0]⟩⟩, by simp⟩
        · have hG_ne : G ≠ 0 := fun h0 => hXG0 (by simp [h0])
          obtain ⟨n, p, hp, ha_eq⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
          have hv := congrArg HomogeneousLocalization.val ha
          rw [ProjSecAway.val_mul, ProjSecAway.val_zero, ← ha_eq] at hv
          change (HomogeneousLocalization.Away.mk (P3Grad K) _ 6 (H * G ^ 6) _).val *
              (HomogeneousLocalization.Away.mk (P3Grad K) _ n p hp).val = 0 at hv
          rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
              Localization.mk_mul, ← Localization.mk_zero 1,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
          obtain ⟨⟨_, k, rfl⟩, hk⟩ := hv
          simp only [OneMemClass.coe_one, one_mul, mul_zero, Submonoid.coe_mul] at hk
          have hp0 : p = 0 := by
            rcases mul_eq_zero.mp hk with hk0 | hrest
            · exact absurd hk0 (pow_ne_zero k hXG0)
            · rcases mul_eq_zero.mp hrest with hHG | hp0
              · rcases mul_eq_zero.mp hHG with hH0 | hG6
                · exact absurd hH0 hH_ne
                · exact absurd hG6 (pow_ne_zero 6 hG_ne)
              · exact hp0
          apply HomogeneousLocalization.val_injective
          rw [← ha_eq, HomogeneousLocalization.Away.val_mk, hp0, Localization.mk_zero, ProjSecAway.val_zero]
      exact affine_cyclic_pole_isQuasiIso D f hloc ζ hζ hreg
  exact eigenChainMap_isQuasiIso_of_algEquiv_square e1 e2 fCub j_loc
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    ω1_loc ω2_loc hj_comm hω1_comm hω2_comm ζ hfCub_comm hchain hfCub_qis

private lemma kChainMap_isQuasiIso_of_bijective {C D : KComplex.{u, u} K}
    (φ : KChainMap C D) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (φ.f n) (hbij n)
  let ψ : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => (e (n + 1)).injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 : (e (n + 1)) (C.d n ((e n).symm y)) = D.d n ((e n) ((e n).symm y)) :=
          (LinearMap.congr_fun (φ.comm n) ((e n).symm y)).symm
        rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) }
  have hba : ψ.comp φ = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  have hab : φ.comp ψ = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨ψ.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (ψ.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

private abbrev deRhamEigenSub {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) (p : ℕ) :
    Submodule K (deRhamModule K A p) :=
  LinearMap.ker (deRhamMap ω p - μ • LinearMap.id)

private lemma mem_deRhamEigenSub_iff {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) (p : ℕ)
    (x : deRhamModule K A p) :
    x ∈ deRhamEigenSub ω μ p ↔ deRhamMap ω p x = μ • x := by
  simp only [deRhamEigenSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

private def deRhamEigenKComplex {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) :
    KComplex.{u, u} K :=
  KComplex.ofNat (fun p => deRhamEigenSub ω μ p)
    (fun p =>
      { toFun := fun x => ⟨deRhamDiff K A p x.1, (mem_deRhamEigenSub_iff ω μ (p + 1) _).mpr (by
          rw [deRhamMap_diff, (mem_deRhamEigenSub_iff ω μ p x.1).mp x.2, map_smul])⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) })
    (fun p => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (deRhamDiff_comp_eq_zero K A p) x.1))

private def deRhamEigenKComplexMap {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {ωA : A →ₐ[K] A} {ωB : B →ₐ[K] B} (f : A →ₐ[K] B) (hcomm : ωB.comp f = f.comp ωA) (μ : K) :
    KChainMap (deRhamEigenKComplex ωA μ) (deRhamEigenKComplex ωB μ) where
  f n := match n with
    | Int.ofNat p =>
      { toFun := fun x => ⟨deRhamMap f p x.1, (mem_deRhamEigenSub_iff ωB μ p _).mpr (by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomm, deRhamMap_comp, LinearMap.comp_apply,
              (mem_deRhamEigenSub_iff ωA μ p x.1).mp x.2, map_smul])⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun x => Subtype.ext (deRhamMap_diff f p x.1).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (map_zero (deRhamMap f 0)).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma deRhamEigenKComplexMap_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {ωA : A →ₐ[K] A} {ωB : B →ₐ[K] B}
    (f : A →ₐ[K] B) (hcomm : ωB.comp f = f.comp ωA) (μ : K)
    (hchain : (deRhamComplexMap ωB).comp (deRhamComplexMap f) = (deRhamComplexMap f).comp (deRhamComplexMap ωA))
    (hqis : (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
      (deRhamComplexMap f) hchain μ).IsQuasiIso) :
    (deRhamEigenKComplexMap f hcomm μ).IsQuasiIso := by
  let isoA : KChainMap (deRhamEigenKComplex ωA μ) (eigenComplex (deRhamComplex K A) (deRhamComplexMap ωA) μ) :=
    { f := fun n => match n with
        | Int.ofNat p => { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat p => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl }
  let isoB : KChainMap (eigenComplex (deRhamComplex K B) (deRhamComplexMap ωB) μ) (deRhamEigenKComplex ωB μ) :=
    { f := fun n => match n with
        | Int.ofNat p => { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat p => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  have hA : isoA.IsQuasiIso := kChainMap_isQuasiIso_of_bijective isoA fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun y => ⟨PUnit.unit, Subtype.ext (show (_ : PUnit) = (y.1 : PUnit) from rfl)⟩⟩
    | ofNat p => exact ⟨fun x y hxy => Subtype.ext (congrArg Subtype.val hxy), fun y => ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩⟩
  have hB : isoB.IsQuasiIso := kChainMap_isQuasiIso_of_bijective isoB fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => Subtype.ext (show (x.1 : PUnit) = (y.1 : PUnit) from rfl),
        fun y => ⟨0, show (_ : PUnit) = (y : PUnit) from rfl⟩⟩
    | ofNat p => exact ⟨fun x y hxy => Subtype.ext (congrArg Subtype.val hxy), fun y => ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩⟩
  have hfact : deRhamEigenKComplexMap f hcomm μ =
      (isoB.comp (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB) (deRhamComplexMap f) hchain μ)).comp isoA := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p => exact LinearMap.ext fun _ => Subtype.ext (by rfl)
  rw [hfact]
  exact (hB.comp hqis).comp hA

private lemma eigenCechBicomplex_dV_mem {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K)
    (p q : ℕ)
    (c : ∀ β : Fin (q + 1) → Fin m,
      deRhamEigenSub (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ β))) μ p)
    (α : Fin (q + 2) → Fin m) :
    (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1) ∈
      deRhamEigenSub (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p := by
  refine (mem_deRhamEigenSub_iff _ μ p _).mpr ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, smul_comm μ ((-1 : ℤ) ^ k.1)]
  congr 1
  have h := (mem_deRhamEigenSub_iff _ μ p (c (α ∘ k.succAbove)).1).mp (c (α ∘ k.succAbove)).2
  have hres_comm : (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))).comp
      (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)) =
      (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)).comp
        (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ (α ∘ k.succAbove)))) := by
    rw [secPullback_comp_secRes, secRes_comp_secPullback]
  change deRhamMap _ p (deRhamMap (secRes sY _) p (c (α ∘ k.succAbove)).1) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hres_comm, deRhamMap_comp, LinearMap.comp_apply,
      h, map_smul]

private def eigenCechBicomplex {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K) :
    KBicomplex.{u, u} K where
  obj p q := ∀ α : Fin (q + 1) → Fin m,
    deRhamEigenSub (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p
  dH p q :=
    { toFun := fun c α => ⟨deRhamDiff K _ p (c α).1, (mem_deRhamEigenSub_iff _ μ (p + 1) _).mpr (by
        rw [deRhamMap_diff, (mem_deRhamEigenSub_iff _ μ p (c α).1).mp (c α).2, map_smul])⟩
      map_add' := fun _ _ => by funext α; exact Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => by funext α; exact Subtype.ext (map_smul _ _ _) }
  dV p q :=
    { toFun := fun c α => ⟨∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1,
        eigenCechBicomplex_dV_mem hωYs U ρ hωY μ p q c α⟩
      map_add' := fun a b => by
        funext α; apply Subtype.ext
        change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p ((a (α ∘ k.succAbove)).1 + (b (α ∘ k.succAbove)).1) =
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (a (α ∘ k.succAbove)).1) +
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (b (α ∘ k.succAbove)).1)
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext α; apply Subtype.ext
        change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (r • (a (α ∘ k.succAbove)).1) =
          r • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (a (α ∘ k.succAbove)).1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm r] }
  dH_dH p q := LinearMap.ext fun c => by
    funext α; exact Subtype.ext (LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ p) (c α).1)
  dV_dV p q := LinearMap.ext fun c => by
    funext α
    exact Subtype.ext (congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sY (U.open_ ∘ ρ) p q) (fun β => (c β).1)) α)
  comm p q := LinearMap.ext fun c => by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) (p + 1)
        (deRhamDiff K _ p (c (α ∘ k.succAbove)).1) =
      deRhamDiff K _ p (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [map_zsmul]; congr 1
      exact deRhamMap_diff (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)) p (c (α ∘ k.succAbove)).1

private def eigenCechBicomplexMap {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i)
    (hωj_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)).comp
        (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) =
      (secPullback hjs (opensInter_le_preimage V U j ρ hj α)).comp
        (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))))
    (μ : K) :
    KBicomplexMap (eigenCechBicomplex hωYs U ρ hωY μ) (eigenCechBicomplex hωXs V id hωX μ) where
  f p q :=
    { toFun := fun c α => ⟨deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p (c α).1,
        (mem_deRhamEigenSub_iff _ μ p _).mpr (by
          have h := (mem_deRhamEigenSub_iff _ μ p (c α).1).mp (c α).2
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hωj_loc q α, deRhamMap_comp,
              LinearMap.comp_apply, h, map_smul])⟩
      map_add' := fun _ _ => by funext α; exact Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => by funext α; exact Subtype.ext (map_smul _ _ _) }
  commH p q := LinearMap.ext fun c => by
    funext α; exact Subtype.ext (deRhamMap_diff (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p (c α).1).symm
  commV p q := LinearMap.ext fun c => by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamMap (secRes sX _) p
        (deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj (α ∘ k.succAbove))) p (c (α ∘ k.succAbove)).1) =
      deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamMap (secRes sY _) p (c (α ∘ k.succAbove)).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul]; congr 1
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp]
    congr 1
    rw [secRes_comp_secPullback, secPullback_comp_secRes]

private def eigenCechIsoLeft {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K) :
    KChainMap (eigenComplex (cechDeRhamComplex sY U) (pullbackChainMap hωYs U U id hωY) μ)
      (eigenCechBicomplex hωYs U ρ hωY μ).tot where
  f n := match n with
    | Int.ofNat m' =>
      { toFun := fun ⟨c, hc⟩ p q h α => ⟨c p q h (ρ ∘ α), (mem_deRhamEigenSub_iff _ μ p _).mpr
          (congrFun (congrFun (congrFun (congrFun ((mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') c).mp hc) p) q) h) (ρ ∘ α))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m' => LinearMap.ext fun ⟨c, hc⟩ => by funext p q h α; apply Subtype.ext; cases p <;> cases q <;> rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => by funext p q h α; exact Subtype.ext rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private def eigenCechIsoRight {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ωX : X ⟶ X} (hωXs : ωX ≫ sX = sX) (V : FinAffineCover X)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i) (μ : K) :
    KChainMap (eigenCechBicomplex hωXs V id hωX μ).tot
      (eigenComplex (cechDeRhamComplex sX V) (pullbackChainMap hωXs V V id hωX) μ) where
  f n := match n with
    | Int.ofNat m' =>
      { toFun := fun c => ⟨fun p q h α => (c p q h α).1, (mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') _).mpr (by
          funext p q h α; exact (mem_deRhamEigenSub_iff _ μ p _).mp (c p q h α).2)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m' => LinearMap.ext fun c => Subtype.ext (by funext p q h α; cases p <;> cases q <;> rfl)
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl

private def piKComplex {ι : Type} (C : ι → KComplex.{u, u} K) : KComplex.{u, u} K where
  obj n := ∀ i, (C i).obj n
  addCommGroup n := inferInstance
  module n := inferInstance
  d n :=
    { toFun := fun c i => (C i).d n (c i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun _ _ => funext fun i => map_smul _ _ _ }
  d_comp_d n := LinearMap.ext fun c => funext fun i => (C i).d_d n (c i)

private lemma piKComplex_dEq {ι : Type} (C : ι → KComplex.{u, u} K) {m n : ℤ} (h : m + 1 = n)
    (w : (piKComplex C).obj m) (i : ι) :
    (piKComplex C).dEq h w i = (C i).dEq h (w i) := by
  subst h; rfl

private def piKChainMap {ι : Type} {C D : ι → KComplex.{u, u} K}
    (φ : ∀ i, KChainMap (C i) (D i)) : KChainMap (piKComplex C) (piKComplex D) where
  f n :=
    { toFun := fun c i => (φ i).f n (c i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun _ _ => funext fun i => map_smul _ _ _ }
  comm n := LinearMap.ext fun c => funext fun i => (φ i).comm_apply n (c i)

private lemma piKChainMap_isQuasiIso {ι : Type} {C D : ι → KComplex.{u, u} K}
    (φ : ∀ i, KChainMap (C i) (D i)) (hφ : ∀ i, (φ i).IsQuasiIso) :
    (piKChainMap φ).IsQuasiIso := by
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨⟨cx, hcx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨cy, hcy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcx' : (piKComplex C).d n cx = 0 := LinearMap.mem_ker.mp hcx
    have hcy' : (piKComplex C).d n cy = 0 := LinearMap.mem_ker.mp hcy
    change (piKComplex C).mkH n cx hcx' = (piKComplex C).mkH n cy hcy'
    rw [KComplex.mkH_eq_mkH_iff]
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx') =
      (piKChainMap φ).mapH n ((piKComplex C).mkH n cy hcy') at hxy
    rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hxy
    obtain ⟨w, hw⟩ := hxy
    have hα : ∀ i, ∃ wi : (C i).obj (n - 1), (C i).dEq (sub_add_cancel n 1) wi = cx i - cy i := fun i => by
      have hcx_i : (C i).d n (cx i) = 0 := congrFun hcx' i
      have hcy_i : (C i).d n (cy i) = 0 := congrFun hcy' i
      have hmap_eq : (φ i).mapH n ((C i).mkH n (cx i) hcx_i) = (φ i).mapH n ((C i).mkH n (cy i) hcy_i) := by
        rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
        exact ⟨w i, (piKComplex_dEq D (sub_add_cancel n 1) w i).symm.trans (congrFun hw i)⟩
      exact (KComplex.mkH_eq_mkH_iff (C i) n (cx i) (cy i) hcx_i hcy_i).mp ((hφ i n).1 hmap_eq)
    exact ⟨fun i => (hα i).choose, funext fun i => (piKComplex_dEq C (sub_add_cancel n 1) _ i).trans (hα i).choose_spec⟩
  · obtain ⟨⟨cz, hcz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hcz' : (piKComplex D).d n cz = 0 := LinearMap.mem_ker.mp hcz
    have hα : ∀ i, ∃ (xi : (C i).obj n), (C i).d n xi = 0 ∧
        ∃ (wi : (D i).obj (n - 1)), (D i).dEq (sub_add_cancel n 1) wi = (φ i).f n xi - cz i := fun i => by
      have hcz_i : (D i).d n (cz i) = 0 := congrFun hcz' i
      obtain ⟨cls, hcls⟩ := (hφ i n).2 ((D i).mkH n (cz i) hcz_i)
      obtain ⟨⟨xi, hxi⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ cls
      have hxi' : (C i).d n xi = 0 := LinearMap.mem_ker.mp hxi
      change (φ i).mapH n ((C i).mkH n xi hxi') = (D i).mkH n (cz i) hcz_i at hcls
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hcls
      obtain ⟨wi, hwi⟩ := hcls
      exact ⟨xi, hxi', wi, hwi⟩
    let cx : (piKComplex C).obj n := fun i => (hα i).choose
    have hcx : (piKComplex C).d n cx = 0 := funext fun i => (hα i).choose_spec.1
    refine ⟨(piKComplex C).mkH n cx hcx, ?_⟩
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx) = (piKComplex D).mkH n cz hcz'
    rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
    exact ⟨fun i => (hα i).choose_spec.2.choose,
      funext fun i => (piKComplex_dEq D (sub_add_cancel n 1) _ i).trans (hα i).choose_spec.2.choose_spec⟩

private lemma pullbackChainMap_eigen_isQuasiIso {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (hωj : ωX ≫ j = j ≫ ωY)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (ρInv : Fin U.m → Fin V.m)
    (hleft : ∀ i, ρInv (ρ i) = i) (hright : ∀ j, ρ (ρInv j) = j)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i)
    (μ : K)
    (hcomm : (pullbackChainMap hωXs V V id hωX).comp (pullbackChainMap hjs V U ρ hj) =
      (pullbackChainMap hjs V U ρ hj).comp (pullbackChainMap hωYs U U id hωY))
    (hloc_qis : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      let ω1_loc := secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))
      let ω2_loc := secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)
      let j_loc := secPullback hjs (opensInter_le_preimage V U j ρ hj α)
      ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
          (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
        (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
          (deRhamComplexMap j_loc) hchain μ).IsQuasiIso) :
    (eigenChainMap
      (ωC := pullbackChainMap hωYs U U id hωY)
      (ωD := pullbackChainMap hωXs V V id hωX)
      (pullbackChainMap hjs V U ρ hj) hcomm μ).IsQuasiIso := by
  have hωj_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)).comp
        (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) =
      (secPullback hjs (opensInter_le_preimage V U j ρ hj α)).comp
        (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) := fun q α => by
    ext x
    have h1 := congrArg (fun φ => φ x) (secPullback_comp hωXs hjs
      (opensInter_le_preimage V V ωX id hωX α) (opensInter_le_preimage V U j ρ hj α))
    have h2 := congrArg (fun φ => φ x) (secPullback_comp hjs hωYs
      (opensInter_le_preimage V U j ρ hj α) (opensInter_le_preimage U U ωY id hωY (ρ ∘ α)))
    rw [h1, h2]
    have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
        (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
        secPullback hsf hle_f x = secPullback hsg hle_g x := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr hωj _ _ _ _
  have hωj_chain : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (deRhamComplexMap (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α))).comp
        (deRhamComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α))) =
      (deRhamComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α))).comp
        (deRhamComplexMap (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α)))) := fun q α => by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap _ p).comp (deRhamMap _ p) = (deRhamMap _ p).comp (deRhamMap _ p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, hωj_loc q α]
  let B1 := eigenCechBicomplex hωYs U ρ hωY μ
  let B2 := eigenCechBicomplex hωXs V id hωX μ
  let Φ := eigenCechBicomplexMap hjs hωYs hωXs U V ρ hj hωY hωX hωj_loc μ
  have hrow_qis : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso := fun q => by
    let C1 := fun α : Fin (q + 1) → Fin V.m =>
      deRhamEigenKComplex (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ
    let C2 := fun α : Fin (q + 1) → Fin V.m =>
      deRhamEigenKComplex (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)) μ
    let φ_loc : ∀ α : Fin (q + 1) → Fin V.m, KChainMap (C1 α) (C2 α) := fun α =>
      deRhamEigenKComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) (hωj_loc q α) μ
    have hloc' : ∀ α, (φ_loc α).IsQuasiIso := fun α =>
      deRhamEigenKComplexMap_isQuasiIso _ (hωj_loc q α) μ (hωj_chain q α) (hloc_qis q α (hωj_chain q α))
    let rIso1 : KChainMap (KBicomplexMap.rowComplex B1 q) (piKComplex C1) :=
      { f := fun n => match n with
          | Int.ofNat p =>
            ({ toFun := fun c α => c α, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
              (KBicomplexMap.rowComplex B1 q).obj (Int.ofNat p) →ₗ[K] (piKComplex C1).obj (Int.ofNat p))
          | Int.negSucc _ => 0
        comm := fun n => by
          cases n with
          | ofNat p => exact LinearMap.ext fun _ => rfl
          | negSucc k =>
            cases k with
            | zero => exact LinearMap.ext fun _ => funext fun _ => rfl
            | succ k' =>
              change (piKComplex C1).d (Int.negSucc (k' + 1)) ∘ₗ (0 : _) =
                (0 : _) ∘ₗ (KBicomplexMap.rowComplex B1 q).d (Int.negSucc (k' + 1))
              simp }
    let rIso2 : KChainMap (piKComplex C2) (KBicomplexMap.rowComplex B2 q) :=
      { f := fun n => match n with
          | Int.ofNat p =>
            ({ toFun := fun c α => c α, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
              (piKComplex C2).obj (Int.ofNat p) →ₗ[K] (KBicomplexMap.rowComplex B2 q).obj (Int.ofNat p))
          | Int.negSucc _ => 0
        comm := fun n => match n with
          | Int.ofNat p => LinearMap.ext fun _ => rfl
          | Int.negSucc 0 => LinearMap.ext fun _ => funext fun _ => rfl
          | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
    have hr1 : rIso1.IsQuasiIso := kChainMap_isQuasiIso_of_bijective rIso1 fun n => by
      cases n with
      | negSucc _ =>
        exact ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
          fun z => ⟨PUnit.unit, funext fun α => show (_ : PUnit) = (z α : PUnit) from rfl⟩⟩
      | ofNat p => exact ⟨fun _ _ hxy => hxy, fun z => ⟨z, rfl⟩⟩
    have hr2 : rIso2.IsQuasiIso := kChainMap_isQuasiIso_of_bijective rIso2 fun n => by
      cases n with
      | negSucc _ =>
        exact ⟨fun x y _ => funext fun α => show (x α : PUnit) = (y α : PUnit) from rfl,
          fun z => ⟨fun _ => PUnit.unit, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
      | ofNat p => exact ⟨fun _ _ hxy => hxy, fun z => ⟨z, rfl⟩⟩
    have hrow_fact : Φ.rowMap q = (rIso2.comp (piKChainMap φ_loc)).comp rIso1 := by
      apply KChainMap.ext; intro n; cases n with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat p => exact LinearMap.ext fun _ => rfl
    rw [hrow_fact]
    exact (hr2.comp (piKChainMap_isQuasiIso φ_loc hloc')).comp hr1
  have htot_qis : Φ.totMap.IsQuasiIso := KBicomplexMap.totMap_isQuasiIso_of_row_isQuasiIso Φ hrow_qis
  let iso1 := eigenCechIsoLeft hωYs U ρ hωY μ
  let iso2 := eigenCechIsoRight hωXs V hωX μ
  have hiso1_qis : iso1.IsQuasiIso := kChainMap_isQuasiIso_of_bijective iso1 fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => Subtype.ext (show (x.1 : PUnit) = (y.1 : PUnit) from rfl),
        fun z => ⟨0, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
    | ofNat m' =>
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        apply Subtype.ext
        let x' : (cechDeRhamBicomplex sY U).totObj m' := x
        let y' : (cechDeRhamBicomplex sY U).totObj m' := y
        change x' = y'
        funext p q h β
        have haux : ∀ (β' : Fin (q + 1) → Fin U.m) (hβ : β' = β),
            x' p q h β' = y' p q h β' → x' p q h β = y' p q h β := by
          intro β' hβ; subst hβ; exact id
        exact haux (ρ ∘ (ρInv ∘ β)) (funext fun k => hright (β k))
          (congrArg Subtype.val (congrFun (congrFun (congrFun (congrFun hxy p) q) h) (ρInv ∘ β)))
      · intro c
        let c' : B1.totObj m' := c
        let c0 : (cechDeRhamBicomplex sY U).totObj m' := fun p q h β =>
          deRhamSecRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm))) p
            (c' p q h (ρInv ∘ β)).1
        have hc0 : (c0 : (cechDeRhamComplex sY U).obj (Int.ofNat m')) ∈
            eigenSubmodule (cechDeRhamComplex sY U) (pullbackChainMap hωYs U U id hωY) μ (Int.ofNat m') := by
          refine (mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') _).mpr ?_
          funext p q h β
          dsimp only [c0]
          let v : deRhamModule K (Sec sY (U.inter (ρ ∘ (ρInv ∘ β)))) p := (c' p q h (ρInv ∘ β)).1
          change deRhamMap (secPullback hωYs _) p (deRhamMap (secRes sY _) p v) =
            μ • deRhamMap (secRes sY _) p v
          have hcomm_res : (secPullback hωYs (opensInter_le_preimage U U ωY id hωY β)).comp
              (secRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm)))) =
              (secRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm)))).comp
                (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ (ρInv ∘ β)))) := by
            rw [secPullback_comp_secRes, secRes_comp_secPullback]
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomm_res, deRhamMap_comp, LinearMap.comp_apply]
          have hce := (mem_deRhamEigenSub_iff _ μ p v).mp (c' p q h (ρInv ∘ β)).2
          rw [hce, map_smul]
        refine ⟨⟨c0, hc0⟩, ?_⟩
        funext p q h α
        apply Subtype.ext
        dsimp only [iso1, eigenCechIsoLeft, c0]
        have hres_eq : ∀ (α₁ α₂ : Fin (q + 1) → Fin V.m) (hα : α₁ = α₂)
            (hle : U.inter (ρ ∘ α₂) ≤ U.inter (ρ ∘ α₁)),
            deRhamSecRes sY hle p (c' p q h α₁).1 = (c' p q h α₂).1 := by
          intro α₁ α₂ hα; subst hα; intro hle; exact LinearMap.congr_fun (deRhamSecRes_id sY _ p) _
        exact hres_eq (ρInv ∘ (ρ ∘ α)) α (funext fun k => hleft (α k)) _
  have hiso2_qis : iso2.IsQuasiIso := kChainMap_isQuasiIso_of_bijective iso2 fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun z => ⟨(PUnit.unit : PUnit), Subtype.ext (show (_ : PUnit) = (z.1 : PUnit) from rfl)⟩⟩
    | ofNat m' =>
      refine ⟨fun x y hxy => funext fun p => funext fun q => funext fun h => funext fun α =>
        Subtype.ext (congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val hxy) p) q) h) α),
        fun ⟨c, hc⟩ => ⟨fun p q h α => ⟨c p q h α, (mem_deRhamEigenSub_iff _ μ p _).mpr
          (congrFun (congrFun (congrFun (congrFun ((mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') c).mp hc) p) q) h) α)⟩,
          Subtype.ext rfl⟩⟩
  have hfact : eigenChainMap (ωC := pullbackChainMap hωYs U U id hωY) (ωD := pullbackChainMap hωXs V V id hωX)
      (pullbackChainMap hjs V U ρ hj) hcomm μ = (iso2.comp Φ.totMap).comp iso1 := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat m' => exact LinearMap.ext fun _ => Subtype.ext rfl
  rw [hfact]
  exact (hiso2_qis.comp htot_qis).comp hiso1_qis

private lemma eigenChainMap_isQuasiIso_congr {C D : KComplex.{u, u} K}
    {ωC₁ ωC₂ : KChainMap C C} {ωD₁ ωD₂ : KChainMap D D}
    {f₁ f₂ : KChainMap C D}
    (hωC : ωC₁ = ωC₂) (hωD : ωD₁ = ωD₂) (hf : f₁ = f₂)
    {h1 : ωD₁.comp f₁ = f₁.comp ωC₁} {h2 : ωD₂.comp f₂ = f₂.comp ωC₂} {μ : K}
    (hqis : (eigenChainMap (ωC := ωC₁) (ωD := ωD₁) f₁ h1 μ).IsQuasiIso) :
    (eigenChainMap (ωC := ωC₂) (ωD := ωD₂) f₂ h2 μ).IsQuasiIso := by
  subst hωC; subst hωD; subst hf; exact hqis

/-- **Core Local-to-Global Theorem:**
On the 16-open cover `W_16`, the restriction map `j^* : C•(W_16^T, Ω•)[ζ] → C•(W_16^{TH}, Ω•)[ζ]`
is a **QUASI-ISOMORPHISM** (from `affine_cyclic_pole_isQuasiIso` + `totMap_isQuasiIso_of_row_isQuasiIso`)! -/
theorem resOpenTHW16_eigen_isQuasiIso :
    (eigenChainMap (ωC := omegaW16ChainMap hS ζ hζ) (ωD := omegaW16THChainMap hS ζ hζ)
      (resOpenTHW16ChainMap hS) (resOpenTHW16_comm_omega hS ζ hζ) ζ).IsQuasiIso :=
  eigenChainMap_isQuasiIso_congr
    (show pullbackChainMap (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS)
        (smoothCover16T hS) id (smoothCover16T_le_omega_preimage hS ζ hζ) =
        omegaW16ChainMap hS ζ hζ from rfl)
    (show pullbackChainMap (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS)
        (smoothCover16TH hS) id (smoothCover16TH_le_omega_preimage hS ζ hζ) =
        omegaW16THChainMap hS ζ hζ from rfl)
    (show pullbackChainMap (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
        (smoothCover16TH hS) (smoothCover16T hS) id (fun _ => le_refl _) =
        resOpenTHW16ChainMap hS from rfl)
    (pullbackChainMap_eigen_isQuasiIso (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
      (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ)
      (omegaTH_comp_ι hS ζ hζ)
      (smoothCover16T hS) (smoothCover16TH hS) id id (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_refl _) (smoothCover16T_le_omega_preimage hS ζ hζ)
      (smoothCover16TH_le_omega_preimage hS ζ hζ) ζ (resOpenTHW16_comm_omega hS ζ hζ)
      (fun q α => resOpenTHW16_local_eigen_isQuasiIso hS ζ hζ q α))

/-- Named `Nonempty` cover witness for `CyclicThreefold`. -/
theorem tkHasFinAffineCover (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6) :
    Nonempty (FinAffineCover (CyclicThreefold K H hH)) :=
  ⟨tkStdCover K H hH⟩

/-- Named `Nonempty` cover witness for `openTH`. -/
theorem openTHHasFinAffineCover (hH : H.IsHomogeneous 6) :
    Nonempty (FinAffineCover (openTH hH).toScheme) :=
  ⟨FinAffineCover.ofAffine (openTH hH).toScheme⟩

/-- The `ζ`-eigenspace of `H^n_{dR}(T/K)` under `ω_T^*`. -/
abbrev H_dR_cyclic_zeta (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) :=
  LinearMap.ker
    (H_dR_pullback (omegaTK_comp_sT K H hH ζ hζ)
      (tkHasFinAffineCover K H hH) (tkHasFinAffineCover K H hH) n - ζ • LinearMap.id)

/-- Canonical `K`-algebra isomorphism `Sec (sT K H hH) (openTH hH) ≃ₐ[K] Sec (sTH hH) ⊤`. -/
def openTHSecTopEquiv (hH : H.IsHomogeneous 6) :
    Sec (sT K H hH) (openTH hH) ≃ₐ[K] Sec (sTH hH) ⊤ :=
  secEquivOfOpenImmersion (sT K H hH) (openTH hH) ⊤ (openTH hH) (by
    rw [← Scheme.Opens.ι_preimage_self (openTH hH), Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_idem])

private lemma algEquiv_deRhamComplexMap_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (deRhamComplexMap e.toAlgHom).IsQuasiIso :=
  kChainMap_isQuasiIso_of_bijective (deRhamComplexMap e.toAlgHom) fun n => by
    cases n with
    | negSucc _ =>
      exact ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun z => ⟨PUnit.unit, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
    | ofNat p =>
      refine ⟨fun x y hxy => ?_, fun y => ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩⟩
      · let x' : deRhamModule K A p := x
        let y' : deRhamModule K A p := y
        have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext a; exact e.symm_apply_apply a
        have hx : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p x') = x' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        have hy : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p y') = y' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        exact hx.symm.trans ((congrArg (deRhamMap e.symm.toAlgHom p) hxy).trans hy)
      · let y' : deRhamModule K B p := y
        have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by ext a; exact e.apply_symm_apply a
        change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p y') = y'
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]

/-- Canonical `K`-linear isomorphism `H^n(Ω•(openTH)) ≃ₗ[K] H^n_{dR}(openTH)` via `cechDeRhamAug`! -/
def openTH_H_dR_equiv (hS : SmoothSextic K H) (n : ℤ) :
    (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n ≃ₗ[K]
      H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n :=
  (((algEquiv_deRhamComplexMap_isQuasiIso (openTHSecTopEquiv hS.isHomog)).equiv n).trans
    ((cechDeRhamAug_isQuasiIso (sTH hS.isHomog) (smoothCover16TH hS)).equiv n)).trans
    (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog)
      (smoothCover16TH hS) n)

private lemma openImmersion_H_dR_equiv_natural {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (sU : U.toScheme ⟶ Spec (CommRingCat.of K)) (hsU : U.ι ≫ sX = sU)
    (hU : Nonempty (FinAffineCover U.toScheme))
    (W : FinAffineCover U.toScheme)
    (hleTop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (eTop : Sec sX U ≃ₐ[K] Sec sU ⊤)
    (heTop : ∀ x, eTop x = secPullback hsU hleTop x)
    {φ : X ⟶ X} {φU : U.toScheme ⟶ U.toScheme}
    (hφs : φ ≫ sX = sX) (hφUs : φU ≫ sU = sU) (hφU_ι : φU ≫ U.ι = U.ι ≫ φ)
    (hU_le : U ≤ φ ⁻¹ᵁ U) (n : ℤ)
    (equiv : (deRhamComplex K (Sec sX U)).H n ≃ₗ[K] H_dR sU hU n)
    (hequiv : equiv = (((algEquiv_deRhamComplexMap_isQuasiIso eTop).equiv n).trans
      ((cechDeRhamAug_isQuasiIso sU W).equiv n)).trans
      (H_dR_equiv sU hU W n))
    (φ_alg : Sec sX U →ₐ[K] Sec sX U)
    (hφ_alg : φ_alg = secPullback hφs hU_le)
    (x : (deRhamComplex K (Sec sX U)).H n) :
    equiv ((deRhamComplexMap φ_alg).mapH n x) =
      H_dR_pullback hφUs hU hU n (equiv x) := by
  subst hequiv
  subst hφ_alg
  rw [H_dR_pullback_eq_pullbackChainMap hφUs hU hU (FinAffineCover.ofAffine U.toScheme)
      (FinAffineCover.ofAffine U.toScheme) id (fun _ => le_refl _) n]
  have hU0 : ∀ z : (deRhamComplex K (Sec sX U)).H n,
      ((((algEquiv_deRhamComplexMap_isQuasiIso eTop).equiv n).trans
        ((cechDeRhamAug_isQuasiIso sU W).equiv n)).trans
        (H_dR_equiv sU hU W n)) z = H_dR_equiv sU hU (FinAffineCover.ofAffine U.toScheme) n
        ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).mapH n
          ((deRhamComplexMap eTop.toAlgHom).mapH n z)) := by
    intro z
    dsimp only [LinearEquiv.trans_apply]
    let ρ0 : Fin W.m → Fin (FinAffineCover.ofAffine U.toScheme).m :=
      fun _ => ⟨0, show 0 < (FinAffineCover.ofAffine U.toScheme).m from Nat.zero_lt_one⟩
    have hρ0 : ∀ i : Fin W.m, W.open_ i ≤ (FinAffineCover.ofAffine U.toScheme).open_ (ρ0 i) :=
      fun _ => le_top
    have href : (refinementMap sU (FinAffineCover.ofAffine U.toScheme) W ρ0 hρ0).comp
        (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)) =
        cechDeRhamAug sU W := by
      apply KChainMap.ext; intro m; cases m with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat k =>
        refine LinearMap.ext fun η => ?_
        funext p q h α
        cases q with
        | succ _ => exact map_zero (deRhamSecRes sU _ p)
        | zero =>
          have hp : p = k := by have := h.down; omega
          subst hp
          let η' : deRhamModule K (Sec sU ⊤) p := η
          let c0 : (cechDeRhamBicomplex sU (FinAffineCover.ofAffine U.toScheme)).totObj p :=
            (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).f (Int.ofNat p) η
          have href_ap := refinementMap_apply sU (FinAffineCover.ofAffine U.toScheme) W ρ0 hρ0 p p 0 h c0 α
          exact href_ap.trans (deRhamSecRes_comp_apply sU _ _ p η')
    have hrefH := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) href)
      ((deRhamComplexMap eTop.toAlgHom).mapH n z)
    rw [KChainMap.mapH_comp, refinementMap_mapH_eq_coverIso] at hrefH
    change H_dR_equiv sU hU W n ((cechDeRhamAug sU W).mapH n ((deRhamComplexMap eTop.toAlgHom).mapH n z)) = _
    rw [← hrefH]
    have hc := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sU hU (FinAffineCover.ofAffine U.toScheme) W n)
      ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).mapH n ((deRhamComplexMap eTop.toAlgHom).mapH n z))
    simpa [LinearEquiv.trans_apply] using hc
  rw [hU0, hU0]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  have heTop_alg : eTop.toAlgHom = secPullback hsU hleTop := AlgHom.ext heTop
  have hchain_eq :
      (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).comp
          ((deRhamComplexMap eTop.toAlgHom).comp (deRhamComplexMap (secPullback hφs hU_le))) =
        (pullbackChainMap hφUs (FinAffineCover.ofAffine U.toScheme) (FinAffineCover.ofAffine U.toScheme) id
          (fun _ => le_refl _)).comp
          ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).comp (deRhamComplexMap eTop.toAlgHom)) := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat k =>
      refine LinearMap.ext fun η => ?_
      funext p q h α
      cases q with
      | succ _ => exact (map_zero (deRhamMap (secPullback hφUs _) p)).symm
      | zero =>
        have hp : p = k := by have := h.down; omega
        subst hp
        let η' : deRhamModule K (Sec sX U) p := η
        change deRhamMap (secRes sU _) p (deRhamMap eTop.toAlgHom p (deRhamMap (secPullback hφs hU_le) p η')) =
          deRhamMap (secPullback hφUs _) p (deRhamMap (secRes sU _) p (deRhamMap eTop.toAlgHom p η'))
        simp only [← LinearMap.comp_apply, ← deRhamMap_comp, heTop_alg]
        congr 1
        have hL1 : (secRes sU (le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤)).comp
              ((secPullback hsU hleTop).comp (secPullback hφs hU_le)) =
            secPullback (f := U.ι ≫ φ) (by rw [Category.assoc, hφs, hsU])
              (le_top.trans (hleTop.trans (Scheme.Hom.preimage_mono U.ι hU_le))) := by
          rw [← AlgHom.comp_assoc, secRes_comp_secPullback, secPullback_comp]
        have hR1 : (secPullback hφUs (opensInter_le_preimage (FinAffineCover.ofAffine U.toScheme)
              (FinAffineCover.ofAffine U.toScheme) φU id (fun _ => le_refl _) α)).comp
              ((secRes sU (le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤)).comp
                (secPullback hsU hleTop)) =
            secPullback (f := φU ≫ U.ι) (by rw [Category.assoc, hsU, hφUs])
              ((opensInter_le_preimage (FinAffineCover.ofAffine U.toScheme)
                (FinAffineCover.ofAffine U.toScheme) φU id (fun _ => le_refl _) α).trans
                (Scheme.Hom.preimage_mono φU (le_top.trans hleTop))) := by
          rw [secRes_comp_secPullback, secPullback_comp]
        have hcongr : ∀ {f1 f2 : U.toScheme ⟶ X} (hfg : f1 = f2)
            (hsf : f1 ≫ sX = sU) (hsg : f2 ≫ sX = sU)
            (hle1 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f1 ⁻¹ᵁ U)
            (hle2 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f2 ⁻¹ᵁ U),
            secPullback hsf hle1 = secPullback hsg hle2 := by
          intro f1 f2 hfg; subst hfg; intro _ _ _ _; rfl
        exact congrArg (fun ψ => deRhamMap ψ p) (hL1.trans ((hcongr hφU_ι.symm _ _ _ _).trans hR1.symm))
  have hmap := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) hchain_eq) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using hmap

private lemma openTHSecTopEquiv_apply (hH : H.IsHomogeneous 6)
    (y : Sec (sT K H hH) (openTH hH)) :
    openTHSecTopEquiv hH y =
      secPullback (sX := sTH hH) (f := (openTH hH).ι) rfl (by rw [Scheme.Opens.ι_preimage_self]) y :=
  rfl

lemma openTH_H_dR_equiv_omega (n : ℤ)
    (x : (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n) :
    openTH_H_dR_equiv hS n ((deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).mapH n x) =
      H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
        (openTHHasFinAffineCover hS.isHomog)
        (openTHHasFinAffineCover hS.isHomog) n (openTH_H_dR_equiv hS n x) :=
  openImmersion_H_dR_equiv_natural (openTH hS.isHomog) (sTH hS.isHomog) rfl
    (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS)
    (by rw [Scheme.Opens.ι_preimage_self])
    (openTHSecTopEquiv hS.isHomog) (openTHSecTopEquiv_apply hS.isHomog)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ) (omegaTH_comp_ι hS ζ hζ) _ n
    (openTH_H_dR_equiv hS n) rfl (omegaOpenTHAlg hS ζ hζ) rfl x

lemma openTH_H_dR_equiv_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n) :
    openTH_H_dR_equiv hS n ((deRhamComplexMap (sigmaOpenTHAlg hS hσH)).mapH n x) =
      H_dR_pullback (sigmaTH_comp_sTH hS hσH)
        (openTHHasFinAffineCover hS.isHomog)
        (openTHHasFinAffineCover hS.isHomog) n (openTH_H_dR_equiv hS n x) :=
  openImmersion_H_dR_equiv_natural (openTH hS.isHomog) (sTH hS.isHomog) rfl
    (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS)
    (by rw [Scheme.Opens.ι_preimage_self])
    (openTHSecTopEquiv hS.isHomog) (openTHSecTopEquiv_apply hS.isHomog)
    (sigmaTK_comp_sT K H hS.isHomog hσH) (sigmaTH_comp_sTH hS hσH) (sigmaTH_comp_ι hS hσH) _ n
    (openTH_H_dR_equiv hS n) rfl (sigmaOpenTHAlg hS hσH) rfl x

private lemma openTH_le_omega_preimage :
    openTH hS.isHomog ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ openTH hS.isHomog := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

private lemma secPullback_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (hω3 : ω ≫ ω ≫ ω = 𝟙 X)
    (U : X.Opens) (hU : U ≤ ω ⁻¹ᵁ U) :
    (secPullback hωs hU).comp ((secPullback hωs hU).comp (secPullback hωs hU)) = AlgHom.id K (Sec sX U) := by
  have hU2 : U ≤ (ω ≫ ω) ⁻¹ᵁ U := fun _ hx => hU (hU hx)
  have hω2s : (ω ≫ ω) ≫ sX = sX := by rw [Category.assoc, hωs, hωs]
  have h1 := secPullback_comp hωs hωs hU hU
  have h2 := secPullback_comp hωs hω2s hU hU2
  have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX)
      (hle_f : U ≤ f ⁻¹ᵁ U) (hle_g : U ≤ g ⁻¹ᵁ U),
      secPullback hsf hle_f = secPullback hsg hle_g := by
    intro f g hfg; subst hfg; intro _ _ _ _; rfl
  rw [h1, h2, hcongr hω3 _ (Category.id_comp _) _ (le_refl _)]
  exact secPullback_id U (le_refl _)

private lemma omegaOpenTHChain_pow_three :
    (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).comp
      ((deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).comp (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))) =
      KChainMap.id _ := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap _ p).comp ((deRhamMap _ p).comp (deRhamMap _ p)) = LinearMap.id
    rw [← deRhamMap_comp, ← deRhamMap_comp]
    have h3 : (omegaOpenTHAlg hS ζ hζ).comp ((omegaOpenTHAlg hS ζ hζ).comp (omegaOpenTHAlg hS ζ hζ)) =
        AlgHom.id K _ :=
      secPullback_pow_three_eq_id (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (omegaTK_pow_three K H hS.isHomog ζ hζ) (openTH hS.isHomog)
        (openTH_le_omega_preimage hS ζ hζ)
    rw [h3, deRhamMap_id]

private def kerEquivOfConj {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (f : V →ₗ[K] V) (g : W →ₗ[K] W) (μ : K)
    (hconj : ∀ v, e (f v) = g (e v)) :
    LinearMap.ker (f - μ • LinearMap.id) ≃ₗ[K] LinearMap.ker (g - μ • LinearMap.id) :=
  LinearEquiv.ofLinearMap
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
            ← hconj v]
        have hv' : f v = μ • v := by
          simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] using hv
        rw [hv', map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        apply e.injective
        have hw' : g w = μ • w := by
          simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] using hw
        rw [hconj, map_smul, e.apply_symm_apply, hw']⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w))
    (LinearMap.ext fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v))

private def kComplex_eigen_equiv
    {V₁ V₂ : Type u} [AddCommGroup V₁] [AddCommGroup V₂] [Module K V₁] [Module K V₂]
    {C₁ C₂ C₃ : KComplex.{u, u} K}
    (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂)
    (ω₁ : KChainMap C₁ C₁) (ω₂ : KChainMap C₂ C₂) (ω₃ : KChainMap C₃ C₃)
    (jC : KChainMap C₁ C₂)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ)
    (e₁ : C₁.H n ≃ₗ[K] V₁) (e₂ : C₂.H n ≃ₗ[K] V₂) (eOpen : C₃.H n ≃ₗ[K] V₂)
    (hf₁ : ∀ v, e₁.symm (f₁ v) = ω₁.mapH n (e₁.symm v))
    (hf₂ : ∀ y, e₂ (ω₂.mapH n y) = f₂ (e₂ y))
    (heOpen_ω : ∀ z, eOpen (ω₃.mapH n z) = f₂ (eOpen z))
    (hω₁ : ω₁.comp (ω₁.comp ω₁) = KChainMap.id C₁)
    (hω₂ : ω₂.comp (ω₂.comp ω₂) = KChainMap.id C₂)
    (hω₃ : ω₃.comp (ω₃.comp ω₃) = KChainMap.id C₃)
    (hcomm : ω₂.comp jC = jC.comp ω₁)
    (hqis : (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).IsQuasiIso) :
    LinearMap.ker (f₁ - μ • LinearMap.id) ≃ₗ[K] (eigenComplex C₃ ω₃ μ).H n :=
  let eq1 := kerEquivOfConj e₁.symm f₁ (ω₁.mapH n) μ hf₁
  let eq2 := (eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).symm
  let eq3 := hqis.equiv n
  let eq4 := eigenComplex_H_equiv_ker ω₂ hω₂ μ hμ3 n
  let eq5 := kerEquivOfConj (e₂.trans eOpen.symm) (ω₂.mapH n) (ω₃.mapH n) μ (fun y => by
    apply eOpen.injective
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, heOpen_ω,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hf₂])
  let eq6 := (eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).symm
  ((((eq1.trans eq2).trans eq3).trans eq4).trans eq5).trans eq6

private lemma kComplex_eigen_equiv_comp
    {V₁ V₂ : Type u} [AddCommGroup V₁] [AddCommGroup V₂] [Module K V₁] [Module K V₂]
    {C₁ C₂ C₃ : KComplex.{u, u} K}
    (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (g : V₁ →ₗ[K] V₂)
    (ω₁ : KChainMap C₁ C₁) (ω₂ : KChainMap C₂ C₂) (ω₃ : KChainMap C₃ C₃)
    (jC : KChainMap C₁ C₂)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ)
    (e₁ : C₁.H n ≃ₗ[K] V₁) (e₂ : C₂.H n ≃ₗ[K] V₂) (eOpen : C₃.H n ≃ₗ[K] V₂)
    (hf₁ : ∀ v, e₁.symm (f₁ v) = ω₁.mapH n (e₁.symm v))
    (hf₂ : ∀ y, e₂ (ω₂.mapH n y) = f₂ (e₂ y))
    (heOpen_ω : ∀ z, eOpen (ω₃.mapH n z) = f₂ (eOpen z))
    (hg : ∀ v, g v = e₂ (jC.mapH n (e₁.symm v)))
    (hω₁ : ω₁.comp (ω₁.comp ω₁) = KChainMap.id C₁)
    (hω₂ : ω₂.comp (ω₂.comp ω₂) = KChainMap.id C₂)
    (hω₃ : ω₃.comp (ω₃.comp ω₃) = KChainMap.id C₃)
    (hcomm : ω₂.comp jC = jC.comp ω₁)
    (hqis : (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).IsQuasiIso)
    (x : LinearMap.ker (f₁ - μ • LinearMap.id)) :
    eOpen ((eigenIncl C₃ ω₃ μ).mapH n
      (kComplex_eigen_equiv f₁ f₂ ω₁ ω₂ ω₃ jC μ hμ3 n e₁ e₂ eOpen hf₁ hf₂ heOpen_ω
        hω₁ hω₂ hω₃ hcomm hqis x)) = g x.1 := by
  rw [hg x.1]
  simp only [kComplex_eigen_equiv, LinearEquiv.trans_apply]
  have h6 : ∀ y : LinearMap.ker (ω₃.mapH n - μ • LinearMap.id),
      (eigenIncl C₃ ω₃ μ).mapH n ((eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).symm y) = y.1 := fun y =>
    congrArg Subtype.val ((eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).apply_symm_apply y)
  rw [h6]
  change eOpen (eOpen.symm (e₂ _)) = e₂ (jC.mapH n (e₁.symm x.1))
  rw [LinearEquiv.apply_symm_apply]
  congr 1
  have hincl_comm : ∀ z : (eigenComplex C₁ ω₁ μ).H n,
      (eigenIncl C₂ ω₂ μ).mapH n ((eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).mapH n z) =
        jC.mapH n ((eigenIncl C₁ ω₁ μ).mapH n z) := fun z => by
    have h1 := LinearMap.congr_fun (KChainMap.mapH_comp (eigenIncl C₂ ω₂ μ)
      (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ) n) z
    have h2 := LinearMap.congr_fun (KChainMap.mapH_comp jC (eigenIncl C₁ ω₁ μ) n) z
    exact h1.symm.trans h2
  change (eigenIncl C₂ ω₂ μ).mapH n ((eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).mapH n
      ((eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).symm ⟨e₁.symm x.1, _⟩)) = _
  rw [hincl_comm]
  congr 1
  exact congrArg Subtype.val ((eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).apply_symm_apply _)

private lemma H_dR_pullback_conj_symm {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (U : FinAffineCover X)
    (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i)
    (φ : KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX U))
    (hφ : φ = pullbackChainMap hωs U U id hU) (n : ℤ) (v : H_dR sX hX n) :
    (H_dR_equiv sX hX U n).symm (H_dR_pullback hωs hX hX n v) =
      φ.mapH n ((H_dR_equiv sX hX U n).symm v) := by
  subst hφ
  have hω := H_dR_pullback_eq_pullbackChainMap hωs hX hX U U id hU n
  have h := congrArg (H_dR_equiv sX hX U n).symm (LinearMap.congr_fun hω v)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h

private lemma H_dR_pullback_conj_fwd {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (U : FinAffineCover X)
    (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i)
    (φ : KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX U))
    (hφ : φ = pullbackChainMap hωs U U id hU) (n : ℤ)
    (y : (cechDeRhamComplex sX U).H n) :
    H_dR_equiv sX hX U n (φ.mapH n y) =
      H_dR_pullback hωs hX hX n (H_dR_equiv sX hX U n y) := by
  subst hφ
  have hω := H_dR_pullback_eq_pullbackChainMap hωs hX hX U U id hU n
  have h := (LinearMap.congr_fun hω (H_dR_equiv sX hX U n y)).symm
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h

private lemma H_dR_pullback_eq_chain {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    {j : X ⟶ Y} (hjs : j ≫ sY = sX)
    (U : FinAffineCover Y) (V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (φ : KChainMap (cechDeRhamComplex sY U) (cechDeRhamComplex sX V))
    (hφ : φ = pullbackChainMap hjs V U ρ hj) (n : ℤ) (v : H_dR sY hY n) :
    H_dR_pullback hjs hX hY n v =
      H_dR_equiv sX hX V n (φ.mapH n ((H_dR_equiv sY hY U n).symm v)) := by
  subst hφ
  exact LinearMap.congr_fun (H_dR_pullback_eq_pullbackChainMap hjs hX hY V U ρ hj n) v

private lemma omegaTK_pullback_conj_w16 (n : ℤ)
    (v : H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n) :
    (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm
      (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n v) =
    (omegaW16ChainMap hS ζ hζ).mapH n
      ((H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm v) :=
  H_dR_pullback_conj_symm (tkHasFinAffineCover K H hS.isHomog)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS)
    (smoothCover16T_le_omega_preimage hS ζ hζ) (omegaW16ChainMap hS ζ hζ) rfl n v

private lemma omegaTH_pullback_conj_w16 (n : ℤ)
    (y : (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)).H n) :
    H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n
      ((omegaW16THChainMap hS ζ hζ).mapH n y) =
    H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
      (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n
      (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n y) :=
  H_dR_pullback_conj_fwd (openTHHasFinAffineCover hS.isHomog)
    (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS)
    (smoothCover16TH_le_omega_preimage hS ζ hζ) (omegaW16THChainMap hS ζ hζ) rfl n y

private lemma openTH_pullback_eq_w16 (n : ℤ)
    (v : H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n) :
    H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
      (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n v =
    H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n
      ((resOpenTHW16ChainMap hS).mapH n
        ((H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm v)) :=
  H_dR_pullback_eq_chain (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog)
    (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
    (smoothCover16T hS) (smoothCover16TH hS) id (fun _ => le_refl _)
    (resOpenTHW16ChainMap hS) rfl n v

private lemma mem_H_dR_eigen_of_comm {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω σ : X ⟶ X} (hωs : ω ≫ sX = sX) (hσs : σ ≫ sX = sX)
    (hcomm_hom : ω ≫ σ = σ ≫ ω) (μ : K) (n : ℤ)
    {v : H_dR sX hX n} (hv : v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id)) :
    H_dR_pullback hσs hX hX n v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hv' : H_dR_pullback hωs hX hX n v = μ • v := by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] using hv
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hωs hσs hX hX hX n) v
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp hσs hωs hX hX hX n) v
  have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX),
      H_dR_pullback hsf hX hX n v = H_dR_pullback hsg hX hX n v := by
    intro f g hfg; subst hfg; intro _ _; rfl
  have hcomm := h1.symm.trans ((hcongr hcomm_hom _ _).trans h2)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hv', map_smul]

private lemma H_dR_pullback_comm_sq {X Y Z W : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
    {f1 : X ⟶ Y} {g1 : Y ⟶ W} {f2 : X ⟶ Z} {g2 : Z ⟶ W}
    (hf1 : f1 ≫ sY = sX) (hg1 : g1 ≫ sW = sY) (hf2 : f2 ≫ sZ = sX) (hg2 : g2 ≫ sW = sZ)
    (hsq : f1 ≫ g1 = f2 ≫ g2)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W))
    (n : ℤ) (v : H_dR sW hW n) :
    H_dR_pullback hf1 hX hY n (H_dR_pullback hg1 hY hW n v) =
      H_dR_pullback hf2 hX hZ n (H_dR_pullback hg2 hZ hW n v) := by
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hf1 hg1 hX hY hW n) v
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp hf2 hg2 hX hZ hW n) v
  have hcongr : ∀ {a b : X ⟶ W} (hab : a = b) (hsa : a ≫ sW = sX) (hsb : b ≫ sW = sX),
      H_dR_pullback hsa hX hW n v = H_dR_pullback hsb hX hW n v := by
    intro a b hab; subst hab; intro _ _; rfl
  have h := h1.symm.trans ((hcongr hsq _ _).trans h2)
  simpa only [LinearMap.comp_apply] using h

private structure IsOpenRestrictionEquiv (n : ℤ)
    (e : H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K]
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).H n) : Prop where
  comp_eq : ∀ x : H_dR_cyclic_zeta hS.isHomog ζ hζ n, openTH_H_dR_equiv hS n
    ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n (e x)) =
    H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
      (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

private theorem exists_H_dR_cyclic_zeta_equiv_open (n : ℤ) :
    ∃ e, IsOpenRestrictionEquiv hS ζ hζ n e :=
  ⟨@kComplex_eigen_equiv K _ _
      (H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
      (H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
      (H_dR.addCommGroup _ _ n) (H_dR.addCommGroup _ _ n)
      (H_dR.module _ _ n) (H_dR.module _ _ n)
      (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
      (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
      (H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
        (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
      (omegaW16ChainMap hS ζ hζ) (omegaW16THChainMap hS ζ hζ)
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (resOpenTHW16ChainMap hS)
      ζ (zeta_cube hζ) n
      (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n)
      (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n)
      (openTH_H_dR_equiv hS n)
      (omegaTK_pullback_conj_w16 hS ζ hζ n) (omegaTH_pullback_conj_w16 hS ζ hζ n)
      (openTH_H_dR_equiv_omega hS ζ hζ n)
      (omegaW16ChainMap_pow_three hS ζ hζ) (omegaW16THChainMap_pow_three hS ζ hζ)
      (omegaOpenTHChain_pow_three hS ζ hζ) (resOpenTHW16_comm_omega hS ζ hζ)
      (resOpenTHW16_eigen_isQuasiIso hS ζ hζ),
    ⟨fun x =>
      @kComplex_eigen_equiv_comp K _ _
        (H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
        (H_dR.addCommGroup _ _ n) (H_dR.addCommGroup _ _ n)
        (H_dR.module _ _ n) (H_dR.module _ _ n)
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
        (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
        (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
          (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
          (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
        (H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
          (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (omegaW16ChainMap hS ζ hζ) (omegaW16THChainMap hS ζ hζ)
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (resOpenTHW16ChainMap hS)
        ζ (zeta_cube hζ) n
        (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n)
        (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n)
        (openTH_H_dR_equiv hS n)
        (omegaTK_pullback_conj_w16 hS ζ hζ n) (omegaTH_pullback_conj_w16 hS ζ hζ n)
        (openTH_H_dR_equiv_omega hS ζ hζ n) (openTH_pullback_eq_w16 hS n)
        (omegaW16ChainMap_pow_three hS ζ hζ) (omegaW16THChainMap_pow_three hS ζ hζ)
        (omegaOpenTHChain_pow_three hS ζ hζ) (resOpenTHW16_comm_omega hS ζ hζ)
        (resOpenTHW16_eigen_isQuasiIso hS ζ hζ) x⟩⟩

/-- **MAIN GLOBAL QUASI-ISOMORPHISM (`H^n_{dR}(T/K)[ζ] ≃ₗ[K] H^n(Ω•(π⁻¹ U_H)[ζ])`):**
Pullback along the open immersion `j : π⁻¹ U_H ↪ T` restricts to a `K`-linear isomorphism
between the `ζ`-eigenspace of `H^n_{dR}(T/K)` and `H^n(Ω•(π⁻¹ U_H)[ζ])`! -/
def H_dR_cyclic_zeta_equiv_open (n : ℤ) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K]
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).H n :=
  Classical.choose (exists_H_dR_cyclic_zeta_equiv_open hS ζ hζ n)

/-- Explicit formula: `H_dR_cyclic_zeta_equiv_open` is literally induced by `H_dR_pullback (openTH.ι)`! -/
theorem openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open (n : ℤ)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    openTH_H_dR_equiv hS n
        ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
          (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)) =
      H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
        (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1 :=
  (Classical.choose_spec (exists_H_dR_cyclic_zeta_equiv_open hS ζ hζ n)).comp_eq x

/-- **`σ`-Equivariance of `H_dR_cyclic_zeta_equiv_open`** (3-line corollary of `H_dR_pullback_comp`!):
when `σ(H) = H`, `H_dR_cyclic_zeta_equiv_open` intertwines `σ_T^*` on `H^n_{dR}(T/K)[ζ]` with
`σ_{openTH}^*` on `H^n(Ω•(π⁻¹ U_H)[ζ])`! -/
theorem H_dR_cyclic_zeta_equiv_open_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    let σT := H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n
    let hσx : σT x.1 ∈ H_dR_cyclic_zeta hS.isHomog ζ hζ n :=
      mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
        (omegaTK_comp_sT K H hS.isHomog ζ hζ) (sigmaTK_comp_sT K H hS.isHomog hσH)
        (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH) ζ n x.2
    (eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
        (H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩) =
      (deRhamComplexMap (sigmaOpenTHAlg hS hσH)).mapH n
        ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
          (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)) := by
  intro σT hσx
  apply (openTH_H_dR_equiv hS n).injective
  rw [openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩,
      openTH_H_dR_equiv_sigma hS hσH n,
      openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n x]
  exact H_dR_pullback_comm_sq (sX := sTH hS.isHomog) (sY := sT K H hS.isHomog)
    (sZ := sTH hS.isHomog) (sW := sT K H hS.isHomog)
    rfl (sigmaTK_comp_sT K H hS.isHomog hσH) (sigmaTH_comp_sTH hS hσH) rfl
    (sigmaTH_comp_ι hS hσH).symm
    (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog)
    (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

end GlobalQuasiIso

end GlobalTheorems

end GlobalCyclicHomotopy

end FptCyclicHomotopy
