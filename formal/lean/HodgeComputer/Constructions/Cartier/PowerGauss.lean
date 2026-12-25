import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Two rings of regular fractions

We use denominators nonzero at a point in characteristic seven, and also
denominators whose reduction is a nonzero polynomial. In the second ring
every fraction becomes integral after multiplying by a power of seven.
Divisibility in the second ring forces vanishing at the point for elements
regular there, by cross multiplication before evaluating at the point.
-/

namespace Power.Place
noncomputable section

section Regular
variable {P L S : Type*} [CommRing P] [Field L] [CommRing S] [IsDomain S]
    (f : P →+* L) (v : P →+* S)

def ringAt : Subring L where
  carrier := {x | ∃ a b : P, v b ≠ 0 ∧ x * f b = f a}
  one_mem' := ⟨1, 1, by simp⟩
  zero_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by rw [neg_mul, hx, map_neg]⟩

theorem regular (a : P) : f a ∈ ringAt f v := ⟨a, 1, by simp⟩

def into : P →+* ringAt f v :=
  f.codRestrict (ringAt f v) (regular f v)

@[simp] theorem into_val (a : P) : (into f v a).val = f a := rfl

variable {f v}

omit [IsDomain S] in
theorem d_ne (hf : Function.Injective f) {b : P} (hb : v b ≠ 0) : f b ≠ 0 :=
  fun h => hb (by rw [(map_eq_zero_iff f hf).mp h, map_zero])

theorem reg_inv (hf : Function.Injective f) {b : P} (hb : v b ≠ 0) :
    (f b)⁻¹ ∈ ringAt f v :=
  ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (d_ne hf hb)]⟩

theorem compare (hf : Function.Injective f) {a b c d : P} {x : L}
    (h : x * f b = f a) (h' : x * f d = f c) : a * d = c * b := by
  apply hf
  rw [map_mul, map_mul, ← h, ← h', mul_right_comm]

variable {K : Type*} [Field K] (v' : P →+* K)

private theorem exists_val (hf : Function.Injective f) (x : ringAt f v') :
    ∃ u : K, ∀ a b, v' b ≠ 0 → x.val * f b = f a → u * v' b = v' a := by
  obtain ⟨a, b, hb, hx⟩ := x.property
  refine ⟨v' a / v' b, fun c d _ he => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hb, ← map_mul, ← map_mul, compare hf hx he]

def residue (hf : Function.Injective f) : ringAt f v' →+* K where
  toFun x := (exists_val v' hf x).choose
  map_one' := by
    simpa using (exists_val v' hf 1).choose_spec 1 1 (by simp) (by simp)
  map_zero' := by
    simpa using (exists_val v' hf 0).choose_spec 0 1 (by simp) (by simp)
  map_add' x y := by
    obtain ⟨a,b,hb,hx⟩ := x.property
    obtain ⟨c,d,hd,hy⟩ := y.property
    have hn : v' (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
    apply mul_right_cancel₀ hn
    rw [(exists_val v' hf (x + y)).choose_spec (a * d + c * b) _ hn (by
      rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
      ring), map_add, map_mul, map_mul, map_mul,
      ← (exists_val v' hf x).choose_spec a b hb hx, ← (exists_val v' hf y).choose_spec c d hd hy]
    ring
  map_mul' x y := by
    obtain ⟨a,b,hb,hx⟩ := x.property
    obtain ⟨c,d,hd,hy⟩ := y.property
    have hn : v' (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
    apply mul_right_cancel₀ hn
    rw [(exists_val v' hf (x * y)).choose_spec (a * c) _ hn (by
      rw [Subring.coe_mul, map_mul, map_mul, ← hx, ← hy]
      ring), map_mul, map_mul,
      ← (exists_val v' hf x).choose_spec a b hb hx, ← (exists_val v' hf y).choose_spec c d hd hy]
    ring

variable {v'}

theorem residue_spec (hf : Function.Injective f) (x : ringAt f v') (a b : P) (hb : v' b ≠ 0)
    (hx : x.val * f b = f a) : residue v' hf x * v' b = v' a :=
  (exists_val v' hf x).choose_spec a b hb hx

@[simp] theorem residue_into (hf : Function.Injective f) (a : P) :
    residue v' hf (into f v' a) = v' a := by
  simpa using residue_spec hf (into f v' a) a 1 (by simp) (by simp)

theorem unit_of_residue (hf : Function.Injective f) {x : ringAt f v'}
    (hx : residue v' hf x ≠ 0) : IsUnit x := by
  obtain ⟨a,b,hb,h⟩ := x.property
  have ha : v' a ≠ 0 := by rw [← residue_spec hf x _ _ hb h]; exact mul_ne_zero hx hb
  refine isUnit_iff_exists_inv.mpr ⟨(⟨f b * (f a)⁻¹,
    (ringAt f v').mul_mem (regular f v' b) (reg_inv hf ha)⟩ : ringAt f v'), ?_⟩
  apply Subtype.ext
  change x.val * (f b * (f a)⁻¹) = 1
  rw [← mul_assoc, h, mul_inv_cancel₀ (d_ne hf ha)]

theorem larger (p : S →+* K) : ringAt f (p.comp v) ≤ ringAt f v := by
  rintro x ⟨a,b,hb,h⟩
  exact ⟨a,b, fun ht => hb (by simp [ht]),h⟩

theorem vanish (hf : Function.Injective f) (p : S →+* K) [CharP S 7]
    (u : ringAt f (p.comp v)) (z : L) (hz : z ∈ ringAt f v) (hu : u.val = 7 * z) :
    residue (p.comp v) hf u = 0 := by
  obtain ⟨a,b,hb,h⟩ := u.property
  obtain ⟨c,d,hd,hz⟩ := hz
  have h' : u.val * f d = f (7 * c) := by rw [hu, mul_assoc, hz, map_mul, map_ofNat]
  have ha := congrArg v (compare hf h h')
  rw [map_mul, map_mul, map_mul, map_ofNat, show (7 : S) = 0 from CharP.cast_eq_zero S 7,
    zero_mul, zero_mul] at ha
  have hn := (mul_eq_zero.mp ha).resolve_right hd
  apply (mul_eq_zero.mp _).resolve_right hb
  rw [residue_spec hf u _ _ hb h, RingHom.comp_apply, hn, map_zero]

end Regular

section Polynomial
open MvPolynomial
open scoped nonZeroDivisors

variable {σ : Type*}
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def reduce (σ : Type*) : MvPolynomial σ ℤ →+* MvPolynomial σ (ZMod 7) :=
  MvPolynomial.map (Int.castRingHom (ZMod 7))

def point (σ : Type*) : MvPolynomial σ ℤ →+* ZMod 7 :=
  (eval (fun _ => 0)).comp (reduce σ)

theorem extract {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q, reduce σ q ≠ 0 ∧ p = 7 ^ n * q := by
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hp
  have h : FiniteMultiplicity (C (7 : ℤ)) p := by
    obtain ⟨n,hn⟩ := (Nat.finiteMultiplicity_iff
      (a := 7) (b := (p.coeff i).natAbs)).mpr ⟨by decide, Int.natAbs_pos.mpr hi⟩
    refine ⟨n, fun he => hn ?_⟩
    rw [← map_pow, C_dvd_iff_dvd_coeff] at he
    simpa only [Int.natAbs_pow, show (7 : ℤ).natAbs = 7 from rfl] using Int.natAbs_dvd_natAbs.mpr (he i)
  obtain ⟨q,hq,hq'⟩ := h.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity (C 7) p,q,?_,?_⟩
  · exact mt (C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod 7)) 7
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a 7) q).mpr hq'
  · simpa only [map_ofNat] using hq

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (σ : Type*) (L : Type*) [Field L]
  [Algebra (MvPolynomial σ ℚ) L] [IsFractionRing (MvPolynomial σ ℚ) L]

def fromInt : MvPolynomial σ ℤ →+* L :=
  (algebraMap (MvPolynomial σ ℚ) L).comp
    (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ))

theorem fromInt_injective : Function.Injective (fromInt σ L) := by
  exact (IsFractionRing.injective (MvPolynomial σ ℚ) L).comp
    (MvPolynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ))

theorem represent (x : L) :
    ∃ a b, b ≠ 0 ∧ x * fromInt σ L b = fromInt σ L a := by
  let M := (nonZeroDivisors ℤ).map (C (σ := σ))
  let ι := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  let j := algebraMap (MvPolynomial σ ℚ) L
  obtain ⟨⟨p,q⟩,hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial σ ℚ)) x
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M p
  obtain ⟨⟨c,d⟩,hcd⟩ := IsLocalization.surj M q.val
  change x * j q.val = j p at hpq
  change p * ι b.val = ι a at hab
  change q.val * ι d.val = ι c at hcd
  have hq : q.val ≠ 0 := nonZeroDivisors.ne_zero q.property
  have nb : ι b.val ≠ 0 := (IsLocalization.map_units (MvPolynomial σ ℚ) b).ne_zero
  have nd : ι d.val ≠ 0 := (IsLocalization.map_units (MvPolynomial σ ℚ) d).ne_zero
  refine ⟨a * d.val,c * b.val, ?_, ?_⟩
  · intro he
    have he' := congrArg ι he
    rw [map_zero, map_mul, ← hcd] at he'
    exact mul_ne_zero (mul_ne_zero hq nd) nb he'
  · change x * j (ι (c * b.val)) = j (ι (a * d.val))
    rw [map_mul ι, map_mul ι, ← hab, ← hcd, map_mul, map_mul, map_mul, map_mul, ← hpq]
    ring

theorem bounded (x : L) :
    ∃ n : ℕ, (7 : L)^n * x ∈ ringAt (fromInt σ L) (reduce σ) := by
  obtain ⟨a,b,hb,h⟩ := represent σ L x
  obtain ⟨n,q,hq,hbq⟩ := extract hb
  refine ⟨n, a, q, hq, ?_⟩
  rw [hbq, map_mul, map_pow, map_ofNat] at h
  rw [← h]
  ring

end Polynomial
end
end Power.Place
