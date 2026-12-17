import Proposal.Absorb

/-!
# Bihomogeneous representatives on the Weierstrass chart

`Rep φ x d e p a` records a polynomial of bidegree (d,e) and parity p
whose value is x₀^d a. The two coordinates fixed by dehomogenization
allow both degrees to be raised independently.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Weierstrass

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {φ : k →+* K} {x : Fin 5 → K}

def Rep (φ : k →+* K) (x : Fin 5 → K) (d e : ℕ) (p : ZMod 2) (a : K) : Prop :=
  ∃ f : P k, IsWeightedHomogeneous diff f (d - (e : ℤ)) ∧ Degree d f ∧
    IsWeightedHomogeneous parity f p ∧ value φ x f = x 0 ^ d * a

namespace Rep

variable {d e r t : ℕ} {p q : ZMod 2} {a b : K}

theorem congr (ha : Rep φ x d e p a) (h : a = b) : Rep φ x d e p b := h ▸ ha

theorem add (ha : Rep φ x d e p a) (hb : Rep φ x d e p b) : Rep φ x d e p (a + b) := by
  obtain ⟨f,hf,df,pf,h⟩ := ha
  obtain ⟨g,hg,dg,pg,h'⟩ := hb
  exact ⟨f+g,hf.add hg,df.add dg,pf.add pg,by rw [map_add,h,h',mul_add]⟩

theorem neg (ha : Rep φ x d e p a) : Rep φ x d e p (-a) := by
  obtain ⟨f,hf,df,pf,h⟩ := ha
  exact ⟨-f,hf.neg,df.neg,pf.neg,by rw [map_neg,h,mul_neg]⟩

theorem sub (ha : Rep φ x d e p a) (hb : Rep φ x d e p b) : Rep φ x d e p (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem mul (ha : Rep φ x d e p a) (hb : Rep φ x r t q b) :
    Rep φ x (d+r) (e+t) (p+q) (a*b) := by
  obtain ⟨f,hf,df,pf,h⟩ := ha
  obtain ⟨g,hg,dg,pg,h'⟩ := hb
  refine ⟨f*g,?_,?_,pf.mul pg,by rw [map_mul,h,h',pow_add]; ring⟩
  · convert hf.mul hg using 1; push_cast; ring
  · rw [Nat.cast_add]
    exact df.mul dg

theorem pow (ha : Rep φ x d e p a) (n : ℕ) :
    Rep φ x (n*d) (n*e) (n • p) (a^n) := by
  obtain ⟨f,hf,df,pf,h⟩ := ha
  refine ⟨f^n,?_,?_,pf.pow n,by rw [map_pow,h,mul_pow,Nat.mul_comm n d,pow_mul]⟩
  · convert hf.pow n using 1; simp only [Nat.cast_mul,nsmul_eq_mul]; ring
  · unfold Degree
    rw [Nat.cast_mul,← nsmul_eq_mul]
    exact df.pow n

theorem coeff (c : k) : Rep φ x 0 0 0 (φ c) := by
  exact ⟨C c,by simpa using isWeightedHomogeneous_C diff c,
    isWeightedHomogeneous_C deg c,isWeightedHomogeneous_C parity c,by simp⟩

theorem num (n : ℕ) : Rep φ x 0 0 0 (n : K) := by
  simpa only [map_natCast] using coeff (φ := φ) (x := x) (n : k)

theorem scale (ha : Rep φ x d e p a) (n : ℕ) : Rep φ x d e p (n*a) := by
  simpa only [Nat.zero_add,zero_add] using (num n).mul ha

theorem divNat (ha : Rep φ x d e p a) (n : ℕ) : Rep φ x d e p (a/n) := by
  simpa only [map_inv₀,map_natCast,div_eq_mul_inv,Nat.add_zero,add_zero] using
    ha.mul (coeff (n : k)⁻¹)

theorem one : Rep φ x 0 0 0 1 := by simpa using num (φ := φ) (x := x) 1

theorem first : Rep φ x 1 0 0 1 := by
  refine ⟨X 0,isWeightedHomogeneous_X k diff 0,isWeightedHomogeneous_X k deg 0,
    isWeightedHomogeneous_X k parity 0,?_⟩
  rw [pow_one,mul_one]; exact value_X (x := x) φ 0

theorem last : Rep φ x 0 1 0 1 := by
  refine ⟨X 4,isWeightedHomogeneous_X k diff 4,isWeightedHomogeneous_X k deg 4,
    isWeightedHomogeneous_X k parity 4,?_⟩
  rw [pow_zero,mul_one]; exact value_last (x := x) φ

theorem grow (ha : Rep φ x d e p a) (m n : ℕ) : Rep φ x (d+m) (e+n) p a := by
  simpa only [one_pow,mul_one,Nat.mul_one,Nat.mul_zero,Nat.add_zero,smul_zero,add_zero] using
    (ha.mul (first.pow m)).mul (last.pow n)

theorem ratio (h : x 1 = x 0*a) : Rep φ x 1 0 1 a := by
  refine ⟨X 1,isWeightedHomogeneous_X k diff 1,isWeightedHomogeneous_X k deg 1,
    isWeightedHomogeneous_X k parity 1,?_⟩
  rw [pow_one,← h]; exact value_X φ 1

theorem second : Rep φ x 0 1 1 (x 2) := by
  refine ⟨X 2,isWeightedHomogeneous_X k diff 2,isWeightedHomogeneous_X k deg 2,
    isWeightedHomogeneous_X k parity 2,?_⟩
  rw [pow_zero,one_mul]; exact value_X φ 2

theorem fiber (h : x 3 = x 0 ^ 4 * a) : Rep φ x 4 4 0 a := by
  refine ⟨X 3,isWeightedHomogeneous_X k diff 3,isWeightedHomogeneous_X k deg 3,
    isWeightedHomogeneous_X k parity 3,?_⟩
  rw [← h]; exact value_X φ 3

theorem unpack (ha : Rep φ x d d p a) :
    ∃ f : P k, Diagonal f ∧ Degree d f ∧ IsWeightedHomogeneous parity f p ∧
      value φ x f = x 0 ^ d * a := by
  simpa only [Rep,sub_self] using ha

end Rep

end OffPaired.Weierstrass
