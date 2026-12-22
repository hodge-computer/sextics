import Proposal.FrameNorm
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-! The cubic directional-resultant field in a tangent chart. -/
noncomputable section
namespace SymmetricSexticResidual.Cubic
open Slope TrivSqZeroExt
section
variable {K : Type*} [CommRing K]

/-- A binary linear form followed by a binary quadratic, in increasing powers
of the second variable. -/
@[ext] structure Source (K : Type*) where
  u : K
  v : K
  w : K
  x : K
  y : K

def first (m : Source K) : Pair K := ⟨m.u,m.v,0,m.w,m.x,m.y,0⟩
def second (m : Source K) : Pair K := ⟨0,m.u,m.v,0,m.w,m.x,m.y⟩

def jet (p d : Pair K) : Pair (TrivSqZeroExt K K) :=
  ⟨(inl p.a + inr d.a),(inl p.b + inr d.b),(inl p.c + inr d.c),(inl p.d + inr d.d),(inl p.e + inr d.e),(inl p.f + inr d.f),(inl p.g + inr d.g)⟩

def variation (p d : Pair K) : K := (jet p d).res.snd

def differential (p d a b : Pair K) : K :=
  (variation (jet p d) (jet a b)).snd

def normal (d : Source K) (l n i j k : K) : Pair K :=
  ⟨i-l*d.u,j-n*d.u-l*d.v,k-n*d.v,-l*d.w,-l*d.x-n*d.w,-l*d.y-n*d.x,-n*d.y⟩

def move (d : Source K) (l n i j k h s t : K) : Source K :=
  ⟨i-h*l-k*d.u,j-h*n-k*d.v,-s*l-k*d.w,-s*n-t*l-k*d.x,-t*n-k*d.y⟩

def pairX (p : Pair K) (d : Source K) : Pair K :=
  normal d (2*p.a) p.b (3*p.d) (2*p.e) p.f
def pairY (p : Pair K) (d : Source K) : Pair K :=
  normal d p.b (2*p.c) p.e (2*p.f) (3*p.g)

def moveX (p : Pair K) (m d : Source K) (h s t : K) : Source K :=
  move d (2*p.a) p.b (2*m.w) m.x m.u h s t
def moveY (p : Pair K) (m d : Source K) (h s t : K) : Source K :=
  move d p.b (2*p.c) m.x (2*m.y) m.v h s t

@[simp] private lemma fst_numeral (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : TrivSqZeroExt K K).fst=(ofNat(n) : K) := rfl
@[simp] private lemma snd_numeral (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : TrivSqZeroExt K K).snd=0 := rfl

/-- Logarithmic Hessian cancellation on the tangent plane. -/
theorem hessian (p : Pair K) (m d : Source K) (h s t : K) :
    p.res * (differential p (pairX p d) (first m) (first (moveX p m d h s t)) +
      differential p (pairY p d) (second m) (second (moveY p m d h s t)) +
      6*h*p.res - d.u * variation p (first m) - d.v * variation p (second m)) =
    variation p (first m) * variation p (pairX p d) +
      variation p (second m) * variation p (pairY p d) := by
  simp [differential, variation, jet, Pair.res, pairX, pairY, first, second, normal, moveX, moveY, move,
    pow_succ,smul_eq_mul]
  grind

def pairDeriv (D : Derivation ℤ K K) (p : Pair K) : Pair K :=
  ⟨D p.a,D p.b,D p.c,D p.d,D p.e,D p.f,D p.g⟩

def sourceDeriv (D : Derivation ℤ K K) (m : Source K) : Source K :=
  ⟨D m.u,D m.v,D m.w,D m.x,D m.y⟩

private lemma D_ofNat (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (ofNat(n) : K) = 0 := D.map_natCast n

private lemma D_res (D : Derivation ℤ K K) (p : Pair K) :
    D p.res = variation p (pairDeriv D p) := by
  simp [Pair.res, variation, jet, pairDeriv, pow_succ, D.leibniz, D_ofNat, smul_eq_mul]
  grind

private lemma D_variation (D : Derivation ℤ K K) (p a : Pair K) :
    D (variation p a) = differential p (pairDeriv D p) a (pairDeriv D a) := by
  simp [differential, variation, Pair.res, jet, pairDeriv, pow_succ, D.leibniz, D_ofNat, smul_eq_mul]
  grind

private lemma D_first (D : Derivation ℤ K K) (m : Source K) :
    pairDeriv D (first m) = first (sourceDeriv D m) := by
  simp [pairDeriv,first,sourceDeriv]

private lemma D_second (D : Derivation ℤ K K) (m : Source K) :
    pairDeriv D (second m) = second (sourceDeriv D m) := by
  simp [pairDeriv,second,sourceDeriv]

end

section
variable {K : Type*} [Field K] [CharZero K]

/-- The two tangent coordinates are logarithmic derivatives of the
Sylvester determinant. The normal component is fixed by the equation. -/
def zX (p : Pair K) (m : Source K) := variation p (first m) / (6*p.res)
def zY (p : Pair K) (m : Source K) := variation p (second m) / (6*p.res)

theorem tangent_divergence (X Y : Derivation ℤ K K) (p : Pair K) (m d : Source K)
    (h s t : K) (hp : p.res ≠ 0)
    (hx : pairDeriv X p = pairX p d) (hy : pairDeriv Y p = pairY p d)
    (hm : sourceDeriv X m = moveX p m d h s t)
    (hn : sourceDeriv Y m = moveY p m d h s t) :
    h + X (zX p m) + Y (zY p m) - d.u*zX p m - d.v*zY p m = 0 := by
  rw [zX,zY,X.leibniz_div,Y.leibniz_div,X.leibniz,Y.leibniz]
  simp only [D_variation, D_res, D_first, D_second, hx, hy, hm, hn, D_ofNat, smul_eq_mul,
    mul_zero, add_zero]
  field_simp
  linear_combination hessian p m d h s t

/-- The first coordinate of the gradient is used as pivot. Give the
normal component divided by this pivot and the remaining two gradient
entries divided by it. -/
def field (s t w : K) (p : Pair K) (m : Source K) : Fin 3 → K :=
  ![w - s*zX p m - t*zY p m, zX p m, zY p m]

omit [CharZero K] in
theorem field_normal (s t w : K) (p : Pair K) (m : Source K) :
    field s t w p m 0 + s * field s t w p m 1 + t * field s t w p m 2 = w := by
  simp [field]
  ring

def along (X Z : Derivation ℤ K K) (s : K) := X - s • Z

omit [CharZero K] in
lemma along_apply (X Z : Derivation ℤ K K) (s z : K) :
    along X Z s z = X z - s * Z z := rfl

/-- The tangent directions hold the moving parameter fixed. Only the normal
derivative of the frame and the normal component require correction.
Here L is the derivative of the cubic in the parameter, L' the second
derivative and M' the derivative of the quadric at the same root. -/
theorem moving_divergence (D : Fin 3 → Derivation ℤ K K) (p : Pair K) (m d : Source K)
    (s t w h u v L L' M M' : K) (hp : p.res ≠ 0) (hl : L ≠ 0)
    (hx : pairDeriv (along (D 1) (D 0) s) p = pairX p d)
    (hy : pairDeriv (along (D 2) (D 0) t) p = pairY p d)
    (hm : sourceDeriv (along (D 1) (D 0) s) m = moveX p m d h u v)
    (hn : sourceDeriv (along (D 2) (D 0) t) m = moveY p m d h u v)
    (hs : D 0 s = d.u - along (D 1) (D 0) s L / L)
    (ht : D 0 t = d.v - along (D 2) (D 0) t L / L)
    (hw : D 0 w = h + (w * D 0 L - M' + M * L' / L) / L) :
    ∑ i, D i (field s t w p m i / L) = -(M' - M * L' / L) / L^2 := by
  have htang := tangent_divergence _ _ p m d h u v hp hx hy hm hn
  simp only [along_apply] at htang hs ht
  simp only [Fin.sum_univ_three,field,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Derivation.leibniz_div,
    map_sub,Derivation.leibniz,smul_eq_mul,hs,ht,hw]
  field_simp
  linear_combination L^2 * htang

end
end SymmetricSexticResidual.Cubic
