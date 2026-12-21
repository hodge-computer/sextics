import Proposal.PowerEight
import Mathlib.Data.ZMod.Basic

/-!
# The two tangent columns at the characteristic-seven centre

The rows of the Jacobian index the entries of the presentation. The two
last columns are the tangent directions supplied by the moving contacts.
-/

set_option autoImplicit false

namespace Power.Sample

open MvPolynomial DoubleOctic.Directions DoubleOctic.Homotopy Power.Eight
noncomputable section

abbrev P (R : Type*) [CommRing R] := MvPolynomial (Fin 6) R

def jacobian {R : Type*} [CommRing R] (Y V W : Fin 8 → P R) : Matrix (Fin 8) (Fin 8) (P R) :=
  Matrix.of fun i j => Fin.lastCases (W i) (Fin.lastCases (V i) (fun k => partialD R k (Y i))) j

def U {R : Type*} [CommRing R] (a b : R) : R :=
  a^5 + a^4*b + a^3*b^2 + a^2*b^3 + a*b^4 + b^5

def U2 {R : Type*} [CommRing R] (a b : R) : R :=
  a^4 + 2*a^3*b + 3*a^2*b^2 + 4*a*b^3 + 5*b^4

def Y : Fin 8 → P (ZMod 7) :=
  let x := X (0 : Fin 6)
  let y := X (1 : Fin 6)
  let z := X (2 : Fin 6)
  let a := X (3 : Fin 6)
  let b := X (4 : Fin 6)
  let p := X (5 : Fin 6)
  let R := x+y
  let l := x-y
  let H := 4*x^3+x*y^2
  let Q := a^2-10*b^2
  let J := a^2*b-5*b^3
  let w := z+p-l
  ![z-R, U z R, w^2-Q, w^4+Q*w^2+Q^2, H+J, 30*(H-J), p-l, U p l-U w z]

def V : Fin 8 → P (ZMod 7) :=
  let x := X (0 : Fin 6)
  let y := X (1 : Fin 6)
  let z := X (2 : Fin 6)
  let a := X (3 : Fin 6)
  let b := X (4 : Fin 6)
  let p := X (5 : Fin 6)
  let R := x+y
  let l := x-y
  let Q := a^2-10*b^2
  let w := z+p-l
  let Rp := 11*x+y
  let lp := -11*x+y
  let Hp := 6*y^3
  ![-Rp, U2 z R*Rp, -2*w*lp, -(4*w^3+2*Q*w)*lp, Hp, 30*Hp, -lp,
    (U2 p l+U2 z w)*lp]

def W : Fin 8 → P (ZMod 7) :=
  let x := X (0 : Fin 6)
  let y := X (1 : Fin 6)
  let z := X (2 : Fin 6)
  let a := X (3 : Fin 6)
  let b := X (4 : Fin 6)
  let p := X (5 : Fin 6)
  let R := x+y
  let l := x-y
  let Q := a^2-10*b^2
  let w := z+p-l
  ![6*R, U z R-6*R*U2 z R, -5*Q, -w^4-10*Q*w^2-5*Q^2, 0, 0, 0, U w z]

theorem jacobian_eq {R : Type*} [CommRing R] (Y : Fin 8 → P R) (d e : Derivation ℤ R R) :
    jac (eight d e) Y = jacobian Y (fun i => vertical d (Y i)) (fun i => vertical e (Y i)) := by
  ext i j : 1
  fin_cases j <;> rfl

private def rows : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 2, 5, 0, 4, 7, 6]
  invFun := ![4, 0, 2, 1, 5, 3, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def cols : Fin 8 → Fin 8 := ![2, 7, 3, 4, 0, 1, 6, 5]

private def shuffle : Equiv.Perm (Fin 8) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 7 *
    Equiv.swap 4 7 * Equiv.swap 5 7 * Equiv.swap 6 7

private theorem shuffled : shuffle ∘ rows = cols := by
  funext i
  fin_cases i <;> rfl

private theorem sign_shuffle : Equiv.Perm.sign shuffle = 1 := by
  simp [shuffle]

variable {R : Type*} [CommRing R]

private theorem det_shuffle (M : Matrix (Fin 8) (Fin 8) R) :
    (M.submatrix rows cols).det = M.det := by
  rw [← shuffled]
  change ((M.submatrix id shuffle).submatrix rows rows).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute', sign_shuffle]
  simp

private structure Entries (R : Type*) where
  r : R
  l : R
  ak : R
  br : R
  bz : R
  b : R
  cw : R
  ck : R
  dw : R
  dk : R
  s : R
  qa : R
  qb : R
  ja : R
  jb : R
  hx : R
  hy : R
  hp : R
  n : R
  ip : R
  iz : R
  ik : R

private def model (v : Entries R) : Matrix (Fin 8) (Fin 8) R :=
  !![-1, -1, 1, 0, 0, 0, -v.r, v.ak;
     v.br, v.br, v.bz, 0, 0, 0, v.br*v.r, v.b-v.ak*v.br;
     -v.cw, v.cw, v.cw, -v.qa, -v.qb, v.cw, -v.cw*v.l, v.ck;
     -v.dw, v.dw, v.dw, v.s*v.qa, v.s*v.qb, v.dw, -v.dw*v.l, v.dk;
     v.hx, v.hy, 0, v.ja, v.jb, 0, v.hp, 0;
     30*v.hx, 30*v.hy, 0, -30*v.ja, -30*v.jb, 0, 30*v.hp, 0;
     -1, 1, 0, 0, 0, 1, -v.l, 0;
     v.n-v.ip, v.ip-v.n, v.iz, 0, 0, v.ip, (v.n-v.ip)*v.l, v.ik]

private def plusRow (M : Matrix (Fin 8) (Fin 8) R) (i j : Fin 8) (c : R) :
    Matrix (Fin 8) (Fin 8) R := M.updateRow i (M i + c • M j)

private theorem det_plusRow (M : Matrix (Fin 8) (Fin 8) R) (i j : Fin 8) (c : R)
    (h : i ≠ j) : (plusRow M i j c).det = M.det :=
  Matrix.det_updateRow_add_smul_self M h c

private def reduce (v : Entries R) : Matrix (Fin 8) (Fin 8) R :=
  let M := plusRow (model v) 1 0 v.br
  let M := plusRow M 2 6 (-v.cw)
  let M := plusRow M 3 6 (-v.dw)
  let M := plusRow M 3 2 v.s
  let M := plusRow M 5 4 (-30)
  plusRow M 7 6 (-v.ip)

private theorem det_reduce (v : Entries R) : (reduce v).det = (model v).det := by
  simp [reduce, det_plusRow]

private def reduced (v : Entries R) : Matrix (Fin 8) (Fin 8) R :=
  !![-1, -1, 1, 0, 0, 0, -v.r, v.ak;
     0, 0, v.bz+v.br, 0, 0, 0, 0, v.b;
     0, 0, v.cw, -v.qa, -v.qb, 0, 0, v.ck;
     0, 0, v.dw+v.s*v.cw, 0, 0, 0, 0, v.dk+v.s*v.ck;
     v.hx, v.hy, 0, v.ja, v.jb, 0, v.hp, 0;
     0, 0, 0, -60*v.ja, -60*v.jb, 0, 0, 0;
     -1, 1, 0, 0, 0, 1, -v.l, 0;
     v.n, -v.n, v.iz, 0, 0, 0, v.n*v.l, v.ik]

private theorem reduce_eq (v : Entries R) : reduce v = reduced v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals simp [reduce, plusRow, Matrix.updateRow_apply, model, reduced]
  all_goals ring

private def blocks {n m : ℕ} (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin n) R)
    (D : Matrix (Fin m) (Fin m) R) : Matrix (Fin (n+m)) (Fin (n+m)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 B D)

private theorem det_blocks {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin m) (Fin m) R) :
    (blocks A B D).det = A.det * D.det := by
  rw [blocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private def grouped (v : Entries R) : Matrix (Fin 8) (Fin 8) R :=
  blocks
    (blocks !![v.bz+v.br, v.b; v.dw+v.s*v.cw, v.dk+v.s*v.ck]
      !![v.cw, v.ck; 0, 0]
      !![-v.qa, -v.qb; -60*v.ja, -60*v.jb])
    !![1, v.ak, 0, 0; 0, 0, v.ja, v.jb; v.iz, v.ik, 0, 0; 0, 0, 0, 0]
    (blocks !![-1, -1, -v.r; v.hx, v.hy, v.hp; v.n, -v.n, v.n*v.l]
      !![-1, 1, -v.l] !![1])

private theorem grouped_eq (v : Entries R) : (reduced v).submatrix rows cols = grouped v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

private theorem det_model (v : Entries R) :
    (model v).det =
      ((v.bz+v.br)*(v.dk+v.s*v.ck) - v.b*(v.dw+v.s*v.cw)) *
      (60*(v.qa*v.jb-v.qb*v.ja)) *
      (v.n*((v.hx-v.hy)*v.l+(v.hx+v.hy)*v.r-2*v.hp)) := by
  rw [← det_reduce, reduce_eq, ← det_shuffle, grouped_eq, grouped, det_blocks, det_blocks,
    det_blocks, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.det_fin_one]
  simp
  ring

private def sample (x y z a b p : R) : Entries R :=
  let r := x+y
  let l := x-y
  let q := a^2-10*b^2
  let w := z+p-l
  { r := 11*x+y
    l := -11*x+y
    ak := 6*r
    br := U2 z r
    bz := U2 r z
    b := U z r
    cw := 2*w
    ck := -5*q
    dw := 4*w^3+2*q*w
    dk := -w^4-10*q*w^2-5*q^2
    s := w^2+2*q
    qa := 2*a
    qb := -20*b
    ja := 2*a*b
    jb := a^2-15*b^2
    hx := 12*x^2+y^2
    hy := 2*x*y
    hp := 6*y^3
    n := U2 p l+U2 l p
    ip := U2 l p-U2 z w
    iz := -(U2 z w+U2 w z)
    ik := U w z }

private theorem dU (d : Derivation ℤ R R) (a b : R) :
    d (U a b) = U2 b a * d a + U2 a b * d b := by
  simp [U, U2, Derivation.leibniz, nsmul_eq_mul]
  ring

private theorem dNat (i : Fin 6) (n : ℕ) [n.AtLeastTwo] :
    partialD (ZMod 7) i (ofNat(n) : P (ZMod 7)) = 0 :=
  (partialD (ZMod 7) i).map_natCast n

private theorem dU_sample (i : Fin 6) (a b : P (ZMod 7)) :
    partialD (ZMod 7) i (U a b) =
      U2 b a * partialD (ZMod 7) i a + U2 a b * partialD (ZMod 7) i b :=
  dU (partialD (ZMod 7) i) a b

private theorem sample_matrix :
    jacobian Y V W = model (sample (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) := by
  apply Matrix.ext
  intro i j
  cases j using Fin.lastCases
  · rw [jacobian, Matrix.of_apply, Fin.lastCases_last]
    fin_cases i <;> simp [W, model, sample]
  rename_i j
  rw [jacobian, Matrix.of_apply, Fin.lastCases_castSucc]
  cases j using Fin.lastCases
  · rw [Fin.lastCases_last]
    fin_cases i <;> simp [V, model, sample]
    ring
  rename_i j
  rw [Fin.lastCases_castSucc]
  fin_cases i <;> fin_cases j <;>
    simp [Y, model, sample, dU_sample, dNat, Derivation.leibniz, nsmul_eq_mul]
  all_goals ring

private def contact (A B w q : R) : R :=
  A*(-w^4-15*q*w^2-15*q^2) - B*(6*w*(w^2+q))

private def core (x y z a b p : R) : R :=
  let r := x+y
  let l := x-y
  let q := a^2-10*b^2
  let w := z+p-l
  contact (U2 r z+U2 z r) (U z r) w q *
    (60*(2*a^2+10*b^2)) * ((U2 p l+U2 l p)*(68*x^2-10*y^2))

private theorem factor (A B w q n x y a b : R) :
    (A*(-w^4-10*q*w^2-5*q^2+(w^2+2*q)*(-5*q)) -
      B*(4*w^3+2*q*w+(w^2+2*q)*(2*w))) *
    (60*(2*a*(a^2-15*b^2)-(-20*b)*(2*a*b))) *
    (n*((12*x^2+y^2-2*x*y)*(-11*x+y) + (12*x^2+y^2+2*x*y)*(11*x+y)-2*(6*y^3))) =
    contact A B w q * (60*(2*a^2+10*b^2)) * (n*(68*x^2-10*y^2)) * a * y := by
  have h : (12*x^2+y^2-2*x*y)*(-11*x+y) + (12*x^2+y^2+2*x*y)*(11*x+y)-2*(6*y^3) =
      (68*x^2-10*y^2)*y := by
    ring
  have j : 2*a*(a^2-15*b^2)-(-20*b)*(2*a*b) = (2*a^2+10*b^2)*a := by
    ring
  have k : A*(-w^4-10*q*w^2-5*q^2+(w^2+2*q)*(-5*q)) -
      B*(4*w^3+2*q*w+(w^2+2*q)*(2*w)) = contact A B w q := by
    unfold contact
    ring
  rw [h, j, k]
  ac_rfl

private theorem det_sample (x y z a b p : R) :
    (model (sample x y z a b p)).det = core x y z a b p * a * y := by
  rw [det_model]
  exact factor (U2 (x+y) z + U2 z (x+y)) (U z (x+y)) (z+p-(x-y))
    (a^2-10*b^2) (U2 p (x-y)+U2 (x-y) p) x y a b

private abbrev E := Fin 6 →₀ ℕ

private def dropVar (i : Fin 6) : P R →+* P R :=
  eval₂Hom C (fun j => if j = i then 0 else X j)

private theorem coeff_dropVar (i : Fin 6) (f : P R) (m : E) :
    (dropVar i f).coeff m = if m i = 0 then f.coeff m else 0 := by
  induction f using MvPolynomial.induction_on generalizing m
  · rcases eq_or_ne 0 m with rfl | h
    · simp [dropVar]
    simp [dropVar, coeff_C, h]
  · rename_i p q hp hq
    by_cases h : m i = 0 <;> simp [hp, hq, h]
  rename_i p j hp
  rw [map_mul]
  by_cases hij : i = j
  · subst j
    by_cases h : m i = 0 <;> simp [dropVar, coeff_mul_X', Finsupp.mem_support_iff, h]
  have hX : dropVar (R := R) i (X j) = X j := by
    simp [dropVar, Ne.symm hij]
  rw [hX, coeff_mul_X', coeff_mul_X']
  by_cases h : m i = 0 <;> simp [hp, Finsupp.single_eq_of_ne hij, h]

private def m₂ : E :=
  Finsupp.single 0 2 + Finsupp.single 2 4 + Finsupp.single 5 4

private def m₁ : E :=
  m₂ + Finsupp.single 0 2 + Finsupp.single 4 4

private theorem mark_shift :
    Finsupp.equivFunOnFinite.symm ![4,1,4,1,4,4] =
      m₁ + Finsupp.single 3 1 + Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp [m₁, m₂]

private theorem strip (f : P R) :
    f.coeff m₁ = (dropVar 1 (dropVar 3 f)).coeff m₁ := by
  rw [coeff_dropVar, coeff_dropVar]
  simp [m₁, m₂]

private theorem dropVar_X (i j : Fin 6) :
    dropVar (R := R) i (X j) = if j = i then 0 else X j :=
  eval₂_X _ _ _

private theorem strip_core :
    (core (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) : P R).coeff m₁ =
    (core (X 0) 0 (X 2) 0 (X 4) (X 5) : P R).coeff m₁ := by
  rw [strip]
  simp [dropVar_X, core, contact, U, U2, map_ofNat]

private theorem above (m : E) (i : Fin 6) (n : ℕ) (f : P R) (h : m i < n) :
    (f * X i ^ n).coeff m = 0 := by
  simp [X_pow_eq_monomial, coeff_mul_monomial', Finsupp.single_le_iff, h.not_ge]

private def low (x z p : R) : R :=
  40800 * contact (U2 x z+U2 z x) (U z x) (z+p-x) 0 * (U2 p x+U2 x p) * x^2

private def middle (x z p : R) : R :=
  40800 * (U2 p x+U2 x p) *
    (150*(U2 x z+U2 z x)*(z+p-x)^2+60*U z x*(z+p-x))

private def high (x z p : R) : R :=
  -61200000 * (U2 p x+U2 x p) * (U2 x z+U2 z x) * x^2

private theorem split_b (A B w n x b : R) :
    contact A B w (0^2-10*b^2) * (60*(2*0^2+10*b^2)) * (n*(68*x^2-10*0^2)) =
    (40800 * contact A B w 0 * n * x^2) * b^2 +
    (40800 * n * (150*A*w^2+60*B*w)) * x^2 * b^4 +
    (-61200000 * n * A * x^2) * b^6 := by
  unfold contact
  ring

private theorem core_split (x z b p : R) :
    core x 0 z 0 b p =
    low x z p * b^2 + middle x z p * x^2 * b^4 + high x z p * b^6 := by
  simp only [core, add_zero, sub_zero]
  exact split_b (U2 x z+U2 z x) (U z x) (z+p-x) (U2 p x+U2 x p) x b

private theorem low_coeff :
    (low (X 0) (X 2) (X 5) * X 4 ^ 2 : P R).coeff m₁ = 0 := by
  have h : dropVar (R := R) 4 (low (X 0) (X 2) (X 5)) = low (X 0) (X 2) (X 5) := by
    simp [dropVar_X, low, contact, U, U2, map_ofNat]
  rw [← h, X_pow_eq_monomial, coeff_mul_monomial', coeff_dropVar]
  simp [m₁, m₂]

private theorem coeff_core :
    (core (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) : P R).coeff m₁ =
    (middle (X 0) (X 2) (X 5) : P R).coeff m₂ := by
  simp only [strip_core, core_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, low_coeff, zero_add]
  have h : m₁ 4 < 6 := by
    simp [m₁, m₂]
  rw [above _ 4 6 _ h, add_zero]
  simp only [m₁, X_pow_eq_monomial, coeff_mul_monomial, mul_one]

-- Only x²z⁴p⁴ is within all three exponent bounds.  Group the remaining
-- terms by which power, x³, z⁵, or p⁵, forces a zero coefficient.
private theorem middle_split (x z p : R) :
    ∃ A B D : R, middle x z p =
      235008000 * x^2 * z^4 * p^4 + A * x^3 + B * z^5 + D * p^5 := by
  refine ⟨14688000 * (
    (15*p^6*z+16*p*z^2*(p^4+p^3*z+p^2*z^2+p*z^3+z^4)) +
    x*(15*p^6+16*z*U p z) +
    x^2*(-14*p^5+p^4*z+16*p^3*z^2+16*p^2*z^3+p*z^4-15*z^5) +
    x^3*(p^3*z+16*p^2*z^2+p*z^3) + x^4*(p^2*z+p*z^2) -
    x^5*(14*p*z) - x^6*(15*p+15*z) + x^7*14),
    14688000 * (31*p^5+16*p^4*z+16*x*p^3*(p+z)+16*x^2*p^2*(p+z)),
    14688000 * (15*p*z^4+x*(15*p*z^3+16*z^4)+x^2*(15*p*z^2+16*z^3)), ?_⟩
  unfold middle U U2
  ring

private theorem coeff_middle :
    (middle (X 0) (X 2) (X 5) : P R).coeff m₂ = 235008000 := by
  obtain ⟨A, B, D, h⟩ := middle_split (X 0 : P R) (X 2) (X 5)
  have hx : m₂ 0 < 3 := by
    simp [m₂]
  have hz : m₂ 2 < 5 := by
    simp [m₂]
  have hp : m₂ 5 < 5 := by
    simp [m₂]
  simp only [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, above _ 0 3 A hx,
    above _ 2 5 B hz, above _ 5 5 D hp, add_zero]
  simp only [m₂, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
  have hc : (235008000 : P R) = C (235008000 : R) := by
    rw [map_ofNat]
  rw [hc, coeff_C_mul, coeff_monomial, ite_eq_left rfl, mul_one]

private theorem sample_det :
    (jacobian Y V W).det = core (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) * X 3 * X 1 := by
  rw [sample_matrix, det_sample]

private theorem marked_coeff {f : P R}
    (h : f = core (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) * X 3 * X 1) :
    f.coeff (Finsupp.equivFunOnFinite.symm ![4,1,4,1,4,4]) = 235008000 := by
  rw [h, mark_shift, coeff_mul_X, coeff_mul_X, coeff_core, coeff_middle]

/-- The marked coefficient of the two-parameter sample is nonzero modulo seven. -/
theorem detected :
    (jacobian Y V W).det.coeff (Finsupp.equivFunOnFinite.symm ![4,1,4,1,4,4]) ≠
      (0 : ZMod 7) := by
  exact ne_of_eq_of_ne (marked_coeff sample_det)
    (show (235008000 : ZMod 7) ≠ 0 by decide +kernel)

end
end Power.Sample
