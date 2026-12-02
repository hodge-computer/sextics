import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import HodgeComputer.Constructions.PolynomialEncoding.PolynomialDigitCheck
import Proposal.FptMonomials

/-!
# Explicit Norm-Contact Polynomial Map `Ψ_cyc : A^45 → A^44` and `ℤ`-Rational Seed

Defines the 45-parameter norm-contact polynomial map
`Ψ_cyc(Q1, Q2, g2, A, B) = Q1^3 + Q2 * g2 + A^2 - B^2` into the 44-dimensional space
`E44` of `σ`-even degree-6 polynomials in `(a, b, c, d)` (matching `FptMonomials.E44`),
along with an explicit small-integer seed `seedZ ∈ {-1, 0, 1, 2}^45` (`chartDelta = 1` over `ℤ`).

Using balanced-tree 3-variable homogeneous Kronecker encoding (`PolynomialDigits.eval_injective_bounded`),
the determinant lift `det(I + 7A) ≡ 1 (mod 7)`, and exact integer tangent/dual witnesses, we prove
over every characteristic-0 field `K` (0 `sorry`, no `native_decide`):
1. `seed_jac_sub_det_ne_zero`: `rank(dΨ_cyc(seedZ)) = 44 / 44` (`det ≠ 0` in `ℤ`),
2. `seed_C0_smooth`: `C_0 = {Q2 = A + B = 0} ⊂ P^3` is smooth,
3. `seed_artinian_regular`: `(Q2, A + B, 3 Q1^2, g2)` has no nontrivial zero in `K^4`,
4. `seed_H0_smooth`: `H_0 = Ψ_cyc(seedZ)` is smooth (`J(H_0)` has no nontrivial zero in `K^4`),
5. `seed_jac_mulVec_tangentZ` and `seed_test_not_mem_artinian`: exact integer kernel vector
   `seedTangentZ ∈ ker(dΨ_cyc(seedZ))` and exact integer dual `ellOfQuad` showing
   `-seedQ1 * a^3*c * seedDhZ ∉ (seedQ2, seedCurveH, 3*seedQ1^2, seedG2)` over every char-0 field `K`.
-/

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial FptMonomials PolynomialEncoding.PolynomialDigits

/-! ## 1. Parameter Monomial Blocks (`5 + 5 + 19 + 8 + 8 = 45`) -/

def Q1Mons : Fin 5 → Tuple :=
  ![![0, 0, 0, 2], ![0, 0, 1, 1], ![0, 0, 2, 0], ![0, 2, 0, 0], ![2, 0, 0, 0]]

def Q2Mons : Fin 5 → Tuple :=
  ![![0, 0, 0, 2], ![0, 0, 1, 1], ![0, 0, 2, 0], ![0, 2, 0, 0], ![2, 0, 0, 0]]

def g2Mons : Fin 19 → Tuple :=
  ![![0, 0, 0, 4], ![0, 0, 1, 3], ![0, 0, 2, 2], ![0, 0, 3, 1], ![0, 0, 4, 0], ![0, 2, 0, 2], ![0, 2, 1, 1], ![0, 2, 2, 0], ![0, 4, 0, 0], ![1, 1, 0, 2], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 3, 0, 0], ![2, 0, 0, 2], ![2, 0, 1, 1], ![2, 0, 2, 0], ![2, 2, 0, 0], ![3, 1, 0, 0], ![4, 0, 0, 0]]

def AMons : Fin 8 → Tuple :=
  ![![0, 1, 0, 2], ![0, 1, 1, 1], ![0, 1, 2, 0], ![0, 3, 0, 0], ![1, 0, 0, 2], ![1, 0, 1, 1], ![1, 0, 2, 0], ![3, 0, 0, 0]]

def BMons : Fin 8 → Tuple :=
  ![![0, 0, 0, 3], ![0, 0, 1, 2], ![0, 0, 2, 1], ![0, 0, 3, 0], ![0, 2, 0, 1], ![0, 2, 1, 0], ![2, 0, 0, 1], ![2, 0, 1, 0]]

def B4Mons : Fin 16 → Tuple :=
  ![![0, 1, 0, 3], ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 3, 0], ![0, 3, 0, 1], ![0, 3, 1, 0], ![1, 0, 0, 3], ![1, 0, 1, 2], ![1, 0, 2, 1], ![1, 0, 3, 0], ![1, 2, 0, 1], ![1, 2, 1, 0], ![2, 1, 0, 1], ![2, 1, 1, 0], ![3, 0, 0, 1], ![3, 0, 1, 0]]

theorem Q1Mons_deg : ∀ i : Fin 5, totalDeg (Q1Mons i) = 2 := by decide
theorem Q2Mons_deg : ∀ i : Fin 5, totalDeg (Q2Mons i) = 2 := by decide
theorem g2Mons_deg : ∀ i : Fin 19, totalDeg (g2Mons i) = 4 := by decide
theorem AMons_deg : ∀ i : Fin 8, totalDeg (AMons i) = 3 := by decide
theorem BMons_deg : ∀ i : Fin 8, totalDeg (BMons i) = 3 := by decide
theorem B4Mons_deg : ∀ i : Fin 16, totalDeg (B4Mons i) = 4 := by decide

theorem Q1Mons_even : ∀ i : Fin 5, yParity (Q1Mons i) = 0 := by decide
theorem Q2Mons_even : ∀ i : Fin 5, yParity (Q2Mons i) = 0 := by decide
theorem g2Mons_even : ∀ i : Fin 19, yParity (g2Mons i) = 0 := by decide
theorem AMons_even : ∀ i : Fin 8, yParity (AMons i) = 0 := by decide
theorem BMons_odd : ∀ i : Fin 8, yParity (BMons i) = 1 := by decide

/-! ## 2. Universal Polynomial Map `Ψ_cyc : A^45 → A^44` -/

noncomputable section UniversalMap

variable {R : Type*} [CommRing R]

theorem exp_degree_eq (e : Exp) : e.degree = e 0 + e 1 + e 2 + e 3 := by
  change ∑ i ∈ e.support, e i = e 0 + e 1 + e 2 + e 3
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]

theorem weight_one_eq (e : Exp) : (Finsupp.weight (1 : Fin 4 → ℕ)) e = e 0 + e 1 + e 2 + e 3 := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact exp_degree_eq e

theorem coeff_finset_sum {ι S : Type*} [CommSemiring S] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) S) (m : Exp) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]

theorem isHomogeneous_coeff_deg {S : Type*} [CommSemiring S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) {e : Exp} (he : p.coeff e ≠ 0) :
    e 0 + e 1 + e 2 + e 3 = d := by
  rw [← weight_one_eq]
  exact hp he

theorem isHomogeneous_nsmul {S : Type*} [CommSemiring S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) (n : ℕ) : (n • p).IsHomogeneous d := by
  rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : S →+* MvPolynomial (Fin 4) S) n]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (n : S)).mul hp

theorem isHomogeneous_zsmul {S : Type*} [CommRing S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) (n : ℤ) : (n • p).IsHomogeneous d := by
  rw [zsmul_eq_mul, ← map_intCast (MvPolynomial.C : S →+* MvPolynomial (Fin 4) S) n]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (n : S)).mul hp

def polyQ1 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 5, monomial (toExp (Q1Mons i)) (z ⟨i.val, by omega⟩)

def polyQ2 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  monomial (toExp ![1, 1, 0, 0]) (1 : R) +
    ∑ i : Fin 5, monomial (toExp (Q2Mons i)) (z ⟨5 + i.val, by omega⟩)

def polyG2 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 19, monomial (toExp (g2Mons i)) (z ⟨10 + i.val, by omega⟩)

def polyA (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 8, monomial (toExp (AMons i)) (z ⟨29 + i.val, by omega⟩)

def polyB (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 8, monomial (toExp (BMons i)) (z ⟨37 + i.val, by omega⟩)

def polyCurveH (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  polyA z + polyB z

/-- The explicit polynomial norm-contact map `Ψ_cyc(z) = Q1^3 + Q2 * g2 + A^2 - B^2`. -/
def psiPoly (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  (polyQ1 z) ^ 3 + polyQ2 z * polyG2 z + (polyA z) ^ 2 - (polyB z) ^ 2

/-- Coordinate `e : Fin 44` of `Ψ_cyc(z)` in the `FptMonomials.E44` basis. -/
def psiCoord (e : Fin 44) (z : Fin 45 → R) : R :=
  (psiPoly z).coeff (toExp (E44 e))

/-- The universal coordinate polynomial `Ψ_cyc^*(t_e) ∈ R[z_0, …, z_44]`. -/
def psiCoordPoly (R : Type*) [CommRing R] (e : Fin 44) : MvPolynomial (Fin 45) R :=
  psiCoord e (fun j => MvPolynomial.X j)

/-- Pullback algebra homomorphism `Ψ_cyc^* : R[t_0, …, t_43] →ₐ[R] R[z_0, …, z_44]`. -/
def psiPullback (R : Type*) [CommRing R] : MvPolynomial (Fin 44) R →ₐ[R] MvPolynomial (Fin 45) R :=
  MvPolynomial.aeval (psiCoordPoly R)

theorem map_polyQ1 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyQ1 z) = polyQ1 (fun j => φ (z j)) := by
  simp only [polyQ1, map_sum, map_monomial]

theorem map_polyQ2 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyQ2 z) = polyQ2 (fun j => φ (z j)) := by
  simp only [polyQ2, map_add, map_sum, map_monomial, map_one]

theorem map_polyG2 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyG2 z) = polyG2 (fun j => φ (z j)) := by
  simp only [polyG2, map_sum, map_monomial]

theorem map_polyA {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyA z) = polyA (fun j => φ (z j)) := by
  simp only [polyA, map_sum, map_monomial]

theorem map_polyB {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyB z) = polyB (fun j => φ (z j)) := by
  simp only [polyB, map_sum, map_monomial]

theorem map_polyCurveH {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyCurveH z) = polyCurveH (fun j => φ (z j)) := by
  simp only [polyCurveH, map_add, map_polyA, map_polyB]

theorem map_psiPoly {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (psiPoly z) = psiPoly (fun j => φ (z j)) := by
  simp only [psiPoly, map_sub, map_add, map_mul, map_pow,
    map_polyQ1, map_polyQ2, map_polyG2, map_polyA, map_polyB]

theorem map_psiCoord {S : Type*} [CommRing S] (φ : R →+* S) (e : Fin 44) (z : Fin 45 → R) :
    φ (psiCoord e z) = psiCoord e (fun j => φ (z j)) := by
  unfold psiCoord
  rw [← MvPolynomial.coeff_map, map_psiPoly]

theorem eval_psiCoordPoly (e : Fin 44) (z : Fin 45 → R) :
    MvPolynomial.eval z (psiCoordPoly R e) = psiCoord e z := by
  unfold psiCoordPoly
  simpa only [MvPolynomial.eval_X] using map_psiCoord (MvPolynomial.eval z) e (fun j => MvPolynomial.X j)

theorem isHomogeneous_monomial_toExp (t : Tuple) (c : R) (d : ℕ) (hd : totalDeg t = d) :
    (monomial (toExp t) c).IsHomogeneous d := by
  apply MvPolynomial.isHomogeneous_monomial
  rw [exp_degree_eq]
  exact hd

theorem polyQ1_isHomogeneous (z : Fin 45 → R) : (polyQ1 z).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 2 (Q1Mons_deg i))

theorem polyQ2_isHomogeneous (z : Fin 45 → R) : (polyQ2 z).IsHomogeneous 2 :=
  (isHomogeneous_monomial_toExp ![1, 1, 0, 0] 1 2 (by decide)).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 2 (Q2Mons_deg i)))

theorem polyG2_isHomogeneous (z : Fin 45 → R) : (polyG2 z).IsHomogeneous 4 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 4 (g2Mons_deg i))

theorem polyA_isHomogeneous (z : Fin 45 → R) : (polyA z).IsHomogeneous 3 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 3 (AMons_deg i))

theorem polyB_isHomogeneous (z : Fin 45 → R) : (polyB z).IsHomogeneous 3 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 3 (BMons_deg i))

theorem polyCurveH_isHomogeneous (z : Fin 45 → R) : (polyCurveH z).IsHomogeneous 3 :=
  (polyA_isHomogeneous z).add (polyB_isHomogeneous z)

theorem psiPoly_isHomogeneous (z : Fin 45 → R) : (psiPoly z).IsHomogeneous 6 := by
  unfold psiPoly
  have h1 : ((polyQ1 z) ^ 3).IsHomogeneous 6 := by simpa using (polyQ1_isHomogeneous z).pow 3
  have h2 : (polyQ2 z * polyG2 z).IsHomogeneous 6 := by simpa using (polyQ2_isHomogeneous z).mul (polyG2_isHomogeneous z)
  have h3 : ((polyA z) ^ 2).IsHomogeneous 6 := by simpa using (polyA_isHomogeneous z).pow 2
  have h4 : ((polyB z) ^ 2).IsHomogeneous 6 := by simpa using (polyB_isHomogeneous z).pow 2
  exact ((h1.add h2).add h3).sub h4

theorem pderiv_isHomogeneous {p : MvPolynomial (Fin 4) R} {d : ℕ} (hp : p.IsHomogeneous (d + 1))
    (i : Fin 4) : (MvPolynomial.pderiv i p).IsHomogeneous d := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hdeg := isHomogeneous_coeff_deg hp hne
  rw [weight_one_eq]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hdeg
  fin_cases i <;> simp at hdeg <;> omega

/-- Explicit 44 × 45 Jacobian matrix `dΨ_cyc(z)` computed via polynomial column products. -/
def psiJacCol (z : Fin 45 → R) (j : Fin 45) : MvPolynomial (Fin 4) R :=
  if h0 : j.val < 5 then
    (3 : R) • (polyQ1 z) ^ 2 * monomial (toExp (Q1Mons ⟨j.val, h0⟩)) 1
  else if h1 : j.val < 10 then
    polyG2 z * monomial (toExp (Q2Mons ⟨j.val - 5, by omega⟩)) 1
  else if h2 : j.val < 29 then
    polyQ2 z * monomial (toExp (g2Mons ⟨j.val - 10, by omega⟩)) 1
  else if h3 : j.val < 37 then
    (2 : R) • polyA z * monomial (toExp (AMons ⟨j.val - 29, by omega⟩)) 1
  else
    (-2 : R) • polyB z * monomial (toExp (BMons ⟨j.val - 37, by omega⟩)) 1

def psiJac (z : Fin 45 → R) : Matrix (Fin 44) (Fin 45) R :=
  fun e j => (psiJacCol z j).coeff (toExp (E44 e))

theorem map_psiJac {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    (psiJac z).map φ = psiJac (fun j => φ (z j)) := by
  ext e j
  simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map]
  congr 1
  unfold psiJacCol
  split_ifs <;>
    simp only [map_mul, map_pow, map_monomial, map_one, smul_eq_C_mul, map_ofNat, map_neg,
      map_polyQ1, map_polyQ2, map_polyG2, map_polyA, map_polyB]

/-- Intrinsic chart denominator `Δ = (1 - z)(1 - 3z)(1 - 2z)^3`, where `z = λ μ`. -/
def chartDelta (z : Fin 45 → R) : R :=
  let prod := z ⟨9, by omega⟩ * z ⟨7, by omega⟩
  (1 - prod) * (1 - 3 * prod) * (1 - 2 * prod) ^ 3

end UniversalMap

/-! ## 3. Balanced-Tree Homogeneous 3-Variable Kronecker Checker + Sparse Evaluators -/

/-- Sparse 4-variable polynomial over `ℕ` as `(e0, e1, e2, e3, coeff)` list (small leaf). -/
abbrev SparsePoly := List (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Balanced binary tree of sparse polynomials (keeps kernel reduction depth ≤ 22!). -/
inductive SpTree where
  | leaf : SparsePoly → SpTree
  | node : SpTree → SpTree → SpTree

/-- Sparse 4-variable polynomial over `ℤ` as `(e0, e1, e2, e3, coeff)` list. -/
abbrev SparsePolyZ := List (ℕ × ℕ × ℕ × ℕ × ℤ)

def kDeg (base : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 + base * (t.2.1 + base * t.2.2.1)

def kDegVar (base : ℕ) (i : Fin 4) (k : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => base * k
  | ⟨2, _⟩ => base * base * k
  | ⟨3, _⟩ => 0

def isDeg (d : ℕ) : SparsePoly → Bool
  | [] => true
  | t :: rest => (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 == d) && isDeg d rest

def isDescAux (base : ℕ) : ℕ → SparsePoly → Bool
  | _, [] => true
  | prev, t :: rest => (kDeg base t <= prev) && isDescAux base (kDeg base t) rest

def isDesc (base : ℕ) : SparsePoly → Bool
  | [] => true
  | t :: rest => isDescAux base (kDeg base t) rest

def evalOne : SparsePoly → ℕ
  | [] => 0
  | t :: rest => t.2.2.2.2 + evalOne rest

/-- 2-stage GMP-friendly power (every `Nat.pow` exponent is ≤ 128 for `e < 16384`, runs in C GMP!). -/
def fastPow (B e : ℕ) : ℕ :=
  if e < 128 then B ^ e
  else B ^ (e % 128) * (B ^ 128) ^ (e / 128)

theorem fastPow_eq (B e : ℕ) : fastPow B e = B ^ e := by
  unfold fastPow
  split_ifs
  · rfl
  · rw [← pow_mul, ← pow_add, Nat.mod_add_div]

def hornerLeafAux (B base : ℕ) : SparsePoly → ℕ → ℕ → ℕ × ℕ
  | [], prev, acc => (acc, prev)
  | t :: rest, prev, acc =>
      let d := kDeg base t
      hornerLeafAux B base rest d (acc * fastPow B (prev - d) + t.2.2.2.2)

def hornerLeaf (B base : ℕ) : SparsePoly → ℕ × ℕ
  | [] => (0, 0)
  | t :: rest => hornerLeafAux B base rest (kDeg base t) t.2.2.2.2

def minDegLeafAux (base : ℕ) : ℕ → SparsePoly → ℕ
  | prev, [] => prev
  | _, t :: rest => minDegLeafAux base (kDeg base t) rest

def minDegLeaf (base : ℕ) : SparsePoly → ℕ
  | [] => 0
  | t :: rest => minDegLeafAux base (kDeg base t) rest

def minDegTree (base : ℕ) : SpTree → ℕ
  | .leaf p => minDegLeaf base p
  | .node _ r => minDegTree base r

def isDegTree (d : ℕ) : SpTree → Bool
  | .leaf p => isDeg d p
  | .node l r => isDegTree d l && isDegTree d r

def isDescTree (base : ℕ) : SpTree → Bool
  | .leaf p => isDesc base p
  | .node l r => isDescTree base l && isDescTree base r && decide (minDegTree base r ≤ minDegTree base l)

def evalOneTree : SpTree → ℕ
  | .leaf p => evalOne p
  | .node l r => evalOneTree l + evalOneTree r

def hornerTreePair (B base : ℕ) : SpTree → ℕ × ℕ
  | .leaf p => hornerLeaf B base p
  | .node l r =>
      match hornerTreePair B base l, hornerTreePair B base r with
      | (vl, dl), (vr, dr) => (vl * fastPow B (dl - dr) + vr, dr)

def hornerTree (B base : ℕ) (t : SpTree) : ℕ :=
  match hornerTreePair B base t with
  | (v, d) => v * fastPow B d

def listKronEval (B base : ℕ) : SparsePoly → ℕ
  | [] => 0
  | t :: rest => t.2.2.2.2 * fastPow B (kDeg base t) + listKronEval B base rest

def listKronTree (B base : ℕ) : SpTree → ℕ
  | .leaf p => listKronEval B base p
  | .node l r => listKronTree B base l + listKronTree B base r

def pderivSp (i : Fin 4) : SparsePoly → SparsePoly
  | [] => []
  | (e0, e1, e2, e3, c) :: rest =>
      match i with
      | ⟨0, _⟩ => if e0 = 0 then pderivSp i rest else (e0 - 1, e1, e2, e3, e0 * c) :: pderivSp i rest
      | ⟨1, _⟩ => if e1 = 0 then pderivSp i rest else (e0, e1 - 1, e2, e3, e1 * c) :: pderivSp i rest
      | ⟨2, _⟩ => if e2 = 0 then pderivSp i rest else (e0, e1, e2 - 1, e3, e2 * c) :: pderivSp i rest
      | ⟨3, _⟩ => if e3 = 0 then pderivSp i rest else (e0, e1, e2, e3 - 1, e3 * c) :: pderivSp i rest

def spCoeff (e : Tuple) : SparsePoly → ℕ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest =>
      (if e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3 then c else 0) + spCoeff e rest

def spTreeCoeff (e : Tuple) : SpTree → ℕ
  | .leaf p => spCoeff e p
  | .node l r => spTreeCoeff e l + spTreeCoeff e r

def spZCoeff (e : Tuple) : SparsePolyZ → ℤ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest =>
      (if e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3 then c else 0) + spZCoeff e rest

def scaleSpZ (s : ℤ) : SparsePolyZ → SparsePolyZ
  | [] => []
  | (e0, e1, e2, e3, c) :: rest => (e0, e1, e2, e3, s * c) :: scaleSpZ s rest

def mulTermSpZ (t : ℕ × ℕ × ℕ × ℕ × ℤ) : SparsePolyZ → SparsePolyZ
  | [] => []
  | u :: rest =>
      (t.1 + u.1, t.2.1 + u.2.1, t.2.2.1 + u.2.2.1, t.2.2.2.1 + u.2.2.2.1, t.2.2.2.2 * u.2.2.2.2) ::
        mulTermSpZ t rest

def mulSpZ : SparsePolyZ → SparsePolyZ → SparsePolyZ
  | [], _ => []
  | t :: rest, q => mulTermSpZ t q ++ mulSpZ rest q

noncomputable section KroneckerSoundness

def evalMv (R : Type*) [CommSemiring R] : SparsePoly → MvPolynomial (Fin 4) R
  | [] => 0
  | t :: rest =>
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) + evalMv R rest

def evalMvTree (R : Type*) [CommSemiring R] : SpTree → MvPolynomial (Fin 4) R
  | .leaf p => evalMv R p
  | .node l r => evalMvTree R l + evalMvTree R r

def evalMvZ (R : Type*) [CommRing R] : SparsePolyZ → MvPolynomial (Fin 4) R
  | [] => 0
  | t :: rest =>
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) + evalMvZ R rest

theorem evalMvZ_append (R : Type*) [CommRing R] (p q : SparsePolyZ) :
    evalMvZ R (p ++ q) = evalMvZ R p + evalMvZ R q := by
  induction p with
  | nil => simp [evalMvZ]
  | cons t rest ih => simp [evalMvZ, ih, add_assoc]

theorem evalMvZ_scaleSpZ (R : Type*) [CommRing R] (s : ℤ) (p : SparsePolyZ) :
    evalMvZ R (scaleSpZ s p) = s • evalMvZ R p := by
  induction p with
  | nil => simp [scaleSpZ, evalMvZ]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [scaleSpZ, evalMvZ, ih, smul_add, MvPolynomial.smul_monomial, zsmul_eq_mul, Int.cast_mul]

private theorem evalMvZ_mulTermSpZ (R : Type*) [CommRing R] (t : ℕ × ℕ × ℕ × ℕ × ℤ) (q : SparsePolyZ) :
    evalMvZ R (mulTermSpZ t q) =
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) * evalMvZ R q := by
  induction q with
  | nil => simp [mulTermSpZ, evalMvZ]
  | cons u rest ih =>
      rcases t with ⟨a0, a1, a2, a3, ca⟩
      rcases u with ⟨b0, b1, b2, b3, cb⟩
      simp only [mulTermSpZ, evalMvZ, ih, mul_add, MvPolynomial.monomial_mul_monomial, Int.cast_mul]
      have hadd : toExp ![a0 + b0, a1 + b1, a2 + b2, a3 + b3] =
          toExp ![a0, a1, a2, a3] + toExp ![b0, b1, b2, b3] := by
        ext i; fin_cases i <;> rfl
      rw [hadd]

theorem evalMvZ_mulSpZ (R : Type*) [CommRing R] (p q : SparsePolyZ) :
    evalMvZ R (mulSpZ p q) = evalMvZ R p * evalMvZ R q := by
  induction p with
  | nil => simp [mulSpZ, evalMvZ]
  | cons t rest ih =>
      simp only [mulSpZ, evalMvZ_append, evalMvZ_mulTermSpZ, ih, evalMvZ, add_mul]

theorem map_evalMv {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (p : SparsePoly) :
    MvPolynomial.map φ (evalMv R p) = evalMv S p := by
  induction p with
  | nil => simp [evalMv]
  | cons t rest ih => simp [evalMv, map_add, map_monomial, map_natCast, ih]

theorem map_evalMvTree {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (t : SpTree) :
    MvPolynomial.map φ (evalMvTree R t) = evalMvTree S t := by
  induction t with
  | leaf p => exact map_evalMv φ p
  | node l r ihl ihr => simp [evalMvTree, map_add, ihl, ihr]

theorem map_evalMvZ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : SparsePolyZ) :
    MvPolynomial.map φ (evalMvZ R p) = evalMvZ S p := by
  induction p with
  | nil => simp [evalMvZ]
  | cons t rest ih => simp [evalMvZ, map_add, map_monomial, map_intCast, ih]

theorem coeff_evalMv (R : Type*) [CommSemiring R] (e : Tuple) (p : SparsePoly) :
    (evalMv R p).coeff (toExp e) = (spCoeff e p : R) := by
  induction p with
  | nil => simp [evalMv, spCoeff]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMv, spCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, Nat.cast_add, ih]
      congr 1
      have hiff : toExp ![e0, e1, e2, e3] = toExp e ↔
          (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) = true := by
        rw [toExp_injective.eq_iff]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          funext i; fin_cases i <;> assumption
      by_cases h : toExp ![e0, e1, e2, e3] = toExp e
      · simp [h, hiff.mp h]
      · simp [h, show (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) ≠ true from fun ht => h (hiff.mpr ht)]

theorem coeff_evalMvTree (R : Type*) [CommSemiring R] (e : Tuple) (t : SpTree) :
    (evalMvTree R t).coeff (toExp e) = (spTreeCoeff e t : R) := by
  induction t with
  | leaf p => exact coeff_evalMv R e p
  | node l r ihl ihr => simp [evalMvTree, spTreeCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihl, ihr]

theorem coeff_evalMvZ (R : Type*) [CommRing R] (e : Tuple) (p : SparsePolyZ) :
    (evalMvZ R p).coeff (toExp e) = (spZCoeff e p : R) := by
  induction p with
  | nil => simp [evalMvZ, spZCoeff]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, spZCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, Int.cast_add, ih]
      congr 1
      have hiff : toExp ![e0, e1, e2, e3] = toExp e ↔
          (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) = true := by
        rw [toExp_injective.eq_iff]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          funext i; fin_cases i <;> assumption
      by_cases h : toExp ![e0, e1, e2, e3] = toExp e
      · simp [h, hiff.mp h]
      · simp [h, show (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) ≠ true from fun ht => h (hiff.mpr ht)]

theorem coeff_mul_monomial_toExp {R : Type*} [CommRing R] (p : MvPolynomial (Fin 4) R)
    (e m : Tuple) :
    (p * monomial (toExp m) 1).coeff (toExp e) =
      if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
        p.coeff (toExp (fun i => e i - m i))
      else 0 := by
  rw [MvPolynomial.coeff_mul_monomial']
  have hle : toExp m ≤ toExp e ↔ m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 := by
    rw [Finsupp.le_def]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption
  by_cases h : toExp m ≤ toExp e
  · simp [h, hle.mp h]
    congr 1; ext i; rfl
  · simp [h, show ¬ (m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3) from fun hm => h (hle.mpr hm)]

theorem pderiv_evalMv (R : Type*) [CommRing R] (i : Fin 4) (p : SparsePoly) :
    MvPolynomial.pderiv i (evalMv R p) = evalMv R (pderivSp i p) := by
  induction p with
  | nil => simp [evalMv, pderivSp]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMv, map_add, ih, pderivSp]
      have hterm : ∀ (k : Fin 4) (ek : ℕ) (e' : Tuple),
          (toExp ![e0, e1, e2, e3]) k = ek →
          (ek ≠ 0 → toExp e' = toExp ![e0, e1, e2, e3] - Finsupp.single k 1) →
          MvPolynomial.pderiv k (monomial (toExp ![e0, e1, e2, e3]) (c : R)) =
            if ek = 0 then 0 else monomial (toExp e') ((ek * c : ℕ) : R) := by
        intro k ek e' hek hsub
        rw [MvPolynomial.pderiv_monomial, hek]
        split_ifs with hz
        · simp [hz]
        · rw [hsub hz, Nat.cast_mul, mul_comm]
      fin_cases i
      · have h0 := hterm 0 e0 ![e0 - 1, e1, e2, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h0 ⊢
        rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, h0]
        split_ifs <;> simp [evalMv]
      · have h1 := hterm 1 e1 ![e0, e1 - 1, e2, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h1 ⊢
        rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, h1]
        split_ifs <;> simp [evalMv]
      · have h2 := hterm 2 e2 ![e0, e1, e2 - 1, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h2 ⊢
        rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, h2]
        split_ifs <;> simp [evalMv]
      · have h3 := hterm 3 e3 ![e0, e1, e2, e3 - 1] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h3 ⊢
        rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, h3]
        split_ifs <;> simp [evalMv]

def pderivSpTree (i : Fin 4) : SpTree → SpTree
  | .leaf p => .leaf (pderivSp i p)
  | .node l r => .node (pderivSpTree i l) (pderivSpTree i r)

theorem pderiv_evalMvTree (R : Type*) [CommRing R] (i : Fin 4) (t : SpTree) :
    MvPolynomial.pderiv i (evalMvTree R t) = evalMvTree R (pderivSpTree i t) := by
  induction t with
  | leaf p => exact pderiv_evalMv R i p
  | node l r ihl ihr => simp [evalMvTree, pderivSpTree, map_add, ihl, ihr]

theorem evalMv_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (p : SparsePoly)
    (hp : isDeg d p = true) : (evalMv R p).IsHomogeneous d := by
  induction p with
  | nil => simpa [evalMv] using MvPolynomial.isHomogeneous_zero (Fin 4) R d
  | cons t rest ih =>
      simp only [isDeg, Bool.and_eq_true, beq_iff_eq] at hp
      apply MvPolynomial.IsHomogeneous.add
      · apply MvPolynomial.isHomogeneous_monomial
        rw [exp_degree_eq]
        exact hp.1
      · exact ih hp.2

theorem evalMvTree_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (t : SpTree)
    (ht : isDegTree d t = true) : (evalMvTree R t).IsHomogeneous d := by
  induction t with
  | leaf p => exact evalMv_isHomogeneous R d p ht
  | node l r ihl ihr =>
      simp only [isDegTree, Bool.and_eq_true] at ht
      exact (ihl ht.1).add (ihr ht.2)

def kronHom (base : ℕ) : MvPolynomial (Fin 4) ℕ →+* Polynomial ℕ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => Polynomial.X
    | ⟨1, _⟩ => Polynomial.X ^ base
    | ⟨2, _⟩ => Polynomial.X ^ (base ^ 2)
    | ⟨3, _⟩ => 1)

theorem kronHom_monomial (base : ℕ) (e : Exp) (c : ℕ) :
    kronHom base (monomial e c) =
      Polynomial.C c * Polynomial.X ^ (e 0 + base * (e 1 + base * e 2)) := by
  unfold kronHom
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [one_pow, mul_one]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2; ring

theorem kronHom_X_pow (base : ℕ) (i : Fin 4) (k : ℕ) :
    kronHom base ((MvPolynomial.X i : MvPolynomial (Fin 4) ℕ) ^ k) =
      Polynomial.X ^ kDegVar base i k := by
  rw [MvPolynomial.X_pow_eq_monomial, kronHom_monomial, map_one, one_mul]
  congr 1
  fin_cases i
  · simp [kDegVar]
  · simp [kDegVar]
  · simp [kDegVar]; ring
  · simp [kDegVar]

theorem kronHom_evalMv_eval_one (base : ℕ) (p : SparsePoly) :
    (kronHom base (evalMv ℕ p)).eval 1 = evalOne p := by
  induction p with
  | nil => simp [evalMv, evalOne]
  | cons t rest ih =>
      simp only [evalMv, evalOne, map_add, Polynomial.eval_add, ih, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one, Nat.cast_id]

theorem kronHom_evalMvTree_eval_one (base : ℕ) (t : SpTree) :
    (kronHom base (evalMvTree ℕ t)).eval 1 = evalOneTree t := by
  induction t with
  | leaf p => exact kronHom_evalMv_eval_one base p
  | node l r ihl ihr => simp [evalMvTree, evalOneTree, map_add, Polynomial.eval_add, ihl, ihr]

private theorem hornerLeafAux_eq (B base : ℕ) (p : SparsePoly) (prev acc : ℕ)
    (h : isDescAux base prev p = true) :
    let res := hornerLeafAux B base p prev acc
    res.1 * B ^ res.2 = acc * B ^ prev + (kronHom base (evalMv ℕ p)).eval B := by
  induction p generalizing prev acc with
  | nil => simp [hornerLeafAux, evalMv]
  | cons t rest ih =>
      simp only [isDescAux, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hornerLeafAux, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, fastPow_eq]
      have hrec := ih (kDeg base t) (acc * B ^ (prev - kDeg base t) + t.2.2.2.2) h.2
      dsimp only at hrec ⊢
      rw [hrec]
      have hpow : B ^ (prev - kDeg base t) * B ^ kDeg base t = B ^ prev := by
        rw [← pow_add, Nat.sub_add_cancel h.1]
      change (acc * B ^ (prev - kDeg base t) + t.2.2.2.2) * B ^ kDeg base t + _ =
        acc * B ^ prev + (t.2.2.2.2 * B ^ kDeg base t + _)
      rw [add_mul, mul_assoc, hpow]; ring

private theorem hornerLeaf_eq (B base : ℕ) (p : SparsePoly) (h : isDesc base p = true) :
    let res := hornerLeaf B base p
    res.1 * B ^ res.2 = (kronHom base (evalMv ℕ p)).eval B := by
  cases p with
  | nil => simp [hornerLeaf, evalMv]
  | cons t rest =>
      simp only [isDesc] at h
      simp only [hornerLeaf, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact hornerLeafAux_eq B base rest (kDeg base t) t.2.2.2.2 h

private theorem hornerLeafAux_snd (B base : ℕ) (p : SparsePoly) (prev acc : ℕ) :
    (hornerLeafAux B base p prev acc).2 = minDegLeafAux base prev p := by
  induction p generalizing prev acc with
  | nil => rfl
  | cons t rest ih => exact ih (kDeg base t) _

private theorem hornerLeaf_snd (B base : ℕ) (p : SparsePoly) :
    (hornerLeaf B base p).2 = minDegLeaf base p := by
  cases p with
  | nil => rfl
  | cons t rest => exact hornerLeafAux_snd B base rest (kDeg base t) t.2.2.2.2

private theorem hornerTreePair_snd (B base : ℕ) (t : SpTree) :
    (hornerTreePair B base t).2 = minDegTree base t := by
  induction t with
  | leaf p => exact hornerLeaf_snd B base p
  | node l r _ ihr =>
      simp only [hornerTreePair, minDegTree]
      exact ihr

private theorem hornerTreePair_eq (B base : ℕ) (t : SpTree) (h : isDescTree base t = true) :
    (hornerTreePair B base t).1 * B ^ (hornerTreePair B base t).2 =
      (kronHom base (evalMvTree ℕ t)).eval B := by
  induction t with
  | leaf p => exact hornerLeaf_eq B base p h
  | node l r ihl ihr =>
      simp only [isDescTree, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl := ihl h.1.1
      have hr := ihr h.1.2
      have hle : (hornerTreePair B base r).2 ≤ (hornerTreePair B base l).2 := by
        rw [hornerTreePair_snd, hornerTreePair_snd]; exact h.2
      simp only [hornerTreePair, evalMvTree, map_add, Polynomial.eval_add]
      rw [← hl, ← hr, fastPow_eq, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

theorem hornerTree_eq (B base : ℕ) (t : SpTree) (h : isDescTree base t = true) :
    hornerTree B base t = (kronHom base (evalMvTree ℕ t)).eval B := by
  unfold hornerTree
  dsimp only
  rw [fastPow_eq]
  exact hornerTreePair_eq B base t h

theorem listKronEval_eq (B base : ℕ) (p : SparsePoly) :
    listKronEval B base p = (kronHom base (evalMv ℕ p)).eval B := by
  induction p with
  | nil => simp [listKronEval, evalMv]
  | cons t rest ih =>
      simp only [listKronEval, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ih, kDeg, fastPow_eq]
      rfl

theorem listKronTree_eq (B base : ℕ) (t : SpTree) :
    listKronTree B base t = (kronHom base (evalMvTree ℕ t)).eval B := by
  induction t with
  | leaf p => exact listKronEval_eq B base p
  | node l r ihl ihr => simp [listKronTree, evalMvTree, map_add, Polynomial.eval_add, ihl, ihr]

private theorem base_digits_unique {base a0 a1 a2 b0 b1 b2 : ℕ}
    (ha0 : a0 < base) (ha1 : a1 < base) (hb0 : b0 < base) (hb1 : b1 < base)
    (heq : a0 + base * (a1 + base * a2) = b0 + base * (b1 + base * b2)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have hbpos : 0 < base := Nat.pos_of_ne_zero (by omega)
  have h0 : a0 = b0 := by
    have hm := congrArg (· % base) heq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] using hm
  have hq1 : a1 + base * a2 = b1 + base * b2 := by
    have hd := congrArg (· / base) heq
    simpa [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt ha0, Nat.div_eq_of_lt hb0] using hd
  have h1 : a1 = b1 := by
    have hm := congrArg (· % base) hq1
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] using hm
  have h2 : a2 = b2 := by
    have hd := congrArg (· / base) hq1
    simpa [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt hb1] using hd
  exact ⟨h0, h1, h2⟩

theorem kronHom_coeff_of_homogeneous {base d : ℕ} (hdb : d < base)
    (p : MvPolynomial (Fin 4) ℕ) (hp : p.IsHomogeneous d)
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = d) :
    (kronHom base p).coeff (e 0 + base * (e 1 + base * e 2)) = p.coeff e := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single e]
  · rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]; simp
  · intro b hb hne
    rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]
    have hneq : e 0 + base * (e 1 + base * e 2) ≠ b 0 + base * (b 1 + base * b 2) := by
      intro hkey
      have hbd := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hb)
      have ⟨h0, h1, h2⟩ := base_digits_unique (by omega : b 0 < base) (by omega : b 1 < base)
        (by omega : e 0 < base) (by omega : e 1 < base) hkey.symm
      apply hne; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · change b 3 = e 3; omega
    simp [hneq]
  · intro henot
    rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]
    simpa using MvPolynomial.notMem_support_iff.mp henot

theorem eq_of_kronHom_eq {base d : ℕ} (hdb : d < base)
    {p q : MvPolynomial (Fin 4) ℕ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hk : kronHom base p = kronHom base q) : p = q := by
  ext e
  by_cases he : e 0 + e 1 + e 2 + e 3 = d
  · rw [← kronHom_coeff_of_homogeneous hdb p hp e he,
        ← kronHom_coeff_of_homogeneous hdb q hq e he, hk]
  · have hp0 : p.coeff e = 0 := by by_contra hne; exact he (isHomogeneous_coeff_deg hp hne)
    have hq0 : q.coeff e = 0 := by by_contra hne; exact he (isHomogeneous_coeff_deg hq hne)
    rw [hp0, hq0]

theorem eq_of_kron_eval {base d B : ℕ} (hdb : d < base) (hB : 0 < B)
    {p q : MvPolynomial (Fin 4) ℕ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hp1 : (kronHom base p).eval 1 < B) (hq1 : (kronHom base q).eval 1 < B)
    (he : (kronHom base p).eval B = (kronHom base q).eval B) : p = q :=
  eq_of_kronHom_eq hdb hp hq (eval_injective_bounded B hB _ _ hp1 hq1 he)

private theorem eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (B : ℕ) :
    (∑ j ∈ s, f j).eval B = ∑ j ∈ s, (f j).eval B :=
  map_sum (Polynomial.evalRingHom B) f s

/-- Master ideal membership checker mod 7 via balanced-tree Kronecker evaluation over `ℕ`. -/
theorem kron_ideal_cert_mod7 {r : ℕ} (base k B : ℕ) (i : Fin 4)
    (hkb : k < base) (hB : 0 < B)
    (deg : Fin r → ℕ) (hdeg : ∀ j, deg j ≤ k)
    (gens lifts : Fin r → SpTree) (q : SpTree)
    (hg_deg : ∀ j, isDegTree (deg j) (gens j) = true)
    (hl_deg : ∀ j, isDegTree (k - deg j) (lifts j) = true)
    (hq_deg : isDegTree k q = true)
    (hg_desc : ∀ j, isDescTree base (gens j) = true)
    (hl_desc : ∀ j, isDescTree base (lifts j) = true)
    (hq_desc : isDescTree base q = true)
    (h1_lhs : (∑ j : Fin r, evalOneTree (lifts j) * evalOneTree (gens j)) < B)
    (h1_rhs : 1 + 7 * evalOneTree q < B)
    (heval : (∑ j : Fin r, hornerTree B base (lifts j) * hornerTree B base (gens j)) =
      fastPow B (kDegVar base i k) + 7 * hornerTree B base q) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
      Ideal.span (Set.range (fun j => evalMvTree (ZMod 7) (gens j))) := by
  let lhsN : MvPolynomial (Fin 4) ℕ := ∑ j : Fin r, evalMvTree ℕ (lifts j) * evalMvTree ℕ (gens j)
  let rhsN : MvPolynomial (Fin 4) ℕ := (MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q
  have hlhs_hom : lhsN.IsHomogeneous k := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have hmul := (evalMvTree_isHomogeneous ℕ (k - deg j) (lifts j) (hl_deg j)).mul
      (evalMvTree_isHomogeneous ℕ (deg j) (gens j) (hg_deg j))
    rwa [Nat.sub_add_cancel (hdeg j)] at hmul
  have hrhs_hom : rhsN.IsHomogeneous k := by
    have hxk : ((MvPolynomial.X i : MvPolynomial (Fin 4) ℕ) ^ k).IsHomogeneous k := by
      rw [MvPolynomial.X_pow_eq_monomial]
      apply MvPolynomial.isHomogeneous_monomial
      rw [exp_degree_eq]; fin_cases i <;> simp
    exact hxk.add (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ k q hq_deg) 7)
  have hlhs1 : (kronHom base lhsN).eval 1 < B := by
    simpa [lhsN, map_sum, map_mul, eval_sum_poly, Polynomial.eval_mul,
      kronHom_evalMvTree_eval_one] using h1_lhs
  have hrhs1 : (kronHom base rhsN).eval 1 < B := by
    have h7 : (kronHom base (7 • evalMvTree ℕ q)).eval 1 = 7 * evalOneTree q := by
      rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
        Nat.cast_id, kronHom_evalMvTree_eval_one]
    change (kronHom base ((MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q)).eval 1 < B
    rw [map_add, Polynomial.eval_add, kronHom_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, h7]
    exact h1_rhs
  have hev : (kronHom base lhsN).eval B = (kronHom base rhsN).eval B := by
    have hL : (kronHom base lhsN).eval B =
        ∑ j : Fin r, hornerTree B base (lifts j) * hornerTree B base (gens j) := by
      simp only [lhsN, map_sum, map_mul, eval_sum_poly, Polynomial.eval_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hornerTree_eq B base (lifts j) (hl_desc j), hornerTree_eq B base (gens j) (hg_desc j)]
    have hR : (kronHom base rhsN).eval B = fastPow B (kDegVar base i k) + 7 * hornerTree B base q := by
      have h7 : (kronHom base (7 • evalMvTree ℕ q)).eval B = 7 * hornerTree B base q := by
        rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
          Nat.cast_id, hornerTree_eq B base q hq_desc]
      change (kronHom base ((MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q)).eval B = _
      rw [map_add, Polynomial.eval_add, kronHom_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
        fastPow_eq, h7]
    rw [hL, hR, heval]
  have hN : lhsN = rhsN := eq_of_kron_eval hkb hB hlhs_hom hrhs_hom hlhs1 hrhs1 hev
  have hZ7 := congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN
  have h7zero : (7 : ZMod 7) = 0 := by decide
  simp only [lhsN, rhsN, map_sum, map_mul, map_add, map_pow, MvPolynomial.map_X,
    map_nsmul, map_evalMvTree] at hZ7
  have hsmul0 : (7 : ℕ) • evalMvTree (ZMod 7) q = 0 := by
    rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) 7,
      show ((7 : ℕ) : ZMod 7) = 0 from h7zero, map_zero, zero_mul]
  rw [hsmul0, add_zero] at hZ7
  rw [← hZ7]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

end KroneckerSoundness

/-! ## 4. Determinant Lift Lemma (`det(I + 7A) ≡ 1 (mod 7)`) for Nullstellensatz -/

noncomputable section DeterminantLift

private def truncMul (p : MvPolynomial (Fin 4) ℤ) (d D : ℕ) : MvPolynomial (Fin 4) ℤ :=
  if d ≤ D then MvPolynomial.homogeneousComponent (D - d) p else 0

private theorem homogeneousComponent_mul_of_isHomogeneous {p q : MvPolynomial (Fin 4) ℤ} {d D : ℕ}
    (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent D (p * q) = truncMul p d D * q := by
  have htr_hom : (truncMul p d D * q).IsHomogeneous D := by
    unfold truncMul
    split_ifs with hle
    · have hmul := (MvPolynomial.homogeneousComponent_isHomogeneous (D - d) p).mul hq
      rwa [Nat.sub_add_cancel hle] at hmul
    · rw [zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hm
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hqx : q.coeff x.2 = 0
    · simp [hqx]
    · have hdx2 := isHomogeneous_coeff_deg hq hqx
      have hdm : m 0 + m 1 + m 2 + m 3 = D := by rw [← exp_degree_eq]; exact hm
      have hsum : (x.1 0 + x.1 1 + x.1 2 + x.1 3) + (x.2 0 + x.2 1 + x.2 2 + x.2 3) = D := by
        have h0 := congrFun (congrArg DFunLike.coe hx) 0
        have h1 := congrFun (congrArg DFunLike.coe hx) 1
        have h2 := congrFun (congrArg DFunLike.coe hx) 2
        have h3 := congrFun (congrArg DFunLike.coe hx) 3
        simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1 h2 h3
        omega
      have hle : d ≤ D := by omega
      have hdx1 : x.1.degree = D - d := by rw [exp_degree_eq]; omega
      simp only [truncMul, hle, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent, hdx1]
  · symm
    by_contra hne
    exact hm (by rw [exp_degree_eq]; exact isHomogeneous_coeff_deg htr_hom hne)

/-- If `f_1, …, f_r ∈ ℤ[a,b,c,d]` are homogeneous and mod `7` their ideal contains `x_i^k`
for all `i : Fin 4`, then over every characteristic-0 field `K`, EVERY degree-`D` monomial
(`D = 4*(k-1)+1`) is an explicit homogeneous `K`-polynomial combination `∑ j, q j * f j`. -/
theorem degD_homog_mem_ideal_of_mod7_powers {r : ℕ} {f : Fin r → MvPolynomial (Fin 4) ℤ}
    {deg : Fin r → ℕ} (hf : ∀ j, (f j).IsHomogeneous (deg j))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ j, deg j ≤ 4 * (k - 1) + 1)
    (hmem : ∀ i : Fin 4,
      (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j))))
    {K : Type*} [Field K] [CharZero K]
    (e0 : Exp) (he0 : e0 0 + e0 1 + e0 2 + e0 3 = 4 * (k - 1) + 1) :
    ∃ q : Fin r → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (4 * (k - 1) + 1 - deg j)) ∧
      monomial e0 (1 : K) = ∑ j : Fin r, q j * MvPolynomial.map (Int.castRingHom K) (f j) := by
  let D : ℕ := 4 * (k - 1) + 1
  let MonD := { e : Exp // e 0 + e 1 + e 2 + e 3 = D }
  let _ : DecidableEq MonD := Classical.decEq MonD
  let _ : Fintype MonD := by
    let emb : MonD ↪ (Fin 4 → Fin (D + 1)) :=
      ⟨fun e i => ⟨e.1 i, by have h := e.2; fin_cases i <;> dsimp at * <;> omega⟩,
       fun a b hab => by
        apply Subtype.ext; ext i
        simpa using congrArg Fin.val (congrFun hab i)⟩
    exact Fintype.ofInjective emb emb.injective
  have hmod7 : ∀ e : MonD,
      (monomial e.1 (1 : ZMod 7)) ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j))) := by
    intro e
    have hpig : ∃ i : Fin 4, k ≤ e.1 i := by
      by_contra hall
      push Not at hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      have hsum := e.2; omega
    obtain ⟨i, hi⟩ := hpig
    have hpow : (monomial e.1 (1 : ZMod 7)) =
        monomial (e.1 - Finsupp.single i k) (1 : ZMod 7) * (MvPolynomial.X i) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun m => monomial m (1 : ZMod 7)) ?_
      ext j
      change e.1 j = e.1 j - Finsupp.single i k j + Finsupp.single i k j
      by_cases hji : i = j
      · subst hji; simp [Nat.sub_add_cancel hi]
      · simp [hji]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (hmem i)
  have hlift : ∀ e : MonD, ∃ (c : Fin r → MvPolynomial (Fin 4) ℤ) (rem : MvPolynomial (Fin 4) ℤ),
      monomial e.1 (1 : ℤ) - ∑ j : Fin r, c j * f j = (7 : ℤ) • rem := by
    intro e
    have he := hmod7 e
    rw [Ideal.mem_span_range_iff_exists_fun] at he
    obtain ⟨c7, hc7⟩ := he
    let liftZ : MvPolynomial (Fin 4) (ZMod 7) → MvPolynomial (Fin 4) ℤ :=
      fun p => ∑ m ∈ p.support, monomial m ((p.coeff m).val : ℤ)
    have hliftZ_map : ∀ p, MvPolynomial.map (Int.castRingHom (ZMod 7)) (liftZ p) = p := by
      intro p
      simp only [liftZ, map_sum, map_monomial, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact p.as_sum.symm
    let cZ : Fin r → MvPolynomial (Fin 4) ℤ := fun j => liftZ (c7 j)
    let diff : MvPolynomial (Fin 4) ℤ := monomial e.1 (1 : ℤ) - ∑ j : Fin r, cZ j * f j
    have hdiff0 : MvPolynomial.map (Int.castRingHom (ZMod 7)) diff = 0 := by
      simp only [diff, map_sub, map_monomial, map_one, map_sum, map_mul, cZ, hliftZ_map, hc7, sub_self]
    have hdiv7 : ∀ m : Exp, (7 : ℤ) ∣ diff.coeff m := by
      intro m
      have hm := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 7) => p.coeff m) hdiff0
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm
    refine ⟨cZ, ∑ m ∈ diff.support, monomial m (diff.coeff m / 7), ?_⟩
    ext m
    change diff.coeff m = _
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_finset_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hms
    · exact (Int.mul_ediv_cancel' (hdiv7 m)).symm
    · push Not at hms; rw [hms, mul_zero]
  choose cOf remOf hrel using hlift
  let M : Matrix MonD MonD ℤ := fun e e' => (if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1
  let MK : Matrix MonD MonD K := M.map (Int.castRingHom K)
  have hM_poly : ∀ e : MonD,
      ∑ e' : MonD, MK e e' • monomial e'.1 (1 : K) =
        ∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
          MvPolynomial.map (Int.castRingHom K) (f j) := by
    intro e
    have hD_rel := congrArg (MvPolynomial.homogeneousComponent D) (hrel e)
    have hmonD : MvPolynomial.homogeneousComponent D (monomial e.1 (1 : ℤ)) = monomial e.1 (1 : ℤ) := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
      by_cases hmeq : e.1 = m
      · subst hmeq
        have hdm : e.1.degree = D := by rw [exp_degree_eq]; exact e.2
        simp [hdm]
      · simp [hmeq]
    have hremD : MvPolynomial.homogeneousComponent D (remOf e) =
        ∑ e' : MonD, monomial e'.1 ((remOf e).coeff e'.1) := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, coeff_finset_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases hm : m 0 + m 1 + m 2 + m 3 = D
      · have hwm : m.degree = D := by rw [exp_degree_eq]; exact hm
        simp only [hwm, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb; simp [show b.1 ≠ m from fun hEq => hb (Subtype.ext hEq)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hwm : m.degree ≠ D := by rw [exp_degree_eq]; exact hm
        simp only [hwm, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro b _
        simp [show b.1 ≠ m from fun hEq => hm (hEq ▸ b.2)]
    simp only [map_sub, map_sum, map_zsmul, hmonD, homogeneousComponent_mul_of_isHomogeneous (hf _)] at hD_rel
    rw [hremD] at hD_rel
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom K)) hD_rel
    simp only [map_sub, map_sum, map_mul, map_zsmul, map_monomial, map_one] at hmap
    have hsub : monomial e.1 (1 : K) -
        (7 : ℤ) • ∑ e' : MonD, monomial e'.1 ((Int.castRingHom K) ((remOf e).coeff e'.1)) =
        ∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
          MvPolynomial.map (Int.castRingHom K) (f j) := by
      rw [← hmap]; abel
    rw [← hsub, Finset.smul_sum]
    have hLHS : ∑ e' : MonD, MK e e' • monomial e'.1 (1 : K) =
        (∑ e' : MonD, (if e = e' then (1 : K) else 0) • monomial e'.1 (1 : K)) -
        ∑ e' : MonD, (7 : ℤ) • monomial e'.1 ((Int.castRingHom K) ((remOf e).coeff e'.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      change ((Int.castRingHom K) ((if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1)) •
          monomial e'.1 (1 : K) = _
      rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, zsmul_eq_mul, Int.cast_ofNat, ← map_sub]
      congr 1
      rw [map_sub, map_mul]
      split_ifs <;> simp <;> ring
    rw [hLHS]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe; simp [Ne.symm hbe]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hdet7 : (M.det : ZMod 7) = 1 := by
    change (Int.castRingHom (ZMod 7)) M.det = 1
    rw [RingHom.map_det]
    have hM7 : (Int.castRingHom (ZMod 7)).mapMatrix M = 1 := by
      ext e e'
      change (Int.castRingHom (ZMod 7)) ((if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1) =
        (1 : Matrix MonD MonD (ZMod 7)) e e'
      rw [map_sub, map_mul, Matrix.one_apply]
      have h7 : (Int.castRingHom (ZMod 7)) (7 : ℤ) = 0 := by decide
      rw [h7, zero_mul, sub_zero]
      split_ifs <;> simp
    rw [hM7, Matrix.det_one]
  have hdetZ : M.det ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hdet7
    exact (by decide : (0 : ZMod 7) ≠ 1) hdet7
  have hdetK : MK.det ≠ 0 := by
    change ((Int.castRingHom K).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  let e0' : MonD := ⟨e0, he0⟩
  refine ⟨fun j => ∑ e : MonD, MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D),
    ?_, ?_⟩
  · intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    have htr : (truncMul (cOf e j) (deg j) D).IsHomogeneous (D - deg j) := by
      unfold truncMul
      have hle : deg j ≤ D := hdeg j
      simp only [hle, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous (D - deg j) (cOf e j)
    have hmap : (MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)).IsHomogeneous (D - deg j) :=
      htr.map (Int.castRingHom K)
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (MK⁻¹ e0' e)).mul hmap
  · have hlin : ∑ e : MonD, MK⁻¹ e0' e • (∑ e' : MonD, MK e e' • monomial e'.1 (1 : K)) =
        ∑ e : MonD, MK⁻¹ e0' e •
          (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
            MvPolynomial.map (Int.castRingHom K) (f j)) :=
      Finset.sum_congr rfl fun e _ => congrArg (MK⁻¹ e0' e • ·) (hM_poly e)
    have hL : ∑ e : MonD, MK⁻¹ e0' e • (∑ e' : MonD, MK e e' • monomial e'.1 (1 : K)) =
        monomial e0 (1 : K) := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoll : ∀ e' : MonD,
          ∑ e : MonD, (MK⁻¹ e0' e * MK e e') • monomial e'.1 (1 : K) =
            (MK⁻¹ * MK) e0' e' • monomial e'.1 (1 : K) := fun e' => by
        rw [← Finset.sum_smul]; rfl
      simp_rw [hcoll, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetK), Matrix.one_apply]
      rw [Finset.sum_eq_single e0']
      · simp [e0']
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hR : ∑ e : MonD, MK⁻¹ e0' e •
          (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
            MvPolynomial.map (Int.castRingHom K) (f j)) =
        ∑ j : Fin r,
          (∑ e : MonD, MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
            MvPolynomial.map (Int.castRingHom K) (f j) := by
      calc
        ∑ e : MonD, MK⁻¹ e0' e •
            (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
              MvPolynomial.map (Int.castRingHom K) (f j))
          = ∑ e : MonD, ∑ j : Fin r,
              (MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
                MvPolynomial.map (Int.castRingHom K) (f j) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => (smul_mul_assoc _ _ _).symm
        _ = ∑ j : Fin r, ∑ e : MonD,
              (MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
                MvPolynomial.map (Int.castRingHom K) (f j) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [← hL, hlin, hR]

/-- If `f_1, …, f_r ∈ ℤ[a,b,c,d]` are homogeneous and mod `7` their ideal contains `x_i^k`
for all `i : Fin 4`, then over every characteristic-0 field `K`, `(f_1, …, f_r)` has no
nontrivial common zero in `K^4`. -/
theorem no_proj_zero_of_mod7_powers {r : ℕ} {f : Fin r → MvPolynomial (Fin 4) ℤ}
    {deg : Fin r → ℕ} (hf : ∀ j, (f j).IsHomogeneous (deg j))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ j, deg j ≤ 4 * (k - 1) + 1)
    (hmem : ∀ i : Fin 4,
      (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j)))) :
    ∀ {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K),
      (∀ j : Fin r, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (f j)) = 0) →
      x = 0 := by
  intro K _ _ x hzero
  let D : ℕ := 4 * (k - 1) + 1
  ext i
  have hi_deg : (Finsupp.single i D) 0 + (Finsupp.single i D) 1 +
      (Finsupp.single i D) 2 + (Finsupp.single i D) 3 = D := by
    fin_cases i <;> simp
  obtain ⟨q, _, hq⟩ := degD_homog_mem_ideal_of_mod7_powers hf hk hdeg hmem (K := K) (Finsupp.single i D) hi_deg
  have hev := congrArg (MvPolynomial.eval x) hq
  simp only [← MvPolynomial.X_pow_eq_monomial, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_sum, MvPolynomial.eval_mul, hzero, mul_zero, Finset.sum_const_zero] at hev
  exact eq_zero_of_pow_eq_zero hev

end DeterminantLift

/-! ## 5. Concrete Small-Integer Seed `seedZ` and Mod-7 / Exact-ℤ Representations -/

def seedZ (i : Fin 45) : ℤ :=
  match i.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (2 : ℤ) | 3 => (2 : ℤ) | 4 => (1 : ℤ) | 5 => (0 : ℤ) | 6 => (1 : ℤ) | 7 => (0 : ℤ) | 8 => (0 : ℤ) | 9 => (-1 : ℤ) | 10 => (0 : ℤ) | 11 => (1 : ℤ) | 12 => (-1 : ℤ) | 13 => (-1 : ℤ) | 14 => (1 : ℤ) | 15 => (0 : ℤ) | 16 => (1 : ℤ) | 17 => (-1 : ℤ) | 18 => (1 : ℤ) | 19 => (-1 : ℤ) | 20 => (0 : ℤ) | 21 => (1 : ℤ) | 22 => (-1 : ℤ) | 23 => (0 : ℤ) | 24 => (1 : ℤ) | 25 => (0 : ℤ) | 26 => (-1 : ℤ) | 27 => (0 : ℤ) | 28 => (0 : ℤ) | 29 => (1 : ℤ) | 30 => (1 : ℤ) | 31 => (0 : ℤ) | 32 => (-1 : ℤ) | 33 => (0 : ℤ) | 34 => (-1 : ℤ) | 35 => (1 : ℤ) | 36 => (1 : ℤ) | 37 => (0 : ℤ) | 38 => (1 : ℤ) | 39 => (0 : ℤ) | 40 => (0 : ℤ) | 41 => (1 : ℤ) | 42 => (1 : ℤ) | 43 => (1 : ℤ) | 44 => (1 : ℤ) | _ => 0

theorem seed_chartDelta : chartDelta seedZ = 1 := by decide

noncomputable section SeedPolys

def seedQ1 : MvPolynomial (Fin 4) ℤ := polyQ1 seedZ
def seedQ2 : MvPolynomial (Fin 4) ℤ := polyQ2 seedZ
def seedG2 : MvPolynomial (Fin 4) ℤ := polyG2 seedZ
def seedA  : MvPolynomial (Fin 4) ℤ := polyA seedZ
def seedB  : MvPolynomial (Fin 4) ℤ := polyB seedZ
def seedCurveH : MvPolynomial (Fin 4) ℤ := polyCurveH seedZ
def seedH  : MvPolynomial (Fin 4) ℤ := psiPoly seedZ

def seedMinor (i j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.pderiv i seedQ2 * MvPolynomial.pderiv j seedCurveH -
    MvPolynomial.pderiv j seedQ2 * MvPolynomial.pderiv i seedCurveH

theorem seedQ1_homog : seedQ1.IsHomogeneous 2 := polyQ1_isHomogeneous seedZ
theorem seedQ2_homog : seedQ2.IsHomogeneous 2 := polyQ2_isHomogeneous seedZ
theorem seedG2_homog : seedG2.IsHomogeneous 4 := polyG2_isHomogeneous seedZ
theorem seedA_homog : seedA.IsHomogeneous 3 := polyA_isHomogeneous seedZ
theorem seedB_homog : seedB.IsHomogeneous 3 := polyB_isHomogeneous seedZ
theorem seedCurveH_homog : seedCurveH.IsHomogeneous 3 := polyCurveH_isHomogeneous seedZ
theorem seedH_homog : seedH.IsHomogeneous 6 := psiPoly_isHomogeneous seedZ
theorem seed3Q1sq_homog : ((3 : ℤ) • seedQ1 ^ 2).IsHomogeneous 4 :=
  isHomogeneous_zsmul (by simpa using seedQ1_homog.pow 2) 3
theorem seedDH_homog (i : Fin 4) : (MvPolynomial.pderiv i seedH).IsHomogeneous 5 :=
  pderiv_isHomogeneous seedH_homog i
theorem seedMinor_homog (i j : Fin 4) : (seedMinor i j).IsHomogeneous 3 := by
  unfold seedMinor
  have h1 := (pderiv_isHomogeneous seedQ2_homog i).mul (pderiv_isHomogeneous seedCurveH_homog j)
  have h2 := (pderiv_isHomogeneous seedQ2_homog j).mul (pderiv_isHomogeneous seedCurveH_homog i)
  exact h1.sub h2

end SeedPolys

def spZ_Q1 : SparsePolyZ := [(0,0,0,2,(1 : ℤ)), (0,0,1,1,(-1 : ℤ)), (0,0,2,0,(2 : ℤ)), (0,2,0,0,(2 : ℤ)), (2,0,0,0,(1 : ℤ))]
def spZ_Q2_tail : SparsePolyZ := [(0,0,1,1,(1 : ℤ)), (2,0,0,0,(-1 : ℤ))]
def spZ_Q2 : SparsePolyZ := (1, 1, 0, 0, (1 : ℤ)) :: spZ_Q2_tail
def spZ_g2 : SparsePolyZ := [(0,0,1,3,(1 : ℤ)), (0,0,2,2,(-1 : ℤ)), (0,0,3,1,(-1 : ℤ)), (0,0,4,0,(1 : ℤ)), (0,2,1,1,(1 : ℤ)), (0,2,2,0,(-1 : ℤ)),
    (0,4,0,0,(1 : ℤ)), (1,1,0,2,(-1 : ℤ)), (1,1,2,0,(1 : ℤ)), (1,3,0,0,(-1 : ℤ)), (2,0,1,1,(1 : ℤ)), (2,2,0,0,(-1 : ℤ))]
def spZ_A  : SparsePolyZ := [(0,1,0,2,(1 : ℤ)), (0,1,1,1,(1 : ℤ)), (0,3,0,0,(-1 : ℤ)), (1,0,1,1,(-1 : ℤ)), (1,0,2,0,(1 : ℤ)), (3,0,0,0,(1 : ℤ))]
def spZ_B  : SparsePolyZ := [(0,0,1,2,(1 : ℤ)), (0,2,0,1,(1 : ℤ)), (0,2,1,0,(1 : ℤ)), (2,0,0,1,(1 : ℤ)), (2,0,1,0,(1 : ℤ))]
def spZ_h  : SparsePolyZ := spZ_A ++ spZ_B
def spZ_3Q1sq : SparsePolyZ := scaleSpZ 3 (mulSpZ spZ_Q1 spZ_Q1)
def spZ_2A    : SparsePolyZ := scaleSpZ 2 spZ_A
def spZ_m2B   : SparsePolyZ := scaleSpZ (-2) spZ_B

def spZToMod7 : SparsePolyZ → SparsePoly
  | [] => []
  | (e0, e1, e2, e3, c) :: rest => (e0, e1, e2, e3, (c % 7).toNat) :: spZToMod7 rest

def sp_Q1 : SpTree := SpTree.leaf [(0,0,2,0,2), (0,0,1,1,6), (0,2,0,0,2), (2,0,0,0,1), (0,0,0,2,1)]
def sp_Q2 : SpTree := SpTree.leaf [(0,0,1,1,1), (1,1,0,0,1), (2,0,0,0,6)]
def sp_g2 : SpTree := SpTree.leaf [(0,0,4,0,1), (0,0,3,1,6), (0,2,2,0,6), (1,1,2,0,1), (0,0,2,2,6), (0,2,1,1,1), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,1), (1,3,0,0,6), (2,2,0,0,6), (1,1,0,2,6)]
def sp_A  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,1,1,1,1), (1,0,1,1,6), (0,3,0,0,6), (0,1,0,2,1), (3,0,0,0,1)]
def sp_B  : SpTree := SpTree.leaf [(0,2,1,0,1), (2,0,1,0,1), (0,0,1,2,1), (0,2,0,1,1), (2,0,0,1,1)]
def sp_h  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,2,1,0,1), (0,1,1,1,1), (2,0,1,0,1), (1,0,1,1,6), (0,0,1,2,1), (0,3,0,0,6), (0,2,0,1,1), (0,1,0,2,1), (3,0,0,0,1), (2,0,0,1,1)]
def sp_H  : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,1), (0,0,5,1,3), (0,2,4,0,3), (1,1,4,0,1), (2,0,4,0,5), (0,0,4,2,3), (0,2,3,1,3), (1,1,3,1,2), (2,0,3,1,1), (0,4,2,0,2), (1,3,2,0,4), (2,2,2,0,3), (0,2,2,2,2), (3,1,2,0,6), (1,1,2,2,6), (2,0,2,2,2)]) (SpTree.node (SpTree.leaf [(0,0,2,4,2), (0,4,1,1,6), (1,3,1,1,2), (2,2,1,1,3), (0,2,1,3,2), (3,1,1,1,3), (1,1,1,3,5), (4,0,1,1,6), (2,0,1,3,5), (0,0,1,5,4), (0,6,0,0,2), (1,5,0,0,1), (2,4,0,0,3), (0,4,0,2,2), (3,3,0,0,5), (2,2,0,2,2)]) (SpTree.leaf [(3,1,0,2,3), (6,0,0,0,2), (4,0,0,2,2), (2,0,0,4,3), (0,0,0,6,1)]))
def sp_3Q1sq : SpTree := SpTree.leaf [(0,0,4,0,5), (0,0,3,1,2), (0,2,2,0,3), (2,0,2,0,5), (0,0,2,2,1), (0,2,1,1,2), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,5), (2,2,0,0,5), (0,2,0,2,5), (4,0,0,0,3), (2,0,0,2,6), (0,0,0,4,3)]
def sp_2A    : SpTree := SpTree.leaf [(1,0,2,0,2), (0,1,1,1,2), (1,0,1,1,5), (0,3,0,0,5), (0,1,0,2,2), (3,0,0,0,2)]
def sp_m2B   : SpTree := SpTree.leaf [(0,2,1,0,5), (2,0,1,0,5), (0,0,1,2,5), (0,2,0,1,5), (2,0,0,1,5)]
def q_3Q1sq  : SpTree := SpTree.leaf [(0,0,4,0,1), (0,0,3,1,10), (0,2,2,0,3), (2,0,2,0,1), (0,0,2,2,17), (0,2,1,1,10), (2,0,1,1,5), (0,0,1,3,5), (0,4,0,0,1), (2,2,0,0,1), (0,2,0,2,1)]
def q_H      : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,1), (0,0,5,1,10), (0,2,4,0,3), (2,0,4,0,2), (0,0,4,2,33), (0,2,3,1,21), (1,1,3,1,1), (2,0,3,1,17), (0,0,3,3,42), (0,4,2,0,4), (1,3,2,0,2), (2,2,2,0,10), (0,2,2,2,36), (1,1,2,2,2), (4,0,2,0,2), (2,0,2,2,29)]) (SpTree.node (SpTree.leaf [(0,0,2,4,17), (0,4,1,1,13), (1,3,1,1,11), (2,2,1,1,15), (0,2,1,3,12), (1,1,1,3,2), (4,0,1,1,6), (2,0,1,3,7), (0,0,1,5,2), (0,6,0,0,6), (2,4,0,0,3), (0,4,0,2,4), (3,3,0,0,7), (4,2,0,0,6), (2,2,0,2,4), (0,2,0,4,1)]) (SpTree.leaf [(3,1,0,2,5), (4,0,0,2,1)]))
def q_h      : SpTree := SpTree.leaf []
def q_2A     : SpTree := SpTree.leaf [(1,0,1,1,1), (0,3,0,0,1)]
def q_m2B    : SpTree := SpTree.leaf []

def sp_minor_0 : SpTree := SpTree.leaf [(1,0,2,0,6), (0,2,1,0,2), (1,1,1,0,3), (0,1,1,1,1), (2,0,1,0,5), (1,0,1,1,6), (0,3,0,0,4), (1,2,0,0,6), (0,2,0,1,2), (1,1,0,1,3), (0,1,0,2,1), (3,0,0,0,4), (2,0,0,1,5), (1,0,0,2,5)]
def q_minor_0  : SpTree := SpTree.leaf [(1,1,1,0,3), (2,0,1,0,1), (1,0,1,1,6), (0,3,0,0,2), (1,2,0,0,30), (1,1,0,1,3), (3,0,0,0,2), (2,0,0,1,1), (1,0,0,2,1)]
def sp_minor_1 : SpTree := SpTree.leaf [(0,0,2,1,6), (1,1,1,0,2), (2,0,1,0,3), (1,0,1,1,5), (0,0,1,2,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,1), (2,1,0,0,1), (1,1,0,1,4), (0,1,0,2,1), (3,0,0,0,5), (2,0,0,1,6), (1,0,0,2,3)]
def q_minor_1  : SpTree := SpTree.leaf [(2,0,1,0,3), (1,0,1,1,1), (0,0,1,2,5), (1,2,0,0,1), (1,1,0,1,2), (3,0,0,0,1), (2,0,0,1,12), (1,0,0,2,3)]
def sp_minor_2 : SpTree := SpTree.leaf [(0,0,3,0,6), (1,0,2,0,5), (0,0,2,1,1), (0,2,1,0,1), (1,1,1,0,4), (0,1,1,1,2), (2,0,1,0,6), (1,0,1,1,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,2), (2,1,0,0,1), (1,1,0,1,3), (3,0,0,0,5)]
def q_minor_2  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,0,2,1,5), (1,1,1,0,2), (2,0,1,0,12), (1,0,1,1,5), (1,2,0,0,1), (1,1,0,1,3), (3,0,0,0,1)]
def sp_minor_3 : SpTree := SpTree.leaf [(0,1,1,1,5), (2,0,1,0,2), (0,0,1,2,6), (1,2,0,0,1), (0,2,0,1,3), (1,1,0,1,1), (0,1,0,2,5), (3,0,0,0,1), (2,0,0,1,6), (1,0,0,2,1), (0,0,0,3,6)]
def q_minor_3  : SpTree := SpTree.leaf [(0,1,1,1,1), (0,2,0,1,15), (0,1,0,2,1)]
def sp_minor_4 : SpTree := SpTree.leaf [(0,1,2,0,5), (0,0,2,1,6), (0,2,1,0,3), (1,1,1,0,1), (0,1,1,1,5), (2,0,1,0,6), (1,0,1,1,2), (0,0,1,2,6), (1,2,0,0,1), (1,1,0,1,2), (3,0,0,0,1)]
def q_minor_4  : SpTree := SpTree.leaf [(0,1,2,0,1), (0,2,1,0,15), (0,1,1,1,1)]
def sp_minor_5 : SpTree := SpTree.leaf [(1,0,2,0,5), (0,2,1,0,6), (2,0,1,0,6), (0,0,1,2,1), (0,2,0,1,1), (0,1,0,2,2), (2,0,0,1,1)]
def q_minor_5  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,1,1,1,1), (1,0,1,1,6), (0,0,1,2,1)]
def sp_dH_0 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,1), (1,0,4,0,3), (0,1,3,1,2), (1,0,3,1,2), (0,3,2,0,4), (1,2,2,0,6), (2,1,2,0,4), (0,1,2,2,6), (1,0,2,2,4), (0,3,1,1,2), (1,2,1,1,6), (2,1,1,1,2), (0,1,1,3,5), (3,0,1,1,3), (1,0,1,3,3), (0,5,0,0,1)]) (SpTree.leaf [(1,4,0,0,6), (2,3,0,0,1), (1,2,0,2,4), (2,1,0,2,2), (5,0,0,0,5), (3,0,0,2,1), (1,0,0,4,6)])
def q_dH_0  : SpTree := SpTree.leaf [(1,0,4,0,1), (2,1,2,0,2), (2,1,1,1,1), (3,0,1,1,3), (1,0,1,3,1), (2,3,0,0,2), (2,1,0,2,1), (5,0,0,0,1), (3,0,0,2,1)]
def sp_dH_1 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,6), (1,0,4,0,1), (0,1,3,1,6), (1,0,3,1,2), (0,3,2,0,1), (1,2,2,0,5), (2,1,2,0,6), (0,1,2,2,4), (3,0,2,0,6), (1,0,2,2,6), (0,3,1,1,3), (1,2,1,1,6), (2,1,1,1,6), (0,1,1,3,4), (3,0,1,1,3), (1,0,1,3,5)]) (SpTree.leaf [(0,5,0,0,5), (1,4,0,0,5), (2,3,0,0,5), (0,3,0,2,1), (3,2,0,0,1), (2,1,0,2,4), (3,0,0,2,3)])
def q_dH_1  : SpTree := SpTree.leaf [(0,3,2,0,1), (1,2,2,0,1), (0,3,1,1,3), (0,5,0,0,1), (2,3,0,0,1), (0,3,0,2,1), (3,2,0,0,2)]
def sp_dH_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,6), (0,0,4,1,1), (0,2,3,0,5), (1,1,3,0,4), (2,0,3,0,6), (0,0,3,2,5), (0,2,2,1,2), (1,1,2,1,6), (2,0,2,1,3), (0,4,1,0,4), (1,3,1,0,1), (2,2,1,0,6), (0,2,1,2,4), (3,1,1,0,5), (1,1,1,2,5), (2,0,1,2,4)]) (SpTree.leaf [(0,0,1,4,4), (0,4,0,1,6), (1,3,0,1,2), (2,2,0,1,3), (0,2,0,3,2), (3,1,0,1,3), (1,1,0,3,5), (4,0,0,1,6), (2,0,0,3,5), (0,0,0,5,4)])
def q_dH_2  : SpTree := SpTree.leaf [(0,0,4,1,2), (0,2,3,0,1), (2,0,3,0,2), (0,0,3,2,1), (0,2,2,1,1), (1,3,1,0,1), (3,1,1,0,1), (1,1,1,2,1)]
def sp_dH_3 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,3), (0,0,4,1,6), (0,2,3,0,3), (1,1,3,0,2), (2,0,3,0,1), (0,2,2,1,4), (1,1,2,1,5), (2,0,2,1,4), (0,0,2,3,1), (0,4,1,0,6), (1,3,1,0,2), (2,2,1,0,3), (0,2,1,2,6), (3,1,1,0,3), (1,1,1,2,1), (4,0,1,0,6)]) (SpTree.leaf [(2,0,1,2,1), (0,0,1,4,6), (0,4,0,1,4), (2,2,0,1,4), (3,1,0,1,6), (4,0,0,1,4), (2,0,0,3,5), (0,0,0,5,6)])
def q_dH_3  : SpTree := SpTree.leaf [(1,1,2,1,1), (0,0,2,3,1), (1,1,1,2,2), (2,0,1,2,2), (0,0,1,4,2), (2,0,0,3,1)]

noncomputable section SeedIdentities

private theorem evalMvZ_filter_ne_zero (l : SparsePolyZ) :
    evalMvZ ℤ (l.filter (fun t => t.2.2.2.2 != 0)) = evalMvZ ℤ l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [List.filter_cons, evalMvZ]
      by_cases hc : c = 0
      · subst hc; simp [ih]
      · have hne : (c != 0) = true := bne_iff_ne.mpr hc
        simp only [hne, ↓reduceIte, evalMvZ, ih]

private theorem sum_monomial_eq_evalMvZ {n : ℕ} (mons : Fin n → Tuple) (coeff : Fin n → ℤ)
    (p : SparsePolyZ)
    (h : (List.ofFn (fun i : Fin n => (mons i 0, mons i 1, mons i 2, mons i 3, coeff i))).filter
      (fun t => t.2.2.2.2 != 0) = p) :
    (∑ i : Fin n, monomial (toExp (mons i)) (coeff i)) = evalMvZ ℤ p := by
  rw [← h, evalMvZ_filter_ne_zero]
  have hsum : (∑ i : Fin n, monomial (toExp (mons i)) (coeff i)) =
      (List.ofFn (fun i : Fin n => monomial (toExp (mons i)) (coeff i))).sum := by
    rw [Fin.sum_univ_def, List.ofFn_eq_map]
  rw [hsum]
  suffices ∀ (l : List (Fin n)),
      (l.map (fun i => monomial (toExp (mons i)) (coeff i))).sum =
      evalMvZ ℤ (l.map (fun i => (mons i 0, mons i 1, mons i 2, mons i 3, coeff i))) by
    simpa [List.ofFn_eq_map] using this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, evalMvZ, ih, Int.cast_id]
      have ht : ![mons i 0, mons i 1, mons i 2, mons i 3] = mons i := by
        funext k; fin_cases k <;> rfl
      rw [ht]

private theorem eq_evalMvZ_Q1 : seedQ1 = evalMvZ ℤ spZ_Q1 :=
  sum_monomial_eq_evalMvZ Q1Mons (fun i => seedZ ⟨i.val, by omega⟩) spZ_Q1 (by decide)

private theorem eq_evalMvZ_Q2 : seedQ2 = evalMvZ ℤ spZ_Q2 := by
  change monomial (toExp ![1, 1, 0, 0]) (1 : ℤ) +
    (∑ i : Fin 5, monomial (toExp (Q2Mons i)) (seedZ ⟨5 + i.val, by omega⟩)) =
    evalMvZ ℤ ((1, 1, 0, 0, (1 : ℤ)) :: spZ_Q2_tail)
  rw [sum_monomial_eq_evalMvZ Q2Mons (fun i => seedZ ⟨5 + i.val, by omega⟩) spZ_Q2_tail (by decide)]
  rfl

private theorem eq_evalMvZ_g2 : seedG2 = evalMvZ ℤ spZ_g2 :=
  sum_monomial_eq_evalMvZ g2Mons (fun i => seedZ ⟨10 + i.val, by omega⟩) spZ_g2 (by decide)

private theorem eq_evalMvZ_A : seedA = evalMvZ ℤ spZ_A :=
  sum_monomial_eq_evalMvZ AMons (fun i => seedZ ⟨29 + i.val, by omega⟩) spZ_A (by decide)

private theorem eq_evalMvZ_B : seedB = evalMvZ ℤ spZ_B :=
  sum_monomial_eq_evalMvZ BMons (fun i => seedZ ⟨37 + i.val, by omega⟩) spZ_B (by decide)

private theorem eq_evalMvZ_h : seedCurveH = evalMvZ ℤ spZ_h := by
  change seedA + seedB = evalMvZ ℤ spZ_h
  rw [eq_evalMvZ_A, eq_evalMvZ_B, spZ_h, evalMvZ_append]

private theorem eq_evalMvZ_2A : (2 : ℤ) • seedA = evalMvZ ℤ spZ_2A := by
  rw [eq_evalMvZ_A, spZ_2A, evalMvZ_scaleSpZ]

private theorem eq_evalMvZ_m2B : (-2 : ℤ) • seedB = evalMvZ ℤ spZ_m2B := by
  rw [eq_evalMvZ_B, spZ_m2B, evalMvZ_scaleSpZ]

private theorem eq_evalMvZ_3Q1sq : (3 : ℤ) • seedQ1 ^ 2 = evalMvZ ℤ spZ_3Q1sq := by
  rw [eq_evalMvZ_Q1, sq, spZ_3Q1sq, evalMvZ_scaleSpZ, evalMvZ_mulSpZ]

theorem seedH_eval_e0 : MvPolynomial.eval ![1, 0, 0, 0] seedH = 2 := by
  change MvPolynomial.eval ![1, 0, 0, 0] (seedQ1 ^ 3 + seedQ2 * seedG2 + seedA ^ 2 - seedB ^ 2) = 2
  rw [eq_evalMvZ_Q1, eq_evalMvZ_Q2, eq_evalMvZ_g2, eq_evalMvZ_A, eq_evalMvZ_B]
  simp [spZ_Q1, spZ_Q2, spZ_Q2_tail, spZ_g2, spZ_A, spZ_B, evalMvZ, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype, Fin.prod_univ_four]

theorem seedQ2_eval_e0 : MvPolynomial.eval ![1, 0, 0, 0] seedQ2 = -1 := by
  rw [eq_evalMvZ_Q2]
  simp [spZ_Q2, spZ_Q2_tail, evalMvZ, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_four]

private theorem int_cast_zmod7_eq_emod (c : ℤ) : (c : ZMod 7) = (((c % 7).toNat : ℕ) : ZMod 7) := by
  have hnn : 0 ≤ c % 7 := Int.emod_nonneg c (by norm_num)
  have h1 : (((c % 7).toNat : ℕ) : ℤ) = c % 7 := Int.toNat_of_nonneg hnn
  have h2 : c = 7 * (c / 7) + c % 7 := (Int.mul_ediv_add_emod c 7).symm
  have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
  calc
    (c : ZMod 7) = ((7 * (c / 7) + c % 7 : ℤ) : ZMod 7) := by rw [← h2]
    _ = ((7 : ℤ) : ZMod 7) * ((c / 7 : ℤ) : ZMod 7) + ((c % 7 : ℤ) : ZMod 7) := by push_cast; rfl
    _ = ((c % 7 : ℤ) : ZMod 7) := by rw [h7, zero_mul, zero_add]
    _ = (((c % 7).toNat : ℕ) : ZMod 7) := by conv_lhs => rw [← h1]; rw [Int.cast_natCast]

private theorem map7_evalMvZ_eq (p : SparsePolyZ) :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (evalMvZ ℤ p) = evalMvTree (ZMod 7) (SpTree.leaf (spZToMod7 p)) := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (evalMvZ ℤ p) = evalMv (ZMod 7) (spZToMod7 p)
  induction p with
  | nil => simp [evalMvZ, spZToMod7, evalMv]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, spZToMod7, evalMv, map_add, map_monomial, Int.cast_id, eq_intCast, ih,
        int_cast_zmod7_eq_emod]

private theorem evalMvTree_eq_of_listKron {d B : ℕ} (hd : d < 7) (hB : 0 < B)
    (p q : SpTree) (hp : isDegTree d p = true) (hq : isDegTree d q = true)
    (hp1 : evalOneTree p < B) (hq1 : evalOneTree q < B)
    (heq : listKronTree B 7 p = listKronTree B 7 q) :
    evalMvTree (ZMod 7) p = evalMvTree (ZMod 7) q := by
  have hN : evalMvTree ℕ p = evalMvTree ℕ q :=
    eq_of_kron_eval hd hB (evalMvTree_isHomogeneous ℕ d p hp) (evalMvTree_isHomogeneous ℕ d q hq)
      (by rwa [kronHom_evalMvTree_eval_one]) (by rwa [kronHom_evalMvTree_eval_one])
      (by rwa [← listKronTree_eq, ← listKronTree_eq])
  simpa only [map_evalMvTree] using congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN

private theorem map7_Q1 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedQ1 = evalMvTree (ZMod 7) sp_Q1 := by
  rw [eq_evalMvZ_Q1, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 2) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_Q1)) sp_Q1 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem map7_Q2 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedQ2 = evalMvTree (ZMod 7) sp_Q2 := by
  rw [eq_evalMvZ_Q2, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 2) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_Q2)) sp_Q2 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem map7_g2 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedG2 = evalMvTree (ZMod 7) sp_g2 := by
  rw [eq_evalMvZ_g2, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 4) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_g2)) sp_g2 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem map7_A : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedA = evalMvTree (ZMod 7) sp_A := by
  rw [eq_evalMvZ_A, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 3) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_A)) sp_A (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem map7_B : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedB = evalMvTree (ZMod 7) sp_B := by
  rw [eq_evalMvZ_B, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 3) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_B)) sp_B (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem eval_kronHom_nsmul (base B n : ℕ) (p : MvPolynomial (Fin 4) ℕ) :
    (kronHom base (n • p)).eval B = n * (kronHom base p).eval B := by
  rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast, Nat.cast_id]

private theorem map7_kron_mod7 {d B : ℕ} (hdb : d < 7) (hB : 0 < B)
    {lhsN : MvPolynomial (Fin 4) ℕ} (hlhs_hom : lhsN.IsHomogeneous d)
    (rhsSp qSp : SpTree) (hrhs_deg : isDegTree d rhsSp = true) (hq_deg : isDegTree d qSp = true)
    (hrhs_desc : isDescTree 7 rhsSp = true) (hq_desc : isDescTree 7 qSp = true)
    (hlhs1 : (kronHom 7 lhsN).eval 1 < B)
    (hrhs1 : evalOneTree rhsSp + 7 * evalOneTree qSp < B)
    (heval : (kronHom 7 lhsN).eval B = hornerTree B 7 rhsSp + 7 * hornerTree B 7 qSp) :
    MvPolynomial.map (Nat.castRingHom (ZMod 7)) lhsN = evalMvTree (ZMod 7) rhsSp := by
  have hrhs_hom : (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp).IsHomogeneous d :=
    (evalMvTree_isHomogeneous ℕ d rhsSp hrhs_deg).add (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ d qSp hq_deg) 7)
  have h1R : (kronHom 7 (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp)).eval 1 < B := by
    rw [map_add, Polynomial.eval_add, eval_kronHom_nsmul,
      kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]
    exact hrhs1
  have hBR : (kronHom 7 lhsN).eval B = (kronHom 7 (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp)).eval B := by
    rw [heval, map_add, Polynomial.eval_add, eval_kronHom_nsmul,
      hornerTree_eq B 7 rhsSp hrhs_desc, hornerTree_eq B 7 qSp hq_desc]
  have hN := eq_of_kron_eval hdb hB hlhs_hom hrhs_hom hlhs1 h1R hBR
  have h7 := congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN
  have h7z : (7 : ZMod 7) = 0 := by decide
  simp only [map_add, map_nsmul, map_evalMvTree] at h7
  have h0 : (7 : ℕ) • evalMvTree (ZMod 7) qSp = 0 := by
    rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) 7,
      show ((7 : ℕ) : ZMod 7) = 0 from h7z, map_zero, zero_mul]
  rwa [h0, add_zero] at h7

private theorem map7_h : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedCurveH = evalMvTree (ZMod 7) sp_h := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedA + seedB) = evalMvTree (ZMod 7) sp_h
  rw [map_add, map7_A, map7_B]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    ((evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)).add (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)))
    sp_h q_h (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, ← hornerTree_eq 10000 7 sp_A (by decide),
          ← hornerTree_eq 10000 7 sp_B (by decide)]; decide)
  simpa [map_add, map_evalMvTree] using h

private theorem map7_3Q1sq :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((3 : ℤ) • seedQ1 ^ 2) = evalMvTree (ZMod 7) sp_3Q1sq := by
  rw [map_zsmul, map_pow, map7_Q1]
  have h := map7_kron_mod7 (d := 4) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q1 (by decide)).pow 2) 3)
    sp_3Q1sq q_3Q1sq (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, map_pow, Polynomial.eval_pow, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          ← hornerTree_eq 10000 7 sp_Q1 (by decide)]; decide)
  simpa [map_nsmul, map_pow, map_evalMvTree, zsmul_eq_mul, nsmul_eq_mul] using h

private theorem map7_2A :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((2 : ℤ) • seedA) = evalMvTree (ZMod 7) sp_2A := by
  rw [map_zsmul, map7_A]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)) 2)
    sp_2A q_2A (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, ← hornerTree_eq 10000 7 sp_A (by decide)]; decide)
  simpa [map_nsmul, map_evalMvTree, zsmul_eq_mul, nsmul_eq_mul] using h

private theorem map7_m2B :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((-2 : ℤ) • seedB) = evalMvTree (ZMod 7) sp_m2B := by
  rw [map_zsmul, map7_B]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)) 5)
    sp_m2B q_m2B (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, ← hornerTree_eq 10000 7 sp_B (by decide)]; decide)
  have hm2 : ((-2 : ℤ) : ZMod 7) = (5 : ZMod 7) := by decide
  have hm2p : ((-2 : ℤ) : MvPolynomial (Fin 4) (ZMod 7)) = (5 : MvPolynomial (Fin 4) (ZMod 7)) := by
    rw [← map_intCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) (-2), hm2,
      map_ofNat]
  rw [zsmul_eq_mul, hm2p]
  simpa [map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_H : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedH = evalMvTree (ZMod 7) sp_H := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedQ1 ^ 3 + seedQ2 * seedG2 + seedA ^ 2 - seedB ^ 2) = _
  rw [map_sub, map_add, map_add, map_pow, map_mul, map_pow, map_pow,
    map7_Q1, map7_Q2, map7_g2, map7_A, map7_B]
  have h := map7_kron_mod7 (d := 6) (B := 100000) (by omega) (by omega)
    (by
      have h1 : ((evalMvTree ℕ sp_Q1) ^ 3).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q1 (by decide)).pow 3
      have h2 : (evalMvTree ℕ sp_Q2 * evalMvTree ℕ sp_g2).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q2 (by decide)).mul (evalMvTree_isHomogeneous ℕ 4 sp_g2 (by decide))
      have h3 : ((evalMvTree ℕ sp_A) ^ 2).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)).pow 2
      have h4 : (6 • (evalMvTree ℕ sp_B) ^ 2).IsHomogeneous 6 :=
        isHomogeneous_nsmul (by simpa using (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)).pow 2) 6
      exact ((h1.add h2).add h3).add h4)
    sp_H q_H (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, map_add, map_add, map_mul, map_pow, map_pow,
          Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
          eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, map_add, map_add, map_mul, map_pow, map_pow,
          Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
          eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          ← hornerTree_eq 100000 7 sp_Q1 (by decide),
          ← hornerTree_eq 100000 7 sp_Q2 (by decide),
          ← hornerTree_eq 100000 7 sp_g2 (by decide),
          ← hornerTree_eq 100000 7 sp_A (by decide),
          ← hornerTree_eq 100000 7 sp_B (by decide)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_pow, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_0 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 1) = evalMvTree (ZMod 7) sp_minor_0 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_0 q_minor_0 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_1 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 2) = evalMvTree (ZMod 7) sp_minor_1 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_1 q_minor_1 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_2 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 3) = evalMvTree (ZMod 7) sp_minor_2 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_2 q_minor_2 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_3 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 1 2) = evalMvTree (ZMod 7) sp_minor_3 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_3 q_minor_3 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_4 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 1 3) = evalMvTree (ZMod 7) sp_minor_4 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_4 q_minor_4 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_minor_5 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 2 3) = evalMvTree (ZMod 7) sp_minor_5 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_5 q_minor_5 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

private theorem map7_dH_0 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 0 seedH) = evalMvTree (ZMod 7) sp_dH_0 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 0 sp_H) (by decide))
    sp_dH_0 q_dH_0 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 0 sp_H)]; decide)
  simpa [map_evalMvTree] using h

private theorem map7_dH_1 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 1 seedH) = evalMvTree (ZMod 7) sp_dH_1 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 1 sp_H) (by decide))
    sp_dH_1 q_dH_1 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 1 sp_H)]; decide)
  simpa [map_evalMvTree] using h

private theorem map7_dH_2 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 2 seedH) = evalMvTree (ZMod 7) sp_dH_2 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 2 sp_H) (by decide))
    sp_dH_2 q_dH_2 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 2 sp_H)]; decide)
  simpa [map_evalMvTree] using h

private theorem map7_dH_3 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 3 seedH) = evalMvTree (ZMod 7) sp_dH_3 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 3 sp_H) (by decide))
    sp_dH_3 q_dH_3 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 3 sp_H)]; decide)
  simpa [map_evalMvTree] using h

end SeedIdentities

/-! ## 6. Full Jacobian Rank (`44 / 44`), Exact Integer Tangent `seedTangentZ`, and Artinian Dual `ellOfQuad` -/

def pivCols (i : Fin 44) : Fin 45 :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨4, by omega⟩ | 5 => ⟨5, by omega⟩ | 6 => ⟨6, by omega⟩ | 7 => ⟨7, by omega⟩ | 8 => ⟨8, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨10, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨12, by omega⟩ | 13 => ⟨13, by omega⟩ | 14 => ⟨14, by omega⟩ | 15 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
    | 1 => match i.val % 16 with | 0 => ⟨16, by omega⟩ | 1 => ⟨17, by omega⟩ | 2 => ⟨18, by omega⟩ | 3 => ⟨19, by omega⟩ | 4 => ⟨20, by omega⟩ | 5 => ⟨21, by omega⟩ | 6 => ⟨22, by omega⟩ | 7 => ⟨23, by omega⟩ | 8 => ⟨24, by omega⟩ | 9 => ⟨25, by omega⟩ | 10 => ⟨26, by omega⟩ | 11 => ⟨27, by omega⟩ | 12 => ⟨28, by omega⟩ | 13 => ⟨29, by omega⟩ | 14 => ⟨30, by omega⟩ | 15 => ⟨31, by omega⟩ | _ => ⟨0, by omega⟩
    | 2 => match i.val % 16 with | 0 => ⟨32, by omega⟩ | 1 => ⟨33, by omega⟩ | 2 => ⟨34, by omega⟩ | 3 => ⟨35, by omega⟩ | 4 => ⟨36, by omega⟩ | 5 => ⟨37, by omega⟩ | 6 => ⟨38, by omega⟩ | 7 => ⟨39, by omega⟩ | 8 => ⟨40, by omega⟩ | 9 => ⟨41, by omega⟩ | 10 => ⟨42, by omega⟩ | 11 => ⟨44, by omega⟩ | _ => ⟨0, by omega⟩
    | _ => ⟨0, by omega⟩

private def seedJacInvRowPacked (i : Fin 44) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 13057587319320978001003536560095185928
  | 2 => 3130982130617610804435171533335847965
  | 3 => 12137761509573371768433187693810791948
  | 4 => 451138270198921755312416142438897968
  | 5 => 9844132089345703658250308418581325295
  | 6 => 14601116677972663258270699260637500365
  | 7 => 6255578892096121257458130881794644722
  | 8 => 3887032509625277724389767456587809620
  | 9 => 1321263189563848210901929439687418122
  | 10 => 4027286987181818364871293059850991180
  | 11 => 5862650383807960681012414263134221811
  | 12 => 14893316595445841564558247881619287729
  | 13 => 13636119120676647136875390520152857082
  | 14 => 9279311744114970435932076943169060288
  | 15 => 4216855399198276636382704422507879820
  | 16 => 2611228274562287561337617551622760563
  | 17 => 2820034609720661303574774497485231276
  | 18 => 3887032509625277915970998837154224021
  | 19 => 8815997321788962439040041121423850781
  | 20 => 280354727781164629434683155086507366
  | 21 => 15217143540966903089716038509617724908
  | 22 => 11025755571309910299052686199818568232
  | 23 => 7875162152843988003091395704394332109
  | 24 => 7152002649181032134911186904554089485
  | 25 => 11648263548545554659822910386943574694
  | 26 => 7182972366206527574953933899799489455
  | 27 => 6458997100263214091847680183998271928
  | 28 => 4587156206555959864039698253066415634
  | 29 => 14817257740893462898102835227252457206
  | 30 => 8319845881198377764736007290013788673
  | 31 => 8796416815094410479711302514907677080
  | 32 => 14322127151520995560777108816485567022
  | 33 => 12898982974864212543218055014924291861
  | 34 => 4274479550011348325378012245132826822
  | 35 => 13299532061041197696039167953052259625
  | 36 => 11609649438285123717599757425376452202
  | 37 => 8688192645560790096459085162512132026
  | 38 => 14341039367052867047233757021390313853
  | 39 => 5354200707675819852520671657098940839
  | 40 => 7171395026271811523617427266424388471
  | 41 => 8828338038924355828638411838309168880
  | 42 => 7336331579397801809274859584771375417
  | 43 => 6942122964259503029349794260601281415
  | _ => 0

private def seedJacInvNat (i j : Fin 44) : ℕ := (seedJacInvRowPacked i / 7 ^ j.val) % 7

def seedJacInvMod7 : Matrix (Fin 44) (Fin 44) (ZMod 7) := fun i j => (seedJacInvNat i j : ZMod 7)

def seedJacPivRowsNat (i : Fin 44) : List (Fin 44 × ℕ) :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => [(⟨0, by omega⟩, 3)] | 1 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 3), (⟨5, by omega⟩, 1), (⟨10, by omega⟩, 1), (⟨37, by omega⟩, 5)] | 2 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 3), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 1), (⟨11, by omega⟩, 1), (⟨38, by omega⟩, 5)] | 3 => [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 1), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 1), (⟨12, by omega⟩, 1), (⟨39, by omega⟩, 5)] | 4 => [(⟨0, by omega⟩, 5), (⟨1, by omega⟩, 2), (⟨2, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 6), (⟨13, by omega⟩, 1), (⟨40, by omega⟩, 5)] | 5 => [(⟨1, by omega⟩, 5), (⟨2, by omega⟩, 2), (⟨6, by omega⟩, 1), (⟨7, by omega⟩, 6), (⟨14, by omega⟩, 1)] | 6 => [(⟨2, by omega⟩, 5), (⟨7, by omega⟩, 1)] | 7 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 3), (⟨29, by omega⟩, 2), (⟨37, by omega⟩, 5)] | 8 => [(⟨0, by omega⟩, 2), (⟨1, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨8, by omega⟩, 1), (⟨15, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨30, by omega⟩, 2), (⟨37, by omega⟩, 5), (⟨38, by omega⟩, 5), (⟨41, by omega⟩, 5)] | 9 => [(⟨0, by omega⟩, 3), (⟨1, by omega⟩, 2), (⟨2, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨5, by omega⟩, 6), (⟨6, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨16, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨31, by omega⟩, 2), (⟨38, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 10 => [(⟨1, by omega⟩, 3), (⟨2, by omega⟩, 2), (⟨3, by omega⟩, 2), (⟨6, by omega⟩, 6), (⟨7, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨17, by omega⟩, 1), (⟨31, by omega⟩, 2), (⟨39, by omega⟩, 5), (⟨40, by omega⟩, 5)] | 11 => [(⟨2, by omega⟩, 3), (⟨3, by omega⟩, 5), (⟨7, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨40, by omega⟩, 5)] | 12 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 5), (⟨5, by omega⟩, 1), (⟨29, by omega⟩, 5), (⟨32, by omega⟩, 2), (⟨41, by omega⟩, 5)] | 13 => [(⟨1, by omega⟩, 5), (⟨3, by omega⟩, 2), (⟨6, by omega⟩, 1), (⟨8, by omega⟩, 1), (⟨18, by omega⟩, 1), (⟨30, by omega⟩, 5), (⟨32, by omega⟩, 2), (⟨41, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 14 => [(⟨2, by omega⟩, 5), (⟨3, by omega⟩, 3), (⟨7, by omega⟩, 1), (⟨8, by omega⟩, 6), (⟨31, by omega⟩, 5), (⟨42, by omega⟩, 5)] | 15 => [(⟨3, by omega⟩, 5), (⟨8, by omega⟩, 1), (⟨32, by omega⟩, 5)] | _ => []
    | 1 => match i.val % 16 with | 0 => [(⟨5, by omega⟩, 6), (⟨10, by omega⟩, 1), (⟨33, by omega⟩, 2)] | 1 => [(⟨6, by omega⟩, 6), (⟨11, by omega⟩, 1), (⟨19, by omega⟩, 1), (⟨29, by omega⟩, 5), (⟨33, by omega⟩, 2), (⟨34, by omega⟩, 2)] | 2 => [(⟨5, by omega⟩, 1), (⟨7, by omega⟩, 6), (⟨12, by omega⟩, 1), (⟨20, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨30, by omega⟩, 5), (⟨34, by omega⟩, 2), (⟨35, by omega⟩, 2)] | 3 => [(⟨6, by omega⟩, 1), (⟨13, by omega⟩, 1), (⟨21, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨31, by omega⟩, 5), (⟨35, by omega⟩, 2)] | 4 => [(⟨7, by omega⟩, 1), (⟨14, by omega⟩, 1), (⟨31, by omega⟩, 2)] | 5 => [(⟨5, by omega⟩, 6), (⟨8, by omega⟩, 6), (⟨15, by omega⟩, 1), (⟨33, by omega⟩, 5)] | 6 => [(⟨6, by omega⟩, 6), (⟨16, by omega⟩, 1), (⟨22, by omega⟩, 1), (⟨32, by omega⟩, 5), (⟨34, by omega⟩, 5)] | 7 => [(⟨7, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨17, by omega⟩, 1), (⟨32, by omega⟩, 2), (⟨35, by omega⟩, 5)] | 8 => [(⟨8, by omega⟩, 6), (⟨18, by omega⟩, 1)] | 9 => [(⟨0, by omega⟩, 6), (⟨4, by omega⟩, 3), (⟨10, by omega⟩, 6), (⟨37, by omega⟩, 5)] | 10 => [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 6), (⟨4, by omega⟩, 1), (⟨5, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨11, by omega⟩, 6), (⟨23, by omega⟩, 1), (⟨33, by omega⟩, 5), (⟨37, by omega⟩, 5), (⟨38, by omega⟩, 5)] | 11 => [(⟨0, by omega⟩, 5), (⟨1, by omega⟩, 1), (⟨2, by omega⟩, 6), (⟨4, by omega⟩, 1), (⟨6, by omega⟩, 1), (⟨9, by omega⟩, 6), (⟨12, by omega⟩, 6), (⟨24, by omega⟩, 1), (⟨33, by omega⟩, 2), (⟨34, by omega⟩, 5), (⟨38, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 12 => [(⟨1, by omega⟩, 5), (⟨2, by omega⟩, 1), (⟨4, by omega⟩, 2), (⟨7, by omega⟩, 1), (⟨9, by omega⟩, 6), (⟨13, by omega⟩, 6), (⟨25, by omega⟩, 1), (⟨34, by omega⟩, 2), (⟨35, by omega⟩, 5), (⟨39, by omega⟩, 5), (⟨40, by omega⟩, 5)] | 13 => [(⟨2, by omega⟩, 5), (⟨4, by omega⟩, 5), (⟨9, by omega⟩, 1), (⟨14, by omega⟩, 6), (⟨35, by omega⟩, 2), (⟨40, by omega⟩, 5)] | 14 => [(⟨0, by omega⟩, 5), (⟨3, by omega⟩, 6), (⟨4, by omega⟩, 5), (⟨5, by omega⟩, 6), (⟨15, by omega⟩, 6), (⟨19, by omega⟩, 1), (⟨41, by omega⟩, 5)] | 15 => [(⟨1, by omega⟩, 5), (⟨3, by omega⟩, 1), (⟨4, by omega⟩, 2), (⟨6, by omega⟩, 6), (⟨8, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨16, by omega⟩, 6), (⟨20, by omega⟩, 1), (⟨26, by omega⟩, 1), (⟨41, by omega⟩, 5), (⟨42, by omega⟩, 5), (⟨43, by omega⟩, 5)] | _ => []
    | 2 => match i.val % 16 with | 0 => [(⟨2, by omega⟩, 5), (⟨3, by omega⟩, 5), (⟨4, by omega⟩, 3), (⟨7, by omega⟩, 6), (⟨9, by omega⟩, 6), (⟨17, by omega⟩, 6), (⟨21, by omega⟩, 1), (⟨42, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 1 => [(⟨3, by omega⟩, 5), (⟨4, by omega⟩, 5), (⟨8, by omega⟩, 6), (⟨9, by omega⟩, 1), (⟨18, by omega⟩, 6), (⟨22, by omega⟩, 1)] | 2 => [(⟨9, by omega⟩, 6), (⟨19, by omega⟩, 6), (⟨23, by omega⟩, 1), (⟨29, by omega⟩, 2), (⟨36, by omega⟩, 2)] | 3 => [(⟨20, by omega⟩, 6), (⟨24, by omega⟩, 1), (⟨27, by omega⟩, 1), (⟨30, by omega⟩, 2), (⟨36, by omega⟩, 2)] | 4 => [(⟨9, by omega⟩, 1), (⟨21, by omega⟩, 6), (⟨25, by omega⟩, 1), (⟨31, by omega⟩, 2)] | 5 => [(⟨9, by omega⟩, 6), (⟨22, by omega⟩, 6), (⟨26, by omega⟩, 1), (⟨32, by omega⟩, 2), (⟨36, by omega⟩, 5)] | 6 => [(⟨0, by omega⟩, 3), (⟨4, by omega⟩, 6), (⟨23, by omega⟩, 6), (⟨33, by omega⟩, 2)] | 7 => [(⟨1, by omega⟩, 3), (⟨4, by omega⟩, 1), (⟨9, by omega⟩, 1), (⟨24, by omega⟩, 6), (⟨28, by omega⟩, 1), (⟨34, by omega⟩, 2), (⟨36, by omega⟩, 5), (⟨43, by omega⟩, 5)] | 8 => [(⟨2, by omega⟩, 3), (⟨4, by omega⟩, 5), (⟨25, by omega⟩, 6), (⟨35, by omega⟩, 2), (⟨36, by omega⟩, 2), (⟨43, by omega⟩, 5)] | 9 => [(⟨3, by omega⟩, 3), (⟨4, by omega⟩, 5), (⟨9, by omega⟩, 6), (⟨26, by omega⟩, 6), (⟨27, by omega⟩, 1)] | 10 => [(⟨27, by omega⟩, 6), (⟨28, by omega⟩, 1)] | 11 => [(⟨4, by omega⟩, 3), (⟨28, by omega⟩, 6), (⟨36, by omega⟩, 2)] | _ => []
    | _ => []

def seedJacZRows (i : Fin 44) : List (Fin 45 × ℤ) :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => [(⟨0, by omega⟩, (3 : ℤ))] | 1 => [(⟨0, by omega⟩, (-6 : ℤ)), (⟨1, by omega⟩, (3 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨10, by omega⟩, (1 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 2 => [(⟨0, by omega⟩, (15 : ℤ)), (⟨1, by omega⟩, (-6 : ℤ)), (⟨2, by omega⟩, (3 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨11, by omega⟩, (1 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ))] | 3 => [(⟨0, by omega⟩, (-12 : ℤ)), (⟨1, by omega⟩, (15 : ℤ)), (⟨2, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨12, by omega⟩, (1 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ))] | 4 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨1, by omega⟩, (-12 : ℤ)), (⟨2, by omega⟩, (15 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨13, by omega⟩, (1 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 5 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨2, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨14, by omega⟩, (1 : ℤ))] | 6 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨7, by omega⟩, (1 : ℤ))] | 7 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (3 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 8 => [(⟨0, by omega⟩, (-12 : ℤ)), (⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨15, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ))] | 9 => [(⟨0, by omega⟩, (24 : ℤ)), (⟨1, by omega⟩, (-12 : ℤ)), (⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (15 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨16, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨31, by omega⟩, (2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 10 => [(⟨1, by omega⟩, (24 : ℤ)), (⟨2, by omega⟩, (-12 : ℤ)), (⟨3, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨17, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 11 => [(⟨2, by omega⟩, (24 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 12 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (-2 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ))] | 13 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨18, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (-2 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 14 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (24 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨31, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ))] | 15 => [(⟨3, by omega⟩, (12 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (-2 : ℤ))] | _ => []
    | 1 => match i.val % 16 with | 0 => [(⟨5, by omega⟩, (-1 : ℤ)), (⟨10, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ))] | 1 => [(⟨6, by omega⟩, (-1 : ℤ)), (⟨11, by omega⟩, (1 : ℤ)), (⟨19, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (-2 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨34, by omega⟩, (2 : ℤ))] | 2 => [(⟨5, by omega⟩, (1 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨12, by omega⟩, (1 : ℤ)), (⟨20, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨30, by omega⟩, (-2 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (2 : ℤ))] | 3 => [(⟨6, by omega⟩, (1 : ℤ)), (⟨13, by omega⟩, (1 : ℤ)), (⟨21, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨31, by omega⟩, (-2 : ℤ)), (⟨35, by omega⟩, (2 : ℤ))] | 4 => [(⟨7, by omega⟩, (1 : ℤ)), (⟨14, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ))] | 5 => [(⟨5, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨15, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (-2 : ℤ))] | 6 => [(⟨6, by omega⟩, (-1 : ℤ)), (⟨16, by omega⟩, (1 : ℤ)), (⟨22, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (-2 : ℤ)), (⟨34, by omega⟩, (-2 : ℤ))] | 7 => [(⟨7, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨17, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (-2 : ℤ))] | 8 => [(⟨8, by omega⟩, (-1 : ℤ)), (⟨18, by omega⟩, (1 : ℤ))] | 9 => [(⟨0, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (3 : ℤ)), (⟨10, by omega⟩, (-1 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ))] | 10 => [(⟨0, by omega⟩, (-6 : ℤ)), (⟨1, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (-6 : ℤ)), (⟨5, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨11, by omega⟩, (-1 : ℤ)), (⟨23, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (-2 : ℤ)), (⟨37, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 11 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨1, by omega⟩, (-6 : ℤ)), (⟨2, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (15 : ℤ)), (⟨6, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨12, by omega⟩, (-1 : ℤ)), (⟨24, by omega⟩, (1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨34, by omega⟩, (-2 : ℤ)), (⟨38, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 12 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨2, by omega⟩, (-6 : ℤ)), (⟨4, by omega⟩, (-12 : ℤ)), (⟨7, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨13, by omega⟩, (-1 : ℤ)), (⟨25, by omega⟩, (1 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨35, by omega⟩, (-2 : ℤ)), (⟨39, by omega⟩, (-2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 13 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨14, by omega⟩, (-1 : ℤ)), (⟨35, by omega⟩, (2 : ℤ)), (⟨40, by omega⟩, (-2 : ℤ))] | 14 => [(⟨0, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (6 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨5, by omega⟩, (-1 : ℤ)), (⟨15, by omega⟩, (-1 : ℤ)), (⟨19, by omega⟩, (1 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 15 => [(⟨1, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (-6 : ℤ)), (⟨4, by omega⟩, (-12 : ℤ)), (⟨6, by omega⟩, (-1 : ℤ)), (⟨8, by omega⟩, (1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨16, by omega⟩, (-1 : ℤ)), (⟨20, by omega⟩, (1 : ℤ)), (⟨26, by omega⟩, (1 : ℤ)), (⟨41, by omega⟩, (-2 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | _ => []
    | 2 => match i.val % 16 with | 0 => [(⟨2, by omega⟩, (12 : ℤ)), (⟨3, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (24 : ℤ)), (⟨7, by omega⟩, (-1 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨17, by omega⟩, (-1 : ℤ)), (⟨21, by omega⟩, (1 : ℤ)), (⟨42, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 1 => [(⟨3, by omega⟩, (12 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨8, by omega⟩, (-1 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨18, by omega⟩, (-1 : ℤ)), (⟨22, by omega⟩, (1 : ℤ))] | 2 => [(⟨9, by omega⟩, (-1 : ℤ)), (⟨19, by omega⟩, (-1 : ℤ)), (⟨23, by omega⟩, (1 : ℤ)), (⟨29, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | 3 => [(⟨20, by omega⟩, (-1 : ℤ)), (⟨24, by omega⟩, (1 : ℤ)), (⟨27, by omega⟩, (1 : ℤ)), (⟨30, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | 4 => [(⟨9, by omega⟩, (1 : ℤ)), (⟨21, by omega⟩, (-1 : ℤ)), (⟨25, by omega⟩, (1 : ℤ)), (⟨31, by omega⟩, (2 : ℤ))] | 5 => [(⟨9, by omega⟩, (-1 : ℤ)), (⟨22, by omega⟩, (-1 : ℤ)), (⟨26, by omega⟩, (1 : ℤ)), (⟨32, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (-2 : ℤ))] | 6 => [(⟨0, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (6 : ℤ)), (⟨23, by omega⟩, (-1 : ℤ)), (⟨33, by omega⟩, (2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ))] | 7 => [(⟨1, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (-6 : ℤ)), (⟨9, by omega⟩, (1 : ℤ)), (⟨24, by omega⟩, (-1 : ℤ)), (⟨28, by omega⟩, (1 : ℤ)), (⟨34, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (-2 : ℤ)), (⟨43, by omega⟩, (-2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 8 => [(⟨2, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨25, by omega⟩, (-1 : ℤ)), (⟨35, by omega⟩, (2 : ℤ)), (⟨36, by omega⟩, (2 : ℤ)), (⟨44, by omega⟩, (-2 : ℤ))] | 9 => [(⟨3, by omega⟩, (3 : ℤ)), (⟨4, by omega⟩, (12 : ℤ)), (⟨9, by omega⟩, (-1 : ℤ)), (⟨26, by omega⟩, (-1 : ℤ)), (⟨27, by omega⟩, (1 : ℤ))] | 10 => [(⟨27, by omega⟩, (-1 : ℤ)), (⟨28, by omega⟩, (1 : ℤ))] | 11 => [(⟨4, by omega⟩, (3 : ℤ)), (⟨28, by omega⟩, (-1 : ℤ)), (⟨36, by omega⟩, (2 : ℤ))] | _ => []
    | _ => []

def seedTangentZ (i : Fin 45) : ℤ :=
  match i.val with | 0 => (0 : ℤ) | 1 => (30156380 : ℤ) | 2 => (-7819654 : ℤ) | 3 => (-2314394 : ℤ) | 4 => (4845878 : ℤ) | 5 => (-436977630 : ℤ) | 6 => (-379492134 : ℤ) | 7 => (93835848 : ℤ) | 8 => (175278996 : ℤ) | 9 => (-106928928 : ℤ) | 10 => (180523062 : ℤ) | 11 => (332718024 : ℤ) | 12 => (-446329578 : ℤ) | 13 => (496491438 : ℤ) | 14 => (17615574 : ℤ) | 15 => (-879199326 : ℤ) | 16 => (963549858 : ℤ) | 17 => (-202720878 : ℤ) | 18 => (175278996 : ℤ) | 19 => (-1876396548 : ℤ) | 20 => (273108216 : ℤ) | 21 => (-1040475552 : ℤ) | 22 => (427109112 : ℤ) | 23 => (-230671848 : ℤ) | 24 => (2659997058 : ℤ) | 25 => (-822095202 : ℤ) | 26 => (-1420937466 : ℤ) | 27 => (-1579073748 : ℤ) | 28 => (-1579073748 : ℤ) | 29 => (-79521123 : ℤ) | 30 => (392898144 : ℤ) | 31 => (-55725711 : ℤ) | 32 => (73753134 : ℤ) | 33 => (-308750346 : ℤ) | 34 => (811322418 : ℤ) | 35 => (13114269 : ℤ) | 36 => (-796805691 : ℤ) | 37 => (-82992714 : ℤ) | 38 => (92903139 : ℤ) | 39 => (481619829 : ℤ) | 40 => (-67000638 : ℤ) | 41 => (-79100922 : ℤ) | 42 => (-59686515 : ℤ) | 43 => (-178876788 : ℤ) | 44 => (-355298034 : ℤ) | _ => 0

theorem seedTangentZ_free_ne_zero : seedTangentZ ⟨43, by omega⟩ ≠ 0 := by decide

def spShiftCoeff (e m : Tuple) (t : SpTree) : ℕ :=
  if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
    spTreeCoeff (fun i => e i - m i) t
  else 0

def spZShiftCoeff (e m : Tuple) (p : SparsePolyZ) : ℤ :=
  if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
    spZCoeff (fun i => e i - m i) p
  else 0

def jacEntryNat (e : Fin 44) (j : Fin 45) : ℕ :=
  if h0 : j.val < 5 then
    spShiftCoeff (E44 e) (Q1Mons ⟨j.val, h0⟩) sp_3Q1sq
  else if h1 : j.val < 10 then
    spShiftCoeff (E44 e) (Q2Mons ⟨j.val - 5, by omega⟩) sp_g2
  else if h2 : j.val < 29 then
    spShiftCoeff (E44 e) (g2Mons ⟨j.val - 10, by omega⟩) sp_Q2
  else if h3 : j.val < 37 then
    spShiftCoeff (E44 e) (AMons ⟨j.val - 29, by omega⟩) sp_2A
  else
    spShiftCoeff (E44 e) (BMons ⟨j.val - 37, by omega⟩) sp_m2B

def jacEntryZ (e : Fin 44) (j : Fin 45) : ℤ :=
  if h0 : j.val < 5 then
    spZShiftCoeff (E44 e) (Q1Mons ⟨j.val, h0⟩) spZ_3Q1sq
  else if h1 : j.val < 10 then
    spZShiftCoeff (E44 e) (Q2Mons ⟨j.val - 5, by omega⟩) spZ_g2
  else if h2 : j.val < 29 then
    spZShiftCoeff (E44 e) (g2Mons ⟨j.val - 10, by omega⟩) spZ_Q2
  else if h3 : j.val < 37 then
    spZShiftCoeff (E44 e) (AMons ⟨j.val - 29, by omega⟩) spZ_2A
  else
    spZShiftCoeff (E44 e) (BMons ⟨j.val - 37, by omega⟩) spZ_m2B

def rowLookup {α R : Type*} [DecidableEq α] [Zero R] : List (α × R) → α → R
  | [], _ => 0
  | (k, v) :: rest, x => if k = x then v else rowLookup rest x

def rowDot {α R : Type*} [AddCommMonoid R] [Mul R] (f : α → R) : List (α × R) → R
  | [] => 0
  | (k, v) :: rest => v * f k + rowDot f rest

private theorem rowDot_eq_sum {n : ℕ} {R : Type*} [CommRing R] (row : List (Fin n × R))
    (hnd : (row.map Prod.fst).Nodup) (f : Fin n → R) :
    rowDot f row = ∑ j : Fin n, rowLookup row j * f j := by
  induction row with
  | nil => simp [rowDot, rowLookup]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hnot : ∀ x, (k, x) ∉ rest := fun x hx => hnd.1 ⟨(k, x), hx, rfl⟩
      have hlook_k : rowLookup rest k = 0 := by
        clear ih hnd
        induction rest with
        | nil => rfl
        | cons ab tl ih2 =>
            rcases ab with ⟨a, b⟩
            have hak : a ≠ k := fun h => hnot b (h ▸ List.mem_cons_self)
            simp [rowLookup, hak, ih2 (fun x hx => hnot x (List.mem_cons_of_mem _ hx))]
      simp only [rowDot, ih hnd.2]
      have hrest : ∑ j : Fin n, rowLookup rest j * f j =
          ∑ j ∈ Finset.univ.erase k, rowLookup rest j * f j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hlook_k, zero_mul, zero_add]
      rw [hrest]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [rowLookup]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [rowLookup, hkj]

private theorem rowDotNat_cast_eq_sum {n : ℕ} (row : List (Fin n × ℕ))
    (hnd : (row.map Prod.fst).Nodup) (f : Fin n → ℕ) :
    ((rowDot f row : ℕ) : ZMod 7) = ∑ j : Fin n, ((rowLookup row j : ℕ) : ZMod 7) * (f j : ZMod 7) := by
  let row7 : List (Fin n × ZMod 7) := row.map (fun kv => (kv.1, (kv.2 : ZMod 7)))
  have hnd7 : (row7.map Prod.fst).Nodup := by
    have : row7.map Prod.fst = row.map Prod.fst := by simp [row7, Function.comp_def]
    rw [this]; exact hnd
  have hdot : ∀ (l : List (Fin n × ℕ)),
      ((rowDot f l : ℕ) : ZMod 7) =
        rowDot (fun j => (f j : ZMod 7)) (l.map (fun kv => (kv.1, (kv.2 : ZMod 7)))) := by
    intro l
    induction l with
    | nil => simp [rowDot]
    | cons kv rest ih =>
        simp only [List.map_cons, rowDot, Nat.cast_add, Nat.cast_mul]
        exact congrArg (_ + ·) ih
  have hlook : ∀ (l : List (Fin n × ℕ)) (j : Fin n),
      rowLookup (l.map (fun kv => (kv.1, (kv.2 : ZMod 7)))) j = ((rowLookup l j : ℕ) : ZMod 7) := by
    intro l j
    induction l with
    | nil => simp [rowLookup]
    | cons kv rest ih =>
        rcases kv with ⟨k, v⟩
        simp only [List.map_cons, rowLookup]
        split_ifs
        · rfl
        · exact ih
  rw [hdot row, rowDot_eq_sum row7 hnd7 (fun j => (f j : ZMod 7))]
  refine Finset.sum_congr rfl fun j _ => by rw [hlook row j]

private theorem psiJac_seedZ_eq_jacEntryZ (e : Fin 44) (j : Fin 45) :
    psiJac seedZ e j = jacEntryZ e j := by
  by_cases h0 : j.val < 5
  · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, ↓reduceDIte]
    rw [show (3 : ℤ) • (polyQ1 seedZ) ^ 2 = (3 : ℤ) • seedQ1 ^ 2 from rfl,
      eq_evalMvZ_3Q1sq, coeff_mul_monomial_toExp]
    split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
  · by_cases h1 : j.val < 10
    · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, ↓reduceDIte]
      rw [show polyG2 seedZ = seedG2 from rfl, eq_evalMvZ_g2, coeff_mul_monomial_toExp]
      split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
    · by_cases h2 : j.val < 29
      · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, ↓reduceDIte]
        rw [show polyQ2 seedZ = seedQ2 from rfl, eq_evalMvZ_Q2, coeff_mul_monomial_toExp]
        split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
      · by_cases h3 : j.val < 37
        · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, h3, ↓reduceDIte]
          rw [show (2 : ℤ) • polyA seedZ = (2 : ℤ) • seedA from rfl, eq_evalMvZ_2A, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]
        · simp only [psiJac, psiJacCol, jacEntryZ, spZShiftCoeff, h0, h1, h2, h3, ↓reduceDIte]
          rw [show (-2 : ℤ) • polyB seedZ = (-2 : ℤ) • seedB from rfl, eq_evalMvZ_m2B, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvZ, Int.cast_id]

private theorem psiJac_seedZ_mod7_eq (e : Fin 44) (j : Fin 45) :
    ((psiJac seedZ).map (Int.castRingHom (ZMod 7))) e j = (jacEntryNat e j : ZMod 7) := by
  by_cases h0 : j.val < 5
  · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
      h0, ↓reduceDIte]
    rw [map_mul, show (3 : ℤ) • (polyQ1 seedZ) ^ 2 = (3 : ℤ) • seedQ1 ^ 2 from rfl,
      map7_3Q1sq, map_monomial, map_one, coeff_mul_monomial_toExp]
    split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
  · by_cases h1 : j.val < 10
    · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
        h0, h1, ↓reduceDIte]
      rw [map_mul, show polyG2 seedZ = seedG2 from rfl, map7_g2, map_monomial, map_one, coeff_mul_monomial_toExp]
      split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
    · by_cases h2 : j.val < 29
      · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
          h0, h1, h2, ↓reduceDIte]
        rw [map_mul, show polyQ2 seedZ = seedQ2 from rfl, map7_Q2, map_monomial, map_one, coeff_mul_monomial_toExp]
        split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
      · by_cases h3 : j.val < 37
        · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
            h0, h1, h2, h3, ↓reduceDIte]
          rw [map_mul, show (2 : ℤ) • polyA seedZ = (2 : ℤ) • seedA from rfl,
            map7_2A, map_monomial, map_one, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]
        · simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map, psiJacCol, jacEntryNat, spShiftCoeff,
            h0, h1, h2, h3, ↓reduceDIte]
          rw [map_mul, show (-2 : ℤ) • polyB seedZ = (-2 : ℤ) • seedB from rfl,
            map7_m2B, map_monomial, map_one, coeff_mul_monomial_toExp]
          split_ifs <;> simp only [coeff_evalMvTree, Nat.cast_zero]

private theorem jacPivNat_lookup :
    ∀ e j : Fin 44, jacEntryNat e (pivCols j) % 7 = rowLookup (seedJacPivRowsNat e) j := by decide

private theorem jacPivNat_nodup :
    ∀ e : Fin 44, ((seedJacPivRowsNat e).map Prod.fst).Nodup := by decide

private theorem jacPivNat_mul_inv :
    ∀ e k : Fin 44, rowDot (fun j => seedJacInvNat j k) (seedJacPivRowsNat e) % 7 =
      if e = k then 1 else 0 := by decide

private theorem nat_cast_zmod7_eq_mod (n : ℕ) : (n : ZMod 7) = ((n % 7 : ℕ) : ZMod 7) := by
  have h1 : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  calc
    (n : ZMod 7) = ((7 * (n / 7) + n % 7 : ℕ) : ZMod 7) := by rw [← h1]
    _ = ((7 : ℕ) : ZMod 7) * ((n / 7 : ℕ) : ZMod 7) + ((n % 7 : ℕ) : ZMod 7) := by push_cast; rfl
    _ = ((n % 7 : ℕ) : ZMod 7) := by rw [h7, zero_mul, zero_add]

theorem seed_jac_sub_det_ne_zero :
    ((psiJac seedZ).submatrix id pivCols).det ≠ 0 := by
  have hmul : (((psiJac seedZ).submatrix id pivCols).map (Int.castRingHom (ZMod 7))) *
      seedJacInvMod7 = 1 := by
    ext e k
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      seedJacInvMod7]
    have hrow : ∀ j : Fin 44, (Int.castRingHom (ZMod 7)) (psiJac seedZ e (pivCols j)) =
        ((rowLookup (R := ℕ) (seedJacPivRowsNat e) j : ℕ) : ZMod 7) := by
      intro j
      rw [show (Int.castRingHom (ZMod 7)) (psiJac seedZ e (pivCols j)) =
        ((psiJac seedZ).map (Int.castRingHom (ZMod 7))) e (pivCols j) from rfl,
        psiJac_seedZ_mod7_eq, nat_cast_zmod7_eq_mod, jacPivNat_lookup]
    simp only [hrow]
    rw [← rowDotNat_cast_eq_sum (seedJacPivRowsNat e) (jacPivNat_nodup e) (fun j => seedJacInvNat j k),
      nat_cast_zmod7_eq_mod, jacPivNat_mul_inv e k]
    split_ifs <;> simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  change ((Int.castRingHom (ZMod 7)).mapMatrix ((psiJac seedZ).submatrix id pivCols)).det *
    seedJacInvMod7.det = 1 at hdet
  rw [← RingHom.map_det] at hdet
  intro h0
  rw [h0, map_zero, zero_mul] at hdet
  exact (by decide : (0 : ZMod 7) ≠ 1) hdet

theorem seed_jac_sub_det_ne_zero_field (K : Type*) [Field K] [CharZero K] :
    ((psiJac (fun j => (seedZ j : K))).submatrix id pivCols).det ≠ 0 := by
  have hmap : (psiJac (fun j => (seedZ j : K))).submatrix id pivCols =
      (Int.castRingHom K).mapMatrix ((psiJac seedZ).submatrix id pivCols) := by
    ext e j
    simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, id_eq]
    exact (congrFun (congrFun (map_psiJac (Int.castRingHom K) seedZ) e) (pivCols j)).symm
  rw [hmap, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr seed_jac_sub_det_ne_zero

private theorem jacZ_lookup :
    ∀ e : Fin 44, ∀ j : Fin 45, jacEntryZ e j = rowLookup (seedJacZRows e) j := by decide

private theorem jacZ_nodup :
    ∀ e : Fin 44, ((seedJacZRows e).map Prod.fst).Nodup := by decide

private theorem jacZ_mul_tangentZ :
    ∀ e : Fin 44, rowDot seedTangentZ (seedJacZRows e) = 0 := by decide

theorem seed_jac_mulVec_tangentZ :
    (psiJac seedZ).mulVec seedTangentZ = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hrow : ∀ j : Fin 45, psiJac seedZ e j = rowLookup (seedJacZRows e) j :=
    fun j => (psiJac_seedZ_eq_jacEntryZ e j).trans (jacZ_lookup e j)
  simp only [hrow]
  rw [← rowDot_eq_sum (seedJacZRows e) (jacZ_nodup e)]
  exact jacZ_mul_tangentZ e

def ellOfQuad (a0 a1 a2 a3 : ℕ) : ℤ :=
  if a0 + a1 + a2 + a3 ≠ 9 then 0 else
  match a0 with
  | 0 => match a1 with
    | 0 => match a2 with | 0 => (593139040081459686692991404266255396 : ℤ) | 1 => (-144089132683481517602302800541992976 : ℤ) | 2 => (43321607847576521441473031978102556 : ℤ) | 3 => (12425988001993679902552932714074608 : ℤ) | 4 => (2515665554176991313324128463026761 : ℤ) | 5 => (4541741430243078669089594379008480 : ℤ) | 6 => (-13691629327220726467856861465276068 : ℤ) | 7 => (-46851725871695883614610344214240688 : ℤ) | 8 => (-61486121883395900179662657453144030 : ℤ) | 9 => (-3362326793936124384265910607989869 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (378853752397054202901536428763556617 : ℤ) | 1 => (-21330975004766893511472515213529233 : ℤ) | 2 => (896781637801597934071841057717971 : ℤ) | 3 => (2221912811699175054304875003688006 : ℤ) | 4 => (-12866700948303232883655799491133776 : ℤ) | 5 => (-12689695641016366526150975139562126 : ℤ) | 6 => (-10045789674937963333629797124248735 : ℤ) | 7 => (24216559061356901979714449666371929 : ℤ) | 8 => (85223474722965971118868766699518390 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-8879650959048776761814429089047838 : ℤ) | 1 => (-5487177378218599296761756875059505 : ℤ) | 2 => (-27952092884273891137400720950291909 : ℤ) | 3 => (17244805188779233277478952873293932 : ℤ) | 4 => (-5254790298900767773425123796194835 : ℤ) | 5 => (20093683904635827934202528757873143 : ℤ) | 6 => (23751280772965681197576584066904318 : ℤ) | 7 => (54768454236664955010510645063375726 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (1073722315658603750332627275843644 : ℤ) | 1 => (25554747311647251464690397869391893 : ℤ) | 2 => (-11047112820141175231571937659906891 : ℤ) | 3 => (73972484699338009055519680654659 : ℤ) | 4 => (11166170056848116440605034032355060 : ℤ) | 5 => (2760254875158359985850262796074697 : ℤ) | 6 => (-30545800037790721839388183582839731 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (11337371001059540062187270988980476 : ℤ) | 1 => (3978367669768602567210062494335264 : ℤ) | 2 => (14415227157439659227295019314034222 : ℤ) | 3 => (-19595243279418873673049485062769116 : ℤ) | 4 => (8822064148678586820759663688884467 : ℤ) | 5 => (-45250333502662144447481101278593975 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (-38517074954998101580242077013957902 : ℤ) | 1 => (404182463564684781957601250480173 : ℤ) | 2 => (17640962139777538395713272881587381 : ℤ) | 3 => (-5854002896618878842139980408347903 : ℤ) | 4 => (-6958846139722832549716677862223979 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (-20745457892250570850864090505884310 : ℤ) | 1 => (-1650106713742141176008785257536595 : ℤ) | 2 => (-23200898219928489644003260041701811 : ℤ) | 3 => (26118662601665112757636876714213307 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (-4139615197023175604012652985307571 : ℤ) | 1 => (3748587992235965993393843140796921 : ℤ) | 2 => (5893882343904483614234518620977739 : ℤ) | _ => 0
    | 8 => match a2 with | 0 => (27495720835567582607205454609727642 : ℤ) | 1 => (7909870936343468826685012399396082 : ℤ) | _ => 0
    | 9 => match a2 with | 0 => (273678983219537485050441579898507 : ℤ) | _ => 0
    | _ => 0
  | 1 => match a1 with
    | 0 => match a2 with | 0 => (-227432300448718455765196416734910424 : ℤ) | 1 => (5380434166494097486080326063522866 : ℤ) | 2 => (25915320124731487754488061653190458 : ℤ) | 3 => (12996862299119150446761306989776466 : ℤ) | 4 => (13739483467543975437930896201659515 : ℤ) | 5 => (1372538250479306193476885668806674 : ℤ) | 6 => (15516036335996207559778456621658084 : ℤ) | 7 => (39211288113036825036239329815685771 : ℤ) | 8 => (36568993079832373378810669983322489 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-132371160167417211722670633085183743 : ℤ) | 1 => (-39215779983063506786687862239678651 : ℤ) | 2 => (-36705576217729994451147771994166552 : ℤ) | 3 => (-5507686122524956512521531117805988 : ℤ) | 4 => (6320471969174445441064020910703703 : ℤ) | 5 => (25846060559980588077599952545961953 : ℤ) | 6 => (11526473292278891504781817466464795 : ℤ) | 7 => (-6443760776904909430639529933702314 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (69777025810541308448320417681008168 : ℤ) | 1 => (42386719507831067547757039366625615 : ℤ) | 2 => (-4574295071299841007023347628865849 : ℤ) | 3 => (-162949955997693199748812184631283 : ℤ) | 4 => (-8501053716967649732979378530129852 : ℤ) | 5 => (-10652272250709824020815313323962863 : ℤ) | 6 => (-33914995463615886717344126556074462 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-29130093639670532253554307001214949 : ℤ) | 1 => (14541881923720266954994083321415859 : ℤ) | 2 => (25690498382624892573008440883541692 : ℤ) | 3 => (-16329569761336438704747931766054237 : ℤ) | 4 => (3015095338670500934269054931904166 : ℤ) | 5 => (-38174985010847328066954762987645540 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (-47927076136818154852845027502825214 : ℤ) | 1 => (-22859983805587395345025226100503806 : ℤ) | 2 => (3625451129520749138114724391169216 : ℤ) | 3 => (-3104492997732693476173837787198572 : ℤ) | 4 => (17918979960651265448747393132146307 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (3107508015213430677865943920852848 : ℤ) | 1 => (5080282291253811990267028602540093 : ℤ) | 2 => (-25062766558394410133698616632976467 : ℤ) | 3 => (39150529679142687408344569451698359 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (21779455503873412271224256073843983 : ℤ) | 1 => (6765252412199682078086613678716010 : ℤ) | 2 => (-4595159055612302408886449630639766 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (30001150935504053245465196973064539 : ℤ) | 1 => (-24429240664864125343759342876039823 : ℤ) | _ => 0
    | 8 => match a2 with | 0 => (-12965113143755123828413632635121437 : ℤ) | _ => 0
    | _ => 0
  | 2 => match a1 with
    | 0 => match a2 with | 0 => (-276460292850898729324973433627176719 : ℤ) | 1 => (4105827864513014654785169738423905 : ℤ) | 2 => (-24279588215736314548594839280091944 : ℤ) | 3 => (-2992020568347965199197402654779227 : ℤ) | 4 => (10862213399417524110153615289712183 : ℤ) | 5 => (12154431232759861609743091080685885 : ℤ) | 6 => (-35325252579416992109828526747775893 : ℤ) | 7 => (-67929882660300809610302187386846344 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (48446050805774414936847902467478935 : ℤ) | 1 => (43283501145632665481828880424343586 : ℤ) | 2 => (-2352382259600665952718472625177843 : ℤ) | 3 => (-13029650904300926083404611675765059 : ℤ) | 4 => (-21190749357984016259130353669691978 : ℤ) | 5 => (-20698061925647787354445110448211598 : ℤ) | 6 => (-9698436402258984737629676889702533 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-34617271017889131550316063876274454 : ℤ) | 1 => (-13410210960553624182406637628876050 : ℤ) | 2 => (42935303571404125850487393756835624 : ℤ) | 3 => (-21584360060237206478173055562249072 : ℤ) | 4 => (23108779243306328868471583689777309 : ℤ) | 5 => (-14423704237881646869378178920741222 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-22372328825170903388154629633433321 : ℤ) | 1 => (-33907096625728570576597163760410697 : ℤ) | 2 => (3699423614220087147170244071823875 : ℤ) | 3 => (8061677059115422964431196245156488 : ℤ) | 4 => (20679234835809625434597655928221004 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (7085875684982033245076006415188112 : ℤ) | 1 => (19495509448693471217562047916574315 : ℤ) | 2 => (-44658009837813283806748101695745583 : ℤ) | 3 => (47972593827821274229104233140582826 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (22183637967438097053181857324324156 : ℤ) | 1 => (24406214551977220473799886560303391 : ℤ) | 2 => (-10449161952231181251026430038987669 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (28351044221761912069456411715527944 : ℤ) | 1 => (-47630138884792614987762602917741634 : ℤ) | _ => 0
    | 7 => match a2 with | 0 => (-9216525151519157835019789494324516 : ℤ) | _ => 0
    | _ => 0
  | 3 => match a1 with
    | 0 => match a2 with | 0 => (53826484972268512422928228531001801 : ℤ) | 1 => (69198821270364153236316942077534044 : ℤ) | 2 => (10644480039518484494042834364598623 : ℤ) | 3 => (709832563243049354526284525894456 : ℤ) | 4 => (-19818211107504710065653468000885304 : ℤ) | 5 => (-5182025589651579794666653826553514 : ℤ) | 6 => (29512851710777840298609652925983238 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-73833051000952638337003926115953105 : ℤ) | 1 => (-50115787178283618633554409623042602 : ℤ) | 2 => (37427617448879169337965862639029636 : ℤ) | 3 => (-15263888091062761037109034651545369 : ℤ) | 4 => (48954839803286916946071536235739262 : ℤ) | 5 => (-2897230945602755364596361454276427 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (20014390682660164159602409733192294 : ℤ) | 1 => (-38481391697028411583620511389276546 : ℤ) | 2 => (3536473658222393947421431887192592 : ℤ) | 3 => (-439376657852226768548182284973364 : ℤ) | 4 => (10026962585099801413782342604258141 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (21627757608702300200070089736603971 : ℤ) | 1 => (45186007831318363790570488800116007 : ℤ) | 2 => (-60987579599149722511496033461799820 : ℤ) | 3 => (50987689166491775163373288072486992 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (-676345838149298291843368776179650 : ℤ) | 1 => (28031665681497969611914610951472607 : ℤ) | 2 => (-13553654949963874727200267826186241 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (33431326513015724059723440318068037 : ℤ) | 1 => (-72692905443187025121461219550718101 : ℤ) | _ => 0
    | 6 => match a2 with | 0 => (-2451272739319475756933175815608506 : ℤ) | _ => 0
    | _ => 0
  | 4 => match a1 with
    | 0 => match a2 with | 0 => (-69727223136439623682218756377529200 : ℤ) | 1 => (-74395375394019933182149248903134546 : ℤ) | 2 => (34435596880531204138768459984250409 : ℤ) | 3 => (-4401674691645236926955419361833186 : ℤ) | 4 => (61109271036046778555814627316425147 : ℤ) | 5 => (-38222483525019747474424888202052320 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (63297891828292829641431290157535880 : ℤ) | 1 => (-40833773956629077536338984014454389 : ℤ) | 2 => (-9493177246078532135983179788572467 : ℤ) | 3 => (-21630126015836243027678535954665342 : ℤ) | 4 => (-10671099340547985940662767843953457 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (8217546648148676017663452107727921 : ℤ) | 1 => (88121311402722489641057882556951631 : ℤ) | 2 => (-82571939659386928989669089024048892 : ℤ) | 3 => (74096468409798104031844871762264301 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (-34583442463877868868440532536590347 : ℤ) | 1 => (31731089295718056759084855023296482 : ℤ) | 2 => (-5491977890848451762769071581029753 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (52926835961709195277285488234642352 : ℤ) | 1 => (-117350915281000308928209321246463684 : ℤ) | _ => 0
    | 5 => match a2 with | 0 => (21954941812657744716866710744694885 : ℤ) | _ => 0
    | _ => 0
  | 5 => match a1 with
    | 0 => match a2 with | 0 => (132496713098656982877748232235069924 : ℤ) | 1 => (-30189293917110593042296149649855766 : ℤ) | 2 => (-8783344682835482781456895262678011 : ℤ) | 3 => (-41448337123340953093332003955550646 : ℤ) | 4 => (-15853124930199565735329421670506971 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-41898240530134942615890957515314681 : ℤ) | 1 => (125548928851601658979023745195981267 : ℤ) | 2 => (-97835827750449690026778123675594261 : ℤ) | 3 => (123051308213085020977916407998003563 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (-73064834160906280452061043925866893 : ℤ) | 1 => (35267562953940450706506286910489074 : ℤ) | 2 => (-5931354548700678531317253866003117 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (98112843793027559067855977034758359 : ℤ) | 1 => (-178338494880150031439705354708263504 : ℤ) | _ => 0
    | 4 => match a2 with | 0 => (49986607494155714328781321696167492 : ℤ) | _ => 0
    | _ => 0
  | 6 => match a1 with
    | 0 => match a2 with | 0 => (-116293615924154875798040206418449227 : ℤ) | 1 => (159984525732132863117792205180231676 : ℤ) | 2 => (-102237502442094926953733543037427447 : ℤ) | 3 => (184160579249131799533731035314428710 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (-113898608117535357988400027940321282 : ℤ) | 1 => (25774385707861918570523107121916607 : ℤ) | 2 => (-27561480564536921558995789820668459 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (186234155195750048708913859591709990 : ℤ) | 1 => (-260910434539536960429374443732312396 : ℤ) | _ => 0
    | 3 => match a2 with | 0 => (81717696789873771087866176719463974 : ℤ) | _ => 0
    | _ => 0
  | 7 => match a1 with
    | 0 => match a2 with | 0 => (-144087902034645951030696177590177048 : ℤ) | 1 => (16991041025026435789066211859238596 : ℤ) | 2 => (-69009817687877874652327793776219105 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (311783084047351707687937604787691257 : ℤ) | 1 => (-358746262289986650456152567407906657 : ℤ) | _ => 0
    | 2 => match a2 with | 0 => (116985259743814221794372463629953048 : ℤ) | _ => 0
    | _ => 0
  | 8 => match a1 with
    | 0 => match a2 with | 0 => (471767609779484570805729809967922933 : ℤ) | 1 => (-460983764732081577409886110445334104 : ℤ) | _ => 0
    | 1 => match a2 with | 0 => (142759645451676140364895570751869655 : ℤ) | _ => 0
    | _ => 0
  | 9 => match a1 with
    | 0 => match a2 with | 0 => (159750686476702576153961782611108251 : ℤ) | _ => 0
    | _ => 0
  | _ => 0

def spZ_dhA : SparsePolyZ := [(0,1,0,2,(-79521123 : ℤ)), (0,1,1,1,(392898144 : ℤ)), (0,1,2,0,(-55725711 : ℤ)), (0,3,0,0,(73753134 : ℤ)), (1,0,0,2,(-308750346 : ℤ)), (1,0,1,1,(811322418 : ℤ)),
    (1,0,2,0,(13114269 : ℤ)), (3,0,0,0,(-796805691 : ℤ))]

def spZ_dhB : SparsePolyZ := [(0,0,0,3,(-82992714 : ℤ)), (0,0,1,2,(92903139 : ℤ)), (0,0,2,1,(481619829 : ℤ)), (0,0,3,0,(-67000638 : ℤ)), (0,2,0,1,(-79100922 : ℤ)), (0,2,1,0,(-59686515 : ℤ)),
    (2,0,0,1,(-178876788 : ℤ)), (2,0,1,0,(-355298034 : ℤ))]

def spZ_dh : SparsePolyZ := spZ_dhA ++ spZ_dhB

def spZ_testPrefix : SparsePolyZ := mulTermSpZ (3, 0, 1, 0, (-1 : ℤ)) spZ_Q1

def evalEllShiftList (a0 a1 a2 a3 : ℕ) : SparsePolyZ → ℤ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest => ellOfQuad (a0 + e0) (a1 + e1) (a2 + e2) (a3 + e3) * c +
      evalEllShiftList a0 a1 a2 a3 rest

def evalEllMulList : SparsePolyZ → SparsePolyZ → ℤ
  | [], _ => 0
  | (a0, a1, a2, a3, ca) :: rest, q =>
      ca * evalEllShiftList a0 a1 a2 a3 q + evalEllMulList rest q

noncomputable section SeedArtinianDual

def seedDhZ : MvPolynomial (Fin 4) ℤ := polyCurveH seedTangentZ

def seedTestZ : MvPolynomial (Fin 4) ℤ :=
  -seedQ1 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * seedDhZ

/-- Degree-9 linear functional induced by `ellOfQuad` (exact integer dual of Artinian ideal). -/
def evalEll (K : Type*) [CommRing K] (p : MvPolynomial (Fin 4) K) : K :=
  ∑ e ∈ p.support, (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * p.coeff e

private theorem evalEll_eq_sum_of_subset {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 4) K) {s : Finset Exp} (hs : p.support ⊆ s) :
    evalEll K p = ∑ e ∈ s, (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * p.coeff e := by
  unfold evalEll
  refine Finset.sum_subset hs fun e _ he => ?_
  rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]

theorem evalEll_zero (K : Type*) [CommRing K] : evalEll K 0 = 0 := by
  simp [evalEll]

theorem evalEll_monomial {K : Type*} [CommRing K] (e : Exp) (c : K) :
    evalEll K (monomial e c) = (ellOfQuad (e 0) (e 1) (e 2) (e 3) : K) * c := by
  classical
  rw [evalEll_eq_sum_of_subset (monomial e c) (s := {e}) (by
    intro m hm
    rw [Finset.mem_singleton]
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at hne
    by_contra h
    exact hne (by simp [Ne.symm h]))]
  simp [MvPolynomial.coeff_monomial]

theorem evalEll_add {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 4) K) :
    evalEll K (p + q) = evalEll K p + evalEll K q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  rw [evalEll_eq_sum_of_subset (p + q) hsub,
      evalEll_eq_sum_of_subset p Finset.subset_union_left,
      evalEll_eq_sum_of_subset q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

theorem evalEll_smul {K : Type*} [CommRing K] (c : K) (p : MvPolynomial (Fin 4) K) :
    evalEll K (c • p) = c * evalEll K p := by
  classical
  have hsub : (c • p).support ⊆ p.support := by
    intro e he
    have hne := MvPolynomial.mem_support_iff.mp he
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hne
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [evalEll_eq_sum_of_subset (c • p) hsub, evalEll, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring

theorem evalEll_sum {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → MvPolynomial (Fin 4) K) :
    evalEll K (∑ i ∈ s, f i) = ∑ i ∈ s, evalEll K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalEll_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, evalEll_add, ih, Finset.sum_insert ha]

theorem evalEll_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : MvPolynomial (Fin 4) R) :
    evalEll S (MvPolynomial.map φ p) = φ (evalEll R p) := by
  rw [p.as_sum, map_sum, evalEll_sum, evalEll_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.map_monomial, evalEll_monomial, evalEll_monomial, map_mul, map_intCast]

private theorem evalEll_monomial_mul_evalMvZ (a0 a1 a2 a3 : ℕ) (p : SparsePolyZ) :
    evalEll ℤ (monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) * evalMvZ ℤ p) =
      evalEllShiftList a0 a1 a2 a3 p := by
  induction p with
  | nil => simp [evalMvZ, evalEllShiftList, evalEll_zero]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, mul_add, evalEll_add, MvPolynomial.monomial_mul_monomial, one_mul,
        evalEll_monomial, evalEllShiftList, ih, Finsupp.coe_add, Pi.add_apply, toExp_apply,
        Int.cast_id]
      rfl

private theorem evalEll_mul_evalMvZ (p q : SparsePolyZ) :
    evalEll ℤ (evalMvZ ℤ p * evalMvZ ℤ q) = evalEllMulList p q := by
  induction p with
  | nil => simp [evalMvZ, evalEllMulList, evalEll_zero]
  | cons t rest ih =>
      rcases t with ⟨a0, a1, a2, a3, ca⟩
      rw [evalMvZ, add_mul, evalEll_add, ih, evalEllMulList]
      simp only [Int.cast_id]
      congr 1
      have hsm : monomial (toExp ![a0, a1, a2, a3]) ca = ca • monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, smul_mul_assoc, evalEll_smul, evalEll_monomial_mul_evalMvZ]

private theorem evalEll_Q2_vanish : ∀ a0 a1 a2 a3 : Fin 8,
    a0.val + a1.val + a2.val + a3.val = 7 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_Q2 = 0 := by decide
private theorem evalEll_h_vanish : ∀ a0 a1 a2 a3 : Fin 7,
    a0.val + a1.val + a2.val + a3.val = 6 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_h = 0 := by decide
private theorem evalEll_3Q1sq_vanish : ∀ a0 a1 a2 a3 : Fin 6,
    a0.val + a1.val + a2.val + a3.val = 5 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_3Q1sq = 0 := by decide
private theorem evalEll_g2_vanish : ∀ a0 a1 a2 a3 : Fin 6,
    a0.val + a1.val + a2.val + a3.val = 5 → evalEllShiftList a0.val a1.val a2.val a3.val spZ_g2 = 0 := by decide
private theorem evalEll_test_ne_zero_sp : evalEllMulList spZ_testPrefix spZ_dh ≠ 0 := by decide

private theorem evalEll_mul_gen_zero {K : Type*} [CommRing K] {d : ℕ}
    (g : MvPolynomial (Fin 4) ℤ) (hg_hom : g.IsHomogeneous d) (hd : d ≤ 9)
    (hvan : ∀ a0 a1 a2 a3 : ℕ, a0 + a1 + a2 + a3 = 9 - d →
      evalEll ℤ (monomial (toExp ![a0, a1, a2, a3]) (1 : ℤ) * g) = 0)
    (c : MvPolynomial (Fin 4) K) :
    evalEll K (c * MvPolynomial.map (Int.castRingHom K) g) = 0 := by
  rw [c.as_sum, Finset.sum_mul, evalEll_sum]
  apply Finset.sum_eq_zero
  intro e _
  have hsm : monomial e (c.coeff e) = c.coeff e • monomial e (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, smul_mul_assoc, evalEll_smul]
  have he_eq : e = toExp ![e 0, e 1, e 2, e 3] := by ext i; fin_cases i <;> rfl
  by_cases hdeg : e 0 + e 1 + e 2 + e 3 = 9 - d
  · have hmap : monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g =
        MvPolynomial.map (Int.castRingHom K) (monomial (toExp ![e 0, e 1, e 2, e 3]) (1 : ℤ) * g) := by
      rw [map_mul, MvPolynomial.map_monomial, map_one (Int.castRingHom K), ← he_eq]
    rw [hmap, evalEll_map, hvan (e 0) (e 1) (e 2) (e 3) hdeg, map_zero, mul_zero]
  · suffices h0 : evalEll K (monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g) = 0 by
      rw [h0, mul_zero]
    unfold evalEll
    apply Finset.sum_eq_zero
    intro m hm
    have hm_ne : (monomial e (1 : K) * MvPolynomial.map (Int.castRingHom K) g).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    rw [mul_comm, MvPolynomial.coeff_mul_monomial'] at hm_ne
    split_ifs at hm_ne with hle
    · rw [MvPolynomial.coeff_map] at hm_ne
      have hnz : g.coeff (m - e) ≠ 0 := fun h => hm_ne (by simp [h])
      have hgd := isHomogeneous_coeff_deg hg_hom hnz
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at hgd
      have hne9 : m 0 + m 1 + m 2 + m 3 ≠ 9 := by omega
      have hell0 : ellOfQuad (m 0) (m 1) (m 2) (m 3) = 0 := by
        unfold ellOfQuad; simp [hne9]
      rw [hell0, Int.cast_zero, zero_mul]
    · exact (hm_ne rfl).elim

private theorem eq_evalMvZ_dh : seedDhZ = evalMvZ ℤ spZ_dh := by
  change (∑ i : Fin 8, monomial (toExp (AMons i)) (seedTangentZ ⟨29 + i.val, by omega⟩)) +
    (∑ i : Fin 8, monomial (toExp (BMons i)) (seedTangentZ ⟨37 + i.val, by omega⟩)) =
    evalMvZ ℤ (spZ_dhA ++ spZ_dhB)
  rw [sum_monomial_eq_evalMvZ AMons (fun i => seedTangentZ ⟨29 + i.val, by omega⟩) spZ_dhA (by decide),
    sum_monomial_eq_evalMvZ BMons (fun i => seedTangentZ ⟨37 + i.val, by omega⟩) spZ_dhB (by decide),
    ← evalMvZ_append]

private theorem eq_evalMvZ_test : seedTestZ = evalMvZ ℤ spZ_testPrefix * evalMvZ ℤ spZ_dh := by
  have hexp : Finsupp.single (0 : Fin 4) 3 + Finsupp.single (2 : Fin 4) 1 = toExp ![3, 0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have hX3 : -((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 3 * MvPolynomial.X 2) =
      monomial (toExp ![3, 0, 1, 0]) (-1 : ℤ) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      hexp, ← map_neg (MvPolynomial.monomial (toExp ![3, 0, 1, 0]))]
  rw [seedTestZ, neg_mul, ← mul_neg, hX3, mul_comm seedQ1, eq_evalMvZ_Q1, eq_evalMvZ_dh,
    spZ_testPrefix, evalMvZ_mulTermSpZ]
  simp only [Int.cast_id]

def artinianGensZ : Fin 4 → MvPolynomial (Fin 4) ℤ :=
  ![seedQ2, seedCurveH, (3 : ℤ) • seedQ1 ^ 2, seedG2]

theorem seed_test_not_mem_artinian (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.map (Int.castRingHom K) seedTestZ ∉
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom K) (artinianGensZ j))) := by
  intro hmem
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : evalEll K (MvPolynomial.map (Int.castRingHom K) seedTestZ) = 0 := by
    rw [← hc, evalEll_sum]
    apply Finset.sum_eq_zero
    intro j _
    fin_cases j
    · exact evalEll_mul_gen_zero seedQ2 seedQ2_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_Q2, evalEll_monomial_mul_evalMvZ]
          exact evalEll_Q2_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 0)
    · exact evalEll_mul_gen_zero seedCurveH seedCurveH_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_h, evalEll_monomial_mul_evalMvZ]
          exact evalEll_h_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 1)
    · exact evalEll_mul_gen_zero ((3 : ℤ) • seedQ1 ^ 2) seed3Q1sq_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_3Q1sq, evalEll_monomial_mul_evalMvZ]
          exact evalEll_3Q1sq_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 2)
    · exact evalEll_mul_gen_zero seedG2 seedG2_homog (by omega)
        (fun a0 a1 a2 a3 hdeg => by
          rw [eq_evalMvZ_g2, evalEll_monomial_mul_evalMvZ]
          exact evalEll_g2_vanish ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ hdeg)
        (c 3)
  rw [evalEll_map, eq_evalMvZ_test, evalEll_mul_evalMvZ] at h0
  exact Int.cast_ne_zero.mpr evalEll_test_ne_zero_sp h0

end SeedArtinianDual

/-! ## 7. Smoothness of `C_0`, Artinian Regularity of `(Q2, h, 3 Q1^2, g2)`, and Smoothness of `H_0` -/

def degs_C0 : Fin 8 → ℕ := ![2, 3, 3, 3, 3, 3, 3, 3]
private def genDesc_C0_0 : SpTree := SpTree.leaf [(0,0,1,1,1), (1,1,0,0,1), (2,0,0,0,6)]
private def genDesc_C0_1 : SpTree := SpTree.leaf [(1,0,2,0,1), (0,2,1,0,1), (0,1,1,1,1), (2,0,1,0,1), (1,0,1,1,6), (0,0,1,2,1), (0,3,0,0,6), (0,2,0,1,1), (0,1,0,2,1), (3,0,0,0,1), (2,0,0,1,1)]
private def genDesc_C0_2 : SpTree := SpTree.leaf [(1,0,2,0,6), (0,2,1,0,2), (1,1,1,0,3), (0,1,1,1,1), (2,0,1,0,5), (1,0,1,1,6), (0,3,0,0,4), (1,2,0,0,6), (0,2,0,1,2), (1,1,0,1,3), (0,1,0,2,1), (3,0,0,0,4), (2,0,0,1,5), (1,0,0,2,5)]
private def genDesc_C0_3 : SpTree := SpTree.leaf [(0,0,2,1,6), (1,1,1,0,2), (2,0,1,0,3), (1,0,1,1,5), (0,0,1,2,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,1), (2,1,0,0,1), (1,1,0,1,4), (0,1,0,2,1), (3,0,0,0,5), (2,0,0,1,6), (1,0,0,2,3)]
private def genDesc_C0_4 : SpTree := SpTree.leaf [(0,0,3,0,6), (1,0,2,0,5), (0,0,2,1,1), (0,2,1,0,1), (1,1,1,0,4), (0,1,1,1,2), (2,0,1,0,6), (1,0,1,1,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,2), (2,1,0,0,1), (1,1,0,1,3), (3,0,0,0,5)]
private def genDesc_C0_5 : SpTree := SpTree.leaf [(0,1,1,1,5), (2,0,1,0,2), (0,0,1,2,6), (1,2,0,0,1), (0,2,0,1,3), (1,1,0,1,1), (0,1,0,2,5), (3,0,0,0,1), (2,0,0,1,6), (1,0,0,2,1), (0,0,0,3,6)]
private def genDesc_C0_6 : SpTree := SpTree.leaf [(0,1,2,0,5), (0,0,2,1,6), (0,2,1,0,3), (1,1,1,0,1), (0,1,1,1,5), (2,0,1,0,6), (1,0,1,1,2), (0,0,1,2,6), (1,2,0,0,1), (1,1,0,1,2), (3,0,0,0,1)]
private def genDesc_C0_7 : SpTree := SpTree.leaf [(1,0,2,0,5), (0,2,1,0,6), (2,0,1,0,6), (0,0,1,2,1), (0,2,0,1,1), (0,1,0,2,2), (2,0,0,1,1)]
def gensDesc_C0 (j : Fin 8) : SpTree :=
  match j.val with | 0 => genDesc_C0_0 | 1 => genDesc_C0_1 | 2 => genDesc_C0_2 | 3 => genDesc_C0_3 | 4 => genDesc_C0_4 | 5 => genDesc_C0_5 | 6 => genDesc_C0_6 | 7 => genDesc_C0_7 | _ => SpTree.leaf []
private def lift_C0_0_0 : SpTree := SpTree.node (SpTree.leaf [(0,0,4,0,3), (0,1,3,0,1), (1,0,3,0,1), (0,0,3,1,2), (0,1,2,1,2), (1,0,2,1,1), (0,0,2,2,3), (1,2,1,0,6), (0,2,1,1,4), (1,1,1,1,1), (0,1,1,2,4), (2,0,1,1,6), (0,0,1,3,2), (0,4,0,0,6), (1,3,0,0,2), (0,3,0,1,5)]) (SpTree.leaf [(2,2,0,0,3), (0,2,0,2,5), (3,1,0,0,6), (2,1,0,1,5), (1,1,0,2,1), (0,1,0,3,2), (4,0,0,0,6), (1,0,0,3,4), (0,0,0,4,3)])
private def lift_C0_0_1 : SpTree := SpTree.leaf [(0,0,3,0,3), (0,1,2,0,4), (1,0,2,0,3), (0,0,2,1,2), (0,2,1,0,6), (1,1,1,0,4), (0,1,1,1,2), (2,0,1,0,5), (1,0,1,1,1), (0,0,1,2,2), (1,2,0,0,2), (0,2,0,1,3), (1,1,0,1,2), (0,1,0,2,3), (2,0,0,1,3), (0,0,0,3,5)]
private def lift_C0_0_2 : SpTree := SpTree.leaf [(0,0,3,0,1), (0,1,2,0,5), (1,0,2,0,3), (0,0,2,1,6), (0,2,1,0,2), (1,1,1,0,2), (0,1,1,1,3), (1,0,1,1,4), (0,0,1,2,6), (1,2,0,0,1), (0,2,0,1,3), (1,1,0,1,6), (0,1,0,2,1), (1,0,0,2,2)]
private def lift_C0_0_3 : SpTree := SpTree.leaf [(0,0,3,0,6), (1,0,2,0,2), (0,0,2,1,5), (0,2,1,0,6), (1,1,1,0,1), (0,1,1,1,3), (2,0,1,0,6), (1,0,1,1,4), (1,2,0,0,6), (0,2,0,1,6), (1,1,0,1,1), (0,1,0,2,3), (2,0,0,1,1), (1,0,0,2,6), (0,0,0,3,5)]
private def lift_C0_0_4 : SpTree := SpTree.leaf [(0,1,2,0,5), (1,0,2,0,3), (0,0,2,1,3), (0,2,1,0,6), (1,1,1,0,2), (0,1,1,1,5), (2,0,1,0,6), (1,0,1,1,3), (0,0,1,2,4), (0,2,0,1,6), (1,1,0,1,6), (0,1,0,2,3), (2,0,0,1,2), (0,0,0,3,4)]
private def lift_C0_0_5 : SpTree := SpTree.leaf [(0,0,3,0,5), (0,1,2,0,2), (1,0,2,0,3), (0,0,2,1,4), (0,2,1,0,2), (1,1,1,0,6), (0,1,1,1,1), (2,0,1,0,3), (1,0,1,1,4), (0,0,1,2,5), (1,2,0,0,3), (0,2,0,1,2), (1,0,0,2,1)]
private def lift_C0_0_6 : SpTree := SpTree.leaf [(0,0,3,0,1), (0,1,2,0,3), (1,0,2,0,2), (0,0,2,1,2), (0,2,1,0,3), (1,1,1,0,4), (0,1,1,1,3), (2,0,1,0,2), (0,0,1,2,3), (0,2,0,1,3), (1,1,0,1,4), (0,1,0,2,6), (2,0,0,1,3), (1,0,0,2,1), (0,0,0,3,3)]
private def lift_C0_0_7 : SpTree := SpTree.leaf [(0,0,3,0,3), (0,1,2,0,1), (1,0,2,0,5), (0,0,2,1,4), (0,2,1,0,4), (1,1,1,0,1), (0,1,1,1,3), (2,0,1,0,3), (0,0,1,2,5), (1,2,0,0,4), (0,2,0,1,2), (1,1,0,1,3), (0,1,0,2,5), (1,0,0,2,1), (0,0,0,3,2)]
def lifts_C0_0 (j : Fin 8) : SpTree :=
  match j.val with | 0 => lift_C0_0_0 | 1 => lift_C0_0_1 | 2 => lift_C0_0_2 | 3 => lift_C0_0_3 | 4 => lift_C0_0_4 | 5 => lift_C0_0_5 | 6 => lift_C0_0_6 | 7 => lift_C0_0_7 | _ => SpTree.leaf []
def q_C0_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,5,0,5), (1,0,5,0,6), (0,0,5,1,9), (0,2,4,0,11), (1,1,4,0,15), (0,1,4,1,14), (2,0,4,0,25), (1,0,4,1,25), (0,0,4,2,17), (0,3,3,0,11), (1,2,3,0,31), (0,2,3,1,33), (2,1,3,0,24), (1,1,3,1,44), (0,1,3,2,28), (3,0,3,0,27)]) (SpTree.node (SpTree.leaf [(2,0,3,1,51), (1,0,3,2,37), (0,0,3,3,18), (0,4,2,0,14), (1,3,2,0,24), (0,3,2,1,25), (2,2,2,0,36), (1,2,2,1,68), (0,2,2,2,42), (3,1,2,0,24), (2,1,2,1,59), (1,1,2,2,57), (0,1,2,3,31), (4,0,2,0,20), (3,0,2,1,39), (2,0,2,2,56)]) (SpTree.leaf [(1,0,2,3,33), (0,0,2,4,19), (0,5,1,0,8), (1,4,1,0,20), (0,4,1,1,16), (2,3,1,0,16), (1,3,1,1,43), (0,3,1,2,29), (3,2,1,0,34), (2,2,1,1,64), (1,2,1,2,57), (0,2,1,3,27), (4,1,1,0,7), (3,1,1,1,45), (2,1,1,2,54), (1,1,1,3,37)]))) (SpTree.node (SpTree.leaf [(0,1,1,4,18), (5,0,1,0,10), (4,0,1,1,28), (3,0,1,2,31), (2,0,1,3,39), (1,0,1,4,21), (0,0,1,5,9), (1,5,0,0,4), (0,5,0,1,6), (2,4,0,0,11), (1,4,0,1,22), (0,4,0,2,9), (3,3,0,0,3), (2,3,0,1,24), (1,3,0,2,26), (0,3,0,3,12)]) (SpTree.node (SpTree.leaf [(4,2,0,0,9), (3,2,0,1,25), (2,2,0,2,33), (1,2,0,3,24), (0,2,0,4,7), (5,1,0,0,6), (4,1,0,1,14), (3,1,0,2,16), (2,1,0,3,18), (1,1,0,4,10), (0,1,0,5,2), (6,0,0,0,5), (5,0,0,1,3), (4,0,0,2,7), (3,0,0,3,19), (2,0,0,4,12)]) (SpTree.leaf [(1,0,0,5,3)])))
private def lift_C0_1_0 : SpTree := SpTree.node (SpTree.leaf [(0,0,4,0,2), (0,1,3,0,4), (0,0,3,1,3), (0,1,2,1,2), (1,0,2,1,5), (0,0,2,2,1), (0,3,1,0,6), (0,2,1,1,2), (1,1,1,1,6), (1,0,1,2,1), (0,0,1,3,2), (0,4,0,0,3), (1,3,0,0,4), (0,3,0,1,3), (1,2,0,1,5), (0,2,0,2,4)]) (SpTree.leaf [(2,1,0,1,2), (1,1,0,2,5), (0,1,0,3,2), (2,0,0,2,6), (1,0,0,3,5), (0,0,0,4,4)])
private def lift_C0_1_1 : SpTree := SpTree.leaf [(0,0,3,0,3), (0,1,2,0,1), (1,0,2,0,3), (0,0,2,1,6), (0,2,1,0,6), (0,1,1,1,6), (2,0,1,0,4), (1,0,1,1,6), (0,0,1,2,5), (0,3,0,0,2), (0,2,0,1,2), (1,1,0,1,4), (0,1,0,2,1), (2,0,0,1,3), (1,0,0,2,6), (0,0,0,3,1)]
private def lift_C0_1_2 : SpTree := SpTree.leaf [(0,0,3,0,4), (0,1,2,0,4), (1,0,2,0,1), (0,0,2,1,3), (0,2,1,0,2), (1,1,1,0,3), (0,1,1,1,3), (0,0,1,2,6), (0,3,0,0,1), (1,1,0,1,4), (0,1,0,2,4), (1,0,0,2,6), (0,0,0,3,4)]
private def lift_C0_1_3 : SpTree := SpTree.leaf [(0,0,3,0,1), (1,0,2,0,6), (0,0,2,1,1), (0,2,1,0,6), (1,1,1,0,5), (1,0,1,1,5), (0,0,1,2,4), (0,3,0,0,6), (0,2,0,1,1), (1,1,0,1,6), (0,1,0,2,1), (2,0,0,1,1), (1,0,0,2,4), (0,0,0,3,6)]
private def lift_C0_1_4 : SpTree := SpTree.leaf [(0,1,2,0,6), (0,0,2,1,4), (0,2,1,0,6), (1,1,1,0,4), (0,1,1,1,5), (2,0,1,0,4), (0,2,0,1,6), (1,1,0,1,6), (0,1,0,2,2), (2,0,0,1,2), (1,0,0,2,2), (0,0,0,3,1)]
private def lift_C0_1_5 : SpTree := SpTree.leaf [(0,0,3,0,4), (0,1,2,0,6), (1,0,2,0,4), (0,0,2,1,5), (0,2,1,0,2), (1,1,1,0,5), (0,1,1,1,5), (2,0,1,0,5), (1,0,1,1,1), (0,0,1,2,3), (0,3,0,0,3), (0,2,0,1,3), (1,1,0,1,6), (0,1,0,2,4), (1,0,0,2,3)]
private def lift_C0_1_6 : SpTree := SpTree.leaf [(0,0,3,0,4), (1,0,2,0,2), (0,0,2,1,5), (0,2,1,0,3), (1,1,1,0,4), (0,1,1,1,6), (2,0,1,0,6), (1,0,1,1,5), (0,0,1,2,3), (0,2,0,1,3), (1,1,0,1,4), (0,1,0,2,1), (2,0,0,1,3), (1,0,0,2,4), (0,0,0,3,1)]
private def lift_C0_1_7 : SpTree := SpTree.leaf [(0,0,3,0,3), (0,1,2,0,2), (1,0,2,0,1), (0,2,1,0,4), (1,1,1,0,1), (2,0,1,0,5), (1,0,1,1,6), (0,0,1,2,6), (0,3,0,0,4), (0,2,0,1,3), (1,1,0,1,5), (0,1,0,2,1), (1,0,0,2,4)]
def lifts_C0_1 (j : Fin 8) : SpTree :=
  match j.val with | 0 => lift_C0_1_0 | 1 => lift_C0_1_1 | 2 => lift_C0_1_2 | 3 => lift_C0_1_3 | 4 => lift_C0_1_4 | 5 => lift_C0_1_5 | 6 => lift_C0_1_6 | 7 => lift_C0_1_7 | _ => SpTree.leaf []
def q_C0_1 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,5,0,8), (1,0,5,0,6), (0,0,5,1,8), (0,2,4,0,11), (1,1,4,0,17), (0,1,4,1,16), (2,0,4,0,18), (1,0,4,1,21), (0,0,4,2,14), (0,3,3,0,11), (1,2,3,0,26), (0,2,3,1,33), (2,1,3,0,28), (1,1,3,1,43), (0,1,3,2,30), (3,0,3,0,19)]) (SpTree.leaf [(2,0,3,1,44), (1,0,3,2,42), (0,0,3,3,20), (0,4,2,0,11), (1,3,2,0,27), (0,3,2,1,33), (2,2,2,0,37), (1,2,2,1,60), (0,2,2,2,42), (3,1,2,0,25), (2,1,2,1,64), (1,1,2,2,61), (0,1,2,3,29), (4,0,2,0,21), (3,0,2,1,42), (2,0,2,2,63)])) (SpTree.node (SpTree.leaf [(1,0,2,3,39), (0,0,2,4,18), (0,5,1,0,12), (1,4,1,0,17), (0,4,1,1,21), (2,3,1,0,29), (1,3,1,1,47), (0,3,1,2,32), (3,2,1,0,17), (2,2,1,1,51), (1,2,1,2,53), (0,2,1,3,25), (4,1,1,0,10), (3,1,1,1,51), (2,1,1,2,53), (1,1,1,3,46)]) (SpTree.node (SpTree.leaf [(0,1,1,4,17), (5,0,1,0,5), (4,0,1,1,16), (3,0,1,2,37), (2,0,1,3,46), (1,0,1,4,25), (0,0,1,5,5), (0,6,0,0,3), (1,5,0,0,6), (0,5,0,1,6), (2,4,0,0,4), (1,4,0,1,18), (0,4,0,2,12), (3,3,0,0,9), (2,3,0,1,30), (1,3,0,2,32)]) (SpTree.leaf [(0,3,0,3,14), (3,2,0,1,15), (2,2,0,2,30), (1,2,0,3,27), (0,2,0,4,9), (4,1,0,1,15), (3,1,0,2,28), (2,1,0,3,25), (1,1,0,4,21), (0,1,0,5,5), (5,0,0,1,3), (4,0,0,2,16), (3,0,0,3,24), (2,0,0,4,18), (1,0,0,5,8)])))
private def lift_C0_2_0 : SpTree := SpTree.leaf [(0,0,3,0,3), (0,1,2,0,2), (0,0,2,1,3), (1,0,1,1,1), (0,0,1,2,2), (0,2,0,1,6), (1,1,0,1,5), (1,0,0,2,3), (0,0,0,3,5)]
private def lift_C0_2_1 : SpTree := SpTree.leaf [(1,0,1,0,5), (0,0,1,1,6), (1,1,0,0,6), (0,1,0,1,3), (2,0,0,0,5), (0,0,0,2,3)]
private def lift_C0_2_2 : SpTree := SpTree.leaf [(0,0,2,0,4), (1,0,1,0,3), (1,1,0,0,2), (0,1,0,1,1), (1,0,0,1,6), (0,0,0,2,2)]
private def lift_C0_2_3 : SpTree := SpTree.leaf [(0,0,2,0,6), (0,1,1,0,5), (1,0,1,0,2), (0,0,1,1,1), (1,1,0,0,1), (0,1,0,1,2), (2,0,0,0,2), (1,0,0,1,3), (0,0,0,2,5)]
private def lift_C0_2_4 : SpTree := SpTree.leaf [(0,0,2,0,6), (0,1,1,0,2), (1,0,1,0,5), (0,0,1,1,4), (1,1,0,0,4), (0,1,0,1,4), (2,0,0,0,3), (1,0,0,1,4), (0,0,0,2,4)]
private def lift_C0_2_5 : SpTree := SpTree.leaf [(0,0,2,0,6), (0,1,1,0,5), (1,0,1,0,1), (0,0,1,1,2), (1,1,0,0,5), (0,1,0,1,3), (2,0,0,0,4), (1,0,0,1,4)]
private def lift_C0_2_6 : SpTree := SpTree.leaf [(0,0,2,0,6), (0,1,1,0,2), (1,0,1,0,6), (0,0,1,1,3), (0,1,0,1,2), (2,0,0,0,1), (1,0,0,1,4), (0,0,0,2,4)]
private def lift_C0_2_7 : SpTree := SpTree.leaf [(0,1,1,0,1), (1,0,1,0,5), (0,1,0,1,4), (2,0,0,0,4), (1,0,0,1,1)]
def lifts_C0_2 (j : Fin 8) : SpTree :=
  match j.val with | 0 => lift_C0_2_0 | 1 => lift_C0_2_1 | 2 => lift_C0_2_2 | 3 => lift_C0_2_3 | 4 => lift_C0_2_4 | 5 => lift_C0_2_5 | 6 => lift_C0_2_6 | 7 => lift_C0_2_7 | _ => SpTree.leaf []
def q_C0_2 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,5,0,5), (0,1,4,0,6), (1,0,4,0,12), (0,0,4,1,15), (0,2,3,0,6), (1,1,3,0,18), (0,1,3,1,23), (2,0,3,0,33), (1,0,3,1,25), (0,0,3,2,19), (0,3,2,0,6), (1,2,2,0,26), (0,2,2,1,16), (2,1,2,0,23), (1,1,2,1,37), (0,1,2,2,25)]) (SpTree.leaf [(3,0,2,0,36), (2,0,2,1,46), (1,0,2,2,33), (0,0,2,3,19), (0,4,1,0,1), (1,3,1,0,15), (0,3,1,1,15), (2,2,1,0,18), (1,2,1,1,28), (0,2,1,2,17), (3,1,1,0,17), (2,1,1,1,47), (1,1,1,2,35), (0,1,1,3,17), (4,0,1,0,18), (3,0,1,1,33)])) (SpTree.node (SpTree.leaf [(2,0,1,2,34), (1,0,1,3,19), (0,0,1,4,7), (1,4,0,0,7), (0,4,0,1,4), (2,3,0,0,11), (1,3,0,1,16), (0,3,0,2,9), (3,2,0,0,5), (2,2,0,1,26), (1,2,0,2,23), (0,2,0,3,7), (4,1,0,0,7), (3,1,0,1,22), (2,1,0,2,23), (1,1,0,3,18)]) (SpTree.leaf [(0,1,0,4,4), (5,0,0,0,5), (4,0,0,1,16), (3,0,0,2,23), (2,0,0,3,20), (1,0,0,4,7)]))
private def lift_C0_3_0 : SpTree := SpTree.leaf [(0,0,4,0,3), (0,1,3,0,6), (0,0,3,1,3), (0,1,2,1,2), (1,0,2,1,5), (0,0,2,2,1), (0,1,1,2,4), (1,0,1,2,1), (1,0,0,3,6), (0,0,0,4,6)]
private def lift_C0_3_1 : SpTree := SpTree.leaf [(0,0,3,0,1), (0,1,2,0,5), (1,0,2,0,1), (0,2,1,0,2), (0,1,1,1,2), (2,0,1,0,6), (0,0,1,2,5), (0,2,0,1,5), (1,1,0,1,5), (0,1,0,2,2), (2,0,0,1,4), (1,0,0,2,1)]
private def lift_C0_3_2 : SpTree := SpTree.leaf [(0,0,3,0,6), (0,1,2,0,6), (1,0,2,0,5), (0,2,1,0,3), (1,1,1,0,1), (0,1,1,1,4), (1,0,1,1,6), (0,0,1,2,2), (0,2,0,1,4), (1,1,0,1,3), (0,1,0,2,4), (0,0,0,3,3)]
private def lift_C0_3_3 : SpTree := SpTree.leaf [(0,0,3,0,5), (1,0,2,0,2), (0,2,1,0,2), (1,1,1,0,4), (1,0,1,1,3), (0,0,1,2,6), (0,2,0,1,5), (1,1,0,1,5), (0,1,0,2,1), (2,0,0,1,4), (1,0,0,2,2), (0,0,0,3,5)]
private def lift_C0_3_4 : SpTree := SpTree.leaf [(0,1,2,0,2), (0,0,2,1,6), (0,2,1,0,2), (1,1,1,0,6), (0,1,1,1,6), (2,0,1,0,6), (1,0,1,1,3), (0,0,1,2,1), (0,2,0,1,5), (1,1,0,1,2), (1,0,0,2,3), (0,0,0,3,1)]
private def lift_C0_3_5 : SpTree := SpTree.leaf [(0,0,3,0,6), (0,1,2,0,2), (1,0,2,0,6), (0,2,1,0,3), (1,1,1,0,4), (0,1,1,1,3), (2,0,1,0,4), (1,0,1,1,6), (0,0,1,2,4), (0,2,0,1,4), (1,1,0,1,6), (0,1,0,2,1), (2,0,0,1,4), (1,0,0,2,1), (0,0,0,3,6)]
private def lift_C0_3_6 : SpTree := SpTree.leaf [(0,0,3,0,6), (1,0,2,0,3), (0,0,2,1,3), (0,2,1,0,1), (1,1,1,0,6), (0,1,1,1,5), (2,0,1,0,2), (1,0,1,1,5), (0,0,1,2,5), (0,2,0,1,6), (1,1,0,1,1), (0,1,0,2,3), (1,0,0,2,1)]
private def lift_C0_3_7 : SpTree := SpTree.leaf [(0,0,3,0,1), (0,1,2,0,3), (1,0,2,0,5), (0,0,2,1,5), (0,2,1,0,6), (1,1,1,0,5), (2,0,1,0,4), (1,0,1,1,3), (0,0,1,2,2), (0,2,0,1,1), (1,1,0,1,2), (0,1,0,2,2), (2,0,0,1,4), (0,0,0,3,6)]
def lifts_C0_3 (j : Fin 8) : SpTree :=
  match j.val with | 0 => lift_C0_3_0 | 1 => lift_C0_3_1 | 2 => lift_C0_3_2 | 3 => lift_C0_3_3 | 4 => lift_C0_3_4 | 5 => lift_C0_3_5 | 6 => lift_C0_3_6 | 7 => lift_C0_3_7 | _ => SpTree.leaf []
def q_C0_3 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,5,0,6), (1,0,5,0,6), (0,0,5,1,15), (0,2,4,0,7), (1,1,4,0,22), (0,1,4,1,18), (2,0,4,0,30), (1,0,4,1,26), (0,0,4,2,16), (0,3,3,0,11), (1,2,3,0,35), (0,2,3,1,26), (2,1,3,0,29), (1,1,3,1,52), (0,1,3,2,22), (3,0,3,0,30)]) (SpTree.leaf [(2,0,3,1,48), (1,0,3,2,33), (0,0,3,3,19), (0,4,2,0,15), (1,3,2,0,22), (0,3,2,1,18), (2,2,2,0,31), (1,2,2,1,51), (0,2,2,2,37), (3,1,2,0,28), (2,1,2,1,54), (1,1,2,2,57), (0,1,2,3,22), (4,0,2,0,18), (3,0,2,1,47), (2,0,2,2,41)])) (SpTree.node (SpTree.leaf [(1,0,2,3,38), (0,0,2,4,14), (0,5,1,0,4), (1,4,1,0,8), (0,4,1,1,15), (2,3,1,0,16), (1,3,1,1,33), (0,3,1,2,30), (3,2,1,0,12), (2,2,1,1,57), (1,2,1,2,53), (0,2,1,3,30), (4,1,1,0,10), (3,1,1,1,33), (2,1,1,2,51), (1,1,1,3,40)]) (SpTree.node (SpTree.leaf [(0,1,1,4,17), (5,0,1,0,6), (4,0,1,1,21), (3,0,1,2,33), (2,0,1,3,41), (1,0,1,4,19), (0,0,1,5,11), (0,5,0,1,8), (1,4,0,1,19), (0,4,0,2,10), (2,3,0,1,14), (1,3,0,2,21), (0,3,0,3,10), (3,2,0,1,16), (2,2,0,2,25), (1,2,0,3,25)]) (SpTree.leaf [(0,2,0,4,11), (4,1,0,1,9), (3,1,0,2,20), (2,1,0,3,20), (1,1,0,4,16), (0,1,0,5,8), (5,0,0,1,4), (4,0,0,2,12), (3,0,0,3,17), (2,0,0,4,22), (1,0,0,5,6), (0,0,0,6,5)])))

def degs_Art : Fin 4 → ℕ := ![2, 3, 4, 4]
private def genDesc_Art_0 : SpTree := SpTree.leaf [(0,0,1,1,1), (1,1,0,0,1), (2,0,0,0,6)]
private def genDesc_Art_1 : SpTree := SpTree.leaf [(1,0,2,0,1), (0,2,1,0,1), (0,1,1,1,1), (2,0,1,0,1), (1,0,1,1,6), (0,0,1,2,1), (0,3,0,0,6), (0,2,0,1,1), (0,1,0,2,1), (3,0,0,0,1), (2,0,0,1,1)]
private def genDesc_Art_2 : SpTree := SpTree.leaf [(0,0,4,0,5), (0,0,3,1,2), (0,2,2,0,3), (2,0,2,0,5), (0,0,2,2,1), (0,2,1,1,2), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,5), (2,2,0,0,5), (0,2,0,2,5), (4,0,0,0,3), (2,0,0,2,6), (0,0,0,4,3)]
private def genDesc_Art_3 : SpTree := SpTree.leaf [(0,0,4,0,1), (0,0,3,1,6), (0,2,2,0,6), (1,1,2,0,1), (0,0,2,2,6), (0,2,1,1,1), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,1), (1,3,0,0,6), (2,2,0,0,6), (1,1,0,2,6)]
def gensDesc_Art (j : Fin 4) : SpTree :=
  match j.val with | 0 => genDesc_Art_0 | 1 => genDesc_Art_1 | 2 => genDesc_Art_2 | 3 => genDesc_Art_3 | _ => SpTree.leaf []
private def lift_Art_0_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,8,0,2), (0,1,7,0,6), (1,0,7,0,2), (0,0,7,1,5), (1,1,6,0,2), (0,1,6,1,2), (2,0,6,0,6), (1,0,6,1,1), (0,0,6,2,4), (1,2,5,0,6), (0,2,5,1,1), (2,1,5,0,3), (0,1,5,2,1), (2,0,5,1,3), (1,0,5,2,4), (0,0,5,3,4)]) (SpTree.node (SpTree.leaf [(1,3,4,0,6), (0,3,4,1,6), (2,2,4,0,2), (1,2,4,1,2), (0,2,4,2,3), (2,1,4,1,3), (1,1,4,2,4), (0,1,4,3,5), (3,0,4,1,3), (2,0,4,2,3), (1,0,4,3,6), (0,0,4,4,5), (0,5,3,0,2), (1,4,3,0,2), (0,4,3,1,6), (2,3,3,0,5)]) (SpTree.leaf [(1,3,3,1,4), (0,3,3,2,2), (2,2,3,1,2), (1,2,3,2,5), (0,2,3,3,2), (3,1,3,1,4), (2,1,3,2,3), (1,1,3,3,2), (0,1,3,4,2), (2,0,3,3,6), (1,0,3,4,6), (0,0,3,5,3), (0,6,2,0,1), (1,5,2,0,5), (0,5,2,1,1), (2,4,2,0,1)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,4,2,2,2), (1,3,2,2,6), (0,3,2,3,6), (2,2,2,2,3), (1,2,2,3,4), (0,2,2,4,2), (2,1,2,3,2), (1,1,2,4,6), (0,1,2,5,5), (4,0,2,2,6), (3,0,2,3,1), (2,0,2,4,4), (1,0,2,5,2), (0,0,2,6,1), (0,7,1,0,3), (1,6,1,0,2)]) (SpTree.leaf [(2,5,1,0,2), (1,5,1,1,2), (0,5,1,2,1), (2,4,1,1,5), (1,4,1,2,1), (0,4,1,3,5), (3,3,1,1,3), (2,3,1,2,3), (1,3,1,3,6), (0,3,1,4,1), (4,2,1,1,4), (2,2,1,3,5), (1,2,1,4,4), (5,1,1,1,5), (3,1,1,3,3), (2,1,1,4,3)])) (SpTree.node (SpTree.leaf [(6,0,1,1,6), (3,0,1,4,2), (2,0,1,5,2), (0,0,1,7,2), (1,7,0,0,2), (0,7,0,1,3), (2,6,0,0,5), (1,6,0,1,2), (3,5,0,0,6), (2,5,0,1,2), (0,5,0,3,1), (4,4,0,0,6), (1,4,0,3,4), (0,4,0,4,2), (5,3,0,0,6), (1,3,0,4,4)]) (SpTree.leaf [(0,3,0,5,3), (6,2,0,0,6), (2,2,0,4,2), (0,2,0,6,3), (7,1,0,0,6), (3,1,0,4,2), (1,1,0,6,1), (0,1,0,7,3), (8,0,0,0,6), (3,0,0,5,5), (2,0,0,6,5), (1,0,0,7,5), (0,0,0,8,2)])))
private def lift_Art_0_1 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,7,0,4), (0,1,6,0,4), (0,0,6,1,4), (0,2,5,0,6), (1,1,5,0,4), (0,1,5,1,3), (2,0,5,0,5), (1,0,5,1,2), (0,0,5,2,3), (0,3,4,0,3), (1,2,4,0,1), (2,1,4,0,1), (1,1,4,1,6), (0,1,4,2,4), (3,0,4,0,6), (2,0,4,1,6)]) (SpTree.leaf [(1,0,4,2,6), (0,0,4,3,2), (1,3,3,0,6), (2,2,3,0,1), (1,2,3,1,4), (0,2,3,2,4), (3,1,3,0,4), (2,1,3,1,6), (1,1,3,2,4), (0,1,3,3,1), (4,0,3,0,6), (3,0,3,1,2), (2,0,3,2,6), (0,5,2,0,5), (1,4,2,0,3), (0,4,2,1,5)])) (SpTree.node (SpTree.leaf [(1,3,2,1,6), (0,3,2,2,6), (2,2,2,1,4), (0,2,2,3,1), (3,1,2,1,2), (2,1,2,2,3), (1,1,2,3,2), (0,1,2,4,6), (4,0,2,1,3), (3,0,2,2,4), (2,0,2,3,5), (1,0,2,4,6), (0,0,2,5,3), (0,6,1,0,3), (1,5,1,0,6), (1,4,1,1,2)]) (SpTree.node (SpTree.leaf [(0,4,1,2,5), (1,3,1,2,6), (0,3,1,3,5), (2,2,1,2,5), (1,2,1,3,1), (0,2,1,4,5), (3,1,1,2,6), (2,1,1,3,6), (0,1,1,5,1), (4,0,1,2,2), (3,0,1,3,2), (2,0,1,4,2), (1,0,1,5,6), (0,0,1,6,6), (0,7,0,0,4), (1,6,0,0,4)]) (SpTree.leaf [(0,6,0,1,3), (1,5,0,1,6), (0,5,0,2,1), (2,2,0,3,5), (1,2,0,4,1), (0,2,0,5,6), (3,1,0,3,6), (2,1,0,4,6), (4,0,0,3,3), (3,0,0,4,6), (2,0,0,5,5), (1,0,0,6,4), (0,0,0,7,4)])))
private def lift_Art_0_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,5), (1,1,4,0,3), (0,1,4,1,6), (2,0,4,0,3), (1,0,4,1,1), (0,0,4,2,1), (0,3,3,0,4), (1,2,3,0,4), (0,2,3,1,5), (2,1,3,0,1), (1,1,3,1,2), (0,1,3,2,2), (3,0,3,0,5), (2,0,3,1,1), (1,0,3,2,4), (0,0,3,3,6)]) (SpTree.node (SpTree.leaf [(0,4,2,0,4), (0,3,2,1,6), (1,2,2,1,2), (0,2,2,2,3), (2,1,2,1,4), (1,1,2,2,2), (0,1,2,3,4), (3,0,2,1,6), (2,0,2,2,4), (1,0,2,3,3), (0,0,2,4,4), (0,5,1,0,1), (0,4,1,1,5), (0,3,1,2,2), (1,2,1,2,6), (0,2,1,3,2)]) (SpTree.leaf [(2,1,1,2,5), (1,1,1,3,2), (0,1,1,4,3), (3,0,1,2,4), (1,0,1,4,3), (0,0,1,5,4), (0,6,0,0,3), (0,5,0,1,1), (1,2,0,3,4), (0,2,0,4,1), (2,1,0,3,5), (1,1,0,4,6), (0,1,0,5,1), (3,0,0,3,6), (2,0,0,4,4)]))
private def lift_Art_0_3 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,6,0,3), (1,0,5,0,3), (0,0,5,1,5), (0,2,4,0,5), (1,1,4,0,4), (0,1,4,1,2), (1,0,4,1,3), (0,0,4,2,3), (0,3,3,0,1), (1,2,3,0,6), (0,2,3,1,2), (2,1,3,0,2), (1,1,3,1,5), (0,1,3,2,1), (3,0,3,0,3), (2,0,3,1,5)]) (SpTree.leaf [(1,0,3,2,5), (0,0,3,3,2), (0,4,2,0,4), (0,3,2,1,1), (1,2,2,1,3), (0,2,2,2,1), (2,1,2,1,1), (1,1,2,2,2), (0,1,2,3,4), (3,0,2,1,5), (2,0,2,2,2), (1,0,2,3,4), (0,0,2,4,1), (0,5,1,0,1), (0,4,1,1,5), (0,3,1,2,1)])) (SpTree.node (SpTree.leaf [(1,2,1,2,2), (0,2,1,3,4), (2,1,1,2,3), (1,1,1,3,3), (3,0,1,2,1), (2,0,1,3,6), (1,0,1,4,5), (0,6,0,0,3), (0,5,0,1,1), (0,3,0,3,5), (0,2,0,4,6), (2,1,0,3,3), (1,1,0,4,3), (0,1,0,5,5), (3,0,0,3,5), (2,0,0,4,4)]) (SpTree.leaf [(0,0,0,6,3)]))
def lifts_Art_0 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_Art_0_0 | 1 => lift_Art_0_1 | 2 => lift_Art_0_2 | 3 => lift_Art_0_3 | _ => SpTree.leaf []
def q_Art_0 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,10,0,4), (1,0,9,0,1), (0,0,9,1,5), (0,2,8,0,6), (1,1,8,0,4), (0,1,8,1,6), (2,0,8,0,8), (1,0,8,1,8), (0,0,8,2,10), (0,3,7,0,7), (1,2,7,0,8), (0,2,7,1,16), (2,1,7,0,8), (1,1,7,1,12), (0,1,7,2,7), (3,0,7,0,7)]) (SpTree.leaf [(2,0,7,1,10), (1,0,7,2,13), (0,0,7,3,14), (0,4,6,0,16), (1,3,6,0,9), (0,3,6,1,16), (2,2,6,0,10), (1,2,6,1,19), (0,2,6,2,20), (3,1,6,0,6), (2,1,6,1,18), (1,1,6,2,18), (0,1,6,3,9), (4,0,6,0,11), (3,0,6,1,17), (2,0,6,2,22)])) (SpTree.node (SpTree.leaf [(1,0,6,3,15), (0,0,6,4,13), (0,5,5,0,9), (1,4,5,0,11), (0,4,5,1,18), (2,3,5,0,15), (1,3,5,1,18), (0,3,5,2,15), (3,2,5,0,18), (2,2,5,1,20), (1,2,5,2,24), (0,2,5,3,14), (4,1,5,0,5), (3,1,5,1,8), (2,1,5,2,24), (1,1,5,3,21)]) (SpTree.leaf [(0,1,5,4,11), (5,0,5,0,6), (4,0,5,1,11), (3,0,5,2,28), (2,0,5,3,24), (1,0,5,4,16), (0,0,5,5,9), (0,6,4,0,11), (1,5,4,0,10), (0,5,4,1,12), (2,4,4,0,15), (1,4,4,1,17), (0,4,4,2,20), (3,3,4,0,18), (2,3,4,1,36), (1,3,4,2,23)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,3,4,3,18), (4,2,4,0,5), (3,2,4,1,21), (2,2,4,2,27), (1,2,4,3,28), (0,2,4,4,15), (5,1,4,0,2), (4,1,4,1,16), (3,1,4,2,19), (2,1,4,3,34), (1,1,4,4,19), (0,1,4,5,10), (6,0,4,0,3), (5,0,4,1,16), (4,0,4,2,15), (3,0,4,3,30)]) (SpTree.leaf [(2,0,4,4,25), (1,0,4,5,12), (0,0,4,6,5), (0,7,3,0,5), (1,6,3,0,11), (0,6,3,1,17), (2,5,3,0,15), (1,5,3,1,16), (0,5,3,2,16), (3,4,3,0,20), (2,4,3,1,31), (1,4,3,2,25), (0,4,3,3,23), (4,3,3,0,17), (3,3,3,1,18), (2,3,3,2,41)])) (SpTree.node (SpTree.leaf [(1,3,3,3,19), (0,3,3,4,16), (5,2,3,0,8), (4,2,3,1,12), (3,2,3,2,38), (2,2,3,3,31), (1,2,3,4,21), (0,2,3,5,21), (6,1,3,0,1), (5,1,3,1,6), (4,1,3,2,17), (3,1,3,3,17), (2,1,3,4,26), (1,1,3,5,18), (0,1,3,6,9), (7,0,3,0,3)]) (SpTree.leaf [(6,0,3,1,2), (5,0,3,2,15), (4,0,3,3,16), (3,0,3,4,29), (2,0,3,5,30), (1,0,3,6,12), (0,0,3,7,7), (0,8,2,0,12), (1,7,2,0,8), (0,7,2,1,12), (2,6,2,0,11), (1,6,2,1,13), (0,6,2,2,18), (3,5,2,0,6), (2,5,2,1,23), (1,5,2,2,10)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,5,2,3,18), (4,4,2,0,3), (3,4,2,1,13), (2,4,2,2,23), (1,4,2,3,22), (0,4,2,4,24), (4,3,2,1,14), (3,3,2,2,18), (2,3,2,3,47), (1,3,2,4,22), (0,3,2,5,21), (5,2,2,1,10), (4,2,2,2,11), (3,2,2,3,36), (2,2,2,4,27), (1,2,2,5,19)]) (SpTree.leaf [(0,2,2,6,17), (6,1,2,1,2), (5,1,2,2,4), (4,1,2,3,25), (3,1,2,4,24), (2,1,2,5,22), (1,1,2,6,9), (0,1,2,7,8), (7,0,2,1,3), (6,0,2,2,9), (5,0,2,3,16), (4,0,2,4,17), (3,0,2,5,19), (2,0,2,6,19), (1,0,2,7,9), (0,0,2,8,6)])) (SpTree.node (SpTree.leaf [(0,9,1,0,4), (1,8,1,0,7), (0,8,1,1,7), (2,7,1,0,5), (1,7,1,1,12), (0,7,1,2,9), (3,6,1,0,3), (2,6,1,1,14), (1,6,1,2,17), (0,6,1,3,12), (4,5,1,0,3), (3,5,1,1,5), (2,5,1,2,20), (1,5,1,3,14), (0,5,1,4,11), (4,4,1,1,8)]) (SpTree.leaf [(3,4,1,2,19), (2,4,1,3,25), (1,4,1,4,11), (0,4,1,5,11), (5,3,1,1,4), (4,3,1,2,13), (3,3,1,3,20), (2,3,1,4,23), (1,3,1,5,13), (0,3,1,6,12), (6,2,1,1,5), (5,2,1,2,7), (4,2,1,3,13), (3,2,1,4,32), (2,2,1,5,16), (1,2,1,6,12)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,2,1,7,8), (7,1,1,1,6), (6,1,1,2,3), (5,1,1,3,6), (4,1,1,4,18), (3,1,1,5,16), (2,1,1,6,13), (1,1,1,7,4), (0,1,1,8,4), (8,0,1,1,6), (7,0,1,2,2), (6,0,1,3,1), (5,0,1,4,12), (4,0,1,5,12), (3,0,1,6,14), (2,0,1,7,13)]) (SpTree.leaf [(1,0,1,8,6), (0,0,1,9,3), (0,10,0,0,6), (1,9,0,0,6), (0,9,0,1,4), (2,8,0,0,5), (1,8,0,1,7), (0,8,0,2,4), (3,7,0,0,3), (2,7,0,1,5), (1,7,0,2,4), (0,7,0,3,2), (4,6,0,0,7), (3,6,0,1,3), (2,6,0,2,3), (1,6,0,3,9)])) (SpTree.node (SpTree.leaf [(0,6,0,4,3), (5,5,0,0,6), (4,5,0,1,3), (3,5,0,2,1), (2,5,0,3,15), (1,5,0,4,11), (0,5,0,5,7), (6,4,0,0,6), (3,4,0,3,19), (2,4,0,4,20), (1,4,0,5,12), (0,4,0,6,2), (7,3,0,0,6), (4,3,0,3,13), (3,3,0,4,20), (2,3,0,5,17)]) (SpTree.node (SpTree.leaf [(1,3,0,6,16), (0,3,0,7,5), (8,2,0,0,6), (5,2,0,3,11), (4,2,0,4,10), (3,2,0,5,13), (2,2,0,6,14), (1,2,0,7,7), (0,2,0,8,1), (9,1,0,0,6), (6,1,0,3,3), (5,1,0,4,6), (4,1,0,5,11), (3,1,0,6,11), (2,1,0,7,7), (1,1,0,8,6)]) (SpTree.leaf [(0,1,0,9,1), (10,0,0,0,5), (7,0,0,3,3), (6,0,0,4,3), (5,0,0,5,11), (4,0,0,6,9), (3,0,0,7,8), (2,0,0,8,4)])))))
private def lift_Art_1_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,8,0,6), (0,1,7,0,6), (1,0,7,0,5), (0,0,7,1,3), (0,2,6,0,6), (1,1,6,0,6), (0,1,6,1,3), (2,0,6,0,4), (1,0,6,1,3), (0,0,6,2,3), (0,3,5,0,2), (1,2,5,0,3), (0,2,5,1,1), (2,1,5,0,1), (1,1,5,1,5), (0,1,5,2,1)]) (SpTree.node (SpTree.leaf [(3,0,5,0,4), (0,0,5,3,2), (1,3,4,0,4), (0,3,4,1,3), (2,2,4,0,3), (1,2,4,1,3), (0,2,4,2,6), (3,1,4,0,3), (2,1,4,1,3), (1,1,4,2,4), (0,1,4,3,6), (3,0,4,1,1), (2,0,4,2,2), (1,0,4,3,5), (0,0,4,4,2), (0,5,3,0,5)]) (SpTree.leaf [(1,4,3,0,5), (0,4,3,1,1), (2,3,3,0,3), (1,3,3,1,3), (0,3,3,2,6), (2,2,3,1,6), (1,2,3,2,6), (0,2,3,3,6), (3,1,3,1,3), (2,1,3,2,4), (1,1,3,3,5), (0,1,3,4,4), (3,0,3,2,6), (2,0,3,3,4), (1,0,3,4,2), (0,0,3,5,6)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,6,2,0,1), (1,5,2,0,3), (0,5,2,1,2), (2,4,2,0,2), (1,4,2,1,3), (0,4,2,2,4), (1,3,2,2,5), (0,3,2,3,5), (2,2,2,2,2), (1,2,2,3,1), (3,1,2,2,5), (2,1,2,3,5), (1,1,2,4,6), (0,1,2,5,3), (3,0,2,3,5), (2,0,2,4,1)]) (SpTree.leaf [(1,0,2,5,2), (0,0,2,6,3), (0,7,1,0,3), (0,6,1,1,4), (1,5,1,1,4), (0,5,1,2,6), (1,4,1,2,4), (0,4,1,3,2), (2,3,1,2,5), (0,3,1,4,1), (2,2,1,3,4), (1,2,1,4,5), (0,2,1,5,5), (3,1,1,3,4), (2,0,1,5,3), (1,0,1,6,3)])) (SpTree.node (SpTree.leaf [(0,0,1,7,5), (1,7,0,0,2), (0,7,0,1,3), (2,6,0,0,6), (0,6,0,2,6), (1,5,0,2,4), (0,5,0,3,4), (2,4,0,2,1), (1,4,0,3,2), (0,4,0,4,6), (2,3,0,3,1), (1,3,0,4,4), (0,3,0,5,2), (2,2,0,4,6), (3,1,0,4,3), (2,1,0,5,6)]) (SpTree.leaf [(0,1,0,7,5), (3,0,0,5,4), (2,0,0,6,3), (1,0,0,7,6), (0,0,0,8,2)])))
private def lift_Art_1_1 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,7,0,1), (0,1,6,0,2), (1,0,6,0,4), (0,0,6,1,2), (0,2,5,0,1), (1,1,5,0,6), (0,1,5,1,1), (2,0,5,0,2), (1,0,5,1,5), (0,0,5,2,4), (0,3,4,0,5), (1,2,4,0,5), (0,2,4,1,6), (1,1,4,1,2), (0,1,4,2,5), (3,0,4,0,6)]) (SpTree.leaf [(1,0,4,2,3), (0,0,4,3,3), (0,4,3,0,3), (1,3,3,0,2), (0,3,3,1,1), (1,2,3,1,6), (0,2,3,2,5), (2,1,3,1,3), (0,1,3,3,1), (3,0,3,1,4), (2,0,3,2,6), (0,0,3,4,6), (0,5,2,0,1), (1,4,2,0,6), (0,4,2,1,1), (1,3,2,1,2)])) (SpTree.node (SpTree.leaf [(0,3,2,2,1), (1,2,2,2,3), (0,2,2,3,5), (3,1,2,1,5), (2,1,2,2,6), (1,1,2,3,6), (0,1,2,4,2), (4,0,2,1,2), (2,0,2,3,6), (0,6,1,0,3), (0,5,1,1,4), (0,4,1,2,4), (1,3,1,2,1), (0,3,1,3,6), (2,2,1,2,4), (1,2,1,3,1)]) (SpTree.node (SpTree.leaf [(0,2,1,4,4), (3,1,1,2,2), (2,1,1,3,5), (1,1,1,4,3), (4,0,1,2,2), (3,0,1,3,4), (2,0,1,4,1), (1,0,1,5,5), (0,0,1,6,6), (0,7,0,0,3), (1,6,0,0,4), (0,6,0,1,3), (0,5,0,2,2), (1,4,0,2,5), (0,4,0,3,1), (2,3,0,2,2)]) (SpTree.leaf [(0,3,0,4,5), (3,2,0,2,1), (2,2,0,3,4), (1,2,0,4,3), (0,2,0,5,5), (4,1,0,2,4), (3,1,0,3,5), (2,1,0,4,5), (1,1,0,5,6), (0,1,0,6,3), (5,0,0,2,4), (4,0,0,3,2), (3,0,0,4,4), (2,0,0,5,5), (1,0,0,6,5)])))
private def lift_Art_1_2 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,6,0,3), (0,1,5,0,4), (1,0,5,0,1), (0,0,5,1,6), (0,2,4,0,5), (1,1,4,0,1), (0,1,4,1,6), (2,0,4,0,5), (1,0,4,1,6), (0,0,4,2,2), (0,3,3,0,5), (0,2,3,1,2), (1,1,3,1,3), (0,1,3,2,2), (2,0,3,1,5), (1,0,3,2,5)]) (SpTree.leaf [(0,0,3,3,3), (0,4,2,0,1), (0,3,2,1,2), (1,2,2,1,3), (0,2,2,2,2), (2,1,2,1,3), (1,1,2,2,3), (0,1,2,3,4), (3,0,2,1,4), (2,0,2,2,5), (1,0,2,3,4), (0,0,2,4,4), (0,3,1,2,5), (0,2,1,3,6), (2,1,1,2,5), (1,1,1,3,1)])) (SpTree.node (SpTree.leaf [(0,1,1,4,6), (3,0,1,2,5), (1,0,1,4,1), (0,0,1,5,2), (0,6,0,0,3), (0,4,0,2,2), (1,3,0,2,5), (0,3,0,3,2), (2,2,0,2,1), (1,2,0,3,5), (0,2,0,4,6), (3,1,0,2,1), (2,1,0,3,4), (1,1,0,4,2), (4,0,0,2,1), (3,0,0,3,5)]) (SpTree.leaf [(2,0,0,4,3)]))
private def lift_Art_1_3 : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,6), (0,1,5,0,1), (1,0,5,0,1), (0,0,5,1,6), (0,2,4,0,6), (1,1,4,0,2), (0,1,4,1,5), (2,0,4,0,3), (1,0,4,1,5), (0,0,4,2,4), (0,3,3,0,5), (1,1,3,1,2), (2,0,3,1,1), (1,0,3,2,1), (0,0,3,3,6), (0,4,2,0,1)]) (SpTree.node (SpTree.leaf [(0,3,2,1,1), (1,2,2,1,1), (0,2,2,2,4), (2,1,2,1,6), (1,1,2,2,6), (0,1,2,3,4), (3,0,2,1,1), (2,0,2,2,5), (1,0,2,3,6), (0,0,2,4,4), (0,3,1,2,3), (1,2,1,2,6), (0,2,1,3,3), (2,1,1,2,6), (3,0,1,2,6), (2,0,1,3,6)]) (SpTree.leaf [(1,0,1,4,6), (0,0,1,5,2), (0,6,0,0,3), (0,4,0,2,6), (2,2,0,2,2), (1,2,0,3,1), (0,2,0,4,2), (3,1,0,2,2), (2,1,0,3,1), (0,1,0,5,3), (4,0,0,2,2), (2,0,0,4,3), (0,0,0,6,6)]))
def lifts_Art_1 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_Art_1_0 | 1 => lift_Art_1_1 | 2 => lift_Art_1_2 | 3 => lift_Art_1_3 | _ => SpTree.leaf []
def q_Art_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,10,0,3), (0,1,9,0,3), (1,0,9,0,1), (0,0,9,1,12), (0,2,8,0,11), (1,1,8,0,3), (0,1,8,1,8), (2,0,8,0,12), (1,0,8,1,8), (0,0,8,2,15), (0,3,7,0,8), (1,2,7,0,3), (0,2,7,1,19), (2,1,7,0,10), (1,1,7,1,9), (0,1,7,2,10)]) (SpTree.leaf [(3,0,7,0,6), (2,0,7,1,21), (1,0,7,2,14), (0,0,7,3,15), (0,4,6,0,13), (1,3,6,0,14), (0,3,6,1,18), (2,2,6,0,23), (1,2,6,1,15), (0,2,6,2,19), (3,1,6,0,8), (2,1,6,1,18), (1,1,6,2,18), (0,1,6,3,11), (4,0,6,0,10), (3,0,6,1,14)])) (SpTree.node (SpTree.leaf [(2,0,6,2,24), (1,0,6,3,16), (0,0,6,4,17), (0,5,5,0,11), (1,4,5,0,9), (0,4,5,1,12), (2,3,5,0,13), (1,3,5,1,20), (0,3,5,2,23), (3,2,5,0,6), (2,2,5,1,26), (1,2,5,2,19), (0,2,5,3,26), (4,1,5,0,4), (3,1,5,1,10), (2,1,5,2,22)]) (SpTree.leaf [(1,1,5,3,22), (0,1,5,4,15), (5,0,5,0,5), (4,0,5,1,14), (3,0,5,2,16), (2,0,5,3,23), (1,0,5,4,16), (0,0,5,5,16), (0,6,4,0,13), (1,5,4,0,11), (0,5,4,1,16), (2,4,4,0,17), (1,4,4,1,19), (0,4,4,2,21), (3,3,4,0,15), (2,3,4,1,29)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,3,4,2,28), (0,3,4,3,24), (4,2,4,0,12), (3,2,4,1,21), (2,2,4,2,41), (1,2,4,3,36), (0,2,4,4,27), (5,1,4,0,3), (4,1,4,1,9), (3,1,4,2,18), (2,1,4,3,38), (1,1,4,4,15), (0,1,4,5,11), (6,0,4,0,3), (5,0,4,1,8), (4,0,4,2,17)]) (SpTree.leaf [(3,0,4,3,33), (2,0,4,4,26), (1,0,4,5,20), (0,0,4,6,11), (0,7,3,0,7), (1,6,3,0,8), (0,6,3,1,7), (2,5,3,0,13), (1,5,3,1,11), (0,5,3,2,16), (3,4,3,0,6), (2,4,3,1,17), (1,4,3,2,20), (0,4,3,3,20), (4,3,3,0,5), (3,3,3,1,13)])) (SpTree.node (SpTree.leaf [(2,3,3,2,35), (1,3,3,3,17), (0,3,3,4,20), (4,2,3,1,12), (3,2,3,2,24), (2,2,3,3,42), (1,2,3,4,26), (0,2,3,5,17), (5,1,3,1,5), (4,1,3,2,17), (3,1,3,3,22), (2,1,3,4,31), (1,1,3,5,13), (0,1,3,6,7), (6,0,3,1,3), (5,0,3,2,15)]) (SpTree.leaf [(4,0,3,3,15), (3,0,3,4,23), (2,0,3,5,25), (1,0,3,6,10), (0,0,3,7,10), (0,8,2,0,6), (1,7,2,0,7), (0,7,2,1,4), (2,6,2,0,6), (1,6,2,1,9), (0,6,2,2,15), (3,5,2,0,3), (2,5,2,1,9), (1,5,2,2,19), (0,5,2,3,15), (4,4,2,0,3)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(3,4,2,1,19), (2,4,2,2,30), (1,4,2,3,25), (0,4,2,4,22), (4,3,2,1,11), (3,3,2,2,24), (2,3,2,3,38), (1,3,2,4,19), (0,3,2,5,12), (5,2,2,1,5), (4,2,2,2,16), (3,2,2,3,36), (2,2,2,4,36), (1,2,2,5,19), (0,2,2,6,16), (6,1,2,1,2)]) (SpTree.leaf [(5,1,2,2,9), (4,1,2,3,20), (3,1,2,4,24), (2,1,2,5,22), (1,1,2,6,8), (0,1,2,7,6), (7,0,2,1,2), (6,0,2,2,4), (5,0,2,3,18), (4,0,2,4,17), (3,0,2,5,13), (2,0,2,6,19), (1,0,2,7,9), (0,0,2,8,9), (0,9,1,0,3), (1,8,1,0,1)])) (SpTree.node (SpTree.leaf [(0,8,1,1,6), (2,7,1,0,3), (1,7,1,1,4), (0,7,1,2,10), (3,6,1,0,1), (2,6,1,1,10), (1,6,1,2,9), (0,6,1,3,15), (3,5,1,1,4), (2,5,1,2,26), (1,5,1,3,9), (0,5,1,4,15), (3,4,1,2,22), (2,4,1,3,22), (1,4,1,4,11), (0,4,1,5,13)]) (SpTree.leaf [(4,3,1,2,23), (3,3,1,3,15), (2,3,1,4,31), (1,3,1,5,18), (0,3,1,6,15), (5,2,1,2,10), (4,2,1,3,16), (3,2,1,4,28), (2,2,1,5,23), (1,2,1,6,9), (0,2,1,7,8), (6,1,1,2,3), (5,1,1,3,10), (4,1,1,4,20), (3,1,1,5,15), (2,1,1,6,22)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,1,1,7,8), (0,1,1,8,5), (7,0,1,2,3), (6,0,1,3,5), (5,0,1,4,9), (4,0,1,5,10), (3,0,1,6,14), (2,0,1,7,14), (1,0,1,8,2), (0,0,1,9,2), (0,10,0,0,5), (1,9,0,0,6), (0,9,0,1,3), (2,8,0,0,5), (1,8,0,1,1), (0,8,0,2,7)]) (SpTree.leaf [(3,7,0,0,3), (2,7,0,1,3), (1,7,0,2,17), (0,7,0,3,3), (4,6,0,0,7), (3,6,0,1,1), (2,6,0,2,18), (1,6,0,3,5), (0,6,0,4,12), (3,5,0,2,11), (2,5,0,3,13), (1,5,0,4,16), (0,5,0,5,7), (4,4,0,2,11), (3,4,0,3,16), (2,4,0,4,22)])) (SpTree.node (SpTree.leaf [(1,4,0,5,12), (0,4,0,6,10), (5,3,0,2,10), (4,3,0,3,8), (3,3,0,4,20), (2,3,0,5,16), (1,3,0,6,16), (0,3,0,7,2), (6,2,0,2,3), (5,2,0,3,7), (4,2,0,4,18), (3,2,0,5,12), (2,2,0,6,15), (1,2,0,7,7), (0,2,0,8,3), (7,1,0,2,1)]) (SpTree.leaf [(6,1,0,3,3), (5,1,0,4,8), (4,1,0,5,11), (3,1,0,6,7), (2,1,0,7,8), (1,1,0,8,7), (8,0,0,2,1), (7,0,0,3,3), (6,0,0,4,3), (5,0,0,5,9), (4,0,0,6,7), (3,0,0,7,8), (2,0,0,8,3)]))))
private def lift_Art_2_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,8,0,4), (0,1,7,0,6), (1,0,7,0,4), (0,0,7,1,5), (0,2,6,0,4), (1,1,6,0,6), (0,1,6,1,5), (2,0,6,0,5), (1,0,6,1,4), (0,0,6,2,6), (0,3,5,0,5), (1,2,5,0,4), (0,2,5,1,4), (2,1,5,0,1), (0,1,5,2,1), (2,0,5,1,1)]) (SpTree.leaf [(1,0,5,2,4), (0,4,4,0,6), (1,3,4,0,6), (0,3,4,1,5), (2,2,4,0,6), (1,2,4,1,5), (0,2,4,2,1), (1,1,4,2,2), (0,1,4,3,3), (3,0,4,1,6), (0,0,4,4,5), (0,5,3,0,4), (0,4,3,1,3), (2,2,3,1,1), (1,2,3,2,6), (0,2,3,3,6)])) (SpTree.node (SpTree.leaf [(3,1,3,1,1), (2,1,3,2,5), (3,0,3,2,1), (2,0,3,3,6), (1,0,3,4,5), (0,0,3,5,5), (0,4,2,2,5), (0,3,2,3,1), (2,2,2,2,2), (1,2,2,3,6), (0,2,2,4,1), (3,1,2,2,5), (2,1,2,3,5), (1,1,2,4,2), (0,1,2,5,1), (3,0,2,3,3)]) (SpTree.node (SpTree.leaf [(2,0,2,4,1), (1,0,2,5,5), (0,0,2,6,3), (0,5,1,2,3), (0,4,1,3,6), (1,3,1,3,3), (0,3,1,4,1), (2,2,1,3,5), (1,2,1,4,5), (0,2,1,5,4), (3,1,1,3,6), (2,1,1,4,3), (1,1,1,5,4), (0,1,1,6,6), (1,0,1,6,4), (0,0,1,7,5)]) (SpTree.leaf [(0,5,0,3,1), (1,4,0,3,4), (0,4,0,4,4), (1,3,0,4,5), (0,3,0,5,2), (1,2,0,5,2), (0,2,0,6,4), (3,1,0,4,1), (2,1,0,5,5), (1,1,0,6,3), (0,1,0,7,5), (3,0,0,5,6), (2,0,0,6,3), (1,0,0,7,1), (0,0,0,8,2)])))
private def lift_Art_2_1 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,7,0,2), (0,1,6,0,5), (1,0,6,0,1), (0,0,6,1,1), (0,2,5,0,5), (1,1,5,0,6), (0,1,5,1,5), (2,0,5,0,6), (1,0,5,1,5), (1,2,4,0,1), (0,2,4,1,1), (2,1,4,0,2), (1,1,4,1,5), (0,1,4,2,6), (3,0,4,0,5), (2,0,4,1,4)]) (SpTree.leaf [(0,0,4,3,5), (0,4,3,0,5), (1,3,3,0,3), (0,3,3,1,1), (2,2,3,0,2), (1,2,3,1,6), (0,2,3,2,5), (3,1,3,0,1), (2,1,3,1,6), (1,1,3,2,6), (0,1,3,3,2), (4,0,3,0,5), (3,0,3,1,5), (2,0,3,2,4), (1,0,3,3,1), (0,0,3,4,1)])) (SpTree.node (SpTree.leaf [(0,4,2,1,5), (1,3,2,1,1), (0,3,2,2,1), (2,2,2,1,1), (1,2,2,2,4), (0,2,2,3,3), (3,1,2,1,1), (2,1,2,2,3), (1,1,2,3,2), (0,1,2,4,4), (4,0,2,1,2), (3,0,2,2,3), (2,0,2,3,4), (1,0,2,4,1), (0,0,2,5,3), (1,3,1,2,1)]) (SpTree.node (SpTree.leaf [(0,3,1,3,4), (2,2,1,2,1), (1,2,1,3,4), (0,2,1,4,5), (3,1,1,2,4), (2,1,1,3,1), (1,1,1,4,4), (0,1,1,5,2), (4,0,1,2,5), (3,0,1,3,3), (2,0,1,4,2), (1,0,1,5,3), (0,0,1,6,6), (0,5,0,2,2), (1,4,0,2,3), (0,4,0,3,3)]) (SpTree.leaf [(2,3,0,2,3), (0,3,0,4,1), (3,2,0,2,5), (2,2,0,3,6), (1,2,0,4,3), (0,2,0,5,2), (4,1,0,2,6), (3,1,0,3,4), (2,1,0,4,4), (1,1,0,5,6), (0,1,0,6,4), (5,0,0,2,6), (4,0,0,3,1), (3,0,0,4,2), (2,0,0,5,4), (1,0,0,6,1)])))
private def lift_Art_2_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,4), (0,1,5,0,6), (1,0,5,0,6), (0,2,4,0,1), (1,1,4,0,6), (0,1,4,1,5), (2,0,4,0,6), (1,0,4,1,5), (0,3,3,0,3), (1,2,3,0,1), (0,2,3,1,2), (2,1,3,0,2), (0,1,3,2,6), (3,0,3,0,3), (2,0,3,1,3), (0,0,3,3,2)]) (SpTree.node (SpTree.leaf [(0,3,2,1,1), (1,2,2,1,5), (0,2,2,2,5), (2,1,2,1,2), (1,1,2,2,4), (3,0,2,1,4), (2,0,2,2,5), (1,0,2,3,6), (0,0,2,4,6), (0,3,1,2,3), (0,2,1,3,4), (2,1,1,2,6), (1,1,1,3,1), (0,1,1,4,4), (3,0,1,2,1), (2,0,1,3,1)]) (SpTree.leaf [(1,0,1,4,6), (0,4,0,2,4), (1,3,0,2,4), (0,3,0,3,5), (2,2,0,2,5), (1,2,0,3,1), (0,2,0,4,1), (3,1,0,2,5), (2,1,0,3,6), (1,1,0,4,3), (4,0,0,2,5), (2,0,0,4,3)]))
private def lift_Art_2_3 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,6,0,2), (0,1,5,0,5), (1,0,5,0,3), (0,0,5,1,4), (0,2,4,0,4), (1,1,4,0,1), (0,1,4,1,2), (1,0,4,1,5), (0,0,4,2,2), (0,3,3,0,4), (1,2,3,0,5), (0,2,3,1,2), (2,1,3,0,4), (1,1,3,1,1), (0,1,3,2,4), (3,0,3,0,6)]) (SpTree.leaf [(2,0,3,1,2), (1,0,3,2,2), (0,0,3,3,4), (1,2,2,1,4), (0,2,2,2,4), (2,1,2,1,4), (1,1,2,2,6), (0,1,2,3,6), (3,0,2,1,1), (2,0,2,2,3), (1,0,2,3,5), (0,0,2,4,5), (0,3,1,2,4), (1,2,1,2,6), (0,2,1,3,3), (2,1,1,2,6)])) (SpTree.node (SpTree.leaf [(0,1,1,4,1), (3,0,1,2,3), (2,0,1,3,1), (1,0,1,4,4), (0,0,1,5,4), (0,4,0,2,3), (0,3,0,3,4), (2,2,0,2,3), (1,2,0,3,2), (0,2,0,4,6), (3,1,0,2,3), (2,1,0,3,5), (1,1,0,4,5), (0,1,0,5,1), (4,0,0,2,3), (3,0,0,3,6)]) (SpTree.leaf [(2,0,0,4,3), (1,0,0,5,1), (0,0,0,6,5)]))
def lifts_Art_2 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_Art_2_0 | 1 => lift_Art_2_1 | 2 => lift_Art_2_2 | 3 => lift_Art_2_3 | _ => SpTree.leaf []
def q_Art_2 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,10,0,3), (0,1,9,0,5), (1,0,9,0,5), (0,0,9,1,4), (0,2,8,0,5), (1,1,8,0,6), (0,1,8,1,11), (2,0,8,0,11), (1,0,8,1,11), (0,0,8,2,7), (0,3,7,0,12), (1,2,7,0,9), (0,2,7,1,12), (2,1,7,0,14), (1,1,7,1,10), (0,1,7,2,15)]) (SpTree.node (SpTree.leaf [(3,0,7,0,12), (2,0,7,1,12), (1,0,7,2,11), (0,0,7,3,9), (0,4,6,0,12), (1,3,6,0,8), (0,3,6,1,15), (2,2,6,0,14), (1,2,6,1,25), (0,2,6,2,18), (3,1,6,0,12), (2,1,6,1,25), (1,1,6,2,16), (0,1,6,3,11), (4,0,6,0,12), (3,0,6,1,24)]) (SpTree.leaf [(2,0,6,2,22), (1,0,6,3,15), (0,0,6,4,13), (0,5,5,0,14), (1,4,5,0,21), (0,4,5,1,10), (2,3,5,0,29), (1,3,5,1,14), (0,3,5,2,22), (3,2,5,0,20), (2,2,5,1,19), (1,2,5,2,28), (0,2,5,3,18), (4,1,5,0,7), (3,1,5,1,7), (2,1,5,2,36)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,1,5,3,20), (0,1,5,4,18), (5,0,5,0,7), (4,0,5,1,11), (3,0,5,2,25), (2,0,5,3,11), (1,0,5,4,21), (0,0,5,5,12), (0,6,4,0,2), (1,5,4,0,10), (0,5,4,1,8), (2,4,4,0,18), (1,4,4,1,24), (0,4,4,2,18), (3,3,4,0,16), (2,3,4,1,30)]) (SpTree.leaf [(1,3,4,2,24), (0,3,4,3,27), (4,2,4,0,11), (3,2,4,1,26), (2,2,4,2,33), (1,2,4,3,33), (0,2,4,4,22), (5,1,4,0,3), (4,1,4,1,9), (3,1,4,2,24), (2,1,4,3,39), (1,1,4,4,18), (0,1,4,5,12), (6,0,4,0,4), (5,0,4,1,18), (4,0,4,2,20)])) (SpTree.node (SpTree.leaf [(3,0,4,3,21), (2,0,4,4,23), (1,0,4,5,15), (0,0,4,6,11), (0,7,3,0,7), (1,6,3,0,8), (0,6,3,1,4), (2,5,3,0,17), (1,5,3,1,8), (0,5,3,2,18), (3,4,3,0,13), (2,4,3,1,16), (1,4,3,2,27), (0,4,3,3,18), (4,3,3,0,16), (3,3,3,1,8)]) (SpTree.leaf [(2,3,3,2,37), (1,3,3,3,15), (0,3,3,4,21), (5,2,3,0,8), (4,2,3,1,8), (3,2,3,2,25), (2,2,3,3,34), (1,2,3,4,27), (0,2,3,5,20), (6,1,3,0,1), (5,1,3,1,2), (4,1,3,2,24), (3,1,3,3,15), (2,1,3,4,31), (1,1,3,5,16), (0,1,3,6,7)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(7,0,3,0,2), (6,0,3,1,3), (5,0,3,2,9), (4,0,3,3,19), (3,0,3,4,25), (2,0,3,5,17), (1,0,3,6,11), (0,0,3,7,11), (0,7,2,1,5), (1,6,2,1,5), (0,6,2,2,10), (2,5,2,1,7), (1,5,2,2,14), (0,5,2,3,13), (3,4,2,1,15), (2,4,2,2,32)]) (SpTree.leaf [(1,4,2,3,21), (0,4,2,4,25), (4,3,2,1,8), (3,3,2,2,23), (2,3,2,3,37), (1,3,2,4,25), (0,3,2,5,13), (5,2,2,1,6), (4,2,2,2,22), (3,2,2,3,38), (2,2,2,4,40), (1,2,2,5,25), (0,2,2,6,21), (6,1,2,1,1), (5,1,2,2,12), (4,1,2,3,20)])) (SpTree.node (SpTree.leaf [(3,1,2,4,19), (2,1,2,5,21), (1,1,2,6,16), (0,1,2,7,4), (7,0,2,1,2), (6,0,2,2,8), (5,0,2,3,15), (4,0,2,4,18), (3,0,2,5,22), (2,0,2,6,18), (1,0,2,7,11), (0,0,2,8,9), (0,7,1,2,3), (1,6,1,2,6), (0,6,1,3,9), (2,5,1,2,20)]) (SpTree.leaf [(1,5,1,3,11), (0,5,1,4,13), (3,4,1,2,16), (2,4,1,3,20), (1,4,1,4,18), (0,4,1,5,10), (4,3,1,2,19), (3,3,1,3,15), (2,3,1,4,29), (1,3,1,5,16), (0,3,1,6,13), (5,2,1,2,5), (4,2,1,3,19), (3,2,1,4,29), (2,2,1,5,21), (1,2,1,6,11)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,2,1,7,6), (6,1,1,2,4), (5,1,1,3,14), (4,1,1,4,20), (3,1,1,5,14), (2,1,1,6,25), (1,1,1,7,11), (0,1,1,8,4), (7,0,1,2,2), (6,0,1,3,8), (5,0,1,4,7), (4,0,1,5,6), (3,0,1,6,16), (2,0,1,7,9), (1,0,1,8,3), (0,0,1,9,1)]) (SpTree.leaf [(0,8,0,2,5), (1,7,0,2,8), (0,7,0,3,7), (2,6,0,2,12), (1,6,0,3,5), (0,6,0,4,6), (3,5,0,2,14), (2,5,0,3,21), (1,5,0,4,17), (0,5,0,5,6), (4,4,0,2,20), (3,4,0,3,16), (2,4,0,4,29), (1,4,0,5,11), (0,4,0,6,7), (5,3,0,2,16)])) (SpTree.node (SpTree.leaf [(4,3,0,3,18), (3,3,0,4,26), (2,3,0,5,19), (1,3,0,6,16), (0,3,0,7,3), (6,2,0,2,9), (5,2,0,3,8), (4,2,0,4,18), (3,2,0,5,10), (2,2,0,6,19), (1,2,0,7,3), (0,2,0,8,1), (7,1,0,2,3), (6,1,0,3,4), (5,1,0,4,11), (4,1,0,5,17)]) (SpTree.leaf [(3,1,0,6,12), (2,1,0,7,9), (1,1,0,8,6), (8,0,0,2,3), (7,0,0,3,1), (6,0,0,4,6), (5,0,0,5,6), (4,0,0,6,8), (3,0,0,7,1), (2,0,0,8,3)]))))
private def lift_Art_3_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,8,0,6), (0,1,7,0,4), (1,0,7,0,3), (0,0,7,1,1), (0,2,6,0,6), (1,1,6,0,5), (0,1,6,1,2), (1,0,6,1,2), (0,0,6,2,6), (0,3,5,0,5), (1,2,5,0,1), (0,2,5,1,5), (2,1,5,0,1), (1,1,5,1,3), (1,0,5,2,1), (0,0,5,3,5)]) (SpTree.leaf [(0,4,4,0,1), (1,3,4,0,1), (2,2,4,0,1), (1,2,4,1,3), (0,2,4,2,1), (2,1,4,1,6), (1,1,4,2,3), (0,1,4,3,1), (2,0,4,2,3), (0,0,4,4,2), (0,5,3,0,3), (0,4,3,1,3), (1,3,3,1,2), (0,3,3,2,1), (2,2,3,1,5), (1,2,3,2,6)])) (SpTree.node (SpTree.leaf [(0,2,3,3,4), (2,1,3,2,2), (1,1,3,3,5), (0,1,3,4,6), (2,0,3,3,6), (1,0,3,4,5), (0,0,3,5,6), (0,4,2,2,1), (1,3,2,2,2), (0,3,2,3,2), (1,2,2,3,4), (0,2,2,4,1), (2,1,2,3,6), (1,1,2,4,2), (0,1,2,5,6), (2,0,2,4,2)]) (SpTree.node (SpTree.leaf [(1,0,2,5,6), (0,0,2,6,3), (0,5,1,2,4), (0,4,1,3,6), (1,3,1,3,3), (0,3,1,4,2), (1,2,1,4,1), (0,2,1,5,4), (2,1,1,4,5), (1,1,1,5,3), (0,1,1,6,6), (2,0,1,5,6), (1,0,1,6,5), (0,0,1,7,2), (0,5,0,3,3), (1,4,0,3,1)]) (SpTree.leaf [(0,4,0,4,4), (1,3,0,4,6), (0,3,0,5,3), (2,2,0,4,5), (0,2,0,6,2), (2,1,0,5,2), (1,1,0,6,6), (0,1,0,7,1), (2,0,0,6,2), (1,0,0,7,4), (0,0,0,8,1)])))
private def lift_Art_3_1 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,7,0,5), (0,1,6,0,3), (1,0,6,0,4), (0,0,6,1,6), (0,2,5,0,2), (1,1,5,0,6), (0,1,5,1,1), (2,0,5,0,5), (1,0,5,1,2), (0,0,5,2,5), (1,2,4,0,6), (2,1,4,0,5), (1,1,4,1,6), (0,1,4,2,2), (3,0,4,0,2), (1,0,4,2,2)]) (SpTree.leaf [(0,0,4,3,2), (0,4,3,0,2), (1,3,3,0,4), (0,3,3,1,3), (2,2,3,0,5), (0,2,3,2,3), (3,1,3,0,6), (2,1,3,1,3), (0,1,3,3,5), (4,0,3,0,2), (3,0,3,1,1), (2,0,3,2,1), (0,0,3,4,6), (0,4,2,1,2), (1,3,2,1,6), (0,3,2,2,1)])) (SpTree.node (SpTree.leaf [(2,2,2,1,6), (1,2,2,2,4), (0,2,2,3,4), (3,1,2,1,6), (1,1,2,3,2), (0,1,2,4,6), (4,0,2,1,5), (3,0,2,2,2), (2,0,2,3,1), (1,0,2,4,4), (1,3,1,2,6), (0,3,1,3,6), (2,2,1,2,6), (1,2,1,3,2), (0,2,1,4,5), (3,1,1,2,3)]) (SpTree.node (SpTree.leaf [(2,1,1,3,4), (1,1,1,4,3), (0,1,1,5,2), (4,0,1,2,2), (3,0,1,3,1), (1,0,1,5,6), (0,0,1,6,1), (0,5,0,2,5), (1,4,0,2,4), (0,4,0,3,1), (2,3,0,2,4), (1,3,0,3,4), (0,3,0,4,4), (3,2,0,2,2), (2,2,0,3,1), (1,2,0,4,5)]) (SpTree.leaf [(0,2,0,5,6), (4,1,0,2,1), (3,1,0,3,3), (2,1,0,4,4), (1,1,0,5,3), (0,1,0,6,1), (5,0,0,2,1), (4,0,0,3,5), (3,0,0,4,3), (2,0,0,5,2), (1,0,0,6,5), (0,0,0,7,5)])))
private def lift_Art_3_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,4), (1,0,5,0,2), (0,0,5,1,6), (0,2,4,0,6), (1,1,4,0,1), (2,0,4,0,1), (1,0,4,1,3), (0,0,4,2,4), (0,3,3,0,4), (1,2,3,0,6), (0,2,3,1,2), (2,1,3,0,5), (1,1,3,1,2), (0,1,3,2,4), (3,0,3,0,4), (2,0,3,1,2)]) (SpTree.node (SpTree.leaf [(1,0,3,2,2), (0,0,3,3,6), (0,3,2,1,6), (1,2,2,1,2), (2,1,2,1,5), (1,1,2,2,6), (3,0,2,1,3), (2,0,2,2,5), (1,0,2,3,1), (0,3,1,2,4), (2,1,1,2,1), (1,1,1,3,4), (0,1,1,4,4), (3,0,1,2,6), (2,0,1,3,5), (1,0,1,4,6)]) (SpTree.leaf [(0,0,1,5,2), (0,4,0,2,3), (1,3,0,2,3), (0,3,0,3,6), (2,2,0,2,2), (1,2,0,3,1), (0,2,0,4,6), (3,1,0,2,2), (2,1,0,3,1), (1,1,0,4,4), (0,1,0,5,3), (4,0,0,2,2), (3,0,0,3,5), (2,0,0,4,5), (0,0,0,6,5)]))
private def lift_Art_3_3 : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,1), (1,0,5,0,6), (0,0,5,1,6), (0,2,4,0,3), (1,1,4,0,6), (0,1,4,1,5), (1,0,4,1,4), (0,3,3,0,3), (1,2,3,0,2), (0,2,3,1,3), (2,1,3,0,3), (1,1,3,1,1), (0,1,3,2,4), (3,0,3,0,1), (2,0,3,1,1), (1,0,3,2,1)]) (SpTree.node (SpTree.leaf [(0,0,3,3,1), (1,2,2,1,3), (0,2,2,2,1), (2,1,2,1,3), (0,1,2,3,3), (3,0,2,1,6), (2,0,2,2,3), (1,0,2,3,6), (0,3,1,2,3), (1,2,1,2,1), (0,2,1,3,4), (2,1,1,2,1), (0,1,1,4,3), (3,0,1,2,4), (2,0,1,3,5), (1,0,1,4,3)]) (SpTree.leaf [(0,0,1,5,1), (0,4,0,2,4), (0,3,0,3,1), (2,2,0,2,4), (0,2,0,4,2), (3,1,0,2,4), (2,1,0,3,2), (1,1,0,4,6), (0,1,0,5,5), (4,0,0,2,4), (3,0,0,3,4), (2,0,0,4,5), (1,0,0,5,6), (0,0,0,6,4)]))
def lifts_Art_3 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_Art_3_0 | 1 => lift_Art_3_1 | 2 => lift_Art_3_2 | 3 => lift_Art_3_3 | _ => SpTree.leaf []
def q_Art_3 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,10,0,3), (1,0,9,0,3), (0,0,9,1,8), (0,2,8,0,8), (1,1,8,0,3), (0,1,8,1,2), (2,0,8,0,10), (1,0,8,1,14), (0,0,8,2,12), (0,3,7,0,8), (1,2,7,0,12), (0,2,7,1,18), (2,1,7,0,10), (1,1,7,1,12), (0,1,7,2,10), (3,0,7,0,9)]) (SpTree.node (SpTree.leaf [(2,0,7,1,13), (1,0,7,2,18), (0,0,7,3,14), (0,4,6,0,11), (1,3,6,0,12), (0,3,6,1,19), (2,2,6,0,17), (1,2,6,1,16), (0,2,6,2,17), (3,1,6,0,7), (2,1,6,1,18), (1,1,6,2,16), (0,1,6,3,11), (4,0,6,0,4), (3,0,6,1,16), (2,0,6,2,23)]) (SpTree.leaf [(1,0,6,3,13), (0,0,6,4,8), (0,5,5,0,6), (1,4,5,0,14), (0,4,5,1,12), (2,3,5,0,23), (1,3,5,1,14), (0,3,5,2,19), (3,2,5,0,17), (2,2,5,1,26), (1,2,5,2,15), (0,2,5,3,16), (4,1,5,0,7), (3,1,5,1,12), (2,1,5,2,25), (1,1,5,3,17)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,1,5,4,12), (5,0,5,0,5), (4,0,5,1,7), (3,0,5,2,19), (2,0,5,3,27), (1,0,5,4,16), (0,0,5,5,7), (0,6,4,0,5), (1,5,4,0,10), (0,5,4,1,6), (2,4,4,0,19), (1,4,4,1,21), (0,4,4,2,15), (3,3,4,0,10), (2,3,4,1,27), (1,3,4,2,16)]) (SpTree.leaf [(0,3,4,3,18), (4,2,4,0,6), (3,2,4,1,27), (2,2,4,2,27), (1,2,4,3,24), (0,2,4,4,20), (5,1,4,0,2), (4,1,4,1,19), (3,1,4,2,16), (2,1,4,3,15), (1,1,4,4,13), (0,1,4,5,13), (6,0,4,0,1), (5,0,4,1,7), (4,0,4,2,13), (3,0,4,3,21)])) (SpTree.node (SpTree.leaf [(2,0,4,4,23), (1,0,4,5,18), (0,0,4,6,10), (0,7,3,0,5), (1,6,3,0,11), (0,6,3,1,5), (2,5,3,0,18), (1,5,3,1,6), (0,5,3,2,16), (3,4,3,0,17), (2,4,3,1,14), (1,4,3,2,18), (0,4,3,3,20), (4,3,3,0,11), (3,3,3,1,10), (2,3,3,2,34)]) (SpTree.leaf [(1,3,3,3,14), (0,3,3,4,24), (5,2,3,0,7), (4,2,3,1,10), (3,2,3,2,36), (2,2,3,3,32), (1,2,3,4,23), (0,2,3,5,17), (6,1,3,0,3), (5,1,3,1,3), (4,1,3,2,18), (3,1,3,3,19), (2,1,3,4,25), (1,1,3,5,17), (0,1,3,6,13), (7,0,3,0,2)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(6,0,3,1,2), (5,0,3,2,15), (4,0,3,3,21), (3,0,3,4,26), (2,0,3,5,30), (1,0,3,6,12), (0,0,3,7,9), (0,7,2,1,6), (1,6,2,1,7), (0,6,2,2,6), (2,5,2,1,16), (1,5,2,2,13), (0,5,2,3,15), (3,4,2,1,15), (2,4,2,2,15), (1,4,2,3,11)]) (SpTree.leaf [(0,4,2,4,17), (4,3,2,1,19), (3,3,2,2,21), (2,3,2,3,39), (1,3,2,4,26), (0,3,2,5,16), (5,2,2,1,9), (4,2,2,2,16), (3,2,2,3,34), (2,2,2,4,28), (1,2,2,5,21), (0,2,2,6,12), (6,1,2,1,3), (5,1,2,2,6), (4,1,2,3,21), (3,1,2,4,24)])) (SpTree.node (SpTree.leaf [(2,1,2,5,25), (1,1,2,6,14), (0,1,2,7,7), (7,0,2,1,2), (6,0,2,2,5), (5,0,2,3,11), (4,0,2,4,17), (3,0,2,5,16), (2,0,2,6,22), (1,0,2,7,10), (0,0,2,8,5), (0,7,1,2,4), (1,6,1,2,9), (0,6,1,3,8), (2,5,1,2,17), (1,5,1,3,16)]) (SpTree.leaf [(0,5,1,4,15), (3,4,1,2,10), (2,4,1,3,24), (1,4,1,4,17), (0,4,1,5,10), (4,3,1,2,10), (3,3,1,3,19), (2,3,1,4,24), (1,3,1,5,22), (0,3,1,6,11), (5,2,1,2,9), (4,2,1,3,14), (3,2,1,4,20), (2,2,1,5,22), (1,2,1,6,17), (0,2,1,7,7)]))) (SpTree.node (SpTree.node (SpTree.leaf [(6,1,1,2,1), (5,1,1,3,5), (4,1,1,4,16), (3,1,1,5,19), (2,1,1,6,18), (1,1,1,7,8), (0,1,1,8,4), (7,0,1,2,3), (6,0,1,3,5), (5,0,1,4,14), (4,0,1,5,17), (3,0,1,6,18), (2,0,1,7,14), (1,0,1,8,9), (0,0,1,9,3), (0,8,0,2,7)]) (SpTree.leaf [(1,7,0,2,9), (0,7,0,3,6), (2,6,0,2,11), (1,6,0,3,6), (0,6,0,4,11), (3,5,0,2,10), (2,5,0,3,11), (1,5,0,4,17), (0,5,0,5,13), (4,4,0,2,13), (3,4,0,3,11), (2,4,0,4,28), (1,4,0,5,11), (0,4,0,6,12), (5,3,0,2,11), (4,3,0,3,14)])) (SpTree.node (SpTree.leaf [(3,3,0,4,30), (2,3,0,5,23), (1,3,0,6,15), (0,3,0,7,10), (6,2,0,2,6), (5,2,0,3,8), (4,2,0,4,23), (3,2,0,5,14), (2,2,0,6,26), (1,2,0,7,6), (0,2,0,8,7), (7,1,0,2,1), (6,1,0,3,1), (5,1,0,4,8), (4,1,0,5,9), (3,1,0,6,15)]) (SpTree.leaf [(2,1,0,7,10), (1,1,0,8,6), (0,1,0,9,2), (8,0,0,2,1), (7,0,0,3,3), (6,0,0,4,5), (5,0,0,5,5), (4,0,0,6,10), (3,0,0,7,7), (2,0,0,8,8), (0,0,0,10,2)]))))

def degs_H0 : Fin 4 → ℕ := ![5, 5, 5, 5]
private def genDesc_H0_0 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,1), (1,0,4,0,3), (0,1,3,1,2), (1,0,3,1,2), (0,3,2,0,4), (1,2,2,0,6), (2,1,2,0,4), (0,1,2,2,6), (1,0,2,2,4), (0,3,1,1,2), (1,2,1,1,6), (2,1,1,1,2), (0,1,1,3,5), (3,0,1,1,3), (1,0,1,3,3), (0,5,0,0,1)]) (SpTree.leaf [(1,4,0,0,6), (2,3,0,0,1), (1,2,0,2,4), (2,1,0,2,2), (5,0,0,0,5), (3,0,0,2,1), (1,0,0,4,6)])
private def genDesc_H0_1 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,6), (1,0,4,0,1), (0,1,3,1,6), (1,0,3,1,2), (0,3,2,0,1), (1,2,2,0,5), (2,1,2,0,6), (0,1,2,2,4), (3,0,2,0,6), (1,0,2,2,6), (0,3,1,1,3), (1,2,1,1,6), (2,1,1,1,6), (0,1,1,3,4), (3,0,1,1,3), (1,0,1,3,5)]) (SpTree.leaf [(0,5,0,0,5), (1,4,0,0,5), (2,3,0,0,5), (0,3,0,2,1), (3,2,0,0,1), (2,1,0,2,4), (3,0,0,2,3)])
private def genDesc_H0_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,6), (0,0,4,1,1), (0,2,3,0,5), (1,1,3,0,4), (2,0,3,0,6), (0,0,3,2,5), (0,2,2,1,2), (1,1,2,1,6), (2,0,2,1,3), (0,4,1,0,4), (1,3,1,0,1), (2,2,1,0,6), (0,2,1,2,4), (3,1,1,0,5), (1,1,1,2,5), (2,0,1,2,4)]) (SpTree.leaf [(0,0,1,4,4), (0,4,0,1,6), (1,3,0,1,2), (2,2,0,1,3), (0,2,0,3,2), (3,1,0,1,3), (1,1,0,3,5), (4,0,0,1,6), (2,0,0,3,5), (0,0,0,5,4)])
private def genDesc_H0_3 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,3), (0,0,4,1,6), (0,2,3,0,3), (1,1,3,0,2), (2,0,3,0,1), (0,2,2,1,4), (1,1,2,1,5), (2,0,2,1,4), (0,0,2,3,1), (0,4,1,0,6), (1,3,1,0,2), (2,2,1,0,3), (0,2,1,2,6), (3,1,1,0,3), (1,1,1,2,1), (4,0,1,0,6)]) (SpTree.leaf [(2,0,1,2,1), (0,0,1,4,6), (0,4,0,1,4), (2,2,0,1,4), (3,1,0,1,6), (4,0,0,1,4), (2,0,0,3,5), (0,0,0,5,6)])
def gensDesc_H0 (j : Fin 4) : SpTree :=
  match j.val with | 0 => genDesc_H0_0 | 1 => genDesc_H0_1 | 2 => genDesc_H0_2 | 3 => genDesc_H0_3 | _ => SpTree.leaf []
private def lift_H0_0_0 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,1), (0,0,11,1,3), (0,2,10,0,5), (1,1,10,0,4), (2,0,10,0,1), (0,0,10,2,4), (1,1,9,1,4), (2,0,9,1,5), (0,0,9,3,2), (0,4,8,0,4), (1,3,8,0,6), (2,2,8,0,5), (0,2,8,2,1), (1,1,8,2,5), (2,0,8,2,1), (0,0,8,4,5)]) (SpTree.leaf [(0,4,7,1,2), (1,3,7,1,5), (2,2,7,1,3), (0,2,7,3,4), (1,1,7,3,5), (2,0,7,3,6), (0,0,7,5,2), (0,6,6,0,3), (1,5,6,0,4), (2,4,6,0,2), (0,4,6,2,1), (2,2,6,2,2), (0,2,6,4,4), (1,1,6,4,2), (2,0,6,4,4), (0,0,6,6,4)])) (SpTree.node (SpTree.leaf [(0,6,5,1,6), (1,5,5,1,4), (2,4,5,1,5), (0,4,5,3,2), (1,3,5,3,1), (1,1,5,5,2), (2,0,5,5,6), (0,8,4,0,3), (2,6,4,0,5), (0,6,4,2,5), (1,5,4,2,5), (0,4,4,4,2), (1,3,4,4,5), (0,2,4,6,5), (1,1,4,6,5), (2,0,4,6,6)]) (SpTree.leaf [(0,0,4,8,6), (0,8,3,1,3), (1,7,3,1,6), (2,6,3,1,3), (0,6,3,3,1), (1,5,3,3,6), (2,4,3,3,5), (0,4,3,5,1), (1,3,3,5,5), (0,2,3,7,2), (2,0,3,7,5), (0,0,3,9,3), (0,10,2,0,3), (1,9,2,0,1), (2,8,2,0,3), (0,8,2,2,3)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,7,2,2,5), (2,6,2,2,1), (0,6,2,4,6), (1,5,2,4,3), (2,4,2,4,3), (0,4,2,6,6), (1,3,2,6,3), (2,2,2,6,6), (0,2,2,8,3), (3,1,2,6,2), (1,1,2,8,4), (2,0,2,8,5), (0,10,1,1,3), (2,8,1,1,5), (0,8,1,3,1), (1,7,1,3,1)]) (SpTree.leaf [(2,6,1,3,2), (1,5,1,5,2), (2,4,1,5,5), (0,4,1,7,4), (1,3,1,7,6), (2,2,1,7,4), (0,2,1,9,6), (3,1,1,7,5), (1,1,1,9,2), (2,0,1,9,3), (0,12,0,0,2), (1,11,0,0,3), (2,10,0,0,1), (0,10,0,2,4), (1,9,0,2,5), (2,8,0,2,4)])) (SpTree.node (SpTree.leaf [(0,8,0,4,4), (1,7,0,4,6), (2,6,0,4,5), (0,6,0,6,6), (0,4,0,8,3), (1,3,0,8,4), (2,2,0,8,2), (0,2,0,10,2), (9,1,0,2,4), (5,1,0,6,3), (3,1,0,8,2), (1,1,0,10,2), (12,0,0,0,3), (10,0,0,2,4), (8,0,0,4,3), (6,0,0,6,4)]) (SpTree.leaf [(4,0,0,8,3), (2,0,0,10,4), (0,0,0,12,1)])))
private def lift_H0_0_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,5), (0,0,11,1,4), (1,1,10,0,3), (2,0,10,0,6), (0,0,10,2,5), (0,2,9,1,5), (1,1,9,1,4), (2,0,9,1,4), (0,0,9,3,3), (1,3,8,0,6), (2,2,8,0,5), (0,2,8,2,6), (2,0,8,2,3), (0,0,8,4,5), (1,3,7,1,2), (2,2,7,1,4)]) (SpTree.leaf [(0,2,7,3,4), (3,1,7,1,1), (1,1,7,3,1), (4,0,7,1,4), (2,0,7,3,1), (0,6,6,0,4), (1,5,6,0,4), (2,4,6,0,2), (2,2,6,2,2), (0,2,6,4,3), (3,1,6,2,3), (1,1,6,4,2), (4,0,6,2,4), (2,0,6,4,5), (0,6,5,1,1), (1,5,5,1,3)])) (SpTree.node (SpTree.leaf [(2,4,5,1,2), (0,4,5,3,4), (3,3,5,1,6), (1,3,5,3,6), (2,2,5,3,2), (0,2,5,5,2), (3,1,5,3,2), (1,1,5,5,5), (2,0,5,5,3), (0,0,5,7,6), (0,8,4,0,4), (2,6,4,0,5), (1,5,4,2,4), (2,4,4,2,1), (0,4,4,4,1), (3,3,4,2,1)]) (SpTree.node (SpTree.leaf [(4,2,4,2,5), (2,2,4,4,2), (0,2,4,6,4), (3,1,4,4,3), (1,1,4,6,2), (4,0,4,4,5), (2,0,4,6,5), (0,8,3,1,3), (1,7,3,1,5), (2,6,3,1,5), (0,6,3,3,5), (3,5,3,1,3), (4,4,3,1,6), (2,4,3,3,3), (0,4,3,5,2), (3,3,3,3,2)]) (SpTree.leaf [(1,3,3,5,2), (4,2,3,3,2), (2,2,3,5,2), (3,1,3,5,1), (1,1,3,7,4), (4,0,3,5,6), (2,0,3,7,4), (0,0,3,9,1), (0,10,2,0,1), (1,9,2,0,6), (2,8,2,0,2), (1,7,2,2,6), (2,6,2,2,6), (0,6,2,4,6), (1,5,2,4,4), (4,4,2,2,4)])))) (SpTree.node (SpTree.node (SpTree.leaf [(2,4,2,4,3), (0,4,2,6,5), (3,3,2,4,3), (1,3,2,6,5), (2,2,2,6,1), (0,2,2,8,6), (3,1,2,6,3), (1,1,2,8,6), (4,0,2,6,6), (2,0,2,8,6), (0,0,2,10,1), (1,9,1,1,4), (2,8,1,1,6), (0,8,1,3,4), (3,7,1,1,6), (1,7,1,3,5)]) (SpTree.leaf [(4,6,1,1,6), (2,6,1,3,1), (0,6,1,5,4), (3,5,1,3,4), (1,5,1,5,6), (4,4,1,3,4), (2,4,1,5,5), (0,4,1,7,2), (3,3,1,5,4), (1,3,1,7,4), (4,2,1,5,6), (2,2,1,7,2), (0,2,1,9,6), (3,1,1,7,1), (1,1,1,9,4), (2,0,1,9,3)])) (SpTree.node (SpTree.leaf [(0,0,1,11,1), (0,12,0,0,1), (1,11,0,0,3), (2,10,0,0,3), (0,10,0,2,4), (3,9,0,0,6), (1,9,0,2,1), (2,8,0,2,1), (0,8,0,4,6), (5,7,0,0,4), (3,7,0,2,1), (1,7,0,4,6), (6,6,0,0,3), (4,6,0,2,5), (2,6,0,4,3), (0,6,0,6,2)]) (SpTree.node (SpTree.leaf [(7,5,0,0,6), (3,5,0,4,5), (1,5,0,6,5), (6,4,0,2,4), (4,4,0,4,5), (2,4,0,6,1), (0,4,0,8,4), (9,3,0,0,6), (7,3,0,2,5), (5,3,0,4,2), (3,3,0,6,2), (1,3,0,8,3), (10,2,0,0,4), (8,2,0,2,5), (6,2,0,4,3), (2,2,0,8,1)]) (SpTree.leaf [(0,2,0,10,4), (11,1,0,0,4), (7,1,0,4,5), (5,1,0,6,6), (3,1,0,8,3), (1,1,0,10,3), (10,0,0,2,4), (8,0,0,4,5), (6,0,0,6,3), (4,0,0,8,3), (2,0,0,10,5), (0,0,0,12,1)]))))
private def lift_H0_0_2 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,1,11,0,2), (1,0,11,0,6), (0,1,10,1,6), (1,0,10,1,2), (0,3,9,0,6), (1,2,9,0,6), (2,1,9,0,5), (0,1,9,2,6), (3,0,9,0,2), (0,3,8,1,4), (1,2,8,1,5), (2,1,8,1,2), (0,1,8,3,3), (3,0,8,1,2), (1,0,8,3,5), (1,4,7,0,4)]) (SpTree.node (SpTree.leaf [(2,3,7,0,6), (0,3,7,2,3), (3,2,7,0,1), (1,2,7,2,3), (4,1,7,0,2), (2,1,7,2,3), (0,1,7,4,5), (3,0,7,2,5), (1,0,7,4,6), (0,5,6,1,2), (1,4,6,1,3), (2,3,6,1,1), (0,3,6,3,4), (3,2,6,1,1), (1,2,6,3,2), (4,1,6,1,6)]) (SpTree.leaf [(2,1,6,3,3), (0,1,6,5,6), (5,0,6,1,1), (3,0,6,3,5), (0,7,5,0,4), (1,6,5,0,2), (2,5,5,0,5), (3,4,5,0,1), (1,4,5,2,2), (4,3,5,0,2), (2,3,5,2,1), (0,3,5,4,4), (5,2,5,0,1), (3,2,5,2,6), (1,2,5,4,5), (6,1,5,0,3)]))) (SpTree.node (SpTree.leaf [(4,1,5,2,3), (2,1,5,4,5), (0,1,5,6,4), (7,0,5,0,2), (5,0,5,2,4), (3,0,5,4,4), (1,0,5,6,6), (0,7,4,1,2), (1,6,4,1,2), (2,5,4,1,6), (0,5,4,3,1), (3,4,4,1,5), (1,4,4,3,3), (4,3,4,1,6), (0,3,4,5,6), (5,2,4,1,4)]) (SpTree.node (SpTree.leaf [(3,2,4,3,4), (1,2,4,5,4), (6,1,4,1,6), (4,1,4,3,5), (2,1,4,5,2), (0,1,4,7,6), (7,0,4,1,3), (5,0,4,3,5), (1,0,4,7,3), (0,9,3,0,5), (1,8,3,0,3), (2,7,3,0,1), (0,7,3,2,6), (3,6,3,0,6), (1,6,3,2,4), (4,5,3,0,2)]) (SpTree.leaf [(0,5,3,4,4), (5,4,3,0,2), (3,4,3,2,5), (1,4,3,4,5), (6,3,3,0,1), (4,3,3,2,1), (2,3,3,4,2), (0,3,3,6,1), (7,2,3,0,2), (5,2,3,2,2), (3,2,3,4,5), (1,2,3,6,4), (8,1,3,0,1), (6,1,3,2,3), (4,1,3,4,5), (2,1,3,6,4)])))) (SpTree.node (SpTree.node (SpTree.leaf [(0,1,3,8,4), (9,0,3,0,3), (7,0,3,2,4), (5,0,3,4,6), (3,0,3,6,5), (0,9,2,1,1), (1,8,2,1,6), (2,7,2,1,5), (3,6,2,1,3), (1,6,2,3,1), (4,5,2,1,5), (2,5,2,3,1), (0,5,2,5,2), (3,4,2,3,2), (1,4,2,5,6), (6,3,2,1,2)]) (SpTree.node (SpTree.leaf [(4,3,2,3,3), (2,3,2,5,4), (5,2,2,3,2), (3,2,2,5,4), (1,2,2,7,5), (8,1,2,1,2), (4,1,2,5,4), (2,1,2,7,3), (0,1,2,9,6), (9,0,2,1,1), (7,0,2,3,4), (5,0,2,5,2), (3,0,2,7,1), (1,0,2,9,5), (0,11,1,0,2), (1,10,1,0,4)]) (SpTree.leaf [(0,9,1,2,4), (3,8,1,0,3), (1,8,1,2,6), (4,7,1,0,6), (2,7,1,2,5), (0,7,1,4,5), (5,6,1,0,3), (3,6,1,2,5), (1,6,1,4,1), (4,5,1,2,6), (2,5,1,4,4), (0,5,1,6,3), (7,4,1,0,4), (5,4,1,2,6), (3,4,1,4,1), (1,4,1,6,5)]))) (SpTree.node (SpTree.node (SpTree.leaf [(8,3,1,0,2), (6,3,1,2,3), (4,3,1,4,6), (2,3,1,6,1), (0,3,1,8,2), (9,2,1,0,1), (7,2,1,2,4), (5,2,1,4,2), (3,2,1,6,6), (1,2,1,8,2), (10,1,1,0,5), (6,1,1,4,6), (4,1,1,6,2), (2,1,1,8,2), (0,1,1,10,2), (9,0,1,2,5)]) (SpTree.leaf [(7,0,1,4,3), (5,0,1,6,4), (3,0,1,8,2), (1,0,1,10,1), (0,11,0,1,5), (1,10,0,1,4), (2,9,0,1,3), (0,9,0,3,3), (3,8,0,1,2), (1,8,0,3,6), (4,7,0,1,4), (2,7,0,3,4), (0,7,0,5,2), (5,6,0,1,4), (3,6,0,3,2), (1,6,0,5,5)])) (SpTree.node (SpTree.leaf [(6,5,0,1,1), (4,5,0,3,4), (2,5,0,5,6), (0,5,0,7,6), (7,4,0,1,5), (5,4,0,3,1), (3,4,0,5,4), (1,4,0,7,4), (8,3,0,1,3), (4,3,0,5,1), (2,3,0,7,5), (0,3,0,9,1), (9,2,0,1,4), (7,2,0,3,5), (3,2,0,7,4), (1,2,0,9,2)]) (SpTree.leaf [(10,1,0,1,1), (6,1,0,5,2), (4,1,0,7,5), (2,1,0,9,2), (0,1,0,11,1), (11,0,0,1,3), (9,0,0,3,6), (7,0,0,5,1), (5,0,0,7,3), (3,0,0,9,3), (1,0,0,11,6)]))))
private def lift_H0_0_3 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,1,11,0,2), (1,0,11,0,4), (0,1,10,1,1), (1,0,10,1,1), (0,3,9,0,6), (1,2,9,0,1), (2,1,9,0,2), (0,1,9,2,2), (1,0,9,2,3), (0,3,8,1,4), (1,2,8,1,2), (2,1,8,1,6), (0,1,8,3,6), (3,0,8,1,6), (1,0,8,3,5), (0,5,7,0,5)]) (SpTree.node (SpTree.leaf [(1,4,7,0,2), (2,3,7,0,5), (0,3,7,2,4), (3,2,7,0,3), (1,2,7,2,3), (4,1,7,0,6), (2,1,7,2,5), (3,0,7,2,3), (0,5,6,1,3), (1,4,6,1,6), (2,3,6,1,3), (0,3,6,3,3), (3,2,6,1,5), (1,2,6,3,3), (4,1,6,1,4), (2,1,6,3,3)]) (SpTree.leaf [(0,1,6,5,1), (5,0,6,1,3), (3,0,6,3,1), (1,6,5,0,4), (0,5,5,2,6), (3,4,5,0,3), (1,4,5,2,2), (4,3,5,0,6), (2,3,5,2,6), (0,3,5,4,1), (5,2,5,0,3), (3,2,5,2,6), (1,2,5,4,4), (6,1,5,0,2), (4,1,5,2,2), (2,1,5,4,1)]))) (SpTree.node (SpTree.leaf [(0,1,5,6,6), (7,0,5,0,6), (5,0,5,2,5), (3,0,5,4,5), (1,0,5,6,1), (1,6,4,1,3), (2,5,4,1,4), (0,5,4,3,6), (3,4,4,1,1), (1,4,4,3,3), (4,3,4,1,4), (0,3,4,5,6), (5,2,4,1,5), (3,2,4,3,6), (1,2,4,5,5), (6,1,4,1,4)]) (SpTree.node (SpTree.leaf [(4,1,4,3,1), (2,1,4,5,4), (0,1,4,7,1), (7,0,4,1,2), (5,0,4,3,1), (3,0,4,5,2), (1,0,4,7,1), (0,9,3,0,2), (1,8,3,0,2), (2,7,3,0,4), (3,6,3,0,4), (1,6,3,2,3), (4,5,3,0,6), (2,5,3,2,1), (0,5,3,4,5), (5,4,3,0,6)]) (SpTree.leaf [(3,4,3,2,1), (1,4,3,4,4), (6,3,3,0,3), (4,3,3,2,3), (2,3,3,4,3), (0,3,3,6,2), (7,2,3,0,6), (5,2,3,2,6), (3,2,3,4,4), (1,2,3,6,2), (8,1,3,0,3), (6,1,3,2,2), (4,1,3,4,1), (2,1,3,6,5), (0,1,3,8,3), (9,0,3,0,2)])))) (SpTree.node (SpTree.node (SpTree.leaf [(7,0,3,2,5), (5,0,3,4,4), (3,0,3,6,5), (1,0,3,8,5), (0,9,2,1,2), (1,8,2,1,2), (2,7,2,1,2), (0,7,2,3,5), (3,6,2,1,2), (1,6,2,3,5), (4,5,2,1,1), (2,5,2,3,5), (0,5,2,5,1), (3,4,2,3,6), (1,4,2,5,1), (6,3,2,1,6)]) (SpTree.node (SpTree.leaf [(4,3,2,3,2), (2,3,2,5,1), (0,3,2,7,2), (5,2,2,3,6), (8,1,2,1,6), (4,1,2,5,5), (2,1,2,7,2), (0,1,2,9,5), (9,0,2,1,3), (7,0,2,3,5), (5,0,2,5,6), (3,0,2,7,4), (0,11,1,0,4), (2,9,1,0,6), (3,8,1,0,4), (1,8,1,2,4)]) (SpTree.leaf [(4,7,1,0,4), (2,7,1,2,6), (0,7,1,4,5), (5,6,1,0,2), (3,6,1,2,4), (1,6,1,4,4), (4,5,1,2,4), (2,5,1,4,2), (0,5,1,6,5), (7,4,1,0,5), (5,4,1,2,4), (3,4,1,4,3), (1,4,1,6,3), (8,3,1,0,6), (6,3,1,2,2), (4,3,1,4,4)]))) (SpTree.node (SpTree.node (SpTree.leaf [(2,3,1,6,3), (0,3,1,8,6), (9,2,1,0,3), (7,2,1,2,5), (5,2,1,4,6), (1,2,1,8,2), (10,1,1,0,1), (6,1,1,4,4), (4,1,1,6,2), (2,1,1,8,6), (0,1,1,10,3), (9,0,1,2,1), (7,0,1,4,2), (5,0,1,6,5), (3,0,1,8,2), (1,0,1,10,6)]) (SpTree.leaf [(0,11,0,1,2), (1,10,0,1,5), (0,9,0,3,1), (3,8,0,1,6), (1,8,0,3,4), (4,7,0,1,5), (2,7,0,3,2), (0,7,0,5,3), (5,6,0,1,5), (3,6,0,3,6), (6,5,0,1,3), (4,5,0,3,5), (2,5,0,5,1), (0,5,0,7,2), (7,4,0,1,1), (5,4,0,3,3)])) (SpTree.node (SpTree.leaf [(3,4,0,5,2), (1,4,0,7,6), (8,3,0,1,2), (4,3,0,5,3), (9,2,0,1,5), (7,2,0,3,1), (3,2,0,7,2), (1,2,0,9,6), (10,1,0,1,3), (6,1,0,5,6), (2,1,0,9,4), (0,1,0,11,4), (11,0,0,1,2), (9,0,0,3,4), (7,0,0,5,3), (5,0,0,7,2)]) (SpTree.leaf [(3,0,0,9,3), (1,0,0,11,2)]))))
def lifts_H0_0 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_H0_0_0 | 1 => lift_H0_0_1 | 2 => lift_H0_0_2 | 3 => lift_H0_0_3 | _ => SpTree.leaf []
def q_H0_0 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,1,16,0,7), (1,0,16,0,8), (0,1,15,1,16), (1,0,15,1,10), (0,3,14,0,12), (1,2,14,0,23), (2,1,14,0,24), (0,1,14,2,22), (3,0,14,0,13), (1,0,14,2,16), (0,3,13,1,28), (1,2,13,1,40), (2,1,13,1,47), (0,1,13,3,29), (3,0,13,1,22), (1,0,13,3,24)]) (SpTree.leaf [(0,5,12,0,19), (1,4,12,0,41), (2,3,12,0,48), (0,3,12,2,43), (3,2,12,0,35), (1,2,12,2,61), (4,1,12,0,26), (2,1,12,2,67), (0,1,12,4,36), (5,0,12,0,11), (3,0,12,2,37), (1,0,12,4,33), (0,5,11,1,31), (1,4,11,1,68), (2,3,11,1,86), (0,3,11,3,46)])) (SpTree.node (SpTree.leaf [(3,2,11,1,76), (1,2,11,3,74), (4,1,11,1,56), (2,1,11,3,77), (0,1,11,5,31), (5,0,11,1,23), (3,0,11,3,48), (1,0,11,5,29), (0,7,10,0,21), (1,6,10,0,36), (2,5,10,0,58), (0,5,10,2,44), (3,4,10,0,53), (1,4,10,2,84), (4,3,10,0,48), (2,3,10,2,116)]) (SpTree.leaf [(0,3,10,4,54), (5,2,10,0,22), (3,2,10,2,101), (1,2,10,4,92), (6,1,10,0,12), (4,1,10,2,66), (2,1,10,4,90), (0,1,10,6,33), (7,0,10,0,5), (5,0,10,2,37), (3,0,10,4,48), (1,0,10,6,31), (0,7,9,1,34), (1,6,9,1,65), (2,5,9,1,100), (0,5,9,3,56)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,4,9,1,108), (1,4,9,3,93), (4,3,9,1,88), (2,3,9,3,128), (0,3,9,5,62), (5,2,9,1,57), (3,2,9,3,119), (1,2,9,5,84), (6,1,9,1,43), (4,1,9,3,83), (2,1,9,5,82), (0,1,9,7,42), (7,0,9,1,24), (5,0,9,3,39), (3,0,9,5,48), (1,0,9,7,25)]) (SpTree.leaf [(0,9,8,0,19), (1,8,8,0,33), (2,7,8,0,55), (0,7,8,2,42), (3,6,8,0,54), (1,6,8,2,75), (4,5,8,0,48), (2,5,8,2,104), (0,5,8,4,55), (5,4,8,0,28), (3,4,8,2,107), (1,4,8,4,97), (6,3,8,0,24), (4,3,8,2,99), (2,3,8,4,123), (0,3,8,6,53)])) (SpTree.node (SpTree.leaf [(7,2,8,0,22), (5,2,8,2,87), (3,2,8,4,128), (1,2,8,6,83), (8,1,8,0,13), (6,1,8,2,60), (4,1,8,4,91), (2,1,8,6,96), (0,1,8,8,30), (9,0,8,0,6), (7,0,8,2,29), (5,0,8,4,54), (3,0,8,6,59), (1,0,8,8,30), (0,9,7,1,27), (1,8,7,1,61)]) (SpTree.node (SpTree.leaf [(2,7,7,1,95), (0,7,7,3,46), (3,6,7,1,92), (1,6,7,3,83), (4,5,7,1,99), (2,5,7,3,111), (0,5,7,5,51), (5,4,7,1,74), (3,4,7,3,119), (1,4,7,5,90), (6,3,7,1,72), (4,3,7,3,111), (2,3,7,5,118), (0,3,7,7,45), (7,2,7,1,51), (5,2,7,3,95)]) (SpTree.leaf [(3,2,7,5,114), (1,2,7,7,79), (8,1,7,1,34), (6,1,7,3,64), (4,1,7,5,97), (2,1,7,7,94), (0,1,7,9,32), (9,0,7,1,14), (7,0,7,3,38), (5,0,7,5,49), (3,0,7,7,57), (1,0,7,9,26), (0,11,6,0,17), (1,10,6,0,36), (2,9,6,0,43), (0,9,6,2,39)]))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(3,8,6,0,45), (1,8,6,2,81), (4,7,6,0,41), (2,7,6,2,102), (0,7,6,4,66), (5,6,6,0,37), (3,6,6,2,117), (1,6,6,4,101), (6,5,6,0,21), (4,5,6,2,113), (2,5,6,4,121), (0,5,6,6,61), (7,4,6,0,31), (5,4,6,2,99), (3,4,6,4,128), (1,4,6,6,108)]) (SpTree.leaf [(8,3,6,0,23), (6,3,6,2,80), (4,3,6,4,106), (2,3,6,6,116), (0,3,6,8,51), (9,2,6,0,19), (7,2,6,2,73), (5,2,6,4,108), (3,2,6,6,133), (1,2,6,8,87), (10,1,6,0,14), (8,1,6,2,43), (6,1,6,4,69), (4,1,6,6,105), (2,1,6,8,91), (0,1,6,10,34)])) (SpTree.node (SpTree.leaf [(11,0,6,0,8), (9,0,6,2,25), (7,0,6,4,50), (5,0,6,6,60), (3,0,6,8,51), (1,0,6,10,21), (0,11,5,1,26), (1,10,5,1,64), (2,9,5,1,87), (0,9,5,3,39), (3,8,5,1,100), (1,8,5,3,103), (4,7,5,1,100), (2,7,5,3,125), (0,7,5,5,57), (5,6,5,1,87)]) (SpTree.leaf [(3,6,5,3,132), (1,6,5,5,111), (6,5,5,1,73), (4,5,5,3,115), (2,5,5,5,133), (0,5,5,7,68), (7,4,5,1,67), (5,4,5,3,106), (3,4,5,5,137), (1,4,5,7,103), (8,3,5,1,53), (6,3,5,3,80), (4,3,5,5,124), (2,3,5,7,116), (0,3,5,9,57), (9,2,5,1,46)]))) (SpTree.node (SpTree.node (SpTree.leaf [(7,2,5,3,81), (5,2,5,5,110), (3,2,5,7,133), (1,2,5,9,89), (10,1,5,1,30), (8,1,5,3,41), (6,1,5,5,79), (4,1,5,7,99), (2,1,5,9,97), (0,1,5,11,31), (11,0,5,1,14), (9,0,5,3,33), (7,0,5,5,54), (5,0,5,7,61), (3,0,5,9,58), (1,0,5,11,28)]) (SpTree.leaf [(0,13,4,0,14), (1,12,4,0,24), (2,11,4,0,39), (0,11,4,2,31), (3,10,4,0,50), (1,10,4,2,78), (4,9,4,0,39), (2,9,4,2,112), (0,9,4,4,56), (5,8,4,0,38), (3,8,4,2,122), (1,8,4,4,112), (6,7,4,0,30), (4,7,4,2,121), (2,7,4,4,132), (0,7,4,6,62)])) (SpTree.node (SpTree.leaf [(7,6,4,0,36), (5,6,4,2,110), (3,6,4,4,148), (1,6,4,6,114), (8,5,4,0,25), (6,5,4,2,87), (4,5,4,4,137), (2,5,4,6,145), (0,5,4,8,58), (9,4,4,0,30), (7,4,4,2,80), (5,4,4,4,123), (3,4,4,6,134), (1,4,4,8,104), (10,3,4,0,22), (8,3,4,2,61)]) (SpTree.node (SpTree.leaf [(6,3,4,4,92), (4,3,4,6,119), (2,3,4,8,117), (0,3,4,10,46), (11,2,4,0,19), (9,2,4,2,58), (7,2,4,4,87), (5,2,4,6,122), (3,2,4,8,128), (1,2,4,10,86), (12,1,4,0,11), (10,1,4,2,43), (8,1,4,4,54), (6,1,4,6,94), (4,1,4,8,88), (2,1,4,10,85)]) (SpTree.leaf [(0,1,4,12,20), (13,0,4,0,3), (11,0,4,2,21), (9,0,4,4,36), (7,0,4,6,54), (5,0,4,8,61), (3,0,4,10,47), (1,0,4,12,19), (0,13,3,1,22), (1,12,3,1,48), (2,11,3,1,73), (0,11,3,3,37), (3,10,3,1,89), (1,10,3,3,76), (4,9,3,1,93), (2,9,3,3,123)])))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,9,3,5,49), (5,8,3,1,83), (3,8,3,3,132), (1,8,3,5,104), (6,7,3,1,74), (4,7,3,3,127), (2,7,3,5,137), (0,7,3,7,46), (7,6,3,1,61), (5,6,3,3,104), (3,6,3,5,141), (1,6,3,7,105), (8,5,3,1,48), (6,5,3,3,86), (4,5,3,5,132), (2,5,3,7,139)]) (SpTree.leaf [(0,5,3,9,58), (9,4,3,1,55), (7,4,3,3,87), (5,4,3,5,118), (3,4,3,7,143), (1,4,3,9,97), (10,3,3,1,45), (8,3,3,3,54), (6,3,3,5,87), (4,3,3,7,112), (2,3,3,9,119), (0,3,3,11,38), (11,2,3,1,37), (9,2,3,3,59), (7,2,3,5,83), (5,2,3,7,109)])) (SpTree.node (SpTree.leaf [(3,2,3,9,124), (1,2,3,11,68), (12,1,3,1,21), (10,1,3,3,39), (8,1,3,5,58), (6,1,3,7,70), (4,1,3,9,96), (2,1,3,11,70), (0,1,3,13,16), (13,0,3,1,10), (11,0,3,3,28), (9,0,3,5,39), (7,0,3,7,52), (5,0,3,9,50), (3,0,3,11,49), (1,0,3,13,17)]) (SpTree.leaf [(0,15,2,0,7), (1,14,2,0,16), (2,13,2,0,25), (0,13,2,2,18), (3,12,2,0,31), (1,12,2,2,58), (4,11,2,0,30), (2,11,2,2,87), (0,11,2,4,37), (5,10,2,0,23), (3,10,2,2,100), (1,10,2,4,83), (6,9,2,0,26), (4,9,2,2,98), (2,9,2,4,125), (0,9,2,6,43)]))) (SpTree.node (SpTree.node (SpTree.leaf [(7,8,2,0,28), (5,8,2,2,94), (3,8,2,4,135), (1,8,2,6,96), (8,7,2,0,25), (6,7,2,2,84), (4,7,2,4,126), (2,7,2,6,119), (0,7,2,8,47), (9,6,2,0,21), (7,6,2,2,67), (5,6,2,4,113), (3,6,2,6,117), (1,6,2,8,94), (10,5,2,0,24), (8,5,2,2,61)]) (SpTree.leaf [(6,5,2,4,80), (4,5,2,6,118), (2,5,2,8,125), (0,5,2,10,43), (11,4,2,0,20), (9,4,2,2,61), (7,4,2,4,83), (5,4,2,6,108), (3,4,2,8,122), (1,4,2,10,82), (12,3,2,0,25), (10,3,2,2,58), (8,3,2,4,67), (6,3,2,6,86), (4,3,2,8,97), (2,3,2,10,96)])) (SpTree.node (SpTree.leaf [(0,3,2,12,29), (13,2,2,0,16), (11,2,2,2,50), (9,2,2,4,64), (7,2,2,6,79), (5,2,2,8,89), (3,2,2,10,102), (1,2,2,12,50), (14,1,2,0,6), (12,1,2,2,33), (10,1,2,4,53), (8,1,2,6,63), (6,1,2,8,71), (4,1,2,10,77), (2,1,2,12,58), (0,1,2,14,14)]) (SpTree.node (SpTree.leaf [(13,0,2,2,11), (11,0,2,4,29), (9,0,2,6,36), (7,0,2,8,40), (5,0,2,10,45), (3,0,2,12,32), (1,0,2,14,11), (0,15,1,1,10), (1,14,1,1,22), (2,13,1,1,33), (0,13,1,3,19), (3,12,1,1,54), (1,12,1,3,53), (4,11,1,1,60), (2,11,1,3,63), (0,11,1,5,36)]) (SpTree.leaf [(5,10,1,1,57), (3,10,1,3,79), (1,10,1,5,64), (6,9,1,1,41), (4,9,1,3,89), (2,9,1,5,86), (0,9,1,7,32), (7,8,1,1,53), (5,8,1,3,90), (3,8,1,5,112), (1,8,1,7,71), (8,7,1,1,42), (6,7,1,3,76), (4,7,1,5,111), (2,7,1,7,87), (0,7,1,9,36)]))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(9,6,1,1,39), (7,6,1,3,71), (5,6,1,5,84), (3,6,1,7,99), (1,6,1,9,63), (10,5,1,1,40), (8,5,1,3,50), (6,5,1,5,75), (4,5,1,7,89), (2,5,1,9,81), (0,5,1,11,28), (11,4,1,1,40), (9,4,1,3,69), (7,4,1,5,73), (5,4,1,7,77), (3,4,1,9,82)]) (SpTree.leaf [(1,4,1,11,57), (12,3,1,1,31), (10,3,1,3,53), (8,3,1,5,64), (6,3,1,7,62), (4,3,1,9,71), (2,3,1,11,58), (0,3,1,13,16), (13,2,1,1,23), (11,2,1,3,46), (9,2,1,5,66), (7,2,1,7,70), (5,2,1,9,69), (3,2,1,11,66), (1,2,1,13,31), (14,1,1,1,13)])) (SpTree.node (SpTree.leaf [(12,1,1,3,28), (10,1,1,5,47), (8,1,1,7,44), (6,1,1,9,57), (4,1,1,11,58), (2,1,1,13,33), (0,1,1,15,9), (15,0,1,1,3), (13,0,1,3,15), (11,0,1,5,26), (9,0,1,7,31), (7,0,1,9,29), (5,0,1,11,30), (3,0,1,13,25), (1,0,1,15,12), (0,17,0,0,1)]) (SpTree.leaf [(1,16,0,0,5), (2,15,0,0,8), (0,15,0,2,9), (3,14,0,0,10), (1,14,0,2,17), (4,13,0,0,7), (2,13,0,2,20), (0,13,0,4,10), (5,12,0,0,9), (3,12,0,2,26), (1,12,0,4,30), (6,11,0,0,8), (4,11,0,2,29), (2,11,0,4,43), (0,11,0,6,12), (7,10,0,0,10)]))) (SpTree.node (SpTree.node (SpTree.leaf [(5,10,0,2,32), (3,10,0,4,46), (1,10,0,6,32), (8,9,0,0,7), (6,9,0,2,30), (4,9,0,4,38), (2,9,0,6,39), (0,9,0,8,13), (9,8,0,0,9), (7,8,0,2,34), (5,8,0,4,42), (3,8,0,6,50), (1,8,0,8,34), (10,7,0,0,8), (8,7,0,2,33), (6,7,0,4,41)]) (SpTree.leaf [(4,7,0,6,36), (2,7,0,8,40), (0,7,0,10,10), (11,6,0,0,10), (9,6,0,2,33), (7,6,0,4,41), (5,6,0,6,42), (3,6,0,8,48), (1,6,0,10,28), (12,5,0,0,7), (10,5,0,2,26), (8,5,0,4,31), (6,5,0,6,42), (4,5,0,8,46), (2,5,0,10,36), (0,5,0,12,10)])) (SpTree.node (SpTree.leaf [(13,4,0,0,6), (11,4,0,2,28), (9,4,0,4,35), (7,4,0,6,33), (5,4,0,8,37), (3,4,0,10,42), (1,4,0,12,21), (14,3,0,0,1), (12,3,0,2,21), (10,3,0,4,24), (8,3,0,6,21), (6,3,0,8,23), (4,3,0,10,31), (2,3,0,12,19), (0,3,0,14,1), (13,2,0,2,18)]) (SpTree.node (SpTree.leaf [(11,2,0,4,24), (9,2,0,6,27), (7,2,0,8,23), (5,2,0,10,28), (3,2,0,12,28), (1,2,0,14,11), (14,1,0,2,11), (12,1,0,4,15), (10,1,0,6,27), (8,1,0,8,21), (6,1,0,10,28), (4,1,0,12,24), (2,1,0,14,15), (0,1,0,16,4), (17,0,0,0,2), (15,0,0,2,7)]) (SpTree.leaf [(13,0,0,4,18), (11,0,0,6,22), (9,0,0,8,20), (7,0,0,10,19), (5,0,0,12,20), (3,0,0,14,14), (1,0,0,16,6)]))))))
private def lift_H0_1_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,10,0,5), (0,1,9,1,2), (1,0,9,1,6), (0,3,8,0,5), (1,2,8,0,5), (2,1,8,0,3), (3,0,8,0,6), (1,0,8,2,3), (0,3,7,1,4), (1,2,7,1,6), (2,1,7,1,3), (3,0,7,1,2), (1,0,7,3,3), (1,4,6,0,4), (1,2,6,2,4), (0,1,6,4,3)]) (SpTree.node (SpTree.leaf [(3,0,6,2,5), (1,0,6,4,2), (0,5,5,1,3), (2,3,5,1,2), (0,3,5,3,2), (1,2,5,3,5), (2,1,5,3,1), (0,1,5,5,4), (3,0,5,3,3), (1,0,5,5,2), (0,7,4,0,3), (2,5,4,0,5), (0,5,4,2,1), (1,4,4,2,5), (0,3,4,4,3), (1,2,4,4,6)]) (SpTree.leaf [(2,1,4,4,6), (0,1,4,6,5), (1,0,4,6,5), (0,7,3,1,6), (1,6,3,1,2), (0,5,3,3,3), (1,4,3,3,4), (2,3,3,3,6), (0,3,3,5,4), (1,2,3,5,6), (2,1,3,5,2), (0,1,3,7,6), (3,0,3,5,4), (1,0,3,7,2), (0,9,2,0,2), (1,8,2,0,2)]))) (SpTree.node (SpTree.leaf [(2,7,2,0,5), (0,7,2,2,3), (1,6,2,2,4), (2,5,2,2,2), (1,4,2,4,3), (2,3,2,4,5), (0,3,2,6,5), (1,2,2,6,2), (0,1,2,8,1), (3,0,2,6,3), (0,9,1,1,6), (1,8,1,1,3), (2,7,1,1,6), (0,7,1,3,6), (1,6,1,3,5), (2,5,1,3,3)]) (SpTree.node (SpTree.leaf [(2,3,1,5,1), (0,3,1,7,1), (3,2,1,5,5), (1,2,1,7,4), (3,0,1,7,4), (1,0,1,9,6), (0,11,0,0,6), (1,10,0,0,2), (2,9,0,0,5), (0,9,0,2,5), (2,7,0,2,5), (0,7,0,4,5), (1,6,0,4,5), (0,5,0,6,2), (2,3,0,6,2), (0,3,0,8,1)]) (SpTree.leaf [(3,2,0,6,1), (1,2,0,8,6), (2,1,0,8,1), (0,1,0,10,1), (3,0,0,8,6), (1,0,0,10,1)])))
private def lift_H0_1_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,1,10,0,5), (1,0,10,0,1), (0,1,9,1,1), (1,0,9,1,2), (0,3,8,0,5), (1,2,8,0,3), (2,1,8,0,4), (0,1,8,2,5), (3,0,8,0,3), (1,0,8,2,6), (0,3,7,1,6), (1,2,7,1,5), (2,1,7,1,5), (0,1,7,3,3), (3,0,7,1,3), (0,5,6,0,2)]) (SpTree.leaf [(1,4,6,0,4), (2,3,6,0,4), (0,3,6,2,3), (3,2,6,0,5), (1,2,6,2,1), (4,1,6,0,4), (2,1,6,2,2), (3,0,6,2,2), (1,0,6,4,6), (0,5,5,1,1), (1,4,5,1,2), (2,3,5,1,1), (0,3,5,3,4), (3,2,5,1,3), (1,2,5,3,1), (4,1,5,1,1)])) (SpTree.node (SpTree.leaf [(2,1,5,3,3), (0,1,5,5,1), (3,0,5,3,6), (1,0,5,5,3), (0,7,4,0,6), (1,6,4,0,2), (2,5,4,0,6), (0,5,4,2,5), (3,4,4,0,4), (1,4,4,2,1), (2,3,4,2,1), (0,3,4,4,1), (3,2,4,2,1), (1,2,4,4,5), (4,1,4,2,5), (2,1,4,4,4)]) (SpTree.leaf [(0,1,4,6,2), (3,0,4,4,2), (1,0,4,6,4), (0,7,3,1,6), (1,6,3,1,6), (2,5,3,1,3), (0,5,3,3,3), (3,4,3,1,5), (1,4,3,3,1), (4,3,3,1,2), (2,3,3,3,5), (0,3,3,5,6), (3,2,3,3,2), (1,2,3,5,1), (4,1,3,3,3), (2,1,3,5,4)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,1,3,7,3), (3,0,3,5,6), (1,0,3,7,6), (0,9,2,0,1), (1,8,2,0,6), (0,7,2,2,6), (3,6,2,0,3), (1,6,2,2,5), (4,5,2,0,4), (2,5,2,2,3), (0,5,2,4,4), (1,4,2,4,1), (4,3,2,2,3), (0,3,2,6,2), (3,2,2,4,5), (1,2,2,6,5)]) (SpTree.leaf [(2,1,2,6,4), (0,1,2,8,4), (3,0,2,6,2), (1,0,2,8,4), (0,9,1,1,2), (1,8,1,1,4), (2,7,1,1,6), (0,7,1,3,2), (3,6,1,1,3), (1,6,1,3,5), (2,5,1,3,4), (0,5,1,5,4), (3,4,1,3,2), (1,4,1,5,5), (4,3,1,3,4), (2,3,1,5,1)])) (SpTree.node (SpTree.leaf [(0,3,1,7,2), (3,2,1,5,1), (1,2,1,7,1), (4,1,1,5,3), (0,1,1,9,1), (3,0,1,7,3), (1,0,1,9,5), (0,11,0,0,6), (1,10,0,0,6), (2,9,0,0,3), (0,9,0,2,6), (3,8,0,0,3), (1,8,0,2,6), (4,7,0,0,3), (3,6,0,2,4), (1,6,0,4,3)]) (SpTree.leaf [(4,5,0,2,1), (2,5,0,4,3), (0,5,0,6,5), (3,4,0,4,4), (1,4,0,6,6), (2,3,0,6,3), (0,3,0,8,5), (3,2,0,6,2), (1,2,0,8,5), (4,1,0,6,4), (2,1,0,8,6), (0,1,0,10,1), (3,0,0,8,6), (1,0,0,10,6)])))
private def lift_H0_1_2 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,11,0,1), (0,0,10,1,1), (0,2,9,0,6), (0,0,9,2,5), (0,2,8,1,6), (1,1,8,1,3), (2,0,8,1,3), (0,0,8,3,2), (0,4,7,0,4), (1,3,7,0,4), (2,2,7,0,3), (0,2,7,2,2), (3,1,7,0,2), (1,1,7,2,5), (4,0,7,0,3), (2,0,7,2,3)]) (SpTree.node (SpTree.leaf [(0,0,7,4,4), (0,4,6,1,1), (1,3,6,1,1), (2,2,6,1,1), (3,1,6,1,6), (1,1,6,3,3), (2,0,6,3,4), (0,6,5,0,2), (1,5,5,0,2), (2,4,5,0,2), (2,2,5,2,6), (0,2,5,4,6), (3,1,5,2,1), (2,0,5,4,5), (0,0,5,6,4), (0,6,4,1,4)]) (SpTree.leaf [(2,4,4,1,3), (0,4,4,3,4), (3,3,4,1,2), (1,3,4,3,5), (2,2,4,3,3), (0,2,4,5,6), (3,1,4,3,2), (1,1,4,5,5), (4,0,4,3,1), (2,0,4,5,3), (0,0,4,7,2), (0,8,3,0,6), (0,6,3,2,5), (1,5,3,2,6), (2,4,3,2,5), (0,4,3,4,5)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,3,3,2,5), (1,3,3,4,4), (2,2,3,4,1), (0,2,3,6,4), (3,1,3,4,5), (1,1,3,6,2), (4,0,3,4,4), (2,0,3,6,6), (0,0,3,8,2), (0,8,2,1,3), (1,7,2,1,5), (2,6,2,1,4), (0,6,2,3,6), (1,5,2,3,2), (2,4,2,3,5), (0,4,2,5,3)]) (SpTree.leaf [(3,3,2,3,5), (2,2,2,5,1), (0,2,2,7,6), (3,1,2,5,1), (1,1,2,7,4), (2,0,2,7,1), (0,0,2,9,3), (0,10,1,0,3), (1,9,1,0,2), (2,8,1,0,3), (0,8,1,2,4), (3,7,1,0,3), (1,7,1,2,1), (2,6,1,2,4), (0,6,1,4,4), (3,5,1,2,6)])) (SpTree.node (SpTree.leaf [(1,5,1,4,1), (2,4,1,4,6), (0,4,1,6,4), (1,3,1,6,1), (4,2,1,4,3), (2,2,1,6,2), (3,1,1,6,3), (1,1,1,8,4), (4,0,1,6,2), (2,0,1,8,2), (0,0,1,10,3), (0,10,0,1,4), (1,9,0,1,4), (2,8,0,1,6), (0,8,0,3,3), (1,7,0,3,1)]) (SpTree.leaf [(2,6,0,3,2), (0,6,0,5,4), (3,5,0,3,3), (1,5,0,5,6), (0,4,0,7,1), (3,3,0,5,6), (1,3,0,7,1), (4,2,0,5,2), (2,2,0,7,3), (3,1,0,7,6), (1,1,0,9,6), (2,0,0,9,4), (0,0,0,11,6)])))
private def lift_H0_1_3 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,11,0,5), (0,0,10,1,4), (1,1,9,0,3), (2,0,9,0,3), (0,0,9,2,1), (0,2,8,1,6), (1,1,8,1,1), (0,0,8,3,3), (0,4,7,0,2), (1,3,7,0,5), (2,2,7,0,2), (0,2,7,2,4), (3,1,7,0,4), (1,1,7,2,2), (4,0,7,0,2), (2,0,7,2,3)]) (SpTree.leaf [(0,0,7,4,4), (0,4,6,1,3), (1,3,6,1,1), (2,2,6,1,2), (0,2,6,3,1), (3,1,6,1,1), (1,1,6,3,6), (4,0,6,1,1), (0,0,6,5,6), (0,6,5,0,6), (2,4,5,0,4), (0,4,5,2,1), (3,3,5,0,4), (1,3,5,2,3), (2,2,5,2,2), (0,2,5,4,6)])) (SpTree.node (SpTree.leaf [(3,1,5,2,3), (1,1,5,4,1), (4,0,5,2,1), (2,0,5,4,2), (0,0,5,6,1), (0,6,4,1,1), (1,5,4,1,6), (2,4,4,1,3), (0,4,4,3,3), (3,3,4,1,4), (1,3,4,3,4), (0,2,4,5,3), (3,1,4,3,1), (1,1,4,5,6), (4,0,4,3,5), (2,0,4,5,4)]) (SpTree.leaf [(0,0,4,7,2), (0,8,3,0,4), (1,7,3,0,5), (2,6,3,0,4), (0,6,3,2,6), (1,5,3,2,4), (0,4,3,4,3), (3,3,3,2,1), (1,3,3,4,4), (0,2,3,6,2), (3,1,3,4,5), (1,1,3,6,1), (4,0,3,4,5), (2,0,3,6,4), (0,0,3,8,5), (0,8,2,1,6)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,7,2,1,1), (2,6,2,1,1), (0,6,2,3,6), (1,5,2,3,4), (2,4,2,3,4), (0,4,2,5,5), (3,3,2,3,1), (1,3,2,5,6), (3,1,2,5,6), (1,1,2,7,4), (4,0,2,5,1), (2,0,2,7,3), (0,0,2,9,1), (2,8,1,0,1), (0,8,1,2,4), (3,7,1,0,5)]) (SpTree.leaf [(1,7,1,2,6), (2,6,1,2,5), (0,6,1,4,3), (3,5,1,2,3), (1,5,1,4,3), (2,4,1,4,1), (0,4,1,6,3), (3,3,1,4,4), (1,3,1,6,3), (2,2,1,6,4), (0,2,1,8,3), (3,1,1,6,3), (1,1,1,8,2), (4,0,1,6,5), (2,0,1,8,2), (0,0,1,10,5)])) (SpTree.node (SpTree.leaf [(0,10,0,1,3), (1,9,0,1,4), (2,8,0,1,1), (0,8,0,3,3), (1,7,0,3,4), (2,6,0,3,1), (1,5,0,5,6), (2,4,0,5,6), (0,4,0,7,4), (3,3,0,5,2), (1,3,0,7,2), (4,2,0,5,1), (2,2,0,7,4), (0,2,0,9,5), (3,1,0,7,5), (1,1,0,9,4)]) (SpTree.leaf [(4,0,0,7,3), (2,0,0,9,4), (0,0,0,11,3)])))
def lifts_H0_1 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_H0_1_0 | 1 => lift_H0_1_1 | 2 => lift_H0_1_2 | 3 => lift_H0_1_3 | _ => SpTree.leaf []
def q_H0_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,16,0,3), (0,0,15,1,7), (0,2,14,0,13), (1,1,14,0,7), (2,0,14,0,3), (0,0,14,2,9), (0,2,13,1,21), (1,1,13,1,19), (2,0,13,1,13), (0,0,13,3,6), (0,4,12,0,22), (1,3,12,0,26), (2,2,12,0,28), (0,2,12,2,38), (3,1,12,0,18), (1,1,12,2,33)]) (SpTree.node (SpTree.leaf [(4,0,12,0,12), (2,0,12,2,18), (0,0,12,4,17), (0,4,11,1,37), (1,3,11,1,52), (2,2,11,1,56), (0,2,11,3,33), (3,1,11,1,47), (1,1,11,3,42), (4,0,11,1,20), (2,0,11,3,29), (0,0,11,5,17), (0,6,10,0,21), (1,5,10,0,37), (2,4,10,0,49), (0,4,10,2,43)]) (SpTree.leaf [(3,3,10,0,43), (1,3,10,2,69), (4,2,10,0,30), (2,2,10,2,89), (0,2,10,4,33), (5,1,10,0,22), (3,1,10,2,65), (1,1,10,4,54), (6,0,10,0,8), (4,0,10,2,31), (2,0,10,4,37), (0,0,10,6,20), (0,6,9,1,38), (1,5,9,1,59), (2,4,9,1,86), (0,4,9,3,51)]))) (SpTree.node (SpTree.leaf [(3,3,9,1,89), (1,3,9,3,82), (4,2,9,1,70), (2,2,9,3,94), (0,2,9,5,43), (5,1,9,1,38), (3,1,9,3,81), (1,1,9,5,56), (6,0,9,1,15), (4,0,9,3,40), (2,0,9,5,41), (0,0,9,7,12), (0,8,8,0,25), (1,7,8,0,33), (2,6,8,0,47), (0,6,8,2,45)]) (SpTree.node (SpTree.leaf [(3,5,8,0,50), (1,5,8,2,81), (4,4,8,0,41), (2,4,8,2,105), (0,4,8,4,53), (5,3,8,0,30), (3,3,8,2,104), (1,3,8,4,84), (6,2,8,0,20), (4,2,8,2,91), (2,2,8,4,107), (0,2,8,6,47), (7,1,8,0,12), (5,1,8,2,42), (3,1,8,4,88), (1,1,8,6,50)]) (SpTree.leaf [(8,0,8,0,6), (6,0,8,2,16), (4,0,8,4,56), (2,0,8,6,48), (0,0,8,8,19), (0,8,7,1,44), (1,7,7,1,64), (2,6,7,1,82), (0,6,7,3,49), (3,5,7,1,77), (1,5,7,3,73), (4,4,7,1,67), (2,4,7,3,103), (0,4,7,5,58), (5,3,7,1,46), (3,3,7,3,103)])))) (SpTree.node (SpTree.node (SpTree.leaf [(1,3,7,5,93), (6,2,7,1,31), (4,2,7,3,91), (2,2,7,5,101), (0,2,7,7,41), (7,1,7,1,13), (5,1,7,3,58), (3,1,7,5,97), (1,1,7,7,59), (8,0,7,1,6), (6,0,7,3,22), (4,0,7,5,56), (2,0,7,7,42), (0,0,7,9,20), (0,10,6,0,20), (1,9,6,0,30)]) (SpTree.node (SpTree.leaf [(2,8,6,0,46), (0,8,6,2,56), (3,7,6,0,48), (1,7,6,2,71), (4,6,6,0,38), (2,6,6,2,94), (0,6,6,4,57), (5,5,6,0,21), (3,5,6,2,96), (1,5,6,4,83), (6,4,6,0,15), (4,4,6,2,65), (2,4,6,4,123), (0,4,6,6,60), (7,3,6,0,4), (5,3,6,2,43)]) (SpTree.leaf [(3,3,6,4,109), (1,3,6,6,88), (6,2,6,2,25), (4,2,6,4,93), (2,2,6,6,114), (0,2,6,8,40), (7,1,6,2,16), (5,1,6,4,58), (3,1,6,6,104), (1,1,6,8,59), (8,0,6,2,5), (6,0,6,4,22), (4,0,6,6,54), (2,0,6,8,42), (0,0,6,10,16), (0,10,5,1,35)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,9,5,1,70), (2,8,5,1,88), (0,8,5,3,62), (3,7,5,1,86), (1,7,5,3,111), (4,6,5,1,55), (2,6,5,3,133), (0,6,5,5,69), (5,5,5,1,43), (3,5,5,3,111), (1,5,5,5,109), (6,4,5,1,22), (4,4,5,3,90), (2,4,5,5,129), (0,4,5,7,56), (7,3,5,1,9)]) (SpTree.leaf [(5,3,5,3,55), (3,3,5,5,135), (1,3,5,7,101), (6,2,5,3,30), (4,2,5,5,102), (2,2,5,7,122), (0,2,5,9,50), (7,1,5,3,13), (5,1,5,5,65), (3,1,5,7,93), (1,1,5,9,67), (8,0,5,3,7), (6,0,5,5,26), (4,0,5,7,57), (2,0,5,9,47), (0,0,5,11,20)])) (SpTree.node (SpTree.leaf [(0,12,4,0,21), (1,11,4,0,31), (2,10,4,0,45), (0,10,4,2,56), (3,9,4,0,48), (1,9,4,2,97), (4,8,4,0,35), (2,8,4,2,119), (0,8,4,4,65), (5,7,4,0,21), (3,7,4,2,108), (1,7,4,4,116), (6,6,4,0,10), (4,6,4,2,78), (2,6,4,4,133), (0,6,4,6,64)]) (SpTree.leaf [(7,5,4,0,7), (5,5,4,2,54), (3,5,4,4,136), (1,5,4,6,117), (6,4,4,2,28), (4,4,4,4,101), (2,4,4,6,140), (0,4,4,8,57), (7,3,4,2,9), (5,3,4,4,58), (3,3,4,6,125), (1,3,4,8,92), (6,2,4,4,37), (4,2,4,6,112), (2,2,4,8,105), (0,2,4,10,37)]))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(7,1,4,4,24), (5,1,4,6,66), (3,1,4,8,107), (1,1,4,10,60), (8,0,4,4,8), (6,0,4,6,29), (4,0,4,8,60), (2,0,4,10,45), (0,0,4,12,14), (0,12,3,1,36), (1,11,3,1,59), (2,10,3,1,77), (0,10,3,3,60), (3,9,3,1,80), (1,9,3,3,101), (4,8,3,1,75)]) (SpTree.node (SpTree.leaf [(2,8,3,3,142), (0,8,3,5,65), (5,7,3,1,41), (3,7,3,3,131), (1,7,3,5,109), (6,6,3,1,14), (4,6,3,3,95), (2,6,3,5,130), (0,6,3,7,57), (7,5,3,1,2), (5,5,3,3,59), (3,5,3,5,131), (1,5,3,7,99), (6,4,3,3,31), (4,4,3,5,100), (2,4,3,7,113)]) (SpTree.leaf [(0,4,3,9,42), (7,3,3,3,16), (5,3,3,5,72), (3,3,3,7,117), (1,3,3,9,79), (6,2,3,5,32), (4,2,3,7,86), (2,2,3,9,91), (0,2,3,11,25), (7,1,3,5,24), (5,1,3,7,64), (3,1,3,9,93), (1,1,3,11,52), (8,0,3,5,10), (6,0,3,7,30), (4,0,3,9,51)]))) (SpTree.node (SpTree.leaf [(2,0,3,11,44), (0,0,3,13,13), (0,14,2,0,7), (1,13,2,0,20), (2,12,2,0,31), (0,12,2,2,36), (3,11,2,0,40), (1,11,2,2,71), (4,10,2,0,26), (2,10,2,2,99), (0,10,2,4,47), (5,9,2,0,21), (3,9,2,2,104), (1,9,2,4,78), (6,8,2,0,15), (4,8,2,2,71)]) (SpTree.node (SpTree.leaf [(2,8,2,4,117), (0,8,2,6,47), (7,7,2,0,11), (5,7,2,2,48), (3,7,2,4,118), (1,7,2,6,82), (6,6,2,2,28), (4,6,2,4,83), (2,6,2,6,114), (0,6,2,8,42), (7,5,2,2,7), (5,5,2,4,47), (3,5,2,6,114), (1,5,2,8,72), (6,4,2,4,27), (4,4,2,6,92)]) (SpTree.leaf [(2,4,2,8,93), (0,4,2,10,35), (7,3,2,4,17), (5,3,2,6,58), (3,3,2,8,96), (1,3,2,10,60), (6,2,2,6,35), (4,2,2,8,92), (2,2,2,10,76), (0,2,2,12,19), (7,1,2,6,16), (5,1,2,8,57), (3,1,2,10,75), (1,1,2,12,37), (8,0,2,6,7), (6,0,2,8,18)])))) (SpTree.node (SpTree.node (SpTree.leaf [(4,0,2,10,49), (2,0,2,12,28), (0,0,2,14,9), (0,14,1,1,14), (1,13,1,1,33), (2,12,1,1,45), (0,12,1,3,30), (3,11,1,1,53), (1,11,1,3,61), (4,10,1,1,38), (2,10,1,3,75), (0,10,1,5,31), (5,9,1,1,32), (3,9,1,3,79), (1,9,1,5,62), (6,8,1,1,16)]) (SpTree.node (SpTree.leaf [(4,8,1,3,61), (2,8,1,5,74), (0,8,1,7,31), (7,7,1,1,11), (5,7,1,3,51), (3,7,1,5,83), (1,7,1,7,57), (6,6,1,3,25), (4,6,1,5,69), (2,6,1,7,75), (0,6,1,9,26), (7,5,1,3,10), (5,5,1,5,44), (3,5,1,7,80), (1,5,1,9,54), (6,4,1,5,30)]) (SpTree.leaf [(4,4,1,7,69), (2,4,1,9,76), (0,4,1,11,29), (7,3,1,5,10), (5,3,1,7,48), (3,3,1,9,74), (1,3,1,11,34), (8,2,1,5,7), (6,2,1,7,37), (4,2,1,9,76), (2,2,1,11,62), (0,2,1,13,15), (7,1,1,7,18), (5,1,1,9,41), (3,1,1,11,60), (1,1,1,13,23)]))) (SpTree.node (SpTree.node (SpTree.leaf [(8,0,1,7,10), (6,0,1,9,23), (4,0,1,11,38), (2,0,1,13,28), (0,0,1,15,12), (0,16,0,0,5), (1,15,0,0,14), (2,14,0,0,14), (0,14,0,2,11), (3,13,0,0,14), (1,13,0,2,24), (4,12,0,0,8), (2,12,0,2,27), (0,12,0,4,7), (5,11,0,0,9), (3,11,0,2,33)]) (SpTree.leaf [(1,11,0,4,24), (6,10,0,0,4), (4,10,0,2,25), (2,10,0,4,31), (0,10,0,6,13), (7,9,0,0,4), (5,9,0,2,20), (3,9,0,4,42), (1,9,0,6,35), (6,8,0,2,10), (4,8,0,4,25), (2,8,0,6,32), (0,8,0,8,13), (7,7,0,2,5), (5,7,0,4,16), (3,7,0,6,39)])) (SpTree.node (SpTree.leaf [(1,7,0,8,26), (6,6,0,4,10), (4,6,0,6,35), (2,6,0,8,42), (0,6,0,10,7), (7,5,0,4,3), (5,5,0,6,30), (3,5,0,8,49), (1,5,0,10,26), (6,4,0,6,14), (4,4,0,8,42), (2,4,0,10,34), (0,4,0,12,11), (7,3,0,6,10), (5,3,0,8,29), (3,3,0,10,36)]) (SpTree.leaf [(1,3,0,12,8), (8,2,0,6,3), (6,2,0,8,24), (4,2,0,10,36), (2,2,0,12,25), (0,2,0,14,6), (7,1,0,8,13), (5,1,0,10,29), (3,1,0,12,28), (1,1,0,14,12), (8,0,0,8,6), (6,0,0,10,12), (4,0,0,12,23), (2,0,0,14,13), (0,0,0,16,6)])))))
private def lift_H0_2_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,11,0,4), (1,0,10,1,2), (2,1,9,0,3), (0,1,9,2,2), (3,0,9,0,1), (1,0,9,2,5), (1,2,8,1,5), (0,1,8,3,4), (3,0,8,1,6), (1,0,8,3,6), (0,5,7,0,2), (0,3,7,2,5), (1,2,7,2,5), (2,1,7,2,6), (0,1,7,4,2), (3,0,7,2,2)]) (SpTree.node (SpTree.leaf [(1,0,7,4,5), (0,5,6,1,4), (1,4,6,1,3), (2,3,6,1,5), (0,3,6,3,3), (1,2,6,3,3), (2,1,6,3,4), (0,1,6,5,4), (3,0,6,3,2), (1,0,6,5,6), (0,7,5,0,4), (1,6,5,0,2), (2,5,5,0,3), (0,5,5,2,4), (1,4,5,2,6), (1,2,5,4,2)]) (SpTree.leaf [(2,1,5,4,6), (0,1,5,6,1), (1,0,5,6,4), (2,5,4,1,4), (0,5,4,3,5), (3,4,4,1,6), (2,3,4,3,3), (1,2,4,5,1), (2,1,4,5,6), (0,1,4,7,1), (3,0,4,5,6), (1,0,4,7,1), (1,8,3,0,5), (2,7,3,0,5), (0,7,3,2,5), (0,5,3,4,5)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,4,3,2,2), (1,4,3,4,4), (2,3,3,4,4), (0,3,3,6,6), (3,2,3,4,4), (1,2,3,6,6), (0,1,3,8,3), (3,0,3,6,6), (1,0,3,8,2), (0,9,2,1,6), (2,7,2,1,4), (0,7,2,3,4), (3,6,2,1,6), (1,6,2,3,4), (2,5,2,3,4), (0,5,2,5,5)]) (SpTree.leaf [(3,4,2,3,4), (1,4,2,5,3), (2,3,2,5,2), (0,3,2,7,5), (3,2,2,5,2), (1,2,2,7,2), (2,1,2,7,3), (0,1,2,9,4), (3,0,2,7,5), (1,0,2,9,5), (2,7,1,2,2), (0,7,1,4,4), (1,6,1,4,4), (0,5,1,6,3), (3,4,1,4,6), (1,4,1,6,1)])) (SpTree.node (SpTree.leaf [(2,3,1,6,1), (1,2,1,8,3), (4,1,1,6,3), (2,1,1,8,1), (0,1,1,10,5), (3,0,1,8,6), (1,0,1,10,2), (0,9,0,3,5), (1,8,0,3,1), (2,7,0,3,6), (0,7,0,5,1), (1,6,0,5,4), (2,5,0,5,3), (0,5,0,7,5), (3,4,0,5,3), (1,4,0,7,5)]) (SpTree.leaf [(2,3,0,7,2), (3,2,0,7,4), (1,2,0,9,5), (4,1,0,7,2), (2,1,0,9,1), (0,1,0,11,2), (3,0,0,9,4), (1,0,0,11,1)])))
private def lift_H0_2_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(1,0,11,0,2), (0,1,10,1,6), (1,0,10,1,5), (0,3,9,0,2), (1,2,9,0,3), (0,1,9,2,1), (1,0,9,2,5), (0,3,8,1,6), (1,2,8,1,5), (2,1,8,1,5), (0,1,8,3,5), (3,0,8,1,3), (1,0,8,3,5), (0,5,7,0,1), (1,4,7,0,2), (0,3,7,2,4)]) (SpTree.leaf [(3,2,7,0,1), (1,2,7,2,4), (4,1,7,0,2), (0,1,7,4,3), (3,0,7,2,1), (1,0,7,4,2), (0,5,6,1,5), (1,4,6,1,6), (2,3,6,1,5), (0,3,6,3,4), (3,2,6,1,6), (4,1,6,1,1), (2,1,6,3,2), (0,1,6,5,6), (1,0,6,5,3), (0,7,5,0,4)])) (SpTree.node (SpTree.leaf [(1,6,5,0,5), (2,5,5,0,4), (0,5,5,2,3), (3,4,5,0,6), (1,4,5,2,3), (4,3,5,0,2), (2,3,5,2,6), (0,3,5,4,3), (3,2,5,2,3), (1,2,5,4,1), (4,1,5,2,3), (2,1,5,4,4), (0,1,5,6,2), (3,0,5,4,3), (1,0,5,6,4), (0,7,4,1,1)]) (SpTree.node (SpTree.leaf [(1,6,4,1,4), (0,5,4,3,6), (3,4,4,1,5), (1,4,4,3,2), (4,3,4,1,4), (2,3,4,3,3), (0,3,4,5,6), (5,2,4,1,3), (3,2,4,3,6), (1,2,4,5,4), (4,1,4,3,4), (2,1,4,5,2), (5,0,4,3,2), (3,0,4,5,5), (1,0,4,7,1), (0,9,3,0,3)]) (SpTree.leaf [(1,8,3,0,2), (2,7,3,0,3), (0,7,3,2,3), (3,6,3,0,2), (1,6,3,2,5), (4,5,3,0,3), (2,5,3,2,2), (0,5,3,4,4), (3,4,3,2,2), (1,4,3,4,4), (4,3,3,2,3), (0,3,3,6,2), (5,2,3,2,3), (3,2,3,4,1), (1,2,3,6,6), (4,1,3,4,3)])))) (SpTree.node (SpTree.node (SpTree.leaf [(2,1,3,6,5), (0,1,3,8,5), (5,0,3,4,2), (0,9,2,1,5), (1,8,2,1,6), (2,7,2,1,3), (0,7,2,3,3), (3,6,2,1,4), (1,6,2,3,3), (4,5,2,1,4), (2,5,2,3,3), (0,5,2,5,1), (5,4,2,1,5), (3,4,2,3,2), (4,3,2,3,1), (2,3,2,5,5)]) (SpTree.leaf [(0,3,2,7,6), (3,2,2,5,3), (1,2,2,7,4), (4,1,2,5,5), (2,1,2,7,1), (0,1,2,9,6), (5,0,2,5,3), (3,0,2,7,3), (1,0,2,9,5), (0,9,1,2,3), (1,8,1,2,2), (2,7,1,2,2), (0,7,1,4,2), (3,6,1,2,4), (1,6,1,4,5), (4,5,1,2,4)])) (SpTree.node (SpTree.leaf [(2,5,1,4,6), (0,5,1,6,2), (3,4,1,4,4), (1,4,1,6,6), (4,3,1,4,4), (0,3,1,8,2), (5,2,1,4,5), (3,2,1,6,3), (1,2,1,8,5), (4,1,1,6,6), (2,1,1,8,6), (3,0,1,8,6), (1,0,1,10,4), (0,9,0,3,2), (1,8,0,3,6), (2,7,0,3,5)]) (SpTree.node (SpTree.leaf [(0,7,0,5,4), (3,6,0,3,5), (1,6,0,5,3), (4,5,0,3,5), (2,5,0,5,3), (0,5,0,7,1), (3,4,0,5,4), (1,4,0,7,2), (4,3,0,5,6), (2,3,0,7,3), (0,3,0,9,2), (5,2,0,5,2), (3,2,0,7,3), (1,2,0,9,6), (4,1,0,7,2), (0,1,0,11,1)]) (SpTree.leaf [(3,0,0,9,2), (1,0,0,11,5)]))))
private def lift_H0_2_2 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,2), (0,0,11,1,2), (0,2,10,0,2), (1,1,10,0,5), (0,0,10,2,3), (1,1,9,1,3), (2,0,9,1,2), (0,0,9,3,1), (0,4,8,0,4), (1,3,8,0,2), (2,2,8,0,5), (3,1,8,0,4), (1,1,8,2,3), (4,0,8,0,3), (0,0,8,4,4), (0,4,7,1,2)]) (SpTree.leaf [(1,3,7,1,1), (2,2,7,1,5), (0,2,7,3,5), (3,1,7,1,4), (1,1,7,3,3), (4,0,7,1,4), (2,0,7,3,4), (0,0,7,5,6), (0,6,6,0,5), (2,4,6,0,5), (0,4,6,2,3), (3,3,6,0,5), (1,3,6,2,1), (2,2,6,2,2), (0,2,6,4,1), (3,1,6,2,4)])) (SpTree.node (SpTree.leaf [(1,1,6,4,5), (4,0,6,2,6), (2,0,6,4,3), (0,0,6,6,2), (0,6,5,1,5), (1,5,5,1,4), (2,4,5,1,5), (0,4,5,3,6), (1,3,5,3,6), (4,2,5,1,4), (2,2,5,3,6), (1,1,5,5,4), (4,0,5,3,2), (2,0,5,5,1), (0,0,5,7,3), (0,8,4,0,3)]) (SpTree.leaf [(1,7,4,0,2), (2,6,4,0,2), (0,6,4,2,6), (2,4,4,2,4), (0,4,4,4,1), (1,3,4,4,4), (4,2,4,2,5), (2,2,4,4,1), (0,2,4,6,1), (3,1,4,4,4), (1,1,4,6,6), (4,0,4,4,4), (2,0,4,6,4), (0,0,4,8,6), (0,8,3,1,4), (1,7,3,1,3)]))) (SpTree.node (SpTree.node (SpTree.leaf [(2,6,3,1,3), (3,5,3,1,3), (1,5,3,3,6), (0,4,3,5,1), (3,3,3,3,1), (1,3,3,5,2), (4,2,3,3,1), (2,2,3,5,1), (3,1,3,5,5), (1,1,3,7,6), (4,0,3,5,1), (2,0,3,7,3), (0,0,3,9,4), (0,10,2,0,2), (1,9,2,0,5), (0,8,2,2,2)]) (SpTree.leaf [(1,7,2,2,2), (0,6,2,4,3), (3,5,2,2,6), (1,5,2,4,5), (2,4,2,4,3), (0,4,2,6,4), (3,3,2,4,4), (1,3,2,6,3), (4,2,2,4,6), (2,2,2,6,4), (3,1,2,6,5), (1,1,2,8,2), (2,0,2,8,5), (0,0,2,10,2), (0,10,1,1,6), (1,9,1,1,4)])) (SpTree.node (SpTree.leaf [(2,8,1,1,6), (0,8,1,3,3), (1,7,1,3,2), (2,6,1,3,4), (0,6,1,5,4), (1,5,1,5,4), (2,4,1,5,6), (0,4,1,7,6), (3,3,1,5,4), (1,3,1,7,3), (4,2,1,5,3), (0,2,1,9,3), (3,1,1,7,2), (1,1,1,9,6), (4,0,1,7,5), (2,0,1,9,6)]) (SpTree.node (SpTree.leaf [(0,0,1,11,5), (0,10,0,2,2), (1,9,0,2,1), (2,8,0,2,2), (1,7,0,4,3), (2,6,0,4,4), (0,6,0,6,6), (1,5,0,6,1), (4,4,0,4,3), (2,4,0,6,2), (0,4,0,8,6), (3,3,0,6,2), (1,3,0,8,6), (4,2,0,6,4), (2,2,0,8,5), (0,2,0,10,4)]) (SpTree.leaf [(3,1,0,8,6), (4,0,0,8,6), (2,0,0,10,1)]))))
private def lift_H0_2_3 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,1), (0,0,11,1,5), (0,2,10,0,2), (1,1,10,0,2), (2,0,10,0,2), (0,0,10,2,1), (1,1,9,1,4), (2,0,9,1,6), (0,0,9,3,3), (0,4,8,0,3), (2,2,8,0,4), (0,2,8,2,2), (3,1,8,0,1), (1,1,8,2,5), (4,0,8,0,5), (2,0,8,2,3)]) (SpTree.leaf [(0,4,7,1,2), (1,3,7,1,6), (2,2,7,1,1), (0,2,7,3,4), (3,1,7,1,2), (1,1,7,3,3), (4,0,7,1,5), (2,0,7,3,5), (0,6,6,0,4), (1,5,6,0,6), (0,4,6,2,1), (1,3,6,2,4), (2,2,6,2,3), (0,2,6,4,5), (3,1,6,2,1), (4,0,6,2,5)])) (SpTree.node (SpTree.leaf [(2,0,6,4,1), (0,0,6,6,5), (0,6,5,1,3), (1,5,5,1,6), (2,4,5,1,3), (0,4,5,3,3), (3,3,5,1,3), (4,2,5,1,4), (0,2,5,5,3), (3,1,5,3,3), (4,0,5,3,1), (2,0,5,5,4), (0,0,5,7,2), (0,8,4,0,6), (1,5,4,2,1), (2,4,4,2,2)]) (SpTree.leaf [(0,4,4,4,1), (3,3,4,2,6), (1,3,4,4,3), (4,2,4,2,4), (0,2,4,6,1), (3,1,4,4,1), (1,1,4,6,4), (4,0,4,4,6), (2,0,4,6,3), (0,0,4,8,2), (0,8,3,1,4), (1,7,3,1,4), (2,6,3,1,1), (0,6,3,3,3), (3,5,3,1,4), (0,4,3,5,3)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,3,3,3,2), (1,3,3,5,5), (4,2,3,3,3), (2,2,3,5,1), (0,2,3,7,5), (3,1,3,5,6), (1,1,3,7,1), (4,0,3,5,3), (2,0,3,7,2), (0,0,3,9,1), (0,10,2,0,2), (0,8,2,2,1), (1,7,2,2,4), (2,6,2,2,4), (0,6,2,4,5), (3,5,2,2,1)]) (SpTree.leaf [(1,5,2,4,5), (2,4,2,4,4), (0,4,2,6,4), (1,3,2,6,5), (4,2,2,4,2), (2,2,2,6,5), (0,2,2,8,2), (3,1,2,6,1), (1,1,2,8,3), (2,0,2,8,2), (0,0,2,10,1), (0,10,1,1,5), (1,9,1,1,3), (0,8,1,3,6), (1,7,1,3,4), (0,6,1,5,2)])) (SpTree.node (SpTree.leaf [(3,5,1,3,2), (1,5,1,5,5), (2,4,1,5,4), (0,4,1,7,6), (3,3,1,5,3), (1,3,1,7,4), (2,2,1,7,1), (0,2,1,9,1), (3,1,1,7,1), (1,1,1,9,5), (4,0,1,7,6), (2,0,1,9,1), (0,0,1,11,6), (0,10,0,2,2), (1,9,0,2,6), (2,8,0,2,4)]) (SpTree.leaf [(0,8,0,4,2), (1,7,0,4,1), (2,6,0,4,6), (3,5,0,4,2), (1,5,0,6,6), (2,4,0,6,6), (0,4,0,8,5), (3,3,0,6,1), (1,3,0,8,1), (2,2,0,8,3), (0,2,0,10,2), (5,1,0,6,1), (3,1,0,8,3), (1,1,0,10,5), (2,0,0,10,3)])))
def lifts_H0_2 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_H0_2_0 | 1 => lift_H0_2_1 | 2 => lift_H0_2_2 | 3 => lift_H0_2_3 | _ => SpTree.leaf []
def q_H0_2 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,17,0,2), (0,0,16,1,5), (0,2,15,0,5), (1,1,15,0,10), (2,0,15,0,3), (0,0,15,2,9), (0,2,14,1,13), (1,1,14,1,20), (2,0,14,1,12), (0,0,14,3,5), (0,4,13,0,13), (1,3,13,0,15), (2,2,13,0,19), (0,2,13,2,20), (3,1,13,0,14), (1,1,13,2,37)]) (SpTree.node (SpTree.leaf [(4,0,13,0,8), (2,0,13,2,21), (0,0,13,4,11), (0,4,12,1,24), (1,3,12,1,35), (2,2,12,1,52), (0,2,12,3,30), (3,1,12,1,41), (1,1,12,3,46), (4,0,12,1,29), (2,0,12,3,30), (0,0,12,5,14), (0,6,11,0,15), (1,5,11,0,22), (2,4,11,0,28), (0,4,11,2,33)]) (SpTree.leaf [(3,3,11,0,31), (1,3,11,2,59), (4,2,11,0,26), (2,2,11,2,74), (0,2,11,4,32), (5,1,11,0,13), (3,1,11,2,63), (1,1,11,4,57), (6,0,11,0,5), (4,0,11,2,37), (2,0,11,4,40), (0,0,11,6,16), (0,6,10,1,30), (1,5,10,1,63), (2,4,10,1,72), (0,4,10,3,41)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,3,10,1,72), (1,3,10,3,75), (4,2,10,1,69), (2,2,10,3,105), (0,2,10,5,39), (5,1,10,1,43), (3,1,10,3,76), (1,1,10,5,60), (6,0,10,1,19), (4,0,10,3,45), (2,0,10,5,46), (0,0,10,7,18), (0,8,9,0,22), (1,7,9,0,24), (2,6,9,0,36), (0,6,9,2,41)]) (SpTree.leaf [(3,5,9,0,33), (1,5,9,2,77), (4,4,9,0,31), (2,4,9,2,110), (0,4,9,4,47), (5,3,9,0,18), (3,3,9,2,98), (1,3,9,4,80), (6,2,9,0,14), (4,2,9,2,98), (2,2,9,4,101), (0,2,9,6,32), (7,1,9,0,9), (5,1,9,2,53), (3,1,9,4,92), (1,1,9,6,69)])) (SpTree.node (SpTree.leaf [(8,0,9,0,5), (6,0,9,2,29), (4,0,9,4,52), (2,0,9,6,50), (0,0,9,8,15), (0,8,8,1,41), (1,7,8,1,66), (2,6,8,1,89), (0,6,8,3,53), (3,5,8,1,93), (1,5,8,3,103), (4,4,8,1,92), (2,4,8,3,130), (0,4,8,5,57), (5,3,8,1,52), (3,3,8,3,118)]) (SpTree.leaf [(1,3,8,5,86), (6,2,8,1,40), (4,2,8,3,111), (2,2,8,5,114), (0,2,8,7,35), (7,1,8,1,18), (5,1,8,3,61), (3,1,8,5,91), (1,1,8,7,70), (8,0,8,1,14), (6,0,8,3,30), (4,0,8,5,55), (2,0,8,7,47), (0,0,8,9,15), (0,10,7,0,20), (1,9,7,0,31)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(2,8,7,0,38), (0,8,7,2,47), (3,7,7,0,36), (1,7,7,2,96), (4,6,7,0,32), (2,6,7,2,108), (0,6,7,4,65), (5,5,7,0,27), (3,5,7,2,122), (1,5,7,4,101), (6,4,7,0,12), (4,4,7,2,107), (2,4,7,4,117), (0,4,7,6,53), (7,3,7,0,2), (5,3,7,2,73)]) (SpTree.leaf [(3,3,7,4,120), (1,3,7,6,92), (6,2,7,2,50), (4,2,7,4,114), (2,2,7,6,115), (0,2,7,8,45), (7,1,7,2,26), (5,1,7,4,60), (3,1,7,6,102), (1,1,7,8,56), (8,0,7,2,12), (6,0,7,4,32), (4,0,7,6,64), (2,0,7,8,50), (0,0,7,10,17), (0,10,6,1,45)])) (SpTree.node (SpTree.leaf [(1,9,6,1,69), (2,8,6,1,88), (0,8,6,3,52), (3,7,6,1,98), (1,7,6,3,95), (4,6,6,1,90), (2,6,6,3,119), (0,6,6,5,63), (5,5,6,1,59), (3,5,6,3,131), (1,5,6,5,109), (6,4,6,1,34), (4,4,6,3,121), (2,4,6,5,125), (0,4,6,7,52), (7,3,6,1,22)]) (SpTree.leaf [(5,3,6,3,75), (3,3,6,5,125), (1,3,6,7,77), (8,2,6,1,6), (6,2,6,3,46), (4,2,6,5,110), (2,2,6,7,106), (0,2,6,9,36), (7,1,6,3,25), (5,1,6,5,69), (3,1,6,7,94), (1,1,6,9,56), (8,0,6,3,12), (6,0,6,5,35), (4,0,6,7,57), (2,0,6,9,46)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,0,6,11,20), (0,12,5,0,13), (1,11,5,0,24), (2,10,5,0,35), (0,10,5,2,48), (3,9,5,0,39), (1,9,5,2,78), (4,8,5,0,27), (2,8,5,2,99), (0,8,5,4,57), (5,7,5,0,17), (3,7,5,2,102), (1,7,5,4,98), (6,6,5,0,8), (4,6,5,2,100), (2,6,5,4,125)]) (SpTree.leaf [(0,6,5,6,58), (7,5,5,0,5), (5,5,5,2,74), (3,5,5,4,134), (1,5,5,6,113), (6,4,5,2,52), (4,4,5,4,118), (2,4,5,6,137), (0,4,5,8,59), (7,3,5,2,28), (5,3,5,4,80), (3,3,5,6,132), (1,3,5,8,84), (8,2,5,2,13), (6,2,5,4,58), (4,2,5,6,131)])) (SpTree.node (SpTree.leaf [(2,2,5,8,101), (0,2,5,10,33), (7,1,5,4,23), (5,1,5,6,74), (3,1,5,8,99), (1,1,5,10,55), (8,0,5,4,10), (6,0,5,6,26), (4,0,5,8,58), (2,0,5,10,38), (0,0,5,12,16), (0,12,4,1,26), (1,11,4,1,41), (2,10,4,1,66), (0,10,4,3,52), (3,9,4,1,74)]) (SpTree.leaf [(1,9,4,3,94), (4,8,4,1,66), (2,8,4,3,111), (0,8,4,5,61), (5,7,4,1,43), (3,7,4,3,116), (1,7,4,5,104), (6,6,4,1,26), (4,6,4,3,104), (2,6,4,5,124), (0,6,4,7,52), (7,5,4,1,18), (5,5,4,3,60), (3,5,4,5,138), (1,5,4,7,110), (8,4,4,1,9)]))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(6,4,4,3,42), (4,4,4,5,121), (2,4,4,7,119), (0,4,4,9,55), (7,3,4,3,25), (5,3,4,5,88), (3,3,4,7,130), (1,3,4,9,92), (8,2,4,3,12), (6,2,4,5,57), (4,2,4,7,123), (2,2,4,9,101), (0,2,4,11,37), (7,1,4,5,35), (5,1,4,7,67), (3,1,4,9,108)]) (SpTree.node (SpTree.leaf [(1,1,4,11,67), (8,0,4,5,18), (6,0,4,7,33), (4,0,4,9,62), (2,0,4,11,42), (0,0,4,13,12), (0,14,3,0,5), (1,13,3,0,8), (2,12,3,0,14), (0,12,3,2,25), (3,11,3,0,17), (1,11,3,2,57), (4,10,3,0,12), (2,10,3,2,72), (0,10,3,4,42), (5,9,3,0,4)]) (SpTree.leaf [(3,9,3,2,82), (1,9,3,4,92), (6,8,3,0,6), (4,8,3,2,62), (2,8,3,4,114), (0,8,3,6,49), (7,7,3,0,4), (5,7,3,2,56), (3,7,3,4,124), (1,7,3,6,107), (6,6,3,2,42), (4,6,3,4,109), (2,6,3,6,132), (0,6,3,8,54), (7,5,3,2,19), (5,5,3,4,76)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,5,3,6,139), (1,5,3,8,103), (8,4,3,2,4), (6,4,3,4,46), (4,4,3,6,119), (2,4,3,8,121), (0,4,3,10,44), (7,3,3,4,26), (5,3,3,6,86), (3,3,3,8,115), (1,3,3,10,86), (8,2,3,4,13), (6,2,3,6,61), (4,2,3,8,125), (2,2,3,10,104), (0,2,3,12,29)]) (SpTree.leaf [(7,1,3,6,24), (5,1,3,8,85), (3,1,3,10,89), (1,1,3,12,49), (8,0,3,6,9), (6,0,3,8,32), (4,0,3,10,52), (2,0,3,12,33), (0,0,3,14,6), (0,14,2,1,15), (1,13,2,1,25), (2,12,2,1,27), (0,12,2,3,27), (3,11,2,1,31), (1,11,2,3,54), (4,10,2,1,33)])) (SpTree.node (SpTree.leaf [(2,10,2,3,76), (0,10,2,5,41), (5,9,2,1,26), (3,9,2,3,85), (1,9,2,5,77), (6,8,2,1,7), (4,8,2,3,73), (2,8,2,5,103), (0,8,2,7,47), (7,7,2,1,7), (5,7,2,3,51), (3,7,2,5,120), (1,7,2,7,97), (8,6,2,1,5), (6,6,2,3,29), (4,6,2,5,125)]) (SpTree.leaf [(2,6,2,7,119), (0,6,2,9,43), (7,5,2,3,21), (5,5,2,5,89), (3,5,2,7,128), (1,5,2,9,97), (8,4,2,3,5), (6,4,2,5,54), (4,4,2,7,117), (2,4,2,9,118), (0,4,2,11,36), (7,3,2,5,30), (5,3,2,7,85), (3,3,2,9,107), (1,3,2,11,66), (8,2,2,5,12)])))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(6,2,2,7,53), (4,2,2,9,114), (2,2,2,11,80), (0,2,2,13,19), (7,1,2,7,24), (5,1,2,9,65), (3,1,2,11,75), (1,1,2,13,33), (8,0,2,7,10), (6,0,2,9,25), (4,0,2,11,51), (2,0,2,13,28), (0,0,2,15,10), (0,14,1,2,13), (1,13,1,2,17), (2,12,1,2,26)]) (SpTree.leaf [(0,12,1,4,17), (3,11,1,2,27), (1,11,1,4,39), (4,10,1,2,31), (2,10,1,4,66), (0,10,1,6,30), (5,9,1,2,22), (3,9,1,4,69), (1,9,1,6,56), (6,8,1,2,12), (4,8,1,4,65), (2,8,1,6,88), (0,8,1,8,36), (7,7,1,2,2), (5,7,1,4,45), (3,7,1,6,79)])) (SpTree.node (SpTree.leaf [(1,7,1,8,61), (6,6,1,4,34), (4,6,1,6,77), (2,6,1,8,87), (0,6,1,10,30), (7,5,1,4,13), (5,5,1,6,68), (3,5,1,8,95), (1,5,1,10,65), (8,4,1,4,5), (6,4,1,6,46), (4,4,1,8,105), (2,4,1,10,84), (0,4,1,12,31), (7,3,1,6,21), (5,3,1,8,58)]) (SpTree.leaf [(3,3,1,10,70), (1,3,1,12,39), (8,2,1,6,6), (6,2,1,8,41), (4,2,1,10,65), (2,2,1,12,46), (0,2,1,14,10), (9,1,1,6,3), (7,1,1,8,22), (5,1,1,10,52), (3,1,1,12,44), (1,1,1,14,25), (8,0,1,8,12), (6,0,1,10,27), (4,0,1,12,38), (2,0,1,14,21)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,0,1,16,8), (0,14,0,3,5), (1,13,0,3,15), (2,12,0,3,18), (0,12,0,5,5), (3,11,0,3,24), (1,11,0,5,15), (4,10,0,3,24), (2,10,0,5,28), (0,10,0,7,10), (5,9,0,3,20), (3,9,0,5,33), (1,9,0,7,25), (6,8,0,3,9), (4,8,0,5,36), (2,8,0,7,33)]) (SpTree.leaf [(0,8,0,9,13), (7,7,0,3,5), (5,7,0,5,28), (3,7,0,7,36), (1,7,0,9,25), (6,6,0,5,24), (4,6,0,7,44), (2,6,0,9,45), (0,6,0,11,11), (7,5,0,5,9), (5,5,0,7,32), (3,5,0,9,43), (1,5,0,11,27), (8,4,0,5,5), (6,4,0,7,22), (4,4,0,9,47)])) (SpTree.node (SpTree.leaf [(2,4,0,11,39), (0,4,0,13,9), (7,3,0,7,10), (5,3,0,9,29), (3,3,0,11,31), (1,3,0,13,9), (8,2,0,7,8), (6,2,0,9,24), (4,2,0,11,35), (2,2,0,13,16), (0,2,0,15,4), (9,1,0,7,2), (7,1,0,9,12), (5,1,0,11,23), (3,1,0,13,15), (1,1,0,15,6)]) (SpTree.leaf [(8,0,0,9,8), (6,0,0,11,9), (4,0,0,13,12), (2,0,0,15,4)])))))
private def lift_H0_3_0 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,1,11,0,1), (1,0,11,0,3), (0,3,9,0,5), (1,2,9,0,2), (2,1,9,0,2), (3,0,9,0,6), (1,0,9,2,2), (0,3,8,1,2), (1,2,8,1,3), (2,1,8,1,6), (3,0,8,1,4), (1,0,8,3,3), (0,5,7,0,1), (0,3,7,2,3), (1,2,7,2,4), (0,1,7,4,4)]) (SpTree.node (SpTree.leaf [(3,0,7,2,2), (1,0,7,4,1), (0,5,6,1,3), (1,4,6,1,4), (2,3,6,1,4), (0,3,6,3,3), (2,1,6,3,4), (0,1,6,5,1), (3,0,6,3,4), (1,0,6,5,4), (0,7,5,0,2), (1,6,5,0,1), (2,5,5,0,5), (0,5,5,2,3), (2,3,5,2,4), (2,1,5,4,4)]) (SpTree.leaf [(0,1,5,6,1), (1,0,5,6,1), (0,7,4,1,3), (1,6,4,1,1), (0,5,4,3,1), (1,4,4,3,5), (2,3,4,3,4), (0,3,4,5,4), (2,1,4,5,3), (0,1,4,7,1), (3,0,4,5,4), (1,8,3,0,6), (2,7,3,0,6), (0,7,3,2,5), (1,6,3,2,5), (2,5,3,2,2)]))) (SpTree.node (SpTree.leaf [(0,5,3,4,2), (1,4,3,4,2), (2,3,3,4,5), (1,2,3,6,6), (2,1,3,6,6), (3,0,3,6,4), (1,0,3,8,2), (0,9,2,1,4), (1,8,2,1,3), (2,7,2,1,4), (0,7,2,3,5), (1,6,2,3,6), (2,5,2,3,5), (0,5,2,5,3), (2,3,2,5,5), (0,3,2,7,1)]) (SpTree.node (SpTree.leaf [(1,2,2,7,2), (3,0,2,7,5), (1,0,2,9,3), (0,7,1,4,4), (1,6,1,4,1), (2,5,1,4,6), (2,3,1,6,5), (0,3,1,8,2), (1,2,1,8,4), (2,1,1,8,1), (0,1,1,10,3), (1,0,1,10,4), (0,7,0,5,6), (1,6,0,5,2), (2,5,0,5,1), (0,5,0,7,1)]) (SpTree.leaf [(1,4,0,7,4), (2,3,0,7,2), (0,3,0,9,5), (3,2,0,7,6), (1,2,0,9,3), (2,1,0,9,5), (0,1,0,11,2), (3,0,0,9,1), (1,0,0,11,5)])))
private def lift_H0_3_1 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,1,11,0,2), (1,0,11,0,1), (0,1,10,1,5), (0,3,9,0,1), (1,2,9,0,2), (2,1,9,0,5), (0,1,9,2,6), (3,0,9,0,4), (1,0,9,2,4), (0,3,8,1,2), (1,2,8,1,2), (1,0,8,3,2), (0,5,7,0,4), (1,4,7,0,1), (0,3,7,2,4), (3,2,7,0,4)]) (SpTree.leaf [(1,2,7,2,2), (4,1,7,0,1), (2,1,7,2,6), (0,1,7,4,3), (1,0,7,4,6), (0,5,6,1,5), (1,4,6,1,1), (2,3,6,1,3), (0,3,6,3,4), (3,2,6,1,3), (4,1,6,1,4), (2,1,6,3,4), (0,1,6,5,3), (3,0,6,3,1), (1,0,6,5,6), (0,7,5,0,2)])) (SpTree.node (SpTree.leaf [(1,6,5,0,6), (2,5,5,0,2), (0,5,5,2,4), (3,4,5,0,3), (1,4,5,2,4), (4,3,5,0,1), (2,3,5,2,3), (3,2,5,2,4), (1,2,5,4,5), (4,1,5,2,1), (2,1,5,4,2), (0,1,5,6,3), (3,0,5,4,5), (1,0,5,6,2), (0,7,4,1,5), (1,6,4,1,4)]) (SpTree.leaf [(2,5,4,1,5), (1,4,4,3,2), (2,3,4,3,1), (0,3,4,5,1), (3,2,4,3,2), (1,2,4,5,4), (4,1,4,3,1), (2,1,4,5,2), (0,1,4,7,5), (3,0,4,5,4), (1,0,4,7,1), (0,9,3,0,5), (1,8,3,0,1), (2,7,3,0,5), (0,7,3,2,5), (3,6,3,0,1)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,6,3,2,1), (4,5,3,0,5), (0,5,3,4,3), (3,4,3,2,4), (1,4,3,4,2), (2,3,3,4,4), (0,3,3,6,1), (3,2,3,4,1), (4,1,3,4,6), (2,1,3,6,6), (0,1,3,8,1), (3,0,3,6,4), (1,0,3,8,2), (1,8,2,1,1), (2,7,2,1,4), (0,7,2,3,1)]) (SpTree.leaf [(3,6,2,1,1), (4,5,2,1,1), (2,5,2,3,4), (0,5,2,5,4), (3,4,2,3,6), (1,4,2,5,6), (2,3,2,5,1), (0,3,2,7,2), (1,2,2,7,5), (4,1,2,5,1), (2,1,2,7,5), (3,0,2,7,4), (1,0,2,9,5), (0,7,1,4,3), (1,6,1,4,3), (2,5,1,4,1)])) (SpTree.node (SpTree.leaf [(4,3,1,4,5), (2,3,1,6,4), (0,3,1,8,6), (3,2,1,6,3), (1,2,1,8,1), (2,1,1,8,5), (0,1,1,10,4), (3,0,1,8,3), (1,0,1,10,5), (0,7,0,5,5), (1,6,0,5,4), (2,5,0,5,5), (0,5,0,7,1), (1,4,0,7,2), (4,3,0,5,2), (2,3,0,7,2)]) (SpTree.leaf [(0,3,0,9,6), (3,2,0,7,6), (1,2,0,9,1), (4,1,0,7,5), (2,1,0,9,4), (0,1,0,11,2), (3,0,0,9,2), (1,0,0,11,1)])))
private def lift_H0_3_2 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,6), (0,0,11,1,5), (0,2,10,0,5), (1,1,10,0,1), (2,0,10,0,3), (0,0,10,2,3), (0,2,9,1,4), (1,1,9,1,6), (2,0,9,1,5), (0,4,8,0,4), (1,3,8,0,3), (2,2,8,0,2), (0,2,8,2,6), (3,1,8,0,5), (1,1,8,2,2), (2,0,8,2,5)]) (SpTree.node (SpTree.leaf [(0,0,8,4,5), (0,4,7,1,1), (1,3,7,1,6), (2,2,7,1,4), (3,1,7,1,5), (1,1,7,3,5), (0,6,6,0,6), (2,4,6,0,6), (0,4,6,2,4), (3,3,6,0,6), (1,3,6,2,1), (2,2,6,2,4), (0,2,6,4,2), (3,1,6,2,6), (1,1,6,4,4), (2,0,6,4,2)]) (SpTree.leaf [(0,0,6,6,6), (1,5,5,1,1), (2,4,5,1,6), (0,4,5,3,3), (3,3,5,1,3), (1,3,5,3,4), (2,2,5,3,5), (0,2,5,5,5), (3,1,5,3,2), (1,1,5,5,2), (2,0,5,5,5), (0,0,5,7,1), (0,8,4,0,5), (1,7,4,0,1), (2,6,4,0,1), (0,6,4,2,1)]))) (SpTree.node (SpTree.node (SpTree.leaf [(1,5,4,2,5), (2,4,4,2,2), (0,4,4,4,4), (1,3,4,4,4), (2,2,4,4,6), (3,1,4,4,2), (1,1,4,6,2), (2,0,4,6,4), (0,0,4,8,2), (0,8,3,1,2), (2,6,3,1,5), (0,6,3,3,6), (2,4,3,3,2), (0,4,3,5,1), (3,3,3,3,5), (1,3,3,5,3)]) (SpTree.leaf [(2,2,3,5,1), (0,2,3,7,6), (3,1,3,5,4), (1,1,3,7,4), (0,0,3,9,5), (0,10,2,0,1), (1,9,2,0,6), (0,8,2,2,5), (1,7,2,2,1), (2,6,2,2,1), (0,6,2,4,2), (1,5,2,4,4), (2,4,2,4,4), (3,3,2,4,4), (1,3,2,6,2), (2,2,2,6,2)])) (SpTree.node (SpTree.leaf [(0,2,2,8,4), (3,1,2,6,1), (1,1,2,8,6), (2,0,2,8,2), (0,0,2,10,1), (0,8,1,3,4), (2,6,1,3,2), (0,6,1,5,2), (1,5,1,5,1), (0,4,1,7,3), (3,3,1,5,3), (1,3,1,7,3), (2,2,1,7,6), (0,2,1,9,1), (3,1,1,7,4), (1,1,1,9,2)]) (SpTree.leaf [(0,0,1,11,3), (0,8,0,4,4), (1,7,0,4,1), (2,6,0,4,6), (1,5,0,6,1), (2,4,0,6,1), (0,4,0,8,2), (3,3,0,6,1), (1,3,0,8,4), (4,2,0,6,2), (2,2,0,8,5), (3,1,0,8,3), (1,1,0,10,6), (4,0,0,8,5), (2,0,0,10,5), (0,0,0,12,3)])))
private def lift_H0_3_3 : SpTree := SpTree.node (SpTree.node (SpTree.leaf [(0,0,12,0,2), (0,0,11,1,5), (0,2,10,0,4), (1,1,10,0,5), (2,0,10,0,6), (0,0,10,2,5), (0,2,9,1,6), (1,1,9,1,3), (2,0,9,1,3), (0,0,9,3,1), (0,4,8,0,4), (1,3,8,0,4), (2,2,8,0,1), (0,2,8,2,1), (3,1,8,0,1), (1,1,8,2,5)]) (SpTree.node (SpTree.leaf [(4,0,8,0,2), (2,0,8,2,3), (0,0,8,4,2), (0,4,7,1,1), (1,3,7,1,6), (2,2,7,1,6), (3,1,7,1,5), (1,1,7,3,1), (2,0,7,3,1), (0,0,7,5,6), (0,6,6,0,2), (1,5,6,0,3), (0,4,6,2,4), (1,3,6,2,2), (2,2,6,2,2), (3,1,6,2,3)]) (SpTree.leaf [(1,1,6,4,5), (4,0,6,2,3), (0,0,6,6,2), (0,6,5,1,6), (2,4,5,1,1), (0,4,5,3,3), (1,3,5,3,4), (2,2,5,3,3), (0,2,5,5,2), (1,1,5,5,2), (4,0,5,3,4), (0,0,5,7,1), (0,8,4,0,3), (0,6,4,2,5), (1,5,4,2,2), (2,4,4,2,4)]))) (SpTree.node (SpTree.node (SpTree.leaf [(0,4,4,4,6), (1,3,4,4,2), (2,2,4,4,5), (0,2,4,6,6), (3,1,4,4,6), (1,1,4,6,5), (4,0,4,4,2), (0,0,4,8,4), (0,8,3,1,3), (1,7,3,1,4), (1,5,3,3,6), (0,4,3,5,5), (1,3,3,5,3), (0,2,3,7,2), (3,1,3,5,6), (1,1,3,7,4)]) (SpTree.leaf [(2,0,3,7,3), (0,0,3,9,3), (0,10,2,0,1), (0,8,2,2,6), (1,7,2,2,2), (0,6,2,4,4), (1,5,2,4,6), (2,4,2,4,1), (1,3,2,6,2), (3,1,2,6,5), (1,1,2,8,3), (4,0,2,6,6), (0,8,1,3,5), (1,7,1,3,1), (0,6,1,5,6), (2,4,1,5,1)])) (SpTree.node (SpTree.leaf [(0,4,1,7,1), (1,3,1,7,6), (2,2,1,7,4), (0,2,1,9,2), (3,1,1,7,4), (1,1,1,9,1), (2,0,1,9,5), (0,0,1,11,6), (0,8,0,4,2), (1,7,0,4,2), (0,6,0,6,4), (1,5,0,6,6), (0,4,0,8,2), (3,3,0,6,4), (1,3,0,8,3), (2,2,0,8,4)]) (SpTree.leaf [(0,2,0,10,6), (3,1,0,8,1), (1,1,0,10,2), (2,0,0,10,1), (0,0,0,12,4)])))
def lifts_H0_3 (j : Fin 4) : SpTree :=
  match j.val with | 0 => lift_H0_3_0 | 1 => lift_H0_3_1 | 2 => lift_H0_3_2 | 3 => lift_H0_3_3 | _ => SpTree.leaf []
def q_H0_3 : SpTree := SpTree.node (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(0,0,17,0,6), (0,0,16,1,9), (0,2,15,0,13), (1,1,15,0,9), (2,0,15,0,12), (0,0,15,2,14), (0,2,14,1,25), (1,1,14,1,25), (2,0,14,1,21), (0,0,14,3,9), (0,4,13,0,18), (1,3,13,0,21), (2,2,13,0,31), (0,2,13,2,40), (3,1,13,0,25), (1,1,13,2,35)]) (SpTree.node (SpTree.leaf [(4,0,13,0,10), (2,0,13,2,27), (0,0,13,4,14), (0,4,12,1,34), (1,3,12,1,50), (2,2,12,1,62), (0,2,12,3,28), (3,1,12,1,55), (1,1,12,3,46), (4,0,12,1,28), (2,0,12,3,27), (0,0,12,5,18), (0,6,11,0,25), (1,5,11,0,27), (2,4,11,0,42), (0,4,11,2,52)]) (SpTree.leaf [(3,3,11,0,42), (1,3,11,2,66), (4,2,11,0,34), (2,2,11,2,96), (0,2,11,4,35), (5,1,11,0,26), (3,1,11,2,78), (1,1,11,4,48), (6,0,11,0,11), (4,0,11,2,37), (2,0,11,4,38), (0,0,11,6,28), (0,6,10,1,39), (1,5,10,1,55), (2,4,10,1,80), (0,4,10,3,45)]))) (SpTree.node (SpTree.node (SpTree.leaf [(3,3,10,1,86), (1,3,10,3,68), (4,2,10,1,78), (2,2,10,3,95), (0,2,10,5,36), (5,1,10,1,38), (3,1,10,3,80), (1,1,10,5,58), (6,0,10,1,14), (4,0,10,3,39), (2,0,10,5,39), (0,0,10,7,11), (0,8,9,0,21), (1,7,9,0,30), (2,6,9,0,37), (0,6,9,2,55)]) (SpTree.leaf [(3,5,9,0,42), (1,5,9,2,78), (4,4,9,0,38), (2,4,9,2,108), (0,4,9,4,45), (5,3,9,0,28), (3,3,9,2,107), (1,3,9,4,74), (6,2,9,0,12), (4,2,9,2,89), (2,2,9,4,101), (0,2,9,6,42), (7,1,9,0,4), (5,1,9,2,54), (3,1,9,4,84), (1,1,9,6,55)])) (SpTree.node (SpTree.leaf [(8,0,9,0,6), (6,0,9,2,15), (4,0,9,4,39), (2,0,9,6,43), (0,0,9,8,15), (0,8,8,1,32), (1,7,8,1,58), (2,6,8,1,71), (0,6,8,3,43), (3,5,8,1,79), (1,5,8,3,83), (4,4,8,1,64), (2,4,8,3,108), (0,4,8,5,50), (5,3,8,1,46), (3,3,8,3,112)]) (SpTree.leaf [(1,3,8,5,86), (6,2,8,1,28), (4,2,8,3,88), (2,2,8,5,100), (0,2,8,7,44), (7,1,8,1,19), (5,1,8,3,44), (3,1,8,5,106), (1,1,8,7,56), (8,0,8,1,4), (6,0,8,3,15), (4,0,8,5,46), (2,0,8,7,38), (0,0,8,9,20), (0,10,7,0,20), (1,9,7,0,25)])))) (SpTree.node (SpTree.node (SpTree.leaf [(2,8,7,0,39), (0,8,7,2,54), (3,7,7,0,34), (1,7,7,2,77), (4,6,7,0,30), (2,6,7,2,101), (0,6,7,4,45), (5,5,7,0,22), (3,5,7,2,99), (1,5,7,4,95), (6,4,7,0,9), (4,4,7,2,77), (2,4,7,4,109), (0,4,7,6,40), (7,3,7,0,1), (5,3,7,2,60)]) (SpTree.node (SpTree.leaf [(3,3,7,4,114), (1,3,7,6,73), (6,2,7,2,36), (4,2,7,4,91), (2,2,7,6,101), (0,2,7,8,27), (7,1,7,2,14), (5,1,7,4,52), (3,1,7,6,100), (1,1,7,8,53), (8,0,7,2,4), (6,0,7,4,11), (4,0,7,6,40), (2,0,7,8,31), (0,0,7,10,16), (0,10,6,1,31)]) (SpTree.leaf [(1,9,6,1,45), (2,8,6,1,73), (0,8,6,3,60), (3,7,6,1,67), (1,7,6,3,74), (4,6,6,1,60), (2,6,6,3,116), (0,6,6,5,60), (5,5,6,1,34), (3,5,6,3,114), (1,5,6,5,90), (6,4,6,1,19), (4,4,6,3,85), (2,4,6,5,118), (0,4,6,7,46), (7,3,6,1,9)]))) (SpTree.node (SpTree.node (SpTree.leaf [(5,3,6,3,50), (3,3,6,5,117), (1,3,6,7,74), (6,2,6,3,26), (4,2,6,5,92), (2,2,6,7,100), (0,2,6,9,31), (7,1,6,3,17), (5,1,6,5,53), (3,1,6,7,97), (1,1,6,9,50), (8,0,6,3,8), (6,0,6,5,15), (4,0,6,7,48), (2,0,6,9,30), (0,0,6,11,16)]) (SpTree.leaf [(0,12,5,0,9), (1,11,5,0,22), (2,10,5,0,34), (0,10,5,2,37), (3,9,5,0,41), (1,9,5,2,71), (4,8,5,0,20), (2,8,5,2,91), (0,8,5,4,60), (5,7,5,0,14), (3,7,5,2,82), (1,7,5,4,84), (6,6,5,0,7), (4,6,5,2,52), (2,6,5,4,114), (0,6,5,6,53)])) (SpTree.node (SpTree.leaf [(7,5,5,0,8), (5,5,5,2,30), (3,5,5,4,119), (1,5,5,6,81), (6,4,5,2,17), (4,4,5,4,93), (2,4,5,6,109), (0,4,5,8,49), (7,3,5,2,6), (5,3,5,4,54), (3,3,5,6,118), (1,3,5,8,80), (6,2,5,4,29), (4,2,5,6,92), (2,2,5,8,106), (0,2,5,10,34)]) (SpTree.leaf [(7,1,5,4,20), (5,1,5,6,53), (3,1,5,8,90), (1,1,5,10,51), (8,0,5,4,4), (6,0,5,6,18), (4,0,5,8,40), (2,0,5,10,33), (0,0,5,12,17), (0,12,4,1,19), (1,11,4,1,31), (2,10,4,1,52), (0,10,4,3,36), (3,9,4,1,44), (1,9,4,3,73), (4,8,4,1,39)]))))) (SpTree.node (SpTree.node (SpTree.node (SpTree.leaf [(2,8,4,3,97), (0,8,4,5,63), (5,7,4,1,26), (3,7,4,3,76), (1,7,4,5,95), (6,6,4,1,8), (4,6,4,3,52), (2,6,4,5,111), (0,6,4,7,45), (7,5,4,1,3), (5,5,4,3,43), (3,5,4,5,114), (1,5,4,7,79), (6,4,4,3,19), (4,4,4,5,90), (2,4,4,7,112)]) (SpTree.node (SpTree.leaf [(0,4,4,9,49), (7,3,4,3,3), (5,3,4,5,54), (3,3,4,7,130), (1,3,4,9,66), (6,2,4,5,29), (4,2,4,7,101), (2,2,4,9,100), (0,2,4,11,34), (7,1,4,5,18), (5,1,4,7,63), (3,1,4,9,94), (1,1,4,11,45), (8,0,4,5,4), (6,0,4,7,20), (4,0,4,9,37)]) (SpTree.leaf [(2,0,4,11,31), (0,0,4,13,16), (0,14,3,0,5), (1,13,3,0,9), (2,12,3,0,16), (0,12,3,2,19), (3,11,3,0,18), (1,11,3,2,26), (4,10,3,0,14), (2,10,3,2,44), (0,10,3,4,38), (5,9,3,0,5), (3,9,3,2,44), (1,9,3,4,64), (6,8,3,0,8), (4,8,3,2,34)]))) (SpTree.node (SpTree.node (SpTree.leaf [(2,8,3,4,89), (0,8,3,6,50), (7,7,3,0,5), (5,7,3,2,22), (3,7,3,4,91), (1,7,3,6,76), (6,6,3,2,13), (4,6,3,4,68), (2,6,3,6,95), (0,6,3,8,31), (7,5,3,2,4), (5,5,3,4,42), (3,5,3,6,102), (1,5,3,8,74), (6,4,3,4,22), (4,4,3,6,77)]) (SpTree.leaf [(2,4,3,8,102), (0,4,3,10,37), (7,3,3,4,13), (5,3,3,6,49), (3,3,3,8,122), (1,3,3,10,70), (6,2,3,6,27), (4,2,3,8,97), (2,2,3,10,89), (0,2,3,12,25), (7,1,3,6,21), (5,1,3,8,54), (3,1,3,10,88), (1,1,3,12,50), (8,0,3,6,8), (6,0,3,8,17)])) (SpTree.node (SpTree.leaf [(4,0,3,10,46), (2,0,3,12,37), (0,0,3,14,9), (0,14,2,1,2), (1,13,2,1,10), (2,12,2,1,10), (0,12,2,3,16), (3,11,2,1,12), (1,11,2,3,17), (4,10,2,1,9), (2,10,2,3,33), (0,10,2,5,32), (5,9,2,1,10), (3,9,2,3,36), (1,9,2,5,62), (6,8,2,1,3)]) (SpTree.leaf [(4,8,2,3,29), (2,8,2,5,74), (0,8,2,7,42), (7,7,2,1,3), (5,7,2,3,16), (3,7,2,5,77), (1,7,2,7,61), (6,6,2,3,7), (4,6,2,5,48), (2,6,2,7,81), (0,6,2,9,30), (7,5,2,3,4), (5,5,2,5,36), (3,5,2,7,96), (1,5,2,9,68), (6,4,2,5,18)])))) (SpTree.node (SpTree.node (SpTree.leaf [(4,4,2,7,77), (2,4,2,9,90), (0,4,2,11,34), (7,3,2,5,11), (5,3,2,7,64), (3,3,2,9,105), (1,3,2,11,64), (6,2,2,7,32), (4,2,2,9,75), (2,2,2,11,79), (0,2,2,13,23), (7,1,2,7,17), (5,1,2,9,45), (3,1,2,11,66), (1,1,2,13,35), (8,0,2,7,7)]) (SpTree.node (SpTree.leaf [(6,0,2,9,20), (4,0,2,11,32), (2,0,2,13,24), (0,0,2,15,8), (0,12,1,4,13), (1,11,1,4,13), (2,10,1,4,22), (0,10,1,6,18), (3,9,1,4,22), (1,9,1,6,31), (4,8,1,4,22), (2,8,1,6,44), (0,8,1,8,33), (5,7,1,4,14), (3,7,1,6,56), (1,7,1,8,48)]) (SpTree.leaf [(6,6,1,4,6), (4,6,1,6,40), (2,6,1,8,63), (0,6,1,10,30), (7,5,1,4,5), (5,5,1,6,20), (3,5,1,8,66), (1,5,1,10,52), (6,4,1,6,11), (4,4,1,8,65), (2,4,1,10,68), (0,4,1,12,31), (7,3,1,6,14), (5,3,1,8,55), (3,3,1,10,80), (1,3,1,12,40)]))) (SpTree.node (SpTree.node (SpTree.leaf [(6,2,1,8,38), (4,2,1,10,65), (2,2,1,12,59), (0,2,1,14,16), (7,1,1,8,13), (5,1,1,10,39), (3,1,1,12,46), (1,1,1,14,21), (6,0,1,10,12), (4,0,1,12,26), (2,0,1,14,23), (0,0,1,16,12), (0,12,0,5,9), (1,11,0,5,15), (2,10,0,5,21), (0,10,0,7,5)]) (SpTree.leaf [(3,9,0,5,15), (1,9,0,7,15), (4,8,0,5,15), (2,8,0,7,24), (0,8,0,9,12), (5,7,0,5,11), (3,7,0,7,34), (1,7,0,9,24), (6,6,0,5,8), (4,6,0,7,35), (2,6,0,9,34), (0,6,0,11,10), (7,5,0,5,1), (5,5,0,7,20), (3,5,0,9,33), (1,5,0,11,23)])) (SpTree.node (SpTree.leaf [(6,4,0,7,14), (4,4,0,9,32), (2,4,0,11,35), (0,4,0,13,8), (7,3,0,7,7), (5,3,0,9,31), (3,3,0,11,35), (1,3,0,13,13), (8,2,0,7,6), (6,2,0,9,21), (4,2,0,11,32), (2,2,0,13,27), (0,2,0,15,6), (7,1,0,9,11), (5,1,0,11,21), (3,1,0,13,24)]) (SpTree.leaf [(1,1,0,15,9), (8,0,0,9,5), (6,0,0,11,13), (4,0,0,13,14), (2,0,0,15,13), (0,0,0,17,5)])))))

noncomputable section SeedNullstellensatz

def gensZ_C0 (j : Fin 8) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => seedQ2 | 1 => seedCurveH | 2 => seedMinor 0 1 | 3 => seedMinor 0 2 | 4 => seedMinor 0 3 | 5 => seedMinor 1 2 | 6 => seedMinor 1 3 | 7 => seedMinor 2 3 | _ => 0

private theorem gensZ_C0_homog : ∀ j : Fin 8, (gensZ_C0 j).IsHomogeneous (degs_C0 j) := by
  intro j; fin_cases j
  · exact seedQ2_homog
  · exact seedCurveH_homog
  · exact seedMinor_homog 0 1
  · exact seedMinor_homog 0 2
  · exact seedMinor_homog 0 3
  · exact seedMinor_homog 1 2
  · exact seedMinor_homog 1 3
  · exact seedMinor_homog 2 3

private theorem gensZ_C0_map7 : ∀ j : Fin 8,
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_C0 j) = evalMvTree (ZMod 7) (gensDesc_C0 j) := by
  intro j; fin_cases j
  · exact map7_Q2
  · exact map7_h
  · exact map7_minor_0
  · exact map7_minor_1
  · exact map7_minor_2
  · exact map7_minor_3
  · exact map7_minor_4
  · exact map7_minor_5

private theorem cert_C0_var0 :
    (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 6 ∈
      Ideal.span (Set.range (fun j : Fin 8 => evalMvTree (ZMod 7) (gensDesc_C0 j))) :=
  kron_ideal_cert_mod7 7 6 100000 0 (by omega) (by omega)
    degs_C0 (by decide) (gensDesc_C0) (lifts_C0_0) (q_C0_0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_C0_var1 :
    (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 6 ∈
      Ideal.span (Set.range (fun j : Fin 8 => evalMvTree (ZMod 7) (gensDesc_C0 j))) :=
  kron_ideal_cert_mod7 7 6 100000 1 (by omega) (by omega)
    degs_C0 (by decide) (gensDesc_C0) (lifts_C0_1) (q_C0_1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_C0_var2 :
    (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 5 ∈
      Ideal.span (Set.range (fun j : Fin 8 => evalMvTree (ZMod 7) (gensDesc_C0 j))) :=
  kron_ideal_cert_mod7 7 5 10000 2 (by omega) (by omega)
    degs_C0 (by decide) (gensDesc_C0) (lifts_C0_2) (q_C0_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_C0_var3 :
    (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 6 ∈
      Ideal.span (Set.range (fun j : Fin 8 => evalMvTree (ZMod 7) (gensDesc_C0 j))) :=
  kron_ideal_cert_mod7 7 6 100000 3 (by omega) (by omega)
    degs_C0 (by decide) (gensDesc_C0) (lifts_C0_3) (q_C0_3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_C0_mod7_powers : ∀ i : Fin 4,
    (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ 6 ∈
      Ideal.span (Set.range (fun j : Fin 8 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_C0 j))) := by
  have hspan : Ideal.span (Set.range (fun j : Fin 8 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_C0 j))) =
      Ideal.span (Set.range (fun j : Fin 8 => evalMvTree (ZMod 7) (gensDesc_C0 j))) := by
    congr 1; ext p; simp only [Set.mem_range, gensZ_C0_map7]
  rw [hspan]
  intro i; fin_cases i
  · exact cert_C0_var0
  · exact cert_C0_var1
  · rw [show (6 : ℕ) = 1 + 5 by omega, pow_add]; exact Ideal.mul_mem_left _ _ cert_C0_var2
  · exact cert_C0_var3

theorem seed_C0_deg21_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 21) :
    ∃ q : Fin 8 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
      monomial e (1 : K) = ∑ j : Fin 8, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_C0 j) :=
  degD_homog_mem_ideal_of_mod7_powers gensZ_C0_homog (k := 6) (by omega) (by decide)
    cert_C0_mod7_powers e he

theorem seed_C0_smooth {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K)
    (hx : ∀ j : Fin 8, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (gensZ_C0 j)) = 0) :
    x = 0 :=
  no_proj_zero_of_mod7_powers gensZ_C0_homog (k := 6) (by omega) (by decide)
    cert_C0_mod7_powers x hx

def gensZ_Art (j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => seedQ2 | 1 => seedCurveH | 2 => (3 : ℤ) • seedQ1 ^ 2 | 3 => seedG2 | _ => 0

private theorem gensZ_Art_homog : ∀ j : Fin 4, (gensZ_Art j).IsHomogeneous (degs_Art j) := by
  intro j; fin_cases j
  · exact seedQ2_homog
  · exact seedCurveH_homog
  · exact seed3Q1sq_homog
  · exact seedG2_homog

private theorem gensZ_Art_map7 : ∀ j : Fin 4,
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_Art j) = evalMvTree (ZMod 7) (gensDesc_Art j) := by
  intro j; fin_cases j
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedQ2) = evalMvTree (ZMod 7) genDesc_Art_0
    rw [map7_Q2]
    exact evalMvTree_eq_of_listKron (d := 2) (B := 1000) (by omega) (by omega)
      sp_Q2 genDesc_Art_0 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedCurveH) = evalMvTree (ZMod 7) genDesc_Art_1
    rw [map7_h]
    exact evalMvTree_eq_of_listKron (d := 3) (B := 1000) (by omega) (by omega)
      sp_h genDesc_Art_1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) ((3 : ℤ) • seedQ1 ^ 2) = evalMvTree (ZMod 7) genDesc_Art_2
    rw [map7_3Q1sq]
    exact evalMvTree_eq_of_listKron (d := 4) (B := 1000) (by omega) (by omega)
      sp_3Q1sq genDesc_Art_2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedG2) = evalMvTree (ZMod 7) genDesc_Art_3
    rw [map7_g2]
    exact evalMvTree_eq_of_listKron (d := 4) (B := 1000) (by omega) (by omega)
      sp_g2 genDesc_Art_3 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cert_Art_var0 :
    (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 10 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_Art j))) :=
  kron_ideal_cert_mod7 11 10 100000 0 (by omega) (by omega)
    degs_Art (by decide) (gensDesc_Art) (lifts_Art_0) (q_Art_0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_Art_var1 :
    (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 10 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_Art j))) :=
  kron_ideal_cert_mod7 11 10 100000 1 (by omega) (by omega)
    degs_Art (by decide) (gensDesc_Art) (lifts_Art_1) (q_Art_1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_Art_var2 :
    (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 10 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_Art j))) :=
  kron_ideal_cert_mod7 11 10 100000 2 (by omega) (by omega)
    degs_Art (by decide) (gensDesc_Art) (lifts_Art_2) (q_Art_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_Art_var3 :
    (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 10 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_Art j))) :=
  kron_ideal_cert_mod7 11 10 100000 3 (by omega) (by omega)
    degs_Art (by decide) (gensDesc_Art) (lifts_Art_3) (q_Art_3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_Art_mod7_powers : ∀ i : Fin 4,
    (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ 10 ∈
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_Art j))) := by
  have hspan : Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_Art j))) =
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_Art j))) := by
    congr 1; ext p; simp only [Set.mem_range, gensZ_Art_map7]
  rw [hspan]
  intro i; fin_cases i
  · exact cert_Art_var0
  · exact cert_Art_var1
  · exact cert_Art_var2
  · exact cert_Art_var3

theorem seed_Art_deg37_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 37) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
      monomial e (1 : K) = ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_Art j) :=
  degD_homog_mem_ideal_of_mod7_powers gensZ_Art_homog (k := 10) (by omega) (by decide)
    cert_Art_mod7_powers e he

theorem seed_artinian_regular {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K)
    (hx : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (gensZ_Art j)) = 0) :
    x = 0 :=
  no_proj_zero_of_mod7_powers gensZ_Art_homog (k := 10) (by omega) (by decide)
    cert_Art_mod7_powers x hx

def gensZ_H0 (j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => MvPolynomial.pderiv 0 seedH | 1 => MvPolynomial.pderiv 1 seedH | 2 => MvPolynomial.pderiv 2 seedH | 3 => MvPolynomial.pderiv 3 seedH | _ => 0

private theorem gensZ_H0_homog : ∀ j : Fin 4, (gensZ_H0 j).IsHomogeneous (degs_H0 j) := by
  intro j; fin_cases j
  · exact seedDH_homog 0
  · exact seedDH_homog 1
  · exact seedDH_homog 2
  · exact seedDH_homog 3

private theorem gensZ_H0_map7 : ∀ j : Fin 4,
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_H0 j) = evalMvTree (ZMod 7) (gensDesc_H0 j) := by
  intro j; fin_cases j
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 0 seedH) = evalMvTree (ZMod 7) genDesc_H0_0
    rw [map7_dH_0]
    exact evalMvTree_eq_of_listKron (d := 5) (B := 1000) (by omega) (by omega)
      sp_dH_0 genDesc_H0_0 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 1 seedH) = evalMvTree (ZMod 7) genDesc_H0_1
    rw [map7_dH_1]
    exact evalMvTree_eq_of_listKron (d := 5) (B := 1000) (by omega) (by omega)
      sp_dH_1 genDesc_H0_1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 2 seedH) = evalMvTree (ZMod 7) genDesc_H0_2
    rw [map7_dH_2]
    exact evalMvTree_eq_of_listKron (d := 5) (B := 1000) (by omega) (by omega)
      sp_dH_2 genDesc_H0_2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 3 seedH) = evalMvTree (ZMod 7) genDesc_H0_3
    rw [map7_dH_3]
    exact evalMvTree_eq_of_listKron (d := 5) (B := 1000) (by omega) (by omega)
      sp_dH_3 genDesc_H0_3 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cert_H0_var0 :
    (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 17 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_H0 j))) :=
  kron_ideal_cert_mod7 18 17 1000000 0 (by omega) (by omega)
    degs_H0 (by decide) (gensDesc_H0) (lifts_H0_0) (q_H0_0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_H0_var1 :
    (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 16 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_H0 j))) :=
  kron_ideal_cert_mod7 18 16 1000000 1 (by omega) (by omega)
    degs_H0 (by decide) (gensDesc_H0) (lifts_H0_1) (q_H0_1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_H0_var2 :
    (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 17 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_H0 j))) :=
  kron_ideal_cert_mod7 18 17 1000000 2 (by omega) (by omega)
    degs_H0 (by decide) (gensDesc_H0) (lifts_H0_2) (q_H0_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_H0_var3 :
    (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) (ZMod 7)) ^ 17 ∈
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_H0 j))) :=
  kron_ideal_cert_mod7 18 17 1000000 3 (by omega) (by omega)
    degs_H0 (by decide) (gensDesc_H0) (lifts_H0_3) (q_H0_3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cert_H0_mod7_powers : ∀ i : Fin 4,
    (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ 17 ∈
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_H0 j))) := by
  have hspan : Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom (ZMod 7)) (gensZ_H0 j))) =
      Ideal.span (Set.range (fun j : Fin 4 => evalMvTree (ZMod 7) (gensDesc_H0 j))) := by
    congr 1; ext p; simp only [Set.mem_range, gensZ_H0_map7]
  rw [hspan]
  intro i; fin_cases i
  · exact cert_H0_var0
  · rw [show (17 : ℕ) = 1 + 16 by omega, pow_add]; exact Ideal.mul_mem_left _ _ cert_H0_var1
  · exact cert_H0_var2
  · exact cert_H0_var3

theorem seed_H0_deg65_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (65 - degs_H0 j)) ∧
      monomial e (1 : K) = ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_H0 j) :=
  degD_homog_mem_ideal_of_mod7_powers gensZ_H0_homog (k := 17) (by omega) (by decide)
    cert_H0_mod7_powers e he

theorem seed_H0_smooth {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K)
    (hx : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (gensZ_H0 j)) = 0) :
    x = 0 :=
  no_proj_zero_of_mod7_powers gensZ_H0_homog (k := 17) (by omega) (by decide)
    cert_H0_mod7_powers x hx

end SeedNullstellensatz

end FptNormContactSeed
