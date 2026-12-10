import HodgeComputer.Constructions.EllipticCompanions.Contraction
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace

/-!
Parameterized cubic-root product splitting field, companion product-divergence
contraction, and weighted normalized-trace descent for separated two-block
ternary constructions.

Given two nonzero bivariate polynomials `pPoly, qPoly : MvPolynomial (Fin 2) ℂ`
viewed in disjoint variable blocks `(x₀, x₁)` and `(x₂, x₃)` of
`F = FractionRing (MvPolynomial (Fin 4) ℂ)`, this module constructs:
- the splitting field `K pPoly qPoly` of `(X^3 - C p) * (X^3 - C q)`,
- its cubic roots `u, v` and coordinate embeddings `phi, psi : P2 →+* K`,
- the extended partial derivations `D : Fin 4 → Derivation ℤ K K` and block
  groups `DX = ![D 0, D 1]`, `DY = ![D 2, D 3]`,
- ordinary product-divergence assembly (in either left/right theta orientation),
- and weighted normalized-trace descent for arbitrary integer exponents `m, n : ℕ`,
  multiplying by `u^m * v^n` and descending the first-order connection equation
  back to `F`.

Extracted from the accepted `crossed-ternary-asymmetric` construction of
`1337isnot1337` and the `split-ternary-q2` adaptation of `fqlx` (both prepared
with OpenAI Codex assistance).
-/

noncomputable section

namespace EllipticCompanions.ProductSplitting

open Polynomial ResidueCalculus CrossedElliptic
open scoped BigOperators

abbrev P2 := MvPolynomial (Fin 2) ℂ
abbrev Base := MvPolynomial (Fin 4) ℂ
abbrev F := FractionRing Base

local instance : Algebra ℤ F := Ring.toIntAlgebra _

def firstIndex : Fin 2 → Fin 4 := ![0, 1]
def secondIndex : Fin 2 → Fin 4 := ![2, 3]

lemma firstIndex_injective : Function.Injective firstIndex := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [firstIndex]

lemma secondIndex_injective : Function.Injective secondIndex := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [secondIndex]

def firstMap : P2 →+* F :=
  (algebraMap Base F).comp (MvPolynomial.rename firstIndex).toRingHom

def secondMap : P2 →+* F :=
  (algebraMap Base F).comp (MvPolynomial.rename secondIndex).toRingHom

lemma firstMap_injective : Function.Injective firstMap :=
  (IsFractionRing.injective Base F).comp (MvPolynomial.rename_injective firstIndex firstIndex_injective)

lemma secondMap_injective : Function.Injective secondMap :=
  (IsFractionRing.injective Base F).comp (MvPolynomial.rename_injective secondIndex secondIndex_injective)

def baseD (i : Fin 4) : Derivation ℤ F F :=
  extendRingDerivation (integerPartial (R := ℂ) i)

lemma baseD_polynomial (i : Fin 4) (P : Base) :
    baseD i (algebraMap Base F P) = algebraMap Base F (integerPartial i P) :=
  extendRingDerivation_apply _ _

section Splitting

variable (pPoly qPoly : P2)

def p : F := firstMap pPoly
def q : F := secondMap qPoly

lemma p_ne_zero (hp : pPoly ≠ 0) : p pPoly ≠ 0 := by
  simpa only [p, map_zero] using firstMap_injective.ne hp

lemma q_ne_zero (hq : qPoly ≠ 0) : q qPoly ≠ 0 := by
  simpa only [q, map_zero] using secondMap_injective.ne hq

def rootsPolynomial : F[X] := (X ^ 3 - C (p pPoly)) * (X ^ 3 - C (q qPoly))

abbrev K := (rootsPolynomial pPoly qPoly).SplittingField

local instance : Algebra ℤ (K pPoly qPoly) := Ring.toIntAlgebra _

def inclusion : F →+* K pPoly qPoly := algebraMap F (K pPoly qPoly)

def coordinates (i : Fin 4) : K pPoly qPoly :=
  inclusion pPoly qPoly (algebraMap Base F (MvPolynomial.X i))

def phi : P2 →+* K pPoly qPoly := (inclusion pPoly qPoly).comp firstMap
def psi : P2 →+* K pPoly qPoly := (inclusion pPoly qPoly).comp secondMap

def D (i : Fin 4) : Derivation ℤ (K pPoly qPoly) (K pPoly qPoly) :=
  extendFiniteDerivation (baseD i)

lemma D_base (i : Fin 4) (c : F) :
    D pPoly qPoly i (inclusion pPoly qPoly c) = inclusion pPoly qPoly (baseD i c) :=
  extendFiniteDerivation_apply _ _

lemma D_polynomial (i : Fin 4) (P : Base) :
    D pPoly qPoly i (inclusion pPoly qPoly (algebraMap Base F P)) =
      inclusion pPoly qPoly (algebraMap Base F (integerPartial i P)) := by
  rw [D_base, baseD_polynomial]

lemma D_C (i : Fin 4) (c : ℂ) :
    D pPoly qPoly i (inclusion pPoly qPoly (algebraMap Base F (MvPolynomial.C c))) = 0 := by
  rw [D_polynomial, integerPartial_C, map_zero, map_zero]

lemma D_coordinate (i j : Fin 4) :
    D pPoly qPoly i (coordinates pPoly qPoly j) = if j = i then 1 else 0 := by
  rw [coordinates, D_polynomial]
  by_cases he : j = i
  · subst j; rw [integerPartial_X_self, map_one, map_one, ite_eq_left rfl]
  · rw [integerPartial_X_of_ne _ _ he, map_zero, map_zero, ite_eq_right he]

lemma phi_injective : Function.Injective (phi pPoly qPoly) :=
  (inclusion pPoly qPoly).injective.comp firstMap_injective

lemma psi_injective : Function.Injective (psi pPoly qPoly) :=
  (inclusion pPoly qPoly).injective.comp secondMap_injective

lemma phi_C (c : ℂ) :
    phi pPoly qPoly (MvPolynomial.C c) =
      inclusion pPoly qPoly (algebraMap Base F (MvPolynomial.C c)) := by
  simp [phi, firstMap]

lemma psi_C (c : ℂ) :
    psi pPoly qPoly (MvPolynomial.C c) =
      inclusion pPoly qPoly (algebraMap Base F (MvPolynomial.C c)) := by
  simp [psi, secondMap]

lemma phi_X (i : Fin 2) :
    phi pPoly qPoly (MvPolynomial.X i) = coordinates pPoly qPoly (firstIndex i) := by
  simp [phi, firstMap, coordinates]

lemma psi_X (i : Fin 2) :
    psi pPoly qPoly (MvPolynomial.X i) = coordinates pPoly qPoly (secondIndex i) := by
  simp [psi, secondMap, coordinates]

lemma first_cubic_splits :
    ((X ^ 3 - C (p pPoly)).map (inclusion pPoly qPoly)).Splits := by
  have hs := IsSplittingField.splits (K pPoly qPoly) (rootsPolynomial pPoly qPoly)
  change (((X ^ 3 - C (p pPoly)) * (X ^ 3 - C (q qPoly))).map
    (algebraMap F (K pPoly qPoly))).Splits at hs
  rw [Polynomial.map_mul] at hs
  exact hs.of_dvd (mul_ne_zero
    (Polynomial.map_ne_zero (monic_X_pow_sub_C (p pPoly) (by decide : (3 : ℕ) ≠ 0)).ne_zero)
    (Polynomial.map_ne_zero (monic_X_pow_sub_C (q qPoly) (by decide : (3 : ℕ) ≠ 0)).ne_zero))
    (dvd_mul_right _ _)

lemma second_cubic_splits :
    ((X ^ 3 - C (q qPoly)).map (inclusion pPoly qPoly)).Splits := by
  have hs := IsSplittingField.splits (K pPoly qPoly) (rootsPolynomial pPoly qPoly)
  change (((X ^ 3 - C (p pPoly)) * (X ^ 3 - C (q qPoly))).map
    (algebraMap F (K pPoly qPoly))).Splits at hs
  rw [Polynomial.map_mul] at hs
  exact hs.of_dvd (mul_ne_zero
    (Polynomial.map_ne_zero (monic_X_pow_sub_C (p pPoly) (by decide : (3 : ℕ) ≠ 0)).ne_zero)
    (Polynomial.map_ne_zero (monic_X_pow_sub_C (q qPoly) (by decide : (3 : ℕ) ≠ 0)).ne_zero))
    (dvd_mul_left _ _)

lemma cubic_degree (c : F) :
    ((X ^ 3 - C c).map (inclusion pPoly qPoly)).degree ≠ 0 := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rw [degree_X_pow_sub_C (by decide : 0 < 3)]
  norm_num

def u : K pPoly qPoly :=
  Polynomial.rootOfSplits (first_cubic_splits pPoly qPoly) (cubic_degree pPoly qPoly (p pPoly))

def v : K pPoly qPoly :=
  Polynomial.rootOfSplits (second_cubic_splits pPoly qPoly) (cubic_degree pPoly qPoly (q qPoly))

lemma u_cube_inclusion : u pPoly qPoly ^ 3 = inclusion pPoly qPoly (p pPoly) := by
  have h := Polynomial.eval_rootOfSplits
    (first_cubic_splits pPoly qPoly) (cubic_degree pPoly qPoly (p pPoly))
  change ((X ^ 3 - C (p pPoly)).map (inclusion pPoly qPoly)).eval (u pPoly qPoly) = 0 at h
  simpa [sub_eq_zero, Polynomial.eval_map_apply] using h

lemma v_cube_inclusion : v pPoly qPoly ^ 3 = inclusion pPoly qPoly (q qPoly) := by
  have h := Polynomial.eval_rootOfSplits
    (second_cubic_splits pPoly qPoly) (cubic_degree pPoly qPoly (q qPoly))
  change ((X ^ 3 - C (q qPoly)).map (inclusion pPoly qPoly)).eval (v pPoly qPoly) = 0 at h
  simpa [sub_eq_zero, Polynomial.eval_map_apply] using h

lemma u_cube : u pPoly qPoly ^ 3 = phi pPoly qPoly pPoly := u_cube_inclusion pPoly qPoly
lemma v_cube : v pPoly qPoly ^ 3 = psi pPoly qPoly qPoly := v_cube_inclusion pPoly qPoly

lemma u_ne_zero (hp : pPoly ≠ 0) : u pPoly qPoly ≠ 0 := by
  intro hu
  have h := u_cube_inclusion pPoly qPoly
  rw [hu, zero_pow (by decide : (3 : ℕ) ≠ 0)] at h
  exact (_root_.map_ne_zero (inclusion pPoly qPoly)).mpr (p_ne_zero pPoly hp) h.symm

lemma v_ne_zero (hq : qPoly ≠ 0) : v pPoly qPoly ≠ 0 := by
  intro hv
  have h := v_cube_inclusion pPoly qPoly
  rw [hv, zero_pow (by decide : (3 : ℕ) ≠ 0)] at h
  exact (_root_.map_ne_zero (inclusion pPoly qPoly)).mpr (q_ne_zero qPoly hq) h.symm

def DX : Fin 2 → Derivation ℤ (K pPoly qPoly) (K pPoly qPoly) :=
  ![D pPoly qPoly 0, D pPoly qPoly 1]

def DY : Fin 2 → Derivation ℤ (K pPoly qPoly) (K pPoly qPoly) :=
  ![D pPoly qPoly 2, D pPoly qPoly 3]

lemma DX_phi_C (i : Fin 2) (c : ℂ) :
    DX pPoly qPoly i (phi pPoly qPoly (MvPolynomial.C c)) = 0 := by
  rw [phi_C]
  fin_cases i <;> exact D_C pPoly qPoly _ c

lemma DY_psi_C (i : Fin 2) (c : ℂ) :
    DY pPoly qPoly i (psi pPoly qPoly (MvPolynomial.C c)) = 0 := by
  rw [psi_C]
  fin_cases i <;> exact D_C pPoly qPoly _ c

lemma DX_phi_X (i j : Fin 2) :
    DX pPoly qPoly i (phi pPoly qPoly (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  rw [phi_X]
  fin_cases i <;> fin_cases j <;> simp [DX, firstIndex, D_coordinate]

lemma DY_psi_X (i j : Fin 2) :
    DY pPoly qPoly i (psi pPoly qPoly (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  rw [psi_X]
  fin_cases i <;> fin_cases j <;> simp [DY, secondIndex, D_coordinate]

lemma polynomialMap_eval₂ (φ : P2 →+* K pPoly qPoly) :
    φ = MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (fun i => φ (MvPolynomial.X i)) := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [MvPolynomial.eval₂Hom_C]; rfl
  · intro i; rw [MvPolynomial.eval₂Hom_X']

lemma DX_psi (i : Fin 2) (P : P2) : DX pPoly qPoly i (psi pPoly qPoly P) = 0 := by
  have hc (c : ℂ) : DX pPoly qPoly i (psi pPoly qPoly (MvPolynomial.C c)) = 0 := by
    rw [psi_C]; fin_cases i <;> exact D_C pPoly qPoly _ c
  have hx (j : Fin 2) : DX pPoly qPoly i (psi pPoly qPoly (MvPolynomial.X j)) = 0 := by
    rw [psi_X]; fin_cases i <;> fin_cases j <;> simp [DX, secondIndex, D_coordinate]
  have h := derivation_eval₂_chain (DX pPoly qPoly i)
    ((psi pPoly qPoly).comp MvPolynomial.C) (fun j => psi pPoly qPoly (MvPolynomial.X j)) hc P
  rw [← polynomialMap_eval₂ pPoly qPoly (psi pPoly qPoly)] at h
  simpa only [hx, mul_zero, Finset.sum_const_zero] using h

lemma DY_phi (i : Fin 2) (P : P2) : DY pPoly qPoly i (phi pPoly qPoly P) = 0 := by
  have hc (c : ℂ) : DY pPoly qPoly i (phi pPoly qPoly (MvPolynomial.C c)) = 0 := by
    rw [phi_C]; fin_cases i <;> exact D_C pPoly qPoly _ c
  have hx (j : Fin 2) : DY pPoly qPoly i (phi pPoly qPoly (MvPolynomial.X j)) = 0 := by
    rw [phi_X]; fin_cases i <;> fin_cases j <;> simp [DY, firstIndex, D_coordinate]
  have h := derivation_eval₂_chain (DY pPoly qPoly i)
    ((phi pPoly qPoly).comp MvPolynomial.C) (fun j => phi pPoly qPoly (MvPolynomial.X j)) hc P
  rw [← polynomialMap_eval₂ pPoly qPoly (phi pPoly qPoly)] at h
  simpa only [hx, mul_zero, Finset.sum_const_zero] using h

lemma D_u (hp : pPoly ≠ 0) (i : Fin 4) :
    D pPoly qPoly i (u pPoly qPoly) =
      inclusion pPoly qPoly (baseD i (p pPoly)) / (3 * u pPoly qPoly ^ 2) := by
  have he := congrArg (D pPoly qPoly i) (u_cube_inclusion pPoly qPoly)
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, D_base] at he
  field_simp [u_ne_zero pPoly qPoly hp]
  linear_combination he

lemma D_v (hq : qPoly ≠ 0) (i : Fin 4) :
    D pPoly qPoly i (v pPoly qPoly) =
      inclusion pPoly qPoly (baseD i (q qPoly)) / (3 * v pPoly qPoly ^ 2) := by
  have he := congrArg (D pPoly qPoly i) (v_cube_inclusion pPoly qPoly)
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, D_base] at he
  field_simp [v_ne_zero pPoly qPoly hq]
  linear_combination he

lemma DX_v (hq : qPoly ≠ 0) (i : Fin 2) : DX pPoly qPoly i (v pPoly qPoly) = 0 := by
  have he := congrArg (DX pPoly qPoly i) (v_cube pPoly qPoly)
  rw [DX_psi] at he
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at he
  have h3 : (3 : K pPoly qPoly) ≠ 0 := by norm_num
  have he' : (3 * v pPoly qPoly ^ 2) * DX pPoly qPoly i (v pPoly qPoly) = 0 := by
    simpa only [Nat.reduceSub, Nat.cast_ofNat, ← mul_assoc] using he
  exact (mul_eq_zero.mp he').resolve_left
    (mul_ne_zero h3 (pow_ne_zero 2 (v_ne_zero pPoly qPoly hq)))

lemma DY_u (hp : pPoly ≠ 0) (i : Fin 2) : DY pPoly qPoly i (u pPoly qPoly) = 0 := by
  have he := congrArg (DY pPoly qPoly i) (u_cube pPoly qPoly)
  rw [DY_phi] at he
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at he
  have h3 : (3 : K pPoly qPoly) ≠ 0 := by norm_num
  have he' : (3 * u pPoly qPoly ^ 2) * DY pPoly qPoly i (u pPoly qPoly) = 0 := by
    simpa only [Nat.reduceSub, Nat.cast_ofNat, ← mul_assoc] using he
  exact (mul_eq_zero.mp he').resolve_left
    (mul_ne_zero h3 (pow_ne_zero 2 (u_ne_zero pPoly qPoly hp)))

/-- Product divergence when the left block carries the ordinary primitive and
the right block carries the theta primitive. -/
theorem ordinary_product_divergence_left
    (hp : pPoly ≠ 0) (hq : qPoly ≠ 0)
    (α β : K pPoly qPoly)
    (hOrdinary : ∃ bf cx cy : E (K pPoly qPoly),
      (delta bf + coefficient (DX pPoly qPoly 0) cx + coefficient (DX pPoly qPoly 1) cy =
        algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) α) ∧
      ∀ Z : Derivation ℤ (K pPoly qPoly) (K pPoly qPoly),
        (∀ P : P2, Z (phi pPoly qPoly P) = 0) → Z (u pPoly qPoly) = 0 →
        coefficient Z bf = 0 ∧ coefficient Z cx = 0 ∧ coefficient Z cy = 0)
    (hTheta : ∃ bg cr cz : E (K pPoly qPoly),
      (delta bg + coefficient (DY pPoly qPoly 0) cr + coefficient (DY pPoly qPoly 1) cz =
        algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) β * thetaRatio) ∧
      ∀ Z : Derivation ℤ (K pPoly qPoly) (K pPoly qPoly),
        (∀ P : P2, Z (psi pPoly qPoly P) = 0) → Z (v pPoly qPoly) = 0 →
        coefficient Z bg = 0 ∧ coefficient Z cr = 0 ∧ coefficient Z cz = 0)
    (hβ : ∀ i : Fin 2, DX pPoly qPoly i β = 0) :
    ∃ U : Fin 4 → K pPoly qPoly, (∑ i, D pPoly qPoly i (U i)) = α * β := by
  obtain ⟨bf, cx, cy, hf, hfk⟩ := hOrdinary
  obtain ⟨bg, cr, cz, hg, hgk⟩ := hTheta
  have hF : delta bf + ∑ i, coefficient (DX pPoly qPoly i) (![cx, cy] i) =
      algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) α := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using hf
  have hB : delta bg + ∑ i, coefficient (DY pPoly qPoly i) (![cr, cz] i) =
      algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) β * thetaRatio := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using hg
  obtain ⟨ux, uy, he⟩ := product_divergence (DX pPoly qPoly) (DY pPoly qPoly) α β bf bg
    ![cx, cy] ![cr, cz] hF hB
    (fun i => (hgk (DX pPoly qPoly i) (DX_psi pPoly qPoly i) (DX_v pPoly qPoly hq i)).1)
    (fun i => (hfk (DY pPoly qPoly i) (DY_phi pPoly qPoly i) (DY_u pPoly qPoly hp i)).1) hβ
  refine ⟨![ux 0, ux 1, uy 0, uy 1], ?_⟩
  simpa [Fin.sum_univ_four, Fin.sum_univ_two, DX, DY, add_assoc] using he

/-- Product divergence when the right block carries the ordinary primitive and
the left block carries the theta primitive. -/
theorem ordinary_product_divergence_right
    (hp : pPoly ≠ 0) (hq : qPoly ≠ 0)
    (α β : K pPoly qPoly)
    (hOrdinary : ∃ bf cr cz : E (K pPoly qPoly),
      (delta bf + coefficient (DY pPoly qPoly 0) cr + coefficient (DY pPoly qPoly 1) cz =
        algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) β) ∧
      ∀ Z : Derivation ℤ (K pPoly qPoly) (K pPoly qPoly),
        (∀ P : P2, Z (psi pPoly qPoly P) = 0) → Z (v pPoly qPoly) = 0 →
        coefficient Z bf = 0 ∧ coefficient Z cr = 0 ∧ coefficient Z cz = 0)
    (hTheta : ∃ bg cx ca : E (K pPoly qPoly),
      (delta bg + coefficient (DX pPoly qPoly 0) cx + coefficient (DX pPoly qPoly 1) ca =
        algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) α * thetaRatio) ∧
      ∀ Z : Derivation ℤ (K pPoly qPoly) (K pPoly qPoly),
        (∀ P : P2, Z (phi pPoly qPoly P) = 0) → Z (u pPoly qPoly) = 0 →
        coefficient Z bg = 0 ∧ coefficient Z cx = 0 ∧ coefficient Z ca = 0)
    (hα : ∀ i : Fin 2, DY pPoly qPoly i α = 0) :
    ∃ U : Fin 4 → K pPoly qPoly, (∑ i, D pPoly qPoly i (U i)) = α * β := by
  obtain ⟨bf, cr, cz, hf, hfk⟩ := hOrdinary
  obtain ⟨bg, cx, ca, hg, hgk⟩ := hTheta
  have hF : delta bf + ∑ i, coefficient (DY pPoly qPoly i) (![cr, cz] i) =
      algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) β := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using hf
  have hB : delta bg + ∑ i, coefficient (DX pPoly qPoly i) (![cx, ca] i) =
      algebraMap (K pPoly qPoly) (E (K pPoly qPoly)) α * thetaRatio := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using hg
  obtain ⟨uy, ux, he⟩ := product_divergence (DY pPoly qPoly) (DX pPoly qPoly) β α bf bg
    ![cr, cz] ![cx, ca] hF hB
    (fun i => (hgk (DY pPoly qPoly i) (DY_phi pPoly qPoly i) (DY_u pPoly qPoly hp i)).1)
    (fun i => (hfk (DX pPoly qPoly i) (DX_psi pPoly qPoly i) (DX_v pPoly qPoly hq i)).1) hα
  refine ⟨![ux 0, ux 1, uy 0, uy 1], ?_⟩
  simpa [Fin.sum_univ_four, Fin.sum_univ_two, DX, DY, add_assoc, add_comm, add_left_comm,
    mul_comm] using he

def weight (m n : ℕ) : K pPoly qPoly := u pPoly qPoly ^ m * v pPoly qPoly ^ n

def connection (m n : ℕ) (i : Fin 4) : F :=
  -((m : F) / (3 * p pPoly)) * baseD i (p pPoly) -
    ((n : F) / (3 * q qPoly)) * baseD i (q qPoly)

lemma D_u_pow (hp : pPoly ≠ 0) (m : ℕ) (i : Fin 4) :
    D pPoly qPoly i (u pPoly qPoly ^ m) =
      (m : K pPoly qPoly) * u pPoly qPoly ^ m *
        inclusion pPoly qPoly (baseD i (p pPoly)) / (3 * inclusion pPoly qPoly (p pPoly)) := by
  cases m with
  | zero => simp
  | succ m =>
    have hu : u pPoly qPoly ≠ 0 := u_ne_zero pPoly qPoly hp
    have h3 : u pPoly qPoly ^ 3 = inclusion pPoly qPoly (p pPoly) := u_cube_inclusion pPoly qPoly
    simp only [Derivation.leibniz_pow, D_u pPoly qPoly hp, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel, ← h3]
    field_simp [hu]
    ring

lemma D_v_pow (hq : qPoly ≠ 0) (n : ℕ) (i : Fin 4) :
    D pPoly qPoly i (v pPoly qPoly ^ n) =
      (n : K pPoly qPoly) * v pPoly qPoly ^ n *
        inclusion pPoly qPoly (baseD i (q qPoly)) / (3 * inclusion pPoly qPoly (q qPoly)) := by
  cases n with
  | zero => simp
  | succ n =>
    have hv : v pPoly qPoly ≠ 0 := v_ne_zero pPoly qPoly hq
    have h3 : v pPoly qPoly ^ 3 = inclusion pPoly qPoly (q qPoly) := v_cube_inclusion pPoly qPoly
    simp only [Derivation.leibniz_pow, D_v pPoly qPoly hq, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel, ← h3]
    field_simp [hv]
    ring

lemma weight_connection (hp : pPoly ≠ 0) (hq : qPoly ≠ 0) (m n : ℕ) (i : Fin 4) :
    D pPoly qPoly i (weight pPoly qPoly m n) +
      weight pPoly qPoly m n * inclusion pPoly qPoly (connection pPoly qPoly m n i) = 0 := by
  have hp' : inclusion pPoly qPoly (p pPoly) ≠ 0 :=
    (_root_.map_ne_zero (inclusion pPoly qPoly)).mpr (p_ne_zero pPoly hp)
  have hq' : inclusion pPoly qPoly (q qPoly) ≠ 0 :=
    (_root_.map_ne_zero (inclusion pPoly qPoly)).mpr (q_ne_zero qPoly hq)
  simp only [weight, connection, Derivation.leibniz, D_u_pow pPoly qPoly hp,
    D_v_pow pPoly qPoly hq, smul_eq_mul, map_sub, map_neg, map_mul, map_div₀, map_natCast,
    map_ofNat]
  field_simp [hp', hq']
  ring

/-- Multiply an ordinary divergence primitive in `K` by `u^m * v^n` and descend
the resulting weighted first-order equation to `F` by normalized trace. -/
theorem weighted_divergence_of_ordinary
    (hp : pPoly ≠ 0) (hq : qPoly ≠ 0) (m n : ℕ)
    (src : F) (sK : K pPoly qPoly)
    (hOrd : ∃ U : Fin 4 → K pPoly qPoly, (∑ i, D pPoly qPoly i (U i)) = sK)
    (hSrc : weight pPoly qPoly m n * sK = inclusion pPoly qPoly src) :
    ∃ W : Fin 4 → F,
      (∑ i, (baseD i (W i) + W i * connection pPoly qPoly m n i)) = src := by
  obtain ⟨U, hU⟩ := hOrd
  let V : Fin 4 → K pPoly qPoly := fun i => weight pPoly qPoly m n * U i
  have hV (i : Fin 4) :
      D pPoly qPoly i (V i) + V i * inclusion pPoly qPoly (connection pPoly qPoly m n i) =
        weight pPoly qPoly m n * D pPoly qPoly i (U i) := by
    dsimp [V]
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination U i * weight_connection pPoly qPoly hp hq m n i
  have he :
      (∑ i, (D pPoly qPoly i (V i) +
        V i * algebraMap F (K pPoly qPoly) (connection pPoly qPoly m n i))) =
      algebraMap F (K pPoly qPoly) src := by
    change (∑ i, (D pPoly qPoly i (V i) +
      V i * inclusion pPoly qPoly (connection pPoly qPoly m n i))) = inclusion pPoly qPoly src
    rw [Finset.sum_congr rfl (fun i _ => hV i)]
    rw [← Finset.mul_sum, hU, hSrc]
  refine ⟨fun i => Algebra.normalizedTrace F (K pPoly qPoly) (V i), ?_⟩
  exact finiteNormalizedTrace_firstOrder baseD (D pPoly qPoly) (D_base pPoly qPoly)
    (connection pPoly qPoly m n) src V he

end Splitting

end EllipticCompanions.ProductSplitting
