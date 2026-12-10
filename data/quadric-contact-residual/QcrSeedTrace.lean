import Proposal.QcrMonomials
import Proposal.QcrPfaffianSeed
import Mathlib.Algebra.Field.ZMod
import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.ProjectiveResidue

/-!
# Seed arithmetic and Artinian reduction for the direct trace calculation

The imported integer seed is used without changing its parameter or Pfaffian conventions.
The module certifies elimination by the fixed hyperplanes, two independent kernel tangents,
and the Artinian socle calculation modulo 109 using explicit sparse witnesses.
The geometric contraction cocycle, its projective trace comparison, and specialization
of that trace to characteristic zero remain separate obligations.
-/

set_option autoImplicit false

namespace QcrSeedTrace

open MvPolynomial Matrix
open scoped BigOperators

abbrev k := ZMod 109

instance k_prime : Fact (Nat.Prime 109) := ⟨by decide +kernel⟩
abbrev S6 (R : Type*) [CommRing R] := MvPolynomial (Fin 6) R
abbrev S4 (R : Type*) [CommRing R] := MvPolynomial (Fin 4) R

noncomputable section

variable {R : Type*} [CommRing R]

/-- The first of the two fixed hyperplanes. -/
def ell0 : S6 R := X 0 + X 2 + X 4

/-- The second of the two fixed hyperplanes. -/
def ell1 : S6 R := X 1 + X 3 + X 5

/-- Eliminate the first two variables, retaining `x₂, y₀, y₁, y₂`. -/
def eliminate : S6 R →ₐ[R] S4 R :=
  aeval ![-(X 0 + X 2), -(X 1 + X 3), X 0, X 1, X 2, X 3]

@[simp] theorem eliminate_X (i : Fin 6) :
    eliminate (X i : S6 R) = ![-(X 0 + X 2), -(X 1 + X 3), X 0, X 1, X 2, X 3] i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem eliminate_C (r : R) : eliminate (C r : S6 R) = C r :=
  MvPolynomial.aeval_C _ _

@[simp] theorem eliminate_ofNat (n : ℕ) [n.AtLeastTwo] :
    eliminate (ofNat(n) : S6 R) = (ofNat(n) : S4 R) := map_ofNat _ n

@[simp] theorem C4_ofNat (n : ℕ) [n.AtLeastTwo] :
    (C (ofNat(n) : R) : S4 R) = ofNat(n) := map_ofNat _ n

@[simp] theorem eliminate_ell0 : eliminate (ell0 : S6 R) = 0 := by
  simp [eliminate, ell0]

@[simp] theorem eliminate_ell1 : eliminate (ell1 : S6 R) = 0 := by
  simp [eliminate, ell1]

/-- The hyperplane ideal over an arbitrary coefficient ring. -/
def hyperplaneIdeal : Ideal (S6 R) := Ideal.span {ell0, ell1}

/-- Inclusion of the four retained coordinates. -/
def include4 : S4 R →ₐ[R] S6 R := aeval ![X 2, X 3, X 4, X 5]

private theorem eliminate_hyperplaneIdeal (f : S6 R) (hf : f ∈ hyperplaneIdeal) :
    eliminate f = 0 := by
  have h : hyperplaneIdeal ≤ RingHom.ker (eliminate : S6 R →ₐ[R] S4 R) := by
    rw [hyperplaneIdeal, Ideal.span_le]
    intro f hf
    rcases (Set.mem_insert_iff.mp hf) with rfl | hf
    · exact eliminate_ell0
    · exact Set.mem_singleton_iff.mp hf ▸ eliminate_ell1
  exact h hf

/-- Elimination descends to the quotient by the two hyperplanes. -/
def quotientEliminate : (S6 R ⧸ hyperplaneIdeal) →ₐ[R] S4 R :=
  Ideal.Quotient.liftₐ _ eliminate eliminate_hyperplaneIdeal

@[simp] theorem quotientEliminate_mk (f : S6 R) :
    quotientEliminate (Ideal.Quotient.mk hyperplaneIdeal f) = eliminate f := rfl

/-- The inverse map is induced by the four retained coordinate functions. -/
def quotientInclude : S4 R →ₐ[R] (S6 R ⧸ hyperplaneIdeal) :=
  (Ideal.Quotient.mkₐ R hyperplaneIdeal).comp include4

private theorem quotientEliminate_include :
    (quotientEliminate.comp quotientInclude : S4 R →ₐ[R] S4 R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [quotientInclude, include4, eliminate]

private theorem quotientInclude_eliminate :
    (quotientInclude.comp quotientEliminate :
      (S6 R ⧸ hyperplaneIdeal) →ₐ[R] (S6 R ⧸ hyperplaneIdeal)) = AlgHom.id R _ := by
  let π := Ideal.Quotient.mkₐ R (hyperplaneIdeal (R := R))
  have h0 : π (ell0 : S6 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have h1 : π (ell1 : S6 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h : (quotientInclude.comp quotientEliminate).comp π = π := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp [quotientInclude, include4, eliminate, π, ell0, ell1] at *
    · linear_combination -h0
    · linear_combination -h1
  ext q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact DFunLike.congr_fun h f

/-- Canonical elimination equivalence; no field or characteristic hypothesis is needed. -/
def hyperplaneQuotientEquiv : (S6 R ⧸ hyperplaneIdeal) ≃ₐ[R] S4 R :=
  AlgEquiv.ofAlgHom quotientEliminate quotientInclude
    quotientEliminate_include quotientInclude_eliminate

end

section Tangents

open QcrPfaffianSeed

/-- The differential of the specified parameter map, reduced modulo 109. -/
def seedDifferential : Matrix (Fin 40) (Fin 42) k :=
  (dPhi tinySeedZ).map (Int.castRingHom k)

/-- Contribution of the two columns omitted from the certified invertible minor. -/
def freeColumn (a b : k) : Fin 40 → k :=
  fun i ↦ seedDifferential i 40 * a + seedDifferential i 41 * b

/-- Kernel tangent with prescribed `dR₃ = a` and `ds = b`. -/
def kernelTangent (a b : k) : Fin 42 → k :=
  Fin.snoc (Fin.snoc (-(invM109 *ᵥ freeColumn a b)) a) b

theorem kernelTangent_mem (a b : k) : seedDifferential *ᵥ kernelTangent a b = 0 := by
  have hw : (dPhi_sub_Z.map (Int.castRingHom k)) *ᵥ
      (-(invM109 *ᵥ freeColumn a b)) = -freeColumn a b := by
    rw [mulVec_neg, mulVec_mulVec, seed_dPhi_mul_inv, one_mulVec]
  funext i
  change (∑ j : Fin 42, seedDifferential i j * kernelTangent a b j) = 0
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [kernelTangent, Fin.snoc_castSucc, Fin.snoc_last]
  change ((dPhi_sub_Z.map (Int.castRingHom k)) *ᵥ
    (-(invM109 *ᵥ freeColumn a b))) i +
      seedDifferential i 40 * a + seedDifferential i 41 * b = 0
  rw [hw]
  simp [freeColumn]

/-- First tangent: the free `R₃` direction, corrected in the first forty coordinates. -/
def v1 : Fin 42 → k := kernelTangent 1 0

/-- Second tangent: the free `s` direction, corrected in the first forty coordinates. -/
def v2 : Fin 42 → k := kernelTangent 0 1

theorem v1_mem : seedDifferential *ᵥ v1 = 0 := kernelTangent_mem 1 0

theorem v2_mem : seedDifferential *ᵥ v2 = 0 := kernelTangent_mem 0 1

@[simp] theorem kernelTangent_R3 (a b : k) : kernelTangent a b 40 = a := rfl

@[simp] theorem kernelTangent_s (a b : k) : kernelTangent a b 41 = b := rfl

/-- The two prescribed free coordinates also certify independence. -/
theorem tangents_independent {a b : k} (h : a • v1 + b • v2 = 0) : a = 0 ∧ b = 0 := by
  have h40 := congrFun h 40
  have h41 := congrFun h 41
  simpa [v1, v2, Pi.add_apply, Pi.smul_apply] using And.intro h40 h41

end Tangents

section Sparse

/-- Four exponents in the retained coordinate order. -/
abbrev E4 := ℕ × ℕ × ℕ × ℕ

/-- Sparse coefficient lists; duplicate exponent tuples are allowed. -/
abbrev Sparse4 := List (E4 × k)

def totalExp (a : E4) : ℕ := a.1 + a.2.1 + a.2.2.1 + a.2.2.2

def addExp (a b : E4) : E4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

noncomputable def exp4 (a : E4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a.1, a.2.1, a.2.2.1, a.2.2.2]

private theorem exp4_add (a b : E4) : exp4 (addExp a b) = exp4 a + exp4 b := by
  ext i
  fin_cases i <;> rfl

noncomputable def sparsePoly (p : Sparse4) : S4 k :=
  (p.map (fun t ↦ monomial (exp4 t.1) t.2)).sum

/-- Packing is used only to sort; checker soundness does not assume injectivity. -/
def sortKey (a : E4) : ℕ := a.1 + 10 * (a.2.1 + 10 * (a.2.2.1 + 10 * a.2.2.2))

def compressAux (a : E4) (c : k) : Sparse4 → Sparse4
  | [] => [(a, c)]
  | (b, d) :: p =>
    if a = b then compressAux a (c + d) p else (a, c) :: compressAux b d p

def compress : Sparse4 → Sparse4
  | [] => []
  | (a, c) :: p => compressAux a c p

def mergeTerms : ℕ → Sparse4 → Sparse4 → Sparse4
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, a :: p, b :: q =>
    if sortKey a.1 ≤ sortKey b.1 then a :: mergeTerms n p (b :: q)
    else b :: mergeTerms n (a :: p) q

def sortTerms : ℕ → Sparse4 → Sparse4
  | 0, p => p
  | n + 1, p =>
    if p.length ≤ 1 then p else
      mergeTerms p.length (sortTerms n (p.take (p.length / 2)))
        (sortTerms n (p.drop (p.length / 2)))

def normalize (p : Sparse4) : Sparse4 := compress (sortTerms 16 p)

def sparseNeg (p : Sparse4) : Sparse4 := p.map (fun t ↦ (t.1, -t.2))

def sparseMul (p q : Sparse4) : Sparse4 :=
  p.flatMap (fun a ↦ q.map (fun b ↦ (addExp a.1 b.1, a.2 * b.2)))

def checkZero (p : Sparse4) : Bool := (normalize p).all (fun t ↦ t.2 == 0)

private theorem sparsePoly_cons (a : E4) (c : k) (p : Sparse4) :
    sparsePoly ((a, c) :: p) = monomial (exp4 a) c + sparsePoly p := rfl

private theorem sparsePoly_append (p q : Sparse4) :
    sparsePoly (p ++ q) = sparsePoly p + sparsePoly q := by
  simp [sparsePoly]

private theorem sparsePoly_compressAux (a : E4) (c : k) (p : Sparse4) :
    sparsePoly (compressAux a c p) = monomial (exp4 a) c + sparsePoly p := by
  induction p generalizing a c with
  | nil => simp [compressAux, sparsePoly]
  | cons t p ih =>
    rcases t with ⟨b, d⟩
    by_cases hab : a = b
    · subst b
      simp [compressAux, sparsePoly_cons, ih, map_add, add_assoc]
    · simp [compressAux, hab, sparsePoly_cons, ih]

private theorem sparsePoly_compress (p : Sparse4) : sparsePoly (compress p) = sparsePoly p := by
  cases p with
  | nil => rfl
  | cons t p => exact sparsePoly_compressAux t.1 t.2 p

private theorem sparsePoly_mergeTerms (n : ℕ) (p q : Sparse4) :
    sparsePoly (mergeTerms n p q) = sparsePoly p + sparsePoly q := by
  induction n generalizing p q with
  | zero => exact sparsePoly_append p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms, sparsePoly]
    | cons a p =>
      cases q with
      | nil => simp [mergeTerms, sparsePoly]
      | cons b q =>
        rcases a with ⟨a, c⟩
        rcases b with ⟨b, d⟩
        simp only [mergeTerms]
        split <;> simp [sparsePoly_cons, ih, add_assoc, add_left_comm]

private theorem sparsePoly_sortTerms (n : ℕ) (p : Sparse4) :
    sparsePoly (sortTerms n p) = sparsePoly p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [sortTerms]
    split
    · rfl
    · rw [sparsePoly_mergeTerms, ih, ih, ← sparsePoly_append, List.take_append_drop]

private theorem sparsePoly_normalize (p : Sparse4) : sparsePoly (normalize p) = sparsePoly p := by
  rw [normalize, sparsePoly_compress, sparsePoly_sortTerms]

private theorem sparsePoly_neg (p : Sparse4) : sparsePoly (sparseNeg p) = -sparsePoly p := by
  simp [sparseNeg, sparsePoly, List.map_map, Function.comp_def, List.sum_neg]

private theorem sparsePoly_mul (p q : Sparse4) :
    sparsePoly (sparseMul p q) = sparsePoly p * sparsePoly q := by
  induction p with
  | nil => simp [sparseMul, sparsePoly]
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    simp only [sparseMul, List.flatMap_cons, sparsePoly_append, sparsePoly_cons]
    change sparsePoly (q.map (fun b ↦ (addExp a b.1, c * b.2))) +
      sparsePoly (sparseMul p q) = _
    rw [ih]
    suffices sparsePoly (q.map (fun b ↦ (addExp a b.1, c * b.2))) =
        monomial (exp4 a) c * sparsePoly q by rw [this, add_mul]
    clear ih
    induction q with
    | nil => simp [sparsePoly]
    | cons t q ihq =>
      rcases t with ⟨b, d⟩
      simp only [List.map_cons, sparsePoly_cons, ihq, mul_add, monomial_mul_monomial, exp4_add]

/-- The list checker proves a polynomial identity in the actual polynomial ring. -/
theorem checkZero_sound (p : Sparse4) (h : checkZero p = true) : sparsePoly p = 0 := by
  rw [← sparsePoly_normalize]
  have ht : ∀ t ∈ normalize p, t.2 = 0 := by simpa [checkZero, List.all_eq_true] using h
  simp only [sparsePoly]
  apply List.sum_eq_zero
  intro f hf
  obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hf
  rw [ht t htmem, map_zero]

/-- Checked equality, including duplicate and zero coefficients. -/
theorem sparseEq_sound (p q : Sparse4) (h : checkZero (p ++ sparseNeg q) = true) :
    sparsePoly p = sparsePoly q := by
  have he := checkZero_sound _ h
  rw [sparsePoly_append, sparsePoly_neg] at he
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)

end Sparse

section Triangular

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- A triangular relation certificate with no surviving row forces vanishing. -/
theorem triangular_zero {n : ℕ} (B : Fin n → M) (row : Fin n → List (Fin n × k))
    (hlt : ∀ i t, t ∈ row i → t.1 < i)
    (hrow : ∀ i, B i = ((row i).map (fun t ↦ t.2 • B t.1)).sum) : ∀ i, B i = 0 := by
  apply Fin.strong_induction_on
  intro i ih
  rw [hrow]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  rw [ih t.1 (hlt i t ht), smul_zero]

/-- A single surviving row determines every class by its normalized coefficient. -/
theorem triangular_socle {n : ℕ} (B : Fin (n + 1) → M)
    (row : Fin (n + 1) → List (Fin (n + 1) × k)) (lam : Fin (n + 1) → k)
    (hlt : ∀ i t, t ∈ row i → t.1 < i)
    (hrow : ∀ i, i ≠ 0 → B i = ((row i).map (fun t ↦ t.2 • B t.1)).sum)
    (hlam : ∀ i, i ≠ 0 → lam i = ((row i).map (fun t ↦ t.2 * lam t.1)).sum)
    (hzero : lam 0 = 1) : ∀ i, B i = lam i • B 0 := by
  apply Fin.strong_induction_on
  intro i ih
  by_cases hi : i = 0
  · subst i
    rw [hzero, one_smul]
  · rw [hrow i hi, hlam i hi, List.sum_smul, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [Function.comp_apply, ih t.1 (hlt i t ht), mul_smul]

end Triangular

section ArtinianData

/-- The six reduced seed equations, in the signed Pfaffian convention. -/
def gen4Sparse : Fin 6 → Sparse4 :=
  fun i ↦
    if i.val < 3 then
      if i.val < 1 then
        [((4, 0, 0, 0), 108), ((3, 1, 0, 0), 104), ((2, 2, 0, 0), 23), ((1, 3, 0, 0), 95), ((0, 4,
          0, 0), 91), ((3, 0, 1, 0), 28), ((2, 1, 1, 0), 81), ((1, 2, 1, 0), 102), ((0, 3, 1, 0),
          91), ((2, 0, 2, 0), 27), ((1, 1, 2, 0), 77), ((0, 2, 2, 0), 82), ((1, 0, 3, 0), 89), ((0,
          1, 3, 0), 91), ((0, 0, 4, 0), 91), ((3, 0, 0, 1), 108), ((2, 1, 0, 1), 11), ((1, 2, 0, 1),
          89), ((0, 3, 0, 1), 57), ((2, 0, 1, 1), 96), ((1, 1, 1, 1), 59), ((0, 2, 1, 1), 87), ((1,
          0, 2, 1), 99), ((0, 1, 2, 1), 62), ((0, 0, 3, 1), 105), ((2, 0, 0, 2), 99), ((1, 1, 0, 2),
          94), ((0, 2, 0, 2), 95), ((1, 0, 1, 2), 107), ((0, 1, 1, 2), 89), ((0, 0, 2, 2), 10), ((1,
          0, 0, 3), 103), ((0, 1, 0, 3), 22), ((0, 0, 1, 3), 100), ((0, 0, 0, 4), 7)]
      else
        if i.val < 2 then
          [((4, 0, 0, 0), 100), ((3, 1, 0, 0), 1), ((2, 2, 0, 0), 49), ((1, 3, 0, 0), 98), ((0, 4,
            0, 0), 103), ((3, 0, 1, 0), 36), ((2, 1, 1, 0), 93), ((1, 2, 1, 0), 38), ((0, 3, 1, 0),
            100), ((2, 0, 2, 0), 85), ((1, 1, 2, 0), 86), ((0, 2, 2, 0), 106), ((1, 0, 3, 0), 34),
            ((0, 1, 3, 0), 100), ((0, 0, 4, 0), 103), ((3, 0, 0, 1), 5), ((2, 1, 0, 1), 62), ((1, 2,
            0, 1), 104), ((0, 3, 0, 1), 51), ((2, 0, 1, 1), 5), ((1, 1, 1, 1), 1), ((0, 2, 1, 1),
            105), ((1, 0, 2, 1), 5), ((0, 1, 2, 1), 65), ((0, 0, 3, 1), 2), ((2, 0, 0, 2), 30), ((1,
            1, 0, 2), 100), ((0, 2, 0, 2), 22), ((1, 0, 1, 2), 1), ((0, 1, 1, 2), 4), ((0, 0, 2, 2),
            83), ((0, 1, 0, 3), 47), ((0, 0, 1, 3), 9), ((0, 0, 0, 4), 3)]
        else
          [((4, 0, 0, 0), 7), ((3, 1, 0, 0), 1), ((2, 2, 0, 0), 63), ((1, 3, 0, 0), 12), ((0, 4, 0,
            0), 29), ((3, 0, 1, 0), 51), ((2, 1, 1, 0), 20), ((1, 2, 1, 0), 2), ((0, 3, 1, 0), 12),
            ((2, 0, 2, 0), 20), ((1, 1, 2, 0), 26), ((0, 2, 2, 0), 58), ((1, 0, 3, 0), 2), ((0, 1,
            3, 0), 12), ((0, 0, 4, 0), 29), ((3, 0, 0, 1), 106), ((2, 1, 0, 1), 71), ((1, 2, 0, 1),
            10), ((0, 3, 0, 1), 5), ((2, 0, 1, 1), 1), ((1, 1, 1, 1), 81), ((0, 2, 1, 1), 10), ((0,
            1, 2, 1), 5), ((2, 0, 0, 2), 9), ((1, 1, 0, 2), 11), ((0, 2, 0, 2), 3), ((1, 0, 1, 2),
            58), ((0, 1, 1, 2), 4), ((0, 0, 2, 2), 43), ((1, 0, 0, 3), 2), ((0, 1, 0, 3), 23), ((0,
            0, 1, 3), 106), ((0, 0, 0, 4), 60)]
    else
      if i.val < 4 then
        [((4, 0, 0, 0), 95), ((3, 1, 0, 0), 13), ((2, 2, 0, 0), 67), ((1, 3, 0, 0), 10), ((0, 4, 0,
          0), 105), ((3, 0, 1, 0), 63), ((2, 1, 1, 0), 39), ((1, 2, 1, 0), 83), ((0, 3, 1, 0), 20),
          ((2, 0, 2, 0), 56), ((1, 1, 2, 0), 44), ((0, 2, 2, 0), 98), ((1, 0, 3, 0), 87), ((0, 1, 3,
          0), 20), ((0, 0, 4, 0), 105), ((3, 0, 0, 1), 102), ((2, 1, 0, 1), 76), ((1, 2, 0, 1), 1),
          ((0, 3, 0, 1), 6), ((1, 1, 1, 1), 90), ((0, 2, 1, 1), 16), ((1, 0, 2, 1), 15), ((0, 1, 2,
          1), 4), ((0, 0, 3, 1), 10), ((2, 0, 0, 2), 83), ((1, 1, 0, 2), 7), ((0, 2, 0, 2), 23),
          ((1, 0, 1, 2), 87), ((0, 1, 1, 2), 12), ((0, 0, 2, 2), 7), ((0, 1, 0, 3), 36), ((0, 0, 1,
          3), 7), ((0, 0, 0, 4), 18)]
      else
        if i.val < 5 then
          [((4, 0, 0, 0), 8), ((3, 1, 0, 0), 101), ((2, 2, 0, 0), 36), ((1, 3, 0, 0), 97), ((0, 4,
            0, 0), 62), ((3, 0, 1, 0), 48), ((2, 1, 1, 0), 78), ((1, 2, 1, 0), 32), ((0, 3, 1, 0),
            93), ((2, 0, 2, 0), 11), ((1, 1, 2, 0), 73), ((0, 2, 2, 0), 12), ((1, 0, 3, 0), 33),
            ((0, 1, 3, 0), 93), ((0, 0, 4, 0), 62), ((3, 0, 0, 1), 5), ((2, 1, 0, 1), 24), ((1, 2,
            0, 1), 102), ((0, 3, 0, 1), 106), ((2, 0, 1, 1), 108), ((1, 1, 1, 1), 9), ((0, 2, 1, 1),
            97), ((1, 0, 2, 1), 102), ((0, 1, 2, 1), 101), ((0, 0, 3, 1), 105), ((2, 0, 0, 2), 10),
            ((1, 1, 0, 2), 97), ((0, 2, 0, 2), 2), ((1, 0, 1, 2), 65), ((0, 1, 1, 2), 94), ((0, 0,
            2, 2), 61), ((1, 0, 0, 3), 1), ((0, 1, 0, 3), 64), ((0, 0, 1, 3), 102), ((0, 0, 0, 4),
            22)]
        else
          [((2, 0, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 0, 1, 0), 2), ((0, 0, 2, 0), 108), ((0, 1, 0,
            1), 4), ((0, 0, 0, 2), 2)]

/-- Thirty exact reduction relations over the specified residue field. -/
def groebnerSparse : Fin 30 → Sparse4 :=
  fun i ↦
    if i.val < 15 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            [((2, 0, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 0, 1, 0), 2), ((0, 0, 2, 0), 108), ((0, 1,
              0, 1), 4), ((0, 0, 0, 2), 2)]
          else
            if i.val < 2 then
              [((1, 1, 2, 0), 1), ((0, 2, 2, 0), 98), ((1, 0, 3, 0), 91), ((0, 1, 3, 0), 14), ((0,
                0, 4, 0), 82), ((1, 2, 0, 1), 73), ((0, 3, 0, 1), 56), ((1, 1, 1, 1), 86), ((1, 0,
                2, 1), 28), ((0, 1, 2, 1), 48), ((0, 0, 3, 1), 94), ((1, 1, 0, 2), 39), ((0, 2, 0,
                2), 69), ((1, 0, 1, 2), 51), ((0, 1, 1, 2), 21), ((0, 0, 2, 2), 73), ((1, 0, 0, 3),
                71), ((0, 1, 0, 3), 61), ((0, 0, 1, 3), 9), ((0, 0, 0, 4), 24)]
            else
              [((0, 3, 1, 0), 1), ((0, 2, 2, 0), 97), ((1, 0, 3, 0), 75), ((0, 1, 3, 0), 64), ((0,
                0, 4, 0), 104), ((1, 2, 0, 1), 65), ((0, 3, 0, 1), 99), ((1, 1, 1, 1), 46), ((0, 2,
                1, 1), 34), ((1, 0, 2, 1), 56), ((0, 1, 2, 1), 40), ((0, 0, 3, 1), 16), ((1, 1, 0,
                2), 67), ((0, 2, 0, 2), 28), ((1, 0, 1, 2), 56), ((0, 1, 1, 2), 93), ((0, 0, 2, 2),
                82), ((1, 0, 0, 3), 90), ((0, 1, 0, 3), 21), ((0, 0, 1, 3), 6), ((0, 0, 0, 4), 18)]
        else
          if i.val < 5 then
            if i.val < 4 then
              [((1, 2, 1, 0), 1), ((0, 2, 2, 0), 79), ((1, 0, 3, 0), 83), ((0, 1, 3, 0), 6), ((0, 0,
                4, 0), 63), ((1, 2, 0, 1), 98), ((0, 3, 0, 1), 37), ((1, 1, 1, 1), 77), ((0, 2, 1,
                1), 54), ((1, 0, 2, 1), 94), ((0, 1, 2, 1), 3), ((0, 0, 3, 1), 49), ((1, 1, 0, 2),
                83), ((0, 2, 0, 2), 22), ((1, 0, 1, 2), 22), ((0, 1, 1, 2), 91), ((0, 0, 2, 2), 8),
                ((1, 0, 0, 3), 78), ((0, 1, 0, 3), 74), ((0, 0, 1, 3), 95), ((0, 0, 0, 4), 5)]
            else
              [((0, 4, 0, 0), 1), ((0, 2, 2, 0), 7), ((1, 0, 3, 0), 100), ((0, 1, 3, 0), 5), ((0, 0,
                4, 0), 96), ((1, 2, 0, 1), 9), ((0, 3, 0, 1), 22), ((1, 1, 1, 1), 5), ((0, 2, 1, 1),
                45), ((1, 0, 2, 1), 42), ((0, 1, 2, 1), 61), ((0, 0, 3, 1), 59), ((1, 1, 0, 2), 51),
                ((0, 2, 0, 2), 33), ((1, 0, 1, 2), 59), ((0, 1, 1, 2), 94), ((0, 0, 2, 2), 60), ((1,
                0, 0, 3), 65), ((0, 1, 0, 3), 69), ((0, 0, 1, 3), 61), ((0, 0, 0, 4), 11)]
          else
            if i.val < 6 then
              [((1, 3, 0, 0), 1), ((0, 2, 2, 0), 91), ((1, 0, 3, 0), 75), ((0, 1, 3, 0), 92), ((0,
                0, 4, 0), 80), ((1, 2, 0, 1), 90), ((0, 3, 0, 1), 20), ((1, 1, 1, 1), 13), ((0, 2,
                1, 1), 12), ((1, 0, 2, 1), 14), ((0, 1, 2, 1), 94), ((0, 0, 3, 1), 4), ((1, 1, 0,
                2), 76), ((0, 2, 0, 2), 55), ((1, 0, 1, 2), 25), ((0, 1, 1, 2), 13), ((0, 0, 2, 2),
                4), ((1, 0, 0, 3), 91), ((0, 1, 0, 3), 96), ((0, 0, 1, 3), 51), ((0, 0, 0, 4), 90)]
            else
              [((0, 0, 4, 1), 1), ((1, 2, 0, 2), 39), ((0, 3, 0, 2), 61), ((1, 1, 1, 2), 66), ((0,
                2, 1, 2), 108), ((1, 0, 2, 2), 6), ((0, 1, 2, 2), 1), ((0, 0, 3, 2), 59), ((1, 1, 0,
                3), 54), ((0, 2, 0, 3), 33), ((1, 0, 1, 3), 31), ((0, 1, 1, 3), 13), ((0, 0, 2, 3),
                54), ((1, 0, 0, 4), 86), ((0, 1, 0, 4), 11), ((0, 0, 1, 4), 7), ((0, 0, 0, 5), 39)]
      else
        if i.val < 11 then
          if i.val < 9 then
            if i.val < 8 then
              [((0, 1, 3, 1), 1), ((1, 2, 0, 2), 51), ((0, 3, 0, 2), 22), ((1, 1, 1, 2), 6), ((0, 2,
                1, 2), 87), ((1, 0, 2, 2), 63), ((0, 1, 2, 2), 92), ((0, 0, 3, 2), 38), ((1, 1, 0,
                3), 57), ((0, 2, 0, 3), 81), ((1, 0, 1, 3), 56), ((0, 1, 1, 3), 73), ((0, 0, 2, 3),
                82), ((1, 0, 0, 4), 12), ((0, 1, 0, 4), 98), ((0, 0, 1, 4), 45), ((0, 0, 0, 5), 37)]
            else
              [((1, 0, 3, 1), 1), ((1, 2, 0, 2), 25), ((0, 3, 0, 2), 80), ((1, 1, 1, 2), 46), ((0,
                2, 1, 2), 59), ((1, 0, 2, 2), 88), ((0, 1, 2, 2), 101), ((0, 0, 3, 2), 39), ((1, 1,
                0, 3), 70), ((0, 2, 0, 3), 99), ((1, 0, 1, 3), 55), ((0, 1, 1, 3), 87), ((0, 0, 2,
                3), 108), ((1, 0, 0, 4), 12), ((0, 1, 0, 4), 45), ((0, 0, 1, 4), 92), ((0, 0, 0, 5),
                30)]
          else
            if i.val < 10 then
              [((0, 2, 2, 1), 1), ((1, 2, 0, 2), 106), ((0, 3, 0, 2), 70), ((1, 1, 1, 2), 99), ((0,
                2, 1, 2), 90), ((1, 0, 2, 2), 14), ((0, 1, 2, 2), 58), ((0, 0, 3, 2), 29), ((1, 1,
                0, 3), 108), ((0, 2, 0, 3), 62), ((1, 0, 1, 3), 49), ((0, 1, 1, 3), 67), ((0, 0, 2,
                3), 24), ((1, 0, 0, 4), 86), ((0, 1, 0, 4), 107), ((0, 0, 1, 4), 83), ((0, 0, 0, 5),
                91)]
            else
              [((0, 0, 5, 0), 1), ((1, 2, 0, 2), 95), ((0, 3, 0, 2), 40), ((1, 1, 1, 2), 4), ((0, 2,
                1, 2), 30), ((1, 0, 2, 2), 107), ((0, 1, 2, 2), 45), ((0, 0, 3, 2), 44), ((1, 1, 0,
                3), 44), ((0, 2, 0, 3), 26), ((1, 0, 1, 3), 39), ((0, 1, 1, 3), 96), ((0, 0, 2, 3),
                89), ((1, 0, 0, 4), 16), ((0, 1, 0, 4), 24), ((0, 0, 1, 4), 77), ((0, 0, 0, 5),
                107)]
        else
          if i.val < 13 then
            if i.val < 12 then
              [((0, 1, 4, 0), 1), ((1, 2, 0, 2), 53), ((0, 3, 0, 2), 42), ((1, 1, 1, 2), 70), ((0,
                2, 1, 2), 69), ((1, 0, 2, 2), 26), ((0, 1, 2, 2), 22), ((0, 0, 3, 2), 65), ((1, 1,
                0, 3), 76), ((0, 2, 0, 3), 25), ((1, 0, 1, 3), 100), ((0, 1, 1, 3), 72), ((0, 0, 2,
                3), 94), ((1, 0, 0, 4), 23), ((0, 1, 0, 4), 44), ((0, 0, 1, 4), 7), ((0, 0, 0, 5),
                31)]
            else
              [((1, 0, 4, 0), 1), ((1, 2, 0, 2), 15), ((0, 3, 0, 2), 60), ((1, 1, 1, 2), 34), ((0,
                2, 1, 2), 91), ((1, 0, 2, 2), 26), ((0, 1, 2, 2), 17), ((0, 0, 3, 2), 12), ((1, 1,
                0, 3), 45), ((0, 2, 0, 3), 16), ((1, 0, 1, 3), 65), ((0, 1, 1, 3), 38), ((0, 0, 2,
                3), 52), ((1, 0, 0, 4), 22), ((0, 1, 0, 4), 47), ((0, 0, 1, 4), 97), ((0, 0, 0, 5),
                3)]
          else
            if i.val < 14 then
              [((0, 2, 3, 0), 1), ((1, 2, 0, 2), 106), ((0, 3, 0, 2), 82), ((1, 1, 1, 2), 22), ((0,
                2, 1, 2), 92), ((1, 0, 2, 2), 41), ((0, 1, 2, 2), 12), ((0, 0, 3, 2), 103), ((1, 1,
                0, 3), 94), ((0, 2, 0, 3), 42), ((1, 0, 1, 3), 61), ((0, 1, 1, 3), 92), ((0, 0, 2,
                3), 46), ((1, 0, 0, 4), 43), ((0, 1, 0, 4), 98), ((0, 0, 1, 4), 93), ((0, 0, 0, 5),
                31)]
            else
              [((0, 0, 3, 3), 1), ((1, 1, 0, 4), 97), ((0, 2, 0, 4), 66), ((1, 0, 1, 4), 79), ((0,
                1, 1, 4), 37), ((0, 0, 2, 4), 26), ((1, 0, 0, 5), 80), ((0, 1, 0, 5), 37), ((0, 0,
                1, 5), 19), ((0, 0, 0, 6), 2)]
    else
      if i.val < 22 then
        if i.val < 18 then
          if i.val < 16 then
            [((0, 1, 2, 3), 1), ((1, 1, 0, 4), 52), ((0, 2, 0, 4), 88), ((1, 0, 1, 4), 100), ((0, 1,
              1, 4), 86), ((0, 0, 2, 4), 39), ((1, 0, 0, 5), 104), ((0, 1, 0, 5), 14), ((0, 0, 1,
              5), 80), ((0, 0, 0, 6), 92)]
          else
            if i.val < 17 then
              [((1, 0, 2, 3), 1), ((1, 1, 0, 4), 61), ((0, 2, 0, 4), 84), ((1, 0, 1, 4), 46), ((0,
                1, 1, 4), 68), ((0, 0, 2, 4), 76), ((1, 0, 0, 5), 87), ((0, 1, 0, 5), 34), ((0, 0,
                1, 5), 90), ((0, 0, 0, 6), 78)]
            else
              [((0, 2, 1, 3), 1), ((1, 1, 0, 4), 14), ((0, 2, 0, 4), 11), ((1, 0, 1, 4), 88), ((0,
                1, 1, 4), 65), ((0, 0, 2, 4), 15), ((1, 0, 0, 5), 22), ((0, 1, 0, 5), 77), ((0, 0,
                1, 5), 52), ((0, 0, 0, 6), 71)]
        else
          if i.val < 20 then
            if i.val < 19 then
              [((1, 1, 1, 3), 1), ((1, 1, 0, 4), 47), ((0, 2, 0, 4), 61), ((1, 0, 1, 4), 14), ((0,
                1, 1, 4), 50), ((0, 0, 2, 4), 80), ((1, 0, 0, 5), 12), ((0, 1, 0, 5), 43), ((0, 0,
                1, 5), 16), ((0, 0, 0, 6), 14)]
            else
              [((0, 3, 0, 3), 1), ((1, 1, 0, 4), 6), ((0, 2, 0, 4), 55), ((1, 0, 1, 4), 64), ((0, 1,
                1, 4), 22), ((0, 0, 2, 4), 22), ((1, 0, 0, 5), 57), ((0, 1, 0, 5), 14), ((0, 0, 1,
                5), 16), ((0, 0, 0, 6), 37)]
          else
            if i.val < 21 then
              [((1, 2, 0, 3), 1), ((1, 1, 0, 4), 6), ((0, 2, 0, 4), 106), ((1, 0, 1, 4), 49), ((0,
                1, 1, 4), 38), ((0, 0, 2, 4), 64), ((1, 0, 0, 5), 55), ((0, 1, 0, 5), 65), ((0, 0,
                1, 5), 21), ((0, 0, 0, 6), 107)]
            else
              [((0, 0, 2, 5), 1), ((1, 0, 0, 6), 6), ((0, 1, 0, 6), 105), ((0, 0, 1, 6), 98), ((0,
                0, 0, 7), 97)]
      else
        if i.val < 26 then
          if i.val < 24 then
            if i.val < 23 then
              [((0, 1, 1, 5), 1), ((1, 0, 0, 6), 60), ((0, 1, 0, 6), 25), ((0, 0, 1, 6), 90), ((0,
                0, 0, 7), 78)]
            else
              [((1, 0, 1, 5), 1), ((1, 0, 0, 6), 18), ((0, 1, 0, 6), 48), ((0, 0, 1, 6), 56), ((0,
                0, 0, 7), 50)]
          else
            if i.val < 25 then
              [((0, 2, 0, 5), 1), ((1, 0, 0, 6), 58), ((0, 1, 0, 6), 106), ((0, 0, 1, 6), 48), ((0,
                0, 0, 7), 42)]
            else
              [((1, 1, 0, 5), 1), ((1, 0, 0, 6), 106), ((0, 1, 0, 6), 96), ((0, 0, 1, 6), 56), ((0,
                0, 0, 7), 67)]
        else
          if i.val < 28 then
            if i.val < 27 then
              [((0, 0, 1, 7), 1), ((0, 0, 0, 8), 64)]
            else
              [((0, 1, 0, 7), 1), ((0, 0, 0, 8), 91)]
          else
            if i.val < 29 then
              [((1, 0, 0, 7), 1), ((0, 0, 0, 8), 61)]
            else
              [((0, 0, 0, 9), 1)]

/-- Triangular ideal-membership witnesses, using only earlier reduction relations. -/
def chainLift : Fin 30 → List (Fin 36 × Sparse4) :=
  fun i ↦
    if i.val < 15 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            [(5, [((0, 0, 0, 0), 1)])]
          else
            if i.val < 2 then
              [(0, [((0, 0, 0, 0), 14)]), (1, [((0, 0, 0, 0), 2)]), (2, [((0, 0, 0, 0), 19)]), (3,
                [((0, 0, 0, 0), 60)]), (4, [((0, 0, 0, 0), 106)]), (5, [((1, 1, 0, 0), 8), ((0, 2,
                0, 0), 30), ((1, 0, 1, 0), 54), ((0, 1, 1, 0), 102), ((0, 0, 2, 0), 106), ((1, 0, 0,
                1), 60), ((0, 1, 0, 1), 98), ((0, 0, 1, 1), 30), ((0, 0, 0, 2), 82)])]
            else
              [(7, [((0, 0, 0, 0), 100)]), (1, [((0, 0, 0, 0), 41)]), (2, [((0, 0, 0, 0), 20)]), (3,
                [((0, 0, 0, 0), 19)]), (4, [((0, 0, 0, 0), 54)]), (5, [((2, 0, 0, 0), 63), ((1, 1,
                0, 0), 15), ((0, 2, 0, 0), 100), ((1, 0, 1, 0), 20), ((0, 1, 1, 0), 69), ((0, 0, 2,
                0), 39), ((1, 0, 0, 1), 45), ((0, 1, 0, 1), 22), ((0, 0, 1, 1), 66), ((0, 0, 0, 2),
                53)])]
        else
          if i.val < 5 then
            if i.val < 4 then
              [(7, [((0, 0, 0, 0), 52)]), (8, [((0, 0, 0, 0), 40)]), (2, [((0, 0, 0, 0), 32)]), (3,
                [((0, 0, 0, 0), 38)]), (4, [((0, 0, 0, 0), 5)]), (5, [((2, 0, 0, 0), 50), ((1, 1, 0,
                0), 59), ((0, 2, 0, 0), 4), ((1, 0, 1, 0), 103), ((0, 1, 1, 0), 95), ((0, 0, 2, 0),
                73), ((1, 0, 0, 1), 10), ((0, 1, 0, 1), 79), ((0, 0, 1, 1), 62), ((0, 0, 0, 2),
                5)])]
            else
              [(7, [((0, 0, 0, 0), 64)]), (8, [((0, 0, 0, 0), 96)]), (9, [((0, 0, 0, 0), 60)]), (3,
                [((0, 0, 0, 0), 72)]), (4, [((0, 0, 0, 0), 55)]), (5, [((2, 0, 0, 0), 23), ((1, 1,
                0, 0), 49), ((0, 2, 0, 0), 40), ((1, 0, 1, 0), 81), ((0, 1, 1, 0), 107), ((0, 0, 2,
                0), 20), ((1, 0, 0, 1), 11), ((0, 1, 0, 1), 92), ((0, 0, 1, 1), 33), ((0, 0, 0, 2),
                77)])]
          else
            if i.val < 6 then
              [(7, [((0, 0, 0, 0), 51)]), (8, [((0, 0, 0, 0), 27)]), (9, [((0, 0, 0, 0), 95)]), (10,
                [((0, 0, 0, 0), 63)]), (4, [((0, 0, 0, 0), 27)]), (5, [((2, 0, 0, 0), 2), ((1, 1, 0,
                0), 107), ((0, 2, 0, 0), 7), ((1, 0, 1, 0), 8), ((0, 1, 1, 0), 78), ((0, 0, 2, 0),
                16), ((1, 0, 0, 1), 83), ((0, 1, 0, 1), 107), ((0, 0, 1, 1), 79), ((0, 0, 0, 2),
                53)])]
            else
              [(7, [((1, 0, 0, 0), 69), ((0, 1, 0, 0), 42), ((0, 0, 1, 0), 90), ((0, 0, 0, 1),
                105)]), (8, [((1, 0, 0, 0), 11), ((0, 1, 0, 0), 71), ((0, 0, 1, 0), 23), ((0, 0, 0,
                1), 78)]), (9, [((1, 0, 0, 0), 98), ((0, 1, 0, 0), 67), ((0, 0, 1, 0), 69), ((0, 0,
                0, 1), 98)]), (10, [((1, 0, 0, 0), 78), ((0, 1, 0, 0), 55), ((0, 0, 1, 0), 27), ((0,
                0, 0, 1), 17)]), (11, [((1, 0, 0, 0), 55), ((0, 1, 0, 0), 31), ((0, 0, 1, 0), 32),
                ((0, 0, 0, 1), 67)]), (5, [((0, 3, 0, 0), 54), ((0, 2, 1, 0), 11), ((0, 1, 2, 0),
                40), ((0, 0, 3, 0), 87), ((0, 2, 0, 1), 29), ((0, 1, 1, 1), 60), ((0, 0, 2, 1),
                108), ((0, 1, 0, 2), 9), ((0, 0, 1, 2), 49), ((0, 0, 0, 3), 45)])]
      else
        if i.val < 11 then
          if i.val < 9 then
            if i.val < 8 then
              [(7, [((1, 0, 0, 0), 12), ((0, 1, 0, 0), 84), ((0, 0, 1, 0), 81), ((0, 0, 0, 1),
                29)]), (8, [((1, 0, 0, 0), 3), ((0, 1, 0, 0), 35), ((0, 0, 1, 0), 26), ((0, 0, 0,
                1), 20)]), (9, [((1, 0, 0, 0), 20), ((0, 1, 0, 0), 31), ((0, 0, 1, 0), 51), ((0, 0,
                0, 1), 20)]), (10, [((1, 0, 0, 0), 65), ((0, 0, 1, 0), 94), ((0, 0, 0, 1), 69)]),
                (11, [((0, 1, 0, 0), 44), ((0, 0, 1, 0), 75), ((0, 0, 0, 1), 95)]), (12, [((0, 0, 0,
                0), 98)]), (5, [((0, 2, 1, 0), 89), ((0, 1, 2, 0), 97), ((0, 0, 3, 0), 6), ((0, 2,
                0, 1), 90), ((0, 1, 1, 1), 17), ((0, 0, 2, 1), 9), ((0, 1, 0, 2), 24), ((0, 0, 1,
                2), 68), ((0, 0, 0, 3), 69)])]
            else
              [(7, [((1, 0, 0, 0), 66), ((0, 1, 0, 0), 31), ((0, 0, 1, 0), 95), ((0, 0, 0, 1),
                69)]), (8, [((1, 0, 0, 0), 81), ((0, 1, 0, 0), 107), ((0, 0, 1, 0), 16), ((0, 0, 0,
                1), 73)]), (9, [((0, 1, 0, 0), 41), ((0, 0, 1, 0), 71), ((0, 0, 0, 1), 49)]), (10,
                [((1, 0, 0, 0), 10), ((0, 0, 1, 0), 2), ((0, 0, 0, 1), 15)]), (11, [((0, 1, 0, 0),
                99), ((0, 0, 1, 0), 96), ((0, 0, 0, 1), 36)]), (12, [((0, 0, 0, 0), 29)]), (13,
                [((0, 0, 0, 0), 82)]), (5, [((0, 1, 2, 0), 43), ((0, 0, 3, 0), 108), ((0, 2, 0, 1),
                73), ((0, 1, 1, 1), 31), ((0, 0, 2, 1), 63), ((0, 1, 0, 2), 100), ((0, 0, 1, 2),
                10), ((0, 0, 0, 3), 18)])]
          else
            if i.val < 10 then
              [(7, [((0, 1, 0, 0), 26), ((0, 0, 1, 0), 13), ((0, 0, 0, 1), 29)]), (8, [((1, 0, 0,
                0), 12), ((0, 1, 0, 0), 27), ((0, 0, 1, 0), 91), ((0, 0, 0, 1), 18)]), (9, [((0, 1,
                0, 0), 30), ((0, 0, 1, 0), 93), ((0, 0, 0, 1), 36)]), (10, [((1, 0, 0, 0), 97), ((0,
                0, 1, 0), 82), ((0, 0, 0, 1), 98)]), (11, [((0, 1, 0, 0), 12), ((0, 0, 1, 0), 67),
                ((0, 0, 0, 1), 14)]), (12, [((0, 0, 0, 0), 93)]), (13, [((0, 0, 0, 0), 25)]), (14,
                [((0, 0, 0, 0), 84)]), (5, [((0, 0, 3, 0), 82), ((0, 2, 0, 1), 91), ((0, 1, 1, 1),
                53), ((0, 0, 2, 1), 50), ((0, 1, 0, 2), 26), ((0, 0, 1, 2), 36), ((0, 0, 0, 3),
                27)])]
            else
              [(7, [((0, 1, 0, 0), 89), ((0, 0, 1, 0), 42), ((0, 0, 0, 1), 59)]), (8, [((0, 1, 0,
                0), 19), ((0, 0, 1, 0), 96), ((0, 0, 0, 1), 38)]), (9, [((0, 1, 0, 0), 54), ((0, 0,
                1, 0), 54), ((0, 0, 0, 1), 51)]), (10, [((1, 0, 0, 0), 73), ((0, 0, 1, 0), 90), ((0,
                0, 0, 1), 12)]), (11, [((0, 1, 0, 0), 36), ((0, 0, 1, 0), 55), ((0, 0, 0, 1), 6)]),
                (12, [((0, 0, 0, 0), 50)]), (13, [((0, 0, 0, 0), 9)]), (14, [((0, 0, 0, 0), 103)]),
                (15, [((0, 0, 0, 0), 97)]), (5, [((0, 0, 3, 0), 3), ((0, 2, 0, 1), 106), ((0, 1, 1,
                1), 71), ((0, 0, 2, 1), 95), ((0, 1, 0, 2), 92), ((0, 0, 1, 2), 53), ((0, 0, 0, 3),
                51)])]
        else
          if i.val < 13 then
            if i.val < 12 then
              [(7, [((0, 1, 0, 0), 26), ((0, 0, 1, 0), 61), ((0, 0, 0, 1), 18)]), (8, [((0, 1, 0,
                0), 22), ((0, 0, 1, 0), 39), ((0, 0, 0, 1), 46)]), (9, [((0, 1, 0, 0), 52), ((0, 0,
                1, 0), 83), ((0, 0, 0, 1), 53)]), (10, [((0, 0, 1, 0), 87), ((0, 0, 0, 1), 1)]),
                (11, [((0, 0, 1, 0), 57), ((0, 0, 0, 1), 78)]), (12, [((0, 0, 0, 0), 107)]), (13,
                [((0, 0, 0, 0), 60)]), (14, [((0, 0, 0, 0), 27)]), (15, [((0, 0, 0, 0), 93)]), (16,
                [((0, 0, 0, 0), 51)])]
            else
              [(7, [((0, 0, 1, 0), 7), ((0, 0, 0, 1), 49)]), (8, [((0, 1, 0, 0), 108), ((0, 0, 1,
                0), 94), ((0, 0, 0, 1), 62)]), (9, [((0, 1, 0, 0), 98), ((0, 0, 0, 1), 31)]), (10,
                [((0, 0, 1, 0), 1), ((0, 0, 0, 1), 70)]), (11, [((0, 0, 1, 0), 11), ((0, 0, 0, 1),
                53)]), (12, [((0, 0, 0, 0), 80)]), (13, [((0, 0, 0, 0), 13)]), (14, [((0, 0, 0, 0),
                27)]), (15, [((0, 0, 0, 0), 31)]), (16, [((0, 0, 0, 0), 10)]), (17, [((0, 0, 0, 0),
                97)])]
          else
            if i.val < 14 then
              [(7, [((0, 0, 1, 0), 103), ((0, 0, 0, 1), 65)]), (8, [((0, 0, 1, 0), 35), ((0, 0, 0,
                1), 65)]), (9, [((0, 1, 0, 0), 92), ((0, 0, 0, 1), 13)]), (10, [((0, 0, 0, 1),
                84)]), (11, [((0, 0, 1, 0), 17), ((0, 0, 0, 1), 31)]), (12, [((0, 0, 0, 0), 27)]),
                (13, [((0, 0, 0, 0), 58)]), (14, [((0, 0, 0, 0), 10)]), (15, [((0, 0, 0, 0), 76)]),
                (16, [((0, 0, 0, 0), 70)]), (17, [((0, 0, 0, 0), 76)]), (18, [((0, 0, 0, 0), 25)])]
            else
              [(7, [((0, 0, 0, 2), 96)]), (8, [((0, 0, 0, 2), 46)]), (9, [((0, 0, 0, 2), 64)]), (10,
                [((0, 0, 0, 2), 6)]), (11, [((0, 0, 0, 2), 31)]), (12, [((0, 0, 1, 0), 30), ((0, 0,
                0, 1), 24)]), (13, [((0, 1, 0, 0), 38), ((0, 0, 1, 0), 13), ((0, 0, 0, 1), 89)]),
                (14, [((0, 0, 1, 0), 15), ((0, 0, 0, 1), 49)]), (15, [((0, 0, 1, 0), 13), ((0, 0, 0,
                1), 61)]), (16, [((0, 1, 0, 0), 11), ((0, 0, 0, 1), 79)]), (17, [((0, 1, 0, 0), 11),
                ((0, 0, 1, 0), 98), ((0, 0, 0, 1), 96)]), (18, [((0, 0, 0, 1), 94)]), (19, [((0, 0,
                1, 0), 98), ((0, 0, 0, 1), 58)])]
    else
      if i.val < 22 then
        if i.val < 18 then
          if i.val < 16 then
            [(7, [((0, 0, 0, 2), 40)]), (8, [((0, 0, 0, 2), 38)]), (9, [((0, 0, 0, 2), 72)]), (10,
              [((0, 0, 0, 2), 59)]), (11, [((0, 0, 0, 2), 88)]), (12, [((0, 0, 1, 0), 13), ((0, 0,
              0, 1), 30)]), (13, [((0, 0, 1, 0), 1), ((0, 0, 0, 1), 94)]), (14, [((0, 0, 1, 0), 22),
              ((0, 0, 0, 1), 44)]), (15, [((0, 0, 1, 0), 95), ((0, 0, 0, 1), 61)]), (16, [((0, 1, 0,
              0), 5), ((0, 0, 0, 1), 96)]), (17, [((0, 1, 0, 0), 12), ((0, 0, 1, 0), 104), ((0, 0,
              0, 1), 108)]), (18, [((0, 0, 0, 1), 87)]), (19, [((0, 0, 1, 0), 97), ((0, 0, 0, 1),
              14)]), (20, [((0, 0, 0, 0), 100)])]
          else
            if i.val < 17 then
              [(7, [((0, 0, 0, 2), 96)]), (8, [((0, 0, 0, 2), 101)]), (9, [((0, 0, 0, 2), 6)]), (10,
                [((0, 0, 0, 2), 20)]), (11, [((0, 0, 0, 2), 46)]), (12, [((0, 0, 1, 0), 84), ((0, 0,
                0, 1), 23)]), (13, [((0, 0, 1, 0), 12), ((0, 0, 0, 1), 36)]), (14, [((0, 0, 1, 0),
                59), ((0, 0, 0, 1), 58)]), (15, [((0, 0, 1, 0), 41), ((0, 0, 0, 1), 22)]), (16,
                [((0, 0, 0, 1), 25)]), (17, [((0, 1, 0, 0), 67), ((0, 0, 0, 1), 97)]), (18, [((0, 0,
                0, 1), 50)]), (19, [((0, 0, 1, 0), 42), ((0, 0, 0, 1), 68)]), (20, [((0, 0, 0, 0),
                2)]), (21, [((0, 0, 0, 0), 90)])]
            else
              [(7, [((0, 0, 0, 2), 56)]), (8, [((0, 0, 0, 2), 105)]), (9, [((0, 0, 0, 2), 100)]),
                (12, [((0, 0, 1, 0), 16), ((0, 0, 0, 1), 70)]), (13, [((0, 0, 1, 0), 97), ((0, 0, 0,
                1), 82)]), (14, [((0, 0, 1, 0), 49), ((0, 0, 0, 1), 48)]), (15, [((0, 0, 1, 0), 46),
                ((0, 0, 0, 1), 104)]), (16, [((0, 0, 0, 1), 93)]), (17, [((0, 0, 0, 1), 12)]), (18,
                [((0, 0, 0, 1), 60)]), (19, [((0, 0, 0, 1), 63)]), (20, [((0, 0, 0, 0), 66)]), (21,
                [((0, 0, 0, 0), 2)]), (22, [((0, 0, 0, 0), 13)])]
        else
          if i.val < 20 then
            if i.val < 19 then
              [(7, [((0, 0, 0, 2), 48)]), (8, [((0, 0, 0, 2), 19)]), (9, [((0, 0, 0, 2), 65)]), (12,
                [((0, 0, 0, 1), 41)]), (13, [((0, 0, 1, 0), 102), ((0, 0, 0, 1), 56)]), (14, [((0,
                0, 1, 0), 71), ((0, 0, 0, 1), 28)]), (15, [((0, 0, 1, 0), 22), ((0, 0, 0, 1), 89)]),
                (17, [((0, 0, 0, 1), 7)]), (18, [((0, 0, 0, 1), 38)]), (19, [((0, 0, 0, 1), 87)]),
                (20, [((0, 0, 0, 0), 75)]), (21, [((0, 0, 0, 0), 80)]), (22, [((0, 0, 0, 0), 67)]),
                (23, [((0, 0, 0, 0), 57)])]
            else
              [(7, [((0, 0, 0, 2), 22)]), (8, [((0, 0, 0, 2), 105)]), (9, [((0, 0, 0, 2), 29)]),
                (12, [((0, 0, 0, 1), 9)]), (13, [((0, 0, 0, 1), 55)]), (14, [((0, 0, 1, 0), 107),
                ((0, 0, 0, 1), 89)]), (15, [((0, 0, 1, 0), 102), ((0, 0, 0, 1), 68)]), (18, [((0, 0,
                0, 1), 2)]), (19, [((0, 0, 0, 1), 7)]), (20, [((0, 0, 0, 0), 31)]), (21, [((0, 0, 0,
                0), 70)]), (22, [((0, 0, 0, 0), 62)]), (23, [((0, 0, 0, 0), 105)]), (24, [((0, 0, 0,
                0), 25)])]
          else
            if i.val < 21 then
              [(7, [((0, 0, 0, 2), 47)]), (8, [((0, 0, 0, 2), 107)]), (9, [((0, 0, 0, 2), 25)]),
                (12, [((0, 0, 0, 1), 60)]), (13, [((0, 0, 0, 1), 72)]), (14, [((0, 0, 0, 1), 76)]),
                (15, [((0, 0, 1, 0), 81), ((0, 0, 0, 1), 57)]), (19, [((0, 0, 0, 1), 28)]), (20,
                [((0, 0, 0, 0), 32)]), (21, [((0, 0, 0, 0), 44)]), (22, [((0, 0, 0, 0), 93)]), (23,
                [((0, 0, 0, 0), 45)]), (24, [((0, 0, 0, 0), 6)]), (25, [((0, 0, 0, 0), 68)])]
            else
              [(14, [((0, 0, 0, 2), 53)]), (15, [((0, 0, 0, 2), 9)]), (20, [((0, 0, 0, 1), 105)]),
                (21, [((0, 0, 0, 1), 107)]), (22, [((0, 1, 0, 0), 34), ((0, 0, 1, 0), 56), ((0, 0,
                0, 1), 44)]), (23, [((0, 1, 0, 0), 36), ((0, 0, 1, 0), 100), ((0, 0, 0, 1), 89)]),
                (24, [((0, 1, 0, 0), 85), ((0, 0, 1, 0), 75), ((0, 0, 0, 1), 29)]), (25, [((0, 0, 1,
                0), 73), ((0, 0, 0, 1), 100)]), (26, [((0, 0, 1, 0), 24), ((0, 0, 0, 1), 86)])]
      else
        if i.val < 26 then
          if i.val < 24 then
            if i.val < 23 then
              [(15, [((0, 0, 0, 2), 34)]), (20, [((0, 0, 0, 1), 48)]), (21, [((0, 0, 0, 1), 77)]),
                (22, [((0, 1, 0, 0), 3), ((0, 0, 0, 1), 53)]), (23, [((0, 1, 0, 0), 8), ((0, 0, 1,
                0), 75), ((0, 0, 0, 1), 87)]), (24, [((0, 1, 0, 0), 63), ((0, 0, 1, 0), 106), ((0,
                0, 0, 1), 95)]), (25, [((0, 0, 1, 0), 101), ((0, 0, 0, 1), 86)]), (26, [((0, 0, 1,
                0), 46), ((0, 0, 0, 1), 7)]), (27, [((0, 0, 0, 0), 40)])]
            else
              [(20, [((0, 0, 0, 1), 102)]), (21, [((0, 0, 0, 1), 26)]), (22, [((0, 1, 0, 0), 16),
                ((0, 0, 0, 1), 93)]), (23, [((0, 1, 0, 0), 30), ((0, 0, 0, 1), 78)]), (24, [((0, 1,
                0, 0), 36), ((0, 0, 1, 0), 93), ((0, 0, 0, 1), 102)]), (25, [((0, 0, 1, 0), 79),
                ((0, 0, 0, 1), 54)]), (26, [((0, 0, 1, 0), 73), ((0, 0, 0, 1), 73)]), (27, [((0, 0,
                0, 0), 93)]), (28, [((0, 0, 0, 0), 2)])]
          else
            if i.val < 25 then
              [(20, [((0, 0, 0, 1), 67)]), (21, [((0, 0, 0, 1), 42)]), (22, [((0, 0, 0, 1), 63)]),
                (23, [((0, 1, 0, 0), 103), ((0, 0, 0, 1), 57)]), (24, [((0, 1, 0, 0), 107), ((0, 0,
                0, 1), 72)]), (25, [((0, 0, 1, 0), 6), ((0, 0, 0, 1), 79)]), (26, [((0, 0, 1, 0),
                2), ((0, 0, 0, 1), 69)]), (27, [((0, 0, 0, 0), 71)]), (28, [((0, 0, 0, 0), 108)]),
                (29, [((0, 0, 0, 0), 55)])]
            else
              [(20, [((0, 0, 0, 1), 71)]), (21, [((0, 0, 0, 1), 59)]), (22, [((0, 0, 0, 1), 22)]),
                (23, [((0, 0, 0, 1), 103)]), (24, [((0, 1, 0, 0), 105), ((0, 0, 0, 1), 32)]), (25,
                [((0, 0, 0, 1), 26)]), (26, [((0, 0, 1, 0), 4), ((0, 0, 0, 1), 79)]), (27, [((0, 0,
                0, 0), 60)]), (28, [((0, 0, 0, 0), 102)]), (29, [((0, 0, 0, 0), 7)]), (30, [((0, 0,
                0, 0), 82)])]
        else
          if i.val < 28 then
            if i.val < 27 then
              [(23, [((0, 0, 0, 2), 49)]), (24, [((0, 0, 0, 2), 75)]), (26, [((0, 0, 0, 2), 56)]),
                (27, [((0, 0, 0, 1), 48)]), (28, [((0, 0, 0, 1), 36)]), (29, [((0, 0, 0, 1), 70)]),
                (30, [((0, 0, 1, 0), 60), ((0, 0, 0, 1), 103)]), (31, [((0, 1, 0, 0), 53), ((0, 0,
                1, 0), 34), ((0, 0, 0, 1), 81)])]
            else
              [(24, [((0, 0, 0, 2), 21)]), (26, [((0, 0, 0, 2), 65)]), (27, [((0, 0, 0, 1), 23)]),
                (28, [((0, 0, 0, 1), 65)]), (29, [((0, 0, 0, 1), 55)]), (30, [((0, 0, 0, 1), 31)]),
                (31, [((0, 1, 0, 0), 44), ((0, 0, 1, 0), 88), ((0, 0, 0, 1), 63)]), (32, [((0, 0, 0,
                0), 74)])]
          else
            if i.val < 29 then
              [(24, [((0, 0, 0, 2), 80)]), (27, [((0, 0, 0, 1), 42)]), (28, [((0, 0, 0, 1), 83)]),
                (29, [((0, 0, 0, 1), 57)]), (30, [((0, 0, 0, 1), 25)]), (31, [((0, 0, 1, 0), 29),
                ((0, 0, 0, 1), 55)]), (32, [((0, 0, 0, 0), 64)]), (33, [((0, 0, 0, 0), 10)])]
            else
              [(29, [((0, 0, 0, 2), 105)]), (32, [((0, 0, 0, 1), 89)]), (33, [((0, 0, 0, 1), 83)]),
                (34, [((0, 0, 1, 0), 4), ((0, 0, 0, 1), 72)])]

/-- Integral coefficients of the reduced equations, before taking residues. -/
def gen4RawSparse : Fin 6 → Sparse4 :=
  fun i ↦
    if i.val < 3 then
      if i.val < 1 then
        [((4, 0, 0, 0), -1), ((3, 1, 0, 0), -5), ((2, 2, 0, 0), 23), ((1, 3, 0, 0), -14), ((0, 4, 0,
          0), -18), ((3, 0, 1, 0), 28), ((2, 1, 1, 0), -28), ((1, 2, 1, 0), -7), ((0, 3, 1, 0),
          -18), ((2, 0, 2, 0), 27), ((1, 1, 2, 0), -32), ((0, 2, 2, 0), -27), ((1, 0, 3, 0), -20),
          ((0, 1, 3, 0), -18), ((0, 0, 4, 0), -18), ((3, 0, 0, 1), -1), ((2, 1, 0, 1), 11), ((1, 2,
          0, 1), -20), ((0, 3, 0, 1), -52), ((2, 0, 1, 1), -13), ((1, 1, 1, 1), -50), ((0, 2, 1, 1),
          -22), ((1, 0, 2, 1), -10), ((0, 1, 2, 1), -47), ((0, 0, 3, 1), -4), ((2, 0, 0, 2), -10),
          ((1, 1, 0, 2), -15), ((0, 2, 0, 2), -14), ((1, 0, 1, 2), -2), ((0, 1, 1, 2), -20), ((0, 0,
          2, 2), 10), ((1, 0, 0, 3), -6), ((0, 1, 0, 3), 22), ((0, 0, 1, 3), -9), ((0, 0, 0, 4), 7)]
      else
        if i.val < 2 then
          [((4, 0, 0, 0), -9), ((3, 1, 0, 0), 1), ((2, 2, 0, 0), 49), ((1, 3, 0, 0), -11), ((0, 4,
            0, 0), -6), ((3, 0, 1, 0), 36), ((2, 1, 1, 0), -16), ((1, 2, 1, 0), 38), ((0, 3, 1, 0),
            -9), ((2, 0, 2, 0), 85), ((1, 1, 2, 0), -23), ((0, 2, 2, 0), -3), ((1, 0, 3, 0), 34),
            ((0, 1, 3, 0), -9), ((0, 0, 4, 0), -6), ((3, 0, 0, 1), 5), ((2, 1, 0, 1), 62), ((1, 2,
            0, 1), -5), ((0, 3, 0, 1), -58), ((2, 0, 1, 1), 5), ((1, 1, 1, 1), 1), ((0, 2, 1, 1),
            -4), ((1, 0, 2, 1), 5), ((0, 1, 2, 1), -44), ((0, 0, 3, 1), 2), ((2, 0, 0, 2), 30), ((1,
            1, 0, 2), -9), ((0, 2, 0, 2), -87), ((1, 0, 1, 2), 1), ((0, 1, 1, 2), 4), ((0, 0, 2, 2),
            -26), ((0, 1, 0, 3), -62), ((0, 0, 1, 3), 9), ((0, 0, 0, 4), 3)]
        else
          [((4, 0, 0, 0), 7), ((3, 1, 0, 0), 1), ((2, 2, 0, 0), -46), ((1, 3, 0, 0), 12), ((0, 4, 0,
            0), -80), ((3, 0, 1, 0), -58), ((2, 1, 1, 0), 20), ((1, 2, 1, 0), -216), ((0, 3, 1, 0),
            12), ((2, 0, 2, 0), -198), ((1, 1, 2, 0), 26), ((0, 2, 2, 0), -160), ((1, 0, 3, 0),
            -216), ((0, 1, 3, 0), 12), ((0, 0, 4, 0), -80), ((3, 0, 0, 1), -3), ((2, 1, 0, 1), -38),
            ((1, 2, 0, 1), 10), ((0, 3, 0, 1), -104), ((2, 0, 1, 1), 1), ((1, 1, 1, 1), -137), ((0,
            2, 1, 1), 10), ((0, 1, 2, 1), -104), ((2, 0, 0, 2), 9), ((1, 1, 0, 2), 11), ((0, 2, 0,
            2), -106), ((1, 0, 1, 2), -51), ((0, 1, 1, 2), 4), ((0, 0, 2, 2), -66), ((1, 0, 0, 3),
            2), ((0, 1, 0, 3), -86), ((0, 0, 1, 3), -3), ((0, 0, 0, 4), -49)]
    else
      if i.val < 4 then
        [((4, 0, 0, 0), -14), ((3, 1, 0, 0), 13), ((2, 2, 0, 0), -42), ((1, 3, 0, 0), 10), ((0, 4,
          0, 0), -4), ((3, 0, 1, 0), -46), ((2, 1, 1, 0), 39), ((1, 2, 1, 0), -26), ((0, 3, 1, 0),
          20), ((2, 0, 2, 0), -53), ((1, 1, 2, 0), 44), ((0, 2, 2, 0), -11), ((1, 0, 3, 0), -22),
          ((0, 1, 3, 0), 20), ((0, 0, 4, 0), -4), ((3, 0, 0, 1), -7), ((2, 1, 0, 1), -33), ((1, 2,
          0, 1), 1), ((0, 3, 0, 1), 6), ((1, 1, 1, 1), -19), ((0, 2, 1, 1), 16), ((1, 0, 2, 1), 15),
          ((0, 1, 2, 1), 4), ((0, 0, 3, 1), 10), ((2, 0, 0, 2), -26), ((1, 1, 0, 2), 7), ((0, 2, 0,
          2), 23), ((1, 0, 1, 2), -22), ((0, 1, 1, 2), 12), ((0, 0, 2, 2), 7), ((0, 1, 0, 3), 36),
          ((0, 0, 1, 3), 7), ((0, 0, 0, 4), 18)]
      else
        if i.val < 5 then
          [((4, 0, 0, 0), 8), ((3, 1, 0, 0), -8), ((2, 2, 0, 0), 36), ((1, 3, 0, 0), -12), ((0, 4,
            0, 0), 62), ((3, 0, 1, 0), 48), ((2, 1, 1, 0), -31), ((1, 2, 1, 0), 141), ((0, 3, 1, 0),
            -16), ((2, 0, 2, 0), 120), ((1, 1, 2, 0), -36), ((0, 2, 2, 0), 121), ((1, 0, 3, 0),
            142), ((0, 1, 3, 0), -16), ((0, 0, 4, 0), 62), ((3, 0, 0, 1), 5), ((2, 1, 0, 1), 24),
            ((1, 2, 0, 1), -7), ((0, 3, 0, 1), 106), ((2, 0, 1, 1), -1), ((1, 1, 1, 1), 118), ((0,
            2, 1, 1), -12), ((1, 0, 2, 1), -7), ((0, 1, 2, 1), 101), ((0, 0, 3, 1), -4), ((2, 0, 0,
            2), 10), ((1, 1, 0, 2), -12), ((0, 2, 0, 2), 111), ((1, 0, 1, 2), 65), ((0, 1, 1, 2),
            -15), ((0, 0, 2, 2), 61), ((1, 0, 0, 3), 1), ((0, 1, 0, 3), 64), ((0, 0, 1, 3), -7),
            ((0, 0, 0, 4), 22)]
        else
          [((2, 0, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 0, 1, 0), 2), ((0, 0, 2, 0), -1), ((0, 1, 0,
            1), 4), ((0, 0, 0, 2), 2)]

/-- The protected residual numerator, in the fixed six-variable order. -/
noncomputable def seedA : S6 ℤ := X 0 ^ 3 * X 3 ^ 3

/-- The same integral seed hypersurface, reduced modulo 109. -/
noncomputable def seedF109 : S6 k :=
  MvPolynomial.map (Int.castRingHom k) QcrPfaffianSeed.seedF

/-- The same integral contact quadric, reduced modulo 109. -/
noncomputable def seedQ109 : S6 k :=
  MvPolynomial.map (Int.castRingHom k) QcrPfaffianSeed.seedQ

/-- The original signed Pfaffian equations together with the contact quadric. -/
noncomputable def seedGeneratorsZ : Fin 6 → S6 ℤ :=
  ![QcrPfaffianSeed.seedPf5 0, QcrPfaffianSeed.seedPf5 1, QcrPfaffianSeed.seedPf5 2,
    QcrPfaffianSeed.seedPf5 3, QcrPfaffianSeed.seedPf5 4, QcrPfaffianSeed.seedQ]

noncomputable def seedGenerators4 (i : Fin 6) : S4 k :=
  eliminate (MvPolynomial.map (Int.castRingHom k) (seedGeneratorsZ i))

private theorem monomial_exp4 (a : E4) (c : k) :
    monomial (exp4 a) c =
      C c * X 0 ^ a.1 * X 1 ^ a.2.1 * X 2 ^ a.2.2.1 * X 3 ^ a.2.2.2 := by
  rw [monomial_eq]
  simp [Finsupp.prod_fintype, exp4, Fin.prod_univ_succ, mul_assoc]

private noncomputable def seedEval : S6 ℤ →+* S4 k :=
  (eliminate : S6 k →ₐ[k] S4 k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))

private theorem seedEval_B01 : seedEval (QcrPfaffianSeed.seedB 0 1) =
    sparsePoly [((2, 0, 0, 0), 3), ((1, 0, 1, 0), 6), ((1, 0, 0, 1), 1), ((0, 2, 0, 0), 2), ((0, 1, 0, 1), -2), ((0, 0, 2, 0), 2), ((0, 0, 0, 2), -2)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B02 : seedEval (QcrPfaffianSeed.seedB 0 2) =
    sparsePoly [((2, 0, 0, 0), 5), ((1, 0, 1, 0), 12), ((0, 2, 0, 0), 7), ((0, 1, 1, 0), 1), ((0, 1, 0, 1), 2), ((0, 0, 2, 0), 7), ((0, 0, 1, 1), 1)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B03 : seedEval (QcrPfaffianSeed.seedB 0 3) =
    sparsePoly [((2, 0, 0, 0), 8), ((1, 0, 1, 0), 20), ((0, 2, 0, 0), 12), ((0, 1, 1, 0), 1), ((0, 1, 0, 1), 4), ((0, 0, 2, 0), 12), ((0, 0, 1, 1), 1), ((0, 0, 0, 2), 4)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B04 : seedEval (QcrPfaffianSeed.seedB 0 4) =
    sparsePoly [((2, 0, 0, 0), 13), ((1, 1, 0, 0), -1), ((1, 0, 1, 0), 22), ((0, 2, 0, 0), 10), ((0, 1, 1, 0), -1), ((0, 1, 0, 1), -2), ((0, 0, 2, 0), 10), ((0, 0, 0, 2), -3)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B12 : seedEval (QcrPfaffianSeed.seedB 1 2) =
    sparsePoly [((2, 0, 0, 0), 1), ((1, 1, 0, 0), -1), ((1, 0, 1, 0), 6), ((0, 2, 0, 0), 8), ((0, 1, 1, 0), -1), ((0, 1, 0, 1), 10), ((0, 0, 2, 0), 8), ((0, 0, 0, 2), 6)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B13 : seedEval (QcrPfaffianSeed.seedB 1 3) =
    sparsePoly [((2, 0, 0, 0), 3), ((1, 0, 1, 0), 4), ((0, 2, 0, 0), 4), ((0, 1, 1, 0), 2), ((0, 1, 0, 1), 4), ((0, 0, 2, 0), 4), ((0, 0, 1, 1), 2), ((0, 0, 0, 2), 7)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B14 : seedEval (QcrPfaffianSeed.seedB 1 4) =
    sparsePoly [((2, 0, 0, 0), 4), ((1, 1, 0, 0), -2), ((1, 0, 1, 0), 12), ((0, 2, 0, 0), 10), ((0, 1, 1, 0), -2), ((0, 1, 0, 1), 8), ((0, 0, 2, 0), 10), ((0, 0, 0, 2), 7)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B23 : seedEval (QcrPfaffianSeed.seedB 2 3) =
    sparsePoly [((2, 0, 0, 0), 5), ((1, 0, 1, 0), 2), ((0, 2, 0, 0), -3), ((0, 1, 1, 0), 3), ((0, 1, 0, 1), -8), ((0, 0, 2, 0), -3), ((0, 0, 1, 1), 3), ((0, 0, 0, 2), 1)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B24 : seedEval (QcrPfaffianSeed.seedB 2 4) =
    sparsePoly [((2, 0, 0, 0), 7), ((1, 1, 0, 0), -3), ((1, 0, 1, 0), 4), ((0, 2, 0, 0), -3), ((0, 1, 1, 0), -3), ((0, 1, 0, 1), -10), ((0, 0, 2, 0), -3)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedEval_B34 : seedEval (QcrPfaffianSeed.seedB 3 4) =
    sparsePoly [((1, 1, 0, 0), -4), ((1, 0, 0, 1), -1), ((0, 1, 1, 0), -9), ((0, 0, 1, 1), -5)] := by
  simp [seedEval, QcrPfaffianSeed.seedB, QcrPfaffianSeed.seedM, QcrPfaffianSeed.calM,
    QcrPfaffianSeed.polyN, QcrPfaffianSeed.seedN, QcrPfaffianSeed.paramN,
    QcrPfaffianSeed.tinySeedZ, QcrPfaffianSeed.seedC_row,
    QcrPfaffianSeed.p, QcrPfaffianSeed.p0, QcrPfaffianSeed.p1, QcrPfaffianSeed.p2,
    QcrPfaffianSeed.z, QcrPfaffianSeed.z0, QcrPfaffianSeed.z1,
    QcrPfaffianSeed.z2, QcrPfaffianSeed.z3, Fin.sum_univ_succ, sparsePoly, monomial_exp4]
  ring

private theorem seedGenerators4_check0 : seedGenerators4 0 = sparsePoly (gen4RawSparse 0) := by
  change seedEval (QcrPfaffianSeed.seedPf5 0) = _
  simp [QcrPfaffianSeed.seedPf5, QcrPfaffianSeed.pf5,
    seedEval_B12, seedEval_B13, seedEval_B14, seedEval_B23, seedEval_B24, seedEval_B34]
  simp only [sub_eq_add_neg, ← sparsePoly_mul, ← sparsePoly_neg, ← sparsePoly_append]
  exact sparseEq_sound _ _ (by decide +kernel)

private theorem seedGenerators4_check1 : seedGenerators4 1 = sparsePoly (gen4RawSparse 1) := by
  change seedEval (QcrPfaffianSeed.seedPf5 1) = _
  simp [QcrPfaffianSeed.seedPf5, QcrPfaffianSeed.pf5,
    seedEval_B02, seedEval_B03, seedEval_B04, seedEval_B23, seedEval_B24, seedEval_B34]
  simp only [sub_eq_add_neg, ← sparsePoly_mul, ← sparsePoly_neg, ← sparsePoly_append]
  exact sparseEq_sound _ _ (by decide +kernel)

private theorem seedGenerators4_check2 : seedGenerators4 2 = sparsePoly (gen4RawSparse 2) := by
  change seedEval (QcrPfaffianSeed.seedPf5 2) = _
  simp [QcrPfaffianSeed.seedPf5, QcrPfaffianSeed.pf5,
    seedEval_B01, seedEval_B03, seedEval_B04, seedEval_B13, seedEval_B14, seedEval_B34]
  simp only [sub_eq_add_neg, ← sparsePoly_mul, ← sparsePoly_neg, ← sparsePoly_append]
  exact sparseEq_sound _ _ (by decide +kernel)

private theorem seedGenerators4_check3 : seedGenerators4 3 = sparsePoly (gen4RawSparse 3) := by
  change seedEval (QcrPfaffianSeed.seedPf5 3) = _
  simp [QcrPfaffianSeed.seedPf5, QcrPfaffianSeed.pf5,
    seedEval_B01, seedEval_B02, seedEval_B04, seedEval_B12, seedEval_B14, seedEval_B24]
  simp only [sub_eq_add_neg, ← sparsePoly_mul, ← sparsePoly_neg, ← sparsePoly_append]
  exact sparseEq_sound _ _ (by decide +kernel)

private theorem seedGenerators4_check4 : seedGenerators4 4 = sparsePoly (gen4RawSparse 4) := by
  change seedEval (QcrPfaffianSeed.seedPf5 4) = _
  simp [QcrPfaffianSeed.seedPf5, QcrPfaffianSeed.pf5,
    seedEval_B01, seedEval_B02, seedEval_B03, seedEval_B12, seedEval_B13, seedEval_B23]
  simp only [sub_eq_add_neg, ← sparsePoly_mul, ← sparsePoly_neg, ← sparsePoly_append]
  exact sparseEq_sound _ _ (by decide +kernel)

private theorem seedGenerators4_check5 : seedGenerators4 5 = sparsePoly (gen4RawSparse 5) := by
  simp [seedGenerators4, seedGeneratorsZ, QcrPfaffianSeed.seedQ, QcrPfaffianSeed.qMap,
    QcrPfaffianSeed.d0, QcrPfaffianSeed.d1, sparsePoly, gen4RawSparse, monomial_exp4]
  ring

private theorem raw_check :
    ∀ i : Fin 6, checkZero (gen4RawSparse i ++ sparseNeg (gen4Sparse i)) = true := by
  decide +kernel

/-- Bind the finite coefficient data to the original seed equations. -/
theorem seedGenerators4_eq (i : Fin 6) : seedGenerators4 i = sparsePoly (gen4Sparse i) := by
  have h : seedGenerators4 i = sparsePoly (gen4RawSparse i) := by
    fin_cases i
    · exact seedGenerators4_check0
    · exact seedGenerators4_check1
    · exact seedGenerators4_check2
    · exact seedGenerators4_check3
    · exact seedGenerators4_check4
    · exact seedGenerators4_check5
  exact h.trans (sparseEq_sound _ _ (raw_check i))

/-- The curve ideal after eliminating the two hyperplanes. -/
noncomputable def seedIdeal4 : Ideal (S4 k) :=
  Ideal.span (Set.range (fun j ↦ sparsePoly (gen4Sparse j)))

private theorem sparsePoly_flatMap {α : Type*} (xs : List α) (f : α → Sparse4) :
    sparsePoly (xs.flatMap f) = (xs.map (fun x ↦ sparsePoly (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sparsePoly_append, ih]

def inputSparse (j : Fin 36) : Sparse4 :=
  if h : j.val < 6 then gen4Sparse ⟨j.val, h⟩
  else groebnerSparse ⟨j.val - 6, by omega⟩

def liftRhs (i : Fin 30) : Sparse4 :=
  (chainLift i).flatMap (fun t ↦ sparseMul t.2 (inputSparse t.1))

private theorem sparsePoly_liftRhs (i : Fin 30) :
    sparsePoly (liftRhs i) =
      ((chainLift i).map (fun t ↦ sparsePoly t.2 * sparsePoly (inputSparse t.1))).sum := by
  rw [liftRhs, sparsePoly_flatMap]
  simp only [sparsePoly_mul]

private theorem chain_bound :
    ∀ i : Fin 30, (chainLift i).all (fun t ↦ decide (t.1.val < 6 + i.val)) = true := by
  decide +kernel

private theorem ideal_list_sum_mem (I : Ideal (S4 k)) (l : List (S4 k))
    (h : ∀ p ∈ l, p ∈ I) : l.sum ∈ I := by
  induction l with
  | nil => exact I.zero_mem
  | cons p l ih =>
    exact I.add_mem (h p (by simp)) (ih (fun q hq ↦ h q (by simp [hq])))

private theorem lift_check_0 :
    checkZero (groebnerSparse 0 ++ sparseNeg (liftRhs 0)) = true := by
  decide +kernel

private theorem lift_check_1 :
    checkZero (groebnerSparse 1 ++ sparseNeg (liftRhs 1)) = true := by
  decide +kernel

private theorem lift_check_2 :
    checkZero (groebnerSparse 2 ++ sparseNeg (liftRhs 2)) = true := by
  decide +kernel

private theorem lift_check_3 :
    checkZero (groebnerSparse 3 ++ sparseNeg (liftRhs 3)) = true := by
  decide +kernel

private theorem lift_check_4 :
    checkZero (groebnerSparse 4 ++ sparseNeg (liftRhs 4)) = true := by
  decide +kernel

private theorem lift_check_5 :
    checkZero (groebnerSparse 5 ++ sparseNeg (liftRhs 5)) = true := by
  decide +kernel

private theorem lift_check_6 :
    checkZero (groebnerSparse 6 ++ sparseNeg (liftRhs 6)) = true := by
  decide +kernel

private theorem lift_check_7 :
    checkZero (groebnerSparse 7 ++ sparseNeg (liftRhs 7)) = true := by
  decide +kernel

private theorem lift_check_8 :
    checkZero (groebnerSparse 8 ++ sparseNeg (liftRhs 8)) = true := by
  decide +kernel

private theorem lift_check_9 :
    checkZero (groebnerSparse 9 ++ sparseNeg (liftRhs 9)) = true := by
  decide +kernel

private theorem lift_check_10 :
    checkZero (groebnerSparse 10 ++ sparseNeg (liftRhs 10)) = true := by
  decide +kernel

private theorem lift_check_11 :
    checkZero (groebnerSparse 11 ++ sparseNeg (liftRhs 11)) = true := by
  decide +kernel

private theorem lift_check_12 :
    checkZero (groebnerSparse 12 ++ sparseNeg (liftRhs 12)) = true := by
  decide +kernel

private theorem lift_check_13 :
    checkZero (groebnerSparse 13 ++ sparseNeg (liftRhs 13)) = true := by
  decide +kernel

private theorem lift_check_14 :
    checkZero (groebnerSparse 14 ++ sparseNeg (liftRhs 14)) = true := by
  decide +kernel

private theorem lift_check_15 :
    checkZero (groebnerSparse 15 ++ sparseNeg (liftRhs 15)) = true := by
  decide +kernel

private theorem lift_check_16 :
    checkZero (groebnerSparse 16 ++ sparseNeg (liftRhs 16)) = true := by
  decide +kernel

private theorem lift_check_17 :
    checkZero (groebnerSparse 17 ++ sparseNeg (liftRhs 17)) = true := by
  decide +kernel

private theorem lift_check_18 :
    checkZero (groebnerSparse 18 ++ sparseNeg (liftRhs 18)) = true := by
  decide +kernel

private theorem lift_check_19 :
    checkZero (groebnerSparse 19 ++ sparseNeg (liftRhs 19)) = true := by
  decide +kernel

private theorem lift_check_20 :
    checkZero (groebnerSparse 20 ++ sparseNeg (liftRhs 20)) = true := by
  decide +kernel

private theorem lift_check_21 :
    checkZero (groebnerSparse 21 ++ sparseNeg (liftRhs 21)) = true := by
  decide +kernel

private theorem lift_check_22 :
    checkZero (groebnerSparse 22 ++ sparseNeg (liftRhs 22)) = true := by
  decide +kernel

private theorem lift_check_23 :
    checkZero (groebnerSparse 23 ++ sparseNeg (liftRhs 23)) = true := by
  decide +kernel

private theorem lift_check_24 :
    checkZero (groebnerSparse 24 ++ sparseNeg (liftRhs 24)) = true := by
  decide +kernel

private theorem lift_check_25 :
    checkZero (groebnerSparse 25 ++ sparseNeg (liftRhs 25)) = true := by
  decide +kernel

private theorem lift_check_26 :
    checkZero (groebnerSparse 26 ++ sparseNeg (liftRhs 26)) = true := by
  decide +kernel

private theorem lift_check_27 :
    checkZero (groebnerSparse 27 ++ sparseNeg (liftRhs 27)) = true := by
  decide +kernel

private theorem lift_check_28 :
    checkZero (groebnerSparse 28 ++ sparseNeg (liftRhs 28)) = true := by
  decide +kernel

private theorem lift_check_29 :
    checkZero (groebnerSparse 29 ++ sparseNeg (liftRhs 29)) = true := by
  decide +kernel

private theorem lift_check (i : Fin 30) :
    checkZero (groebnerSparse i ++ sparseNeg (liftRhs i)) = true := by
  fin_cases i
  · exact lift_check_0
  · exact lift_check_1
  · exact lift_check_2
  · exact lift_check_3
  · exact lift_check_4
  · exact lift_check_5
  · exact lift_check_6
  · exact lift_check_7
  · exact lift_check_8
  · exact lift_check_9
  · exact lift_check_10
  · exact lift_check_11
  · exact lift_check_12
  · exact lift_check_13
  · exact lift_check_14
  · exact lift_check_15
  · exact lift_check_16
  · exact lift_check_17
  · exact lift_check_18
  · exact lift_check_19
  · exact lift_check_20
  · exact lift_check_21
  · exact lift_check_22
  · exact lift_check_23
  · exact lift_check_24
  · exact lift_check_25
  · exact lift_check_26
  · exact lift_check_27
  · exact lift_check_28
  · exact lift_check_29

/-- Each reduction relation belongs to the ideal of the six original seed equations. -/
theorem groebner_mem : ∀ i : Fin 30, sparsePoly (groebnerSparse i) ∈ seedIdeal4 := by
  apply Fin.strong_induction_on
  intro i ih
  rw [sparseEq_sound _ _ (lift_check i), sparsePoly_liftRhs]
  apply ideal_list_sum_mem
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  apply Ideal.mul_mem_left
  have hb : ∀ t ∈ chainLift i, t.1.val < 6 + i.val := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using chain_bound i
  unfold inputSparse
  split
  · exact Ideal.subset_span (Set.mem_range_self _)
  · exact ih _ (by change t.1.val - 6 < i.val; have := hb t ht; omega)

/-- Degree-8 monomials in increasing reverse lexicographic order. -/
def basis8 : Fin 165 → E4 :=
  fun i ↦
    if i.val < 82 then
      if i.val < 41 then
        if i.val < 20 then
          if i.val < 10 then
            if i.val < 5 then
              if i.val < 2 then
                if i.val < 1 then
                  (0, 0, 0, 8)
                else
                  (0, 0, 1, 7)
              else
                if i.val < 3 then
                  (0, 1, 0, 7)
                else
                  if i.val < 4 then
                    (1, 0, 0, 7)
                  else
                    (0, 0, 2, 6)
            else
              if i.val < 7 then
                if i.val < 6 then
                  (0, 1, 1, 6)
                else
                  (1, 0, 1, 6)
              else
                if i.val < 8 then
                  (0, 2, 0, 6)
                else
                  if i.val < 9 then
                    (1, 1, 0, 6)
                  else
                    (2, 0, 0, 6)
          else
            if i.val < 15 then
              if i.val < 12 then
                if i.val < 11 then
                  (0, 0, 3, 5)
                else
                  (0, 1, 2, 5)
              else
                if i.val < 13 then
                  (1, 0, 2, 5)
                else
                  if i.val < 14 then
                    (0, 2, 1, 5)
                  else
                    (1, 1, 1, 5)
            else
              if i.val < 17 then
                if i.val < 16 then
                  (2, 0, 1, 5)
                else
                  (0, 3, 0, 5)
              else
                if i.val < 18 then
                  (1, 2, 0, 5)
                else
                  if i.val < 19 then
                    (2, 1, 0, 5)
                  else
                    (3, 0, 0, 5)
        else
          if i.val < 30 then
            if i.val < 25 then
              if i.val < 22 then
                if i.val < 21 then
                  (0, 0, 4, 4)
                else
                  (0, 1, 3, 4)
              else
                if i.val < 23 then
                  (1, 0, 3, 4)
                else
                  if i.val < 24 then
                    (0, 2, 2, 4)
                  else
                    (1, 1, 2, 4)
            else
              if i.val < 27 then
                if i.val < 26 then
                  (2, 0, 2, 4)
                else
                  (0, 3, 1, 4)
              else
                if i.val < 28 then
                  (1, 2, 1, 4)
                else
                  if i.val < 29 then
                    (2, 1, 1, 4)
                  else
                    (3, 0, 1, 4)
          else
            if i.val < 35 then
              if i.val < 32 then
                if i.val < 31 then
                  (0, 4, 0, 4)
                else
                  (1, 3, 0, 4)
              else
                if i.val < 33 then
                  (2, 2, 0, 4)
                else
                  if i.val < 34 then
                    (3, 1, 0, 4)
                  else
                    (4, 0, 0, 4)
            else
              if i.val < 38 then
                if i.val < 36 then
                  (0, 0, 5, 3)
                else
                  if i.val < 37 then
                    (0, 1, 4, 3)
                  else
                    (1, 0, 4, 3)
              else
                if i.val < 39 then
                  (0, 2, 3, 3)
                else
                  if i.val < 40 then
                    (1, 1, 3, 3)
                  else
                    (2, 0, 3, 3)
      else
        if i.val < 61 then
          if i.val < 51 then
            if i.val < 46 then
              if i.val < 43 then
                if i.val < 42 then
                  (0, 3, 2, 3)
                else
                  (1, 2, 2, 3)
              else
                if i.val < 44 then
                  (2, 1, 2, 3)
                else
                  if i.val < 45 then
                    (3, 0, 2, 3)
                  else
                    (0, 4, 1, 3)
            else
              if i.val < 48 then
                if i.val < 47 then
                  (1, 3, 1, 3)
                else
                  (2, 2, 1, 3)
              else
                if i.val < 49 then
                  (3, 1, 1, 3)
                else
                  if i.val < 50 then
                    (4, 0, 1, 3)
                  else
                    (0, 5, 0, 3)
          else
            if i.val < 56 then
              if i.val < 53 then
                if i.val < 52 then
                  (1, 4, 0, 3)
                else
                  (2, 3, 0, 3)
              else
                if i.val < 54 then
                  (3, 2, 0, 3)
                else
                  if i.val < 55 then
                    (4, 1, 0, 3)
                  else
                    (5, 0, 0, 3)
            else
              if i.val < 58 then
                if i.val < 57 then
                  (0, 0, 6, 2)
                else
                  (0, 1, 5, 2)
              else
                if i.val < 59 then
                  (1, 0, 5, 2)
                else
                  if i.val < 60 then
                    (0, 2, 4, 2)
                  else
                    (1, 1, 4, 2)
        else
          if i.val < 71 then
            if i.val < 66 then
              if i.val < 63 then
                if i.val < 62 then
                  (2, 0, 4, 2)
                else
                  (0, 3, 3, 2)
              else
                if i.val < 64 then
                  (1, 2, 3, 2)
                else
                  if i.val < 65 then
                    (2, 1, 3, 2)
                  else
                    (3, 0, 3, 2)
            else
              if i.val < 68 then
                if i.val < 67 then
                  (0, 4, 2, 2)
                else
                  (1, 3, 2, 2)
              else
                if i.val < 69 then
                  (2, 2, 2, 2)
                else
                  if i.val < 70 then
                    (3, 1, 2, 2)
                  else
                    (4, 0, 2, 2)
          else
            if i.val < 76 then
              if i.val < 73 then
                if i.val < 72 then
                  (0, 5, 1, 2)
                else
                  (1, 4, 1, 2)
              else
                if i.val < 74 then
                  (2, 3, 1, 2)
                else
                  if i.val < 75 then
                    (3, 2, 1, 2)
                  else
                    (4, 1, 1, 2)
            else
              if i.val < 79 then
                if i.val < 77 then
                  (5, 0, 1, 2)
                else
                  if i.val < 78 then
                    (0, 6, 0, 2)
                  else
                    (1, 5, 0, 2)
              else
                if i.val < 80 then
                  (2, 4, 0, 2)
                else
                  if i.val < 81 then
                    (3, 3, 0, 2)
                  else
                    (4, 2, 0, 2)
    else
      if i.val < 123 then
        if i.val < 102 then
          if i.val < 92 then
            if i.val < 87 then
              if i.val < 84 then
                if i.val < 83 then
                  (5, 1, 0, 2)
                else
                  (6, 0, 0, 2)
              else
                if i.val < 85 then
                  (0, 0, 7, 1)
                else
                  if i.val < 86 then
                    (0, 1, 6, 1)
                  else
                    (1, 0, 6, 1)
            else
              if i.val < 89 then
                if i.val < 88 then
                  (0, 2, 5, 1)
                else
                  (1, 1, 5, 1)
              else
                if i.val < 90 then
                  (2, 0, 5, 1)
                else
                  if i.val < 91 then
                    (0, 3, 4, 1)
                  else
                    (1, 2, 4, 1)
          else
            if i.val < 97 then
              if i.val < 94 then
                if i.val < 93 then
                  (2, 1, 4, 1)
                else
                  (3, 0, 4, 1)
              else
                if i.val < 95 then
                  (0, 4, 3, 1)
                else
                  if i.val < 96 then
                    (1, 3, 3, 1)
                  else
                    (2, 2, 3, 1)
            else
              if i.val < 99 then
                if i.val < 98 then
                  (3, 1, 3, 1)
                else
                  (4, 0, 3, 1)
              else
                if i.val < 100 then
                  (0, 5, 2, 1)
                else
                  if i.val < 101 then
                    (1, 4, 2, 1)
                  else
                    (2, 3, 2, 1)
        else
          if i.val < 112 then
            if i.val < 107 then
              if i.val < 104 then
                if i.val < 103 then
                  (3, 2, 2, 1)
                else
                  (4, 1, 2, 1)
              else
                if i.val < 105 then
                  (5, 0, 2, 1)
                else
                  if i.val < 106 then
                    (0, 6, 1, 1)
                  else
                    (1, 5, 1, 1)
            else
              if i.val < 109 then
                if i.val < 108 then
                  (2, 4, 1, 1)
                else
                  (3, 3, 1, 1)
              else
                if i.val < 110 then
                  (4, 2, 1, 1)
                else
                  if i.val < 111 then
                    (5, 1, 1, 1)
                  else
                    (6, 0, 1, 1)
          else
            if i.val < 117 then
              if i.val < 114 then
                if i.val < 113 then
                  (0, 7, 0, 1)
                else
                  (1, 6, 0, 1)
              else
                if i.val < 115 then
                  (2, 5, 0, 1)
                else
                  if i.val < 116 then
                    (3, 4, 0, 1)
                  else
                    (4, 3, 0, 1)
            else
              if i.val < 120 then
                if i.val < 118 then
                  (5, 2, 0, 1)
                else
                  if i.val < 119 then
                    (6, 1, 0, 1)
                  else
                    (7, 0, 0, 1)
              else
                if i.val < 121 then
                  (0, 0, 8, 0)
                else
                  if i.val < 122 then
                    (0, 1, 7, 0)
                  else
                    (1, 0, 7, 0)
      else
        if i.val < 144 then
          if i.val < 133 then
            if i.val < 128 then
              if i.val < 125 then
                if i.val < 124 then
                  (0, 2, 6, 0)
                else
                  (1, 1, 6, 0)
              else
                if i.val < 126 then
                  (2, 0, 6, 0)
                else
                  if i.val < 127 then
                    (0, 3, 5, 0)
                  else
                    (1, 2, 5, 0)
            else
              if i.val < 130 then
                if i.val < 129 then
                  (2, 1, 5, 0)
                else
                  (3, 0, 5, 0)
              else
                if i.val < 131 then
                  (0, 4, 4, 0)
                else
                  if i.val < 132 then
                    (1, 3, 4, 0)
                  else
                    (2, 2, 4, 0)
          else
            if i.val < 138 then
              if i.val < 135 then
                if i.val < 134 then
                  (3, 1, 4, 0)
                else
                  (4, 0, 4, 0)
              else
                if i.val < 136 then
                  (0, 5, 3, 0)
                else
                  if i.val < 137 then
                    (1, 4, 3, 0)
                  else
                    (2, 3, 3, 0)
            else
              if i.val < 141 then
                if i.val < 139 then
                  (3, 2, 3, 0)
                else
                  if i.val < 140 then
                    (4, 1, 3, 0)
                  else
                    (5, 0, 3, 0)
              else
                if i.val < 142 then
                  (0, 6, 2, 0)
                else
                  if i.val < 143 then
                    (1, 5, 2, 0)
                  else
                    (2, 4, 2, 0)
        else
          if i.val < 154 then
            if i.val < 149 then
              if i.val < 146 then
                if i.val < 145 then
                  (3, 3, 2, 0)
                else
                  (4, 2, 2, 0)
              else
                if i.val < 147 then
                  (5, 1, 2, 0)
                else
                  if i.val < 148 then
                    (6, 0, 2, 0)
                  else
                    (0, 7, 1, 0)
            else
              if i.val < 151 then
                if i.val < 150 then
                  (1, 6, 1, 0)
                else
                  (2, 5, 1, 0)
              else
                if i.val < 152 then
                  (3, 4, 1, 0)
                else
                  if i.val < 153 then
                    (4, 3, 1, 0)
                  else
                    (5, 2, 1, 0)
          else
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 155 then
                  (6, 1, 1, 0)
                else
                  (7, 0, 1, 0)
              else
                if i.val < 157 then
                  (0, 8, 0, 0)
                else
                  if i.val < 158 then
                    (1, 7, 0, 0)
                  else
                    (2, 6, 0, 0)
            else
              if i.val < 162 then
                if i.val < 160 then
                  (3, 5, 0, 0)
                else
                  if i.val < 161 then
                    (4, 4, 0, 0)
                  else
                    (5, 3, 0, 0)
              else
                if i.val < 163 then
                  (6, 2, 0, 0)
                else
                  if i.val < 164 then
                    (7, 1, 0, 0)
                  else
                    (8, 0, 0, 0)

def reductionRow8 : Fin 165 → List (Fin 165 × k) :=
  fun i ↦
    if i.val < 82 then
      if i.val < 41 then
        if i.val < 20 then
          if i.val < 10 then
            if i.val < 5 then
              if i.val < 2 then
                if i.val < 1 then
                  []
                else
                  [(0, 45)]
              else
                if i.val < 3 then
                  [(0, 18)]
                else
                  if i.val < 4 then
                    [(0, 48)]
                  else
                    [(3, 103), (2, 4), (1, 11), (0, 12)]
            else
              if i.val < 7 then
                if i.val < 6 then
                  [(3, 49), (2, 84), (1, 19), (0, 31)]
                else
                  [(3, 91), (2, 61), (1, 53), (0, 59)]
              else
                if i.val < 8 then
                  [(3, 51), (2, 3), (1, 61), (0, 67)]
                else
                  if i.val < 9 then
                    [(3, 3), (2, 13), (1, 53), (0, 42)]
                  else
                    [(7, 108), (6, 107), (4, 1), (2, 105), (0, 107)]
          else
            if i.val < 15 then
              if i.val < 12 then
                if i.val < 11 then
                  [(8, 12), (7, 43), (6, 30), (5, 72), (4, 83), (3, 29), (2, 72), (1, 90), (0, 107)]
                else
                  [(8, 57), (7, 21), (6, 9), (5, 23), (4, 70), (3, 5), (2, 95), (1, 29), (0, 17)]
              else
                if i.val < 13 then
                  [(8, 48), (7, 25), (6, 63), (5, 41), (4, 33), (3, 22), (2, 75), (1, 19), (0, 31)]
                else
                  if i.val < 14 then
                    [(8, 95), (7, 98), (6, 21), (5, 44), (4, 94), (3, 87), (2, 32), (1, 57), (0,
                      38)]
                  else
                    [(8, 62), (7, 48), (6, 95), (5, 59), (4, 29), (3, 97), (2, 66), (1, 93), (0,
                      95)]
            else
              if i.val < 17 then
                if i.val < 16 then
                  [(13, 108), (12, 107), (10, 1), (5, 105), (1, 107)]
                else
                  [(8, 103), (7, 54), (6, 45), (5, 87), (4, 87), (3, 52), (2, 95), (1, 93), (0, 72)]
              else
                if i.val < 18 then
                  [(8, 103), (7, 3), (6, 60), (5, 71), (4, 45), (3, 54), (2, 44), (1, 88), (0, 2)]
                else
                  if i.val < 19 then
                    [(16, 108), (14, 107), (11, 1), (7, 105), (2, 107)]
                  else
                    [(17, 108), (15, 107), (12, 1), (8, 105), (3, 107)]
        else
          if i.val < 30 then
            if i.val < 25 then
              if i.val < 22 then
                if i.val < 21 then
                  [(17, 70), (16, 48), (14, 43), (13, 1), (12, 103), (11, 108), (10, 50), (8, 55),
                    (7, 76), (6, 78), (5, 96), (4, 55), (3, 23), (2, 98), (1, 102), (0, 70)]
                else
                  [(17, 58), (16, 87), (14, 103), (13, 22), (12, 46), (11, 17), (10, 71), (8, 52),
                    (7, 28), (6, 53), (5, 36), (4, 27), (3, 97), (2, 11), (1, 64), (0, 72)]
              else
                if i.val < 23 then
                  [(17, 84), (16, 29), (14, 63), (13, 50), (12, 21), (11, 8), (10, 70), (8, 39), (7,
                    10), (6, 54), (5, 22), (4, 1), (3, 97), (2, 64), (1, 17), (0, 79)]
                else
                  if i.val < 24 then
                    [(17, 3), (16, 39), (14, 10), (13, 19), (12, 95), (11, 51), (10, 80), (8, 1),
                      (7, 47), (6, 60), (5, 42), (4, 85), (3, 23), (2, 2), (1, 26), (0, 18)]
                  else
                    [(23, 11), (22, 18), (21, 95), (20, 27), (17, 36), (16, 53), (14, 23), (12, 81),
                      (11, 61), (10, 15), (8, 70), (7, 40), (6, 58), (5, 88), (4, 36), (3, 38), (2,
                      48), (1, 100), (0, 85)]
            else
              if i.val < 27 then
                if i.val < 26 then
                  [(23, 108), (22, 107), (20, 1), (11, 105), (4, 107)]
                else
                  [(23, 12), (22, 34), (21, 45), (20, 5), (17, 44), (16, 10), (14, 63), (13, 75),
                    (12, 53), (11, 69), (10, 93), (8, 42), (7, 81), (6, 53), (5, 16), (4, 27), (3,
                    19), (2, 88), (1, 103), (0, 91)]
              else
                if i.val < 28 then
                  [(23, 30), (22, 26), (21, 103), (20, 46), (17, 11), (16, 72), (14, 32), (13, 55),
                    (12, 15), (11, 106), (10, 60), (8, 26), (7, 87), (6, 87), (5, 18), (4, 101), (3,
                    31), (2, 35), (1, 14), (0, 104)]
                else
                  if i.val < 29 then
                    [(26, 108), (24, 107), (21, 1), (13, 105), (5, 107)]
                  else
                    [(27, 108), (25, 107), (22, 1), (14, 105), (6, 107)]
          else
            if i.val < 35 then
              if i.val < 32 then
                if i.val < 31 then
                  [(23, 102), (22, 9), (21, 104), (20, 13), (17, 100), (16, 87), (14, 104), (13,
                    64), (12, 67), (11, 48), (10, 50), (8, 58), (7, 76), (6, 50), (5, 15), (4, 49),
                    (3, 44), (2, 40), (1, 48), (0, 98)]
                else
                  [(23, 18), (22, 34), (21, 17), (20, 29), (17, 19), (16, 89), (14, 96), (13, 97),
                    (12, 95), (11, 15), (10, 105), (8, 33), (7, 54), (6, 84), (5, 96), (4, 105), (3,
                    18), (2, 13), (1, 58), (0, 19)]
              else
                if i.val < 33 then
                  [(30, 108), (27, 107), (23, 1), (16, 105), (7, 107)]
                else
                  if i.val < 34 then
                    [(31, 108), (28, 107), (24, 1), (17, 105), (8, 107)]
                  else
                    [(32, 108), (29, 107), (25, 1), (18, 105), (9, 107)]
            else
              if i.val < 38 then
                if i.val < 36 then
                  [(27, 70), (26, 48), (24, 43), (23, 1), (22, 103), (21, 108), (20, 50), (14, 55),
                    (13, 76), (12, 78), (11, 96), (10, 55), (6, 23), (5, 98), (4, 102), (1, 70)]
                else
                  if i.val < 37 then
                    [(31, 70), (30, 48), (27, 43), (26, 1), (24, 103), (23, 108), (21, 50), (17,
                      55), (16, 76), (14, 78), (13, 96), (11, 55), (8, 23), (7, 98), (5, 102), (2,
                      70)]
                  else
                    [(32, 70), (31, 48), (28, 43), (27, 1), (25, 103), (24, 108), (22, 50), (18,
                      55), (17, 76), (15, 78), (14, 96), (12, 55), (9, 23), (8, 98), (6, 102), (3,
                      70)]
              else
                if i.val < 39 then
                  [(31, 58), (30, 87), (27, 103), (26, 22), (24, 46), (23, 17), (21, 71), (17, 52),
                    (16, 28), (14, 53), (13, 36), (11, 27), (8, 97), (7, 11), (5, 64), (2, 72)]
                else
                  if i.val < 40 then
                    [(38, 11), (37, 18), (36, 95), (35, 27), (27, 36), (26, 53), (24, 23), (22, 81),
                      (21, 61), (20, 15), (14, 70), (13, 40), (12, 58), (11, 88), (10, 36), (6, 38),
                      (5, 48), (4, 100), (1, 85)]
                  else
                    [(38, 108), (37, 107), (35, 1), (21, 105), (10, 107)]
      else
        if i.val < 61 then
          if i.val < 51 then
            if i.val < 46 then
              if i.val < 43 then
                if i.val < 42 then
                  [(38, 12), (37, 34), (36, 45), (35, 5), (27, 44), (26, 10), (24, 63), (23, 75),
                    (22, 53), (21, 69), (20, 93), (14, 42), (13, 81), (12, 53), (11, 16), (10, 27),
                    (6, 19), (5, 88), (4, 103), (1, 91)]
                else
                  [(41, 11), (39, 18), (38, 95), (36, 27), (31, 36), (30, 53), (27, 23), (24, 81),
                    (23, 61), (21, 15), (17, 70), (16, 40), (14, 58), (13, 88), (11, 36), (8, 38),
                    (7, 48), (5, 100), (2, 85)]
              else
                if i.val < 44 then
                  [(41, 108), (39, 107), (36, 1), (23, 105), (11, 107)]
                else
                  if i.val < 45 then
                    [(42, 108), (40, 107), (37, 1), (24, 105), (12, 107)]
                  else
                    [(41, 12), (39, 34), (38, 45), (36, 5), (31, 44), (30, 10), (27, 63), (26, 75),
                      (24, 53), (23, 69), (21, 93), (17, 42), (16, 81), (14, 53), (13, 16), (11,
                      27), (8, 19), (7, 88), (5, 103), (2, 91)]
            else
              if i.val < 48 then
                if i.val < 47 then
                  [(42, 12), (40, 34), (39, 45), (37, 5), (32, 44), (31, 10), (28, 63), (27, 75),
                    (25, 53), (24, 69), (22, 93), (18, 42), (17, 81), (15, 53), (14, 16), (12, 27),
                    (9, 19), (8, 88), (6, 103), (3, 91)]
                else
                  [(45, 108), (42, 107), (38, 1), (26, 105), (13, 107)]
              else
                if i.val < 49 then
                  [(46, 108), (43, 107), (39, 1), (27, 105), (14, 107)]
                else
                  if i.val < 50 then
                    [(47, 108), (44, 107), (40, 1), (28, 105), (15, 107)]
                  else
                    [(41, 102), (39, 9), (38, 104), (36, 13), (31, 100), (30, 87), (27, 104), (26,
                      64), (24, 67), (23, 48), (21, 50), (17, 58), (16, 76), (14, 50), (13, 15),
                      (11, 49), (8, 44), (7, 40), (5, 48), (2, 98)]
          else
            if i.val < 56 then
              if i.val < 53 then
                if i.val < 52 then
                  [(42, 102), (40, 9), (39, 104), (37, 13), (32, 100), (31, 87), (28, 104), (27,
                    64), (25, 67), (24, 48), (22, 50), (18, 58), (17, 76), (15, 50), (14, 15), (12,
                    49), (9, 44), (8, 40), (6, 48), (3, 98)]
                else
                  [(50, 108), (46, 107), (41, 1), (30, 105), (16, 107)]
              else
                if i.val < 54 then
                  [(51, 108), (47, 107), (42, 1), (31, 105), (17, 107)]
                else
                  if i.val < 55 then
                    [(52, 108), (48, 107), (43, 1), (32, 105), (18, 107)]
                  else
                    [(53, 108), (49, 107), (44, 1), (33, 105), (19, 107)]
            else
              if i.val < 58 then
                if i.val < 57 then
                  [(42, 70), (41, 48), (39, 43), (38, 1), (37, 103), (36, 108), (35, 50), (24, 55),
                    (23, 76), (22, 78), (21, 96), (20, 55), (12, 23), (11, 98), (10, 102), (4, 70)]
                else
                  [(46, 70), (45, 48), (42, 43), (41, 1), (39, 103), (38, 108), (36, 50), (27, 55),
                    (26, 76), (24, 78), (23, 96), (21, 55), (14, 23), (13, 98), (11, 102), (5, 70)]
              else
                if i.val < 59 then
                  [(47, 70), (46, 48), (43, 43), (42, 1), (40, 103), (39, 108), (37, 50), (28, 55),
                    (27, 76), (25, 78), (24, 96), (22, 55), (15, 23), (14, 98), (12, 102), (6, 70)]
                else
                  if i.val < 60 then
                    [(51, 70), (50, 48), (46, 43), (45, 1), (42, 103), (41, 108), (38, 50), (31,
                      55), (30, 76), (27, 78), (26, 96), (23, 55), (17, 23), (16, 98), (13, 102),
                      (7, 70)]
                  else
                    [(59, 11), (58, 18), (57, 95), (56, 27), (42, 36), (41, 53), (39, 23), (37, 81),
                      (36, 61), (35, 15), (24, 70), (23, 40), (22, 58), (21, 88), (20, 36), (12,
                      38), (11, 48), (10, 100), (4, 85)]
        else
          if i.val < 71 then
            if i.val < 66 then
              if i.val < 63 then
                if i.val < 62 then
                  [(59, 108), (58, 107), (56, 1), (36, 105), (20, 107)]
                else
                  [(59, 12), (58, 34), (57, 45), (56, 5), (42, 44), (41, 10), (39, 63), (38, 75),
                    (37, 53), (36, 69), (35, 93), (24, 42), (23, 81), (22, 53), (21, 16), (20, 27),
                    (12, 19), (11, 88), (10, 103), (4, 91)]
              else
                if i.val < 64 then
                  [(62, 11), (60, 18), (59, 95), (57, 27), (46, 36), (45, 53), (42, 23), (39, 81),
                    (38, 61), (36, 15), (27, 70), (26, 40), (24, 58), (23, 88), (21, 36), (14, 38),
                    (13, 48), (11, 100), (5, 85)]
                else
                  if i.val < 65 then
                    [(62, 108), (60, 107), (57, 1), (38, 105), (21, 107)]
                  else
                    [(63, 108), (61, 107), (58, 1), (39, 105), (22, 107)]
            else
              if i.val < 68 then
                if i.val < 67 then
                  [(62, 12), (60, 34), (59, 45), (57, 5), (46, 44), (45, 10), (42, 63), (41, 75),
                    (39, 53), (38, 69), (36, 93), (27, 42), (26, 81), (24, 53), (23, 16), (21, 27),
                    (14, 19), (13, 88), (11, 103), (5, 91)]
                else
                  [(66, 11), (63, 18), (62, 95), (59, 27), (51, 36), (50, 53), (46, 23), (42, 81),
                    (41, 61), (38, 15), (31, 70), (30, 40), (27, 58), (26, 88), (23, 36), (17, 38),
                    (16, 48), (13, 100), (7, 85)]
              else
                if i.val < 69 then
                  [(66, 108), (63, 107), (59, 1), (41, 105), (23, 107)]
                else
                  if i.val < 70 then
                    [(67, 108), (64, 107), (60, 1), (42, 105), (24, 107)]
                  else
                    [(68, 108), (65, 107), (61, 1), (43, 105), (25, 107)]
          else
            if i.val < 76 then
              if i.val < 73 then
                if i.val < 72 then
                  [(66, 12), (63, 34), (62, 45), (59, 5), (51, 44), (50, 10), (46, 63), (45, 75),
                    (42, 53), (41, 69), (38, 93), (31, 42), (30, 81), (27, 53), (26, 16), (23, 27),
                    (17, 19), (16, 88), (13, 103), (7, 91)]
                else
                  [(67, 12), (64, 34), (63, 45), (60, 5), (52, 44), (51, 10), (47, 63), (46, 75),
                    (43, 53), (42, 69), (39, 93), (32, 42), (31, 81), (28, 53), (27, 16), (24, 27),
                    (18, 19), (17, 88), (14, 103), (8, 91)]
              else
                if i.val < 74 then
                  [(71, 108), (67, 107), (62, 1), (45, 105), (26, 107)]
                else
                  if i.val < 75 then
                    [(72, 108), (68, 107), (63, 1), (46, 105), (27, 107)]
                  else
                    [(73, 108), (69, 107), (64, 1), (47, 105), (28, 107)]
            else
              if i.val < 79 then
                if i.val < 77 then
                  [(74, 108), (70, 107), (65, 1), (48, 105), (29, 107)]
                else
                  if i.val < 78 then
                    [(66, 102), (63, 9), (62, 104), (59, 13), (51, 100), (50, 87), (46, 104), (45,
                      64), (42, 67), (41, 48), (38, 50), (31, 58), (30, 76), (27, 50), (26, 15),
                      (23, 49), (17, 44), (16, 40), (13, 48), (7, 98)]
                  else
                    [(67, 102), (64, 9), (63, 104), (60, 13), (52, 100), (51, 87), (47, 104), (46,
                      64), (43, 67), (42, 48), (39, 50), (32, 58), (31, 76), (28, 50), (27, 15),
                      (24, 49), (18, 44), (17, 40), (14, 48), (8, 98)]
              else
                if i.val < 80 then
                  [(77, 108), (72, 107), (66, 1), (50, 105), (30, 107)]
                else
                  if i.val < 81 then
                    [(78, 108), (73, 107), (67, 1), (51, 105), (31, 107)]
                  else
                    [(79, 108), (74, 107), (68, 1), (52, 105), (32, 107)]
    else
      if i.val < 123 then
        if i.val < 102 then
          if i.val < 92 then
            if i.val < 87 then
              if i.val < 84 then
                if i.val < 83 then
                  [(80, 108), (75, 107), (69, 1), (53, 105), (33, 107)]
                else
                  [(81, 108), (76, 107), (70, 1), (54, 105), (34, 107)]
              else
                if i.val < 85 then
                  [(63, 70), (62, 48), (60, 43), (59, 1), (58, 103), (57, 108), (56, 50), (39, 55),
                    (38, 76), (37, 78), (36, 96), (35, 55), (22, 23), (21, 98), (20, 102), (10, 70)]
                else
                  if i.val < 86 then
                    [(67, 70), (66, 48), (63, 43), (62, 1), (60, 103), (59, 108), (57, 50), (42,
                      55), (41, 76), (39, 78), (38, 96), (36, 55), (24, 23), (23, 98), (21, 102),
                      (11, 70)]
                  else
                    [(68, 70), (67, 48), (64, 43), (63, 1), (61, 103), (60, 108), (58, 50), (43,
                      55), (42, 76), (40, 78), (39, 96), (37, 55), (25, 23), (24, 98), (22, 102),
                      (12, 70)]
            else
              if i.val < 89 then
                if i.val < 88 then
                  [(72, 70), (71, 48), (67, 43), (66, 1), (63, 103), (62, 108), (59, 50), (46, 55),
                    (45, 76), (42, 78), (41, 96), (38, 55), (27, 23), (26, 98), (23, 102), (13, 70)]
                else
                  [(87, 11), (86, 18), (85, 95), (84, 27), (63, 36), (62, 53), (60, 23), (58, 81),
                    (57, 61), (56, 15), (39, 70), (38, 40), (37, 58), (36, 88), (35, 36), (22, 38),
                    (21, 48), (20, 100), (10, 85)]
              else
                if i.val < 90 then
                  [(87, 108), (86, 107), (84, 1), (57, 105), (35, 107)]
                else
                  if i.val < 91 then
                    [(87, 12), (86, 34), (85, 45), (84, 5), (63, 44), (62, 10), (60, 63), (59, 75),
                      (58, 53), (57, 69), (56, 93), (39, 42), (38, 81), (37, 53), (36, 16), (35,
                      27), (22, 19), (21, 88), (20, 103), (10, 91)]
                  else
                    [(90, 11), (88, 18), (87, 95), (85, 27), (67, 36), (66, 53), (63, 23), (60, 81),
                      (59, 61), (57, 15), (42, 70), (41, 40), (39, 58), (38, 88), (36, 36), (24,
                      38), (23, 48), (21, 100), (11, 85)]
          else
            if i.val < 97 then
              if i.val < 94 then
                if i.val < 93 then
                  [(90, 108), (88, 107), (85, 1), (59, 105), (36, 107)]
                else
                  [(91, 108), (89, 107), (86, 1), (60, 105), (37, 107)]
              else
                if i.val < 95 then
                  [(90, 12), (88, 34), (87, 45), (85, 5), (67, 44), (66, 10), (63, 63), (62, 75),
                    (60, 53), (59, 69), (57, 93), (42, 42), (41, 81), (39, 53), (38, 16), (36, 27),
                    (24, 19), (23, 88), (21, 103), (11, 91)]
                else
                  if i.val < 96 then
                    [(94, 11), (91, 18), (90, 95), (87, 27), (72, 36), (71, 53), (67, 23), (63, 81),
                      (62, 61), (59, 15), (46, 70), (45, 40), (42, 58), (41, 88), (38, 36), (27,
                      38), (26, 48), (23, 100), (13, 85)]
                  else
                    [(94, 108), (91, 107), (87, 1), (62, 105), (38, 107)]
            else
              if i.val < 99 then
                if i.val < 98 then
                  [(95, 108), (92, 107), (88, 1), (63, 105), (39, 107)]
                else
                  [(96, 108), (93, 107), (89, 1), (64, 105), (40, 107)]
              else
                if i.val < 100 then
                  [(94, 12), (91, 34), (90, 45), (87, 5), (72, 44), (71, 10), (67, 63), (66, 75),
                    (63, 53), (62, 69), (59, 93), (46, 42), (45, 81), (42, 53), (41, 16), (38, 27),
                    (27, 19), (26, 88), (23, 103), (13, 91)]
                else
                  if i.val < 101 then
                    [(99, 11), (95, 18), (94, 95), (90, 27), (78, 36), (77, 53), (72, 23), (67, 81),
                      (66, 61), (62, 15), (51, 70), (50, 40), (46, 58), (45, 88), (41, 36), (31,
                      38), (30, 48), (26, 100), (16, 85)]
                  else
                    [(99, 108), (95, 107), (90, 1), (66, 105), (41, 107)]
        else
          if i.val < 112 then
            if i.val < 107 then
              if i.val < 104 then
                if i.val < 103 then
                  [(100, 108), (96, 107), (91, 1), (67, 105), (42, 107)]
                else
                  [(101, 108), (97, 107), (92, 1), (68, 105), (43, 107)]
              else
                if i.val < 105 then
                  [(102, 108), (98, 107), (93, 1), (69, 105), (44, 107)]
                else
                  if i.val < 106 then
                    [(99, 12), (95, 34), (94, 45), (90, 5), (78, 44), (77, 10), (72, 63), (71, 75),
                      (67, 53), (66, 69), (62, 93), (51, 42), (50, 81), (46, 53), (45, 16), (41,
                      27), (31, 19), (30, 88), (26, 103), (16, 91)]
                  else
                    [(100, 12), (96, 34), (95, 45), (91, 5), (79, 44), (78, 10), (73, 63), (72, 75),
                      (68, 53), (67, 69), (63, 93), (52, 42), (51, 81), (47, 53), (46, 16), (42,
                      27), (32, 19), (31, 88), (27, 103), (17, 91)]
            else
              if i.val < 109 then
                if i.val < 108 then
                  [(105, 108), (100, 107), (94, 1), (71, 105), (45, 107)]
                else
                  [(106, 108), (101, 107), (95, 1), (72, 105), (46, 107)]
              else
                if i.val < 110 then
                  [(107, 108), (102, 107), (96, 1), (73, 105), (47, 107)]
                else
                  if i.val < 111 then
                    [(108, 108), (103, 107), (97, 1), (74, 105), (48, 107)]
                  else
                    [(109, 108), (104, 107), (98, 1), (75, 105), (49, 107)]
          else
            if i.val < 117 then
              if i.val < 114 then
                if i.val < 113 then
                  [(99, 102), (95, 9), (94, 104), (90, 13), (78, 100), (77, 87), (72, 104), (71,
                    64), (67, 67), (66, 48), (62, 50), (51, 58), (50, 76), (46, 50), (45, 15), (41,
                    49), (31, 44), (30, 40), (26, 48), (16, 98)]
                else
                  [(100, 102), (96, 9), (95, 104), (91, 13), (79, 100), (78, 87), (73, 104), (72,
                    64), (68, 67), (67, 48), (63, 50), (52, 58), (51, 76), (47, 50), (46, 15), (42,
                    49), (32, 44), (31, 40), (27, 48), (17, 98)]
              else
                if i.val < 115 then
                  [(112, 108), (106, 107), (99, 1), (77, 105), (50, 107)]
                else
                  if i.val < 116 then
                    [(113, 108), (107, 107), (100, 1), (78, 105), (51, 107)]
                  else
                    [(114, 108), (108, 107), (101, 1), (79, 105), (52, 107)]
            else
              if i.val < 120 then
                if i.val < 118 then
                  [(115, 108), (109, 107), (102, 1), (80, 105), (53, 107)]
                else
                  if i.val < 119 then
                    [(116, 108), (110, 107), (103, 1), (81, 105), (54, 107)]
                  else
                    [(117, 108), (111, 107), (104, 1), (82, 105), (55, 107)]
              else
                if i.val < 121 then
                  [(63, 14), (62, 69), (60, 105), (59, 79), (58, 2), (57, 64), (56, 65), (39, 65),
                    (38, 83), (37, 70), (36, 13), (35, 20), (22, 93), (21, 85), (20, 32), (10, 2)]
                else
                  if i.val < 122 then
                    [(67, 14), (66, 69), (63, 105), (62, 79), (60, 2), (59, 64), (57, 65), (42, 65),
                      (41, 83), (39, 70), (38, 13), (36, 20), (24, 93), (23, 85), (21, 32), (11, 2)]
                  else
                    [(68, 14), (67, 69), (64, 105), (63, 79), (61, 2), (60, 64), (58, 65), (43, 65),
                      (42, 83), (40, 70), (39, 13), (37, 20), (25, 93), (24, 85), (22, 32), (12, 2)]
      else
        if i.val < 144 then
          if i.val < 133 then
            if i.val < 128 then
              if i.val < 125 then
                if i.val < 124 then
                  [(72, 14), (71, 69), (67, 105), (66, 79), (63, 2), (62, 64), (59, 65), (46, 65),
                    (45, 83), (42, 70), (41, 13), (38, 20), (27, 93), (26, 85), (23, 32), (13, 2)]
                else
                  [(123, 11), (122, 18), (121, 95), (120, 27), (91, 36), (90, 53), (88, 23), (86,
                    81), (85, 61), (84, 15), (60, 70), (59, 40), (58, 58), (57, 88), (56, 36), (37,
                    38), (36, 48), (35, 100), (20, 85)]
              else
                if i.val < 126 then
                  [(123, 108), (122, 107), (120, 1), (85, 105), (56, 107)]
                else
                  if i.val < 127 then
                    [(123, 12), (122, 34), (121, 45), (120, 5), (91, 44), (90, 10), (88, 63), (87,
                      75), (86, 53), (85, 69), (84, 93), (60, 42), (59, 81), (58, 53), (57, 16),
                      (56, 27), (37, 19), (36, 88), (35, 103), (20, 91)]
                  else
                    [(126, 11), (124, 18), (123, 95), (121, 27), (95, 36), (94, 53), (91, 23), (88,
                      81), (87, 61), (85, 15), (63, 70), (62, 40), (60, 58), (59, 88), (57, 36),
                      (39, 38), (38, 48), (36, 100), (21, 85)]
            else
              if i.val < 130 then
                if i.val < 129 then
                  [(126, 108), (124, 107), (121, 1), (87, 105), (57, 107)]
                else
                  [(127, 108), (125, 107), (122, 1), (88, 105), (58, 107)]
              else
                if i.val < 131 then
                  [(126, 12), (124, 34), (123, 45), (121, 5), (95, 44), (94, 10), (91, 63), (90,
                    75), (88, 53), (87, 69), (85, 93), (63, 42), (62, 81), (60, 53), (59, 16), (57,
                    27), (39, 19), (38, 88), (36, 103), (21, 91)]
                else
                  if i.val < 132 then
                    [(130, 11), (127, 18), (126, 95), (123, 27), (100, 36), (99, 53), (95, 23), (91,
                      81), (90, 61), (87, 15), (67, 70), (66, 40), (63, 58), (62, 88), (59, 36),
                      (42, 38), (41, 48), (38, 100), (23, 85)]
                  else
                    [(130, 108), (127, 107), (123, 1), (90, 105), (59, 107)]
          else
            if i.val < 138 then
              if i.val < 135 then
                if i.val < 134 then
                  [(131, 108), (128, 107), (124, 1), (91, 105), (60, 107)]
                else
                  [(132, 108), (129, 107), (125, 1), (92, 105), (61, 107)]
              else
                if i.val < 136 then
                  [(130, 12), (127, 34), (126, 45), (123, 5), (100, 44), (99, 10), (95, 63), (94,
                    75), (91, 53), (90, 69), (87, 93), (67, 42), (66, 81), (63, 53), (62, 16), (59,
                    27), (42, 19), (41, 88), (38, 103), (23, 91)]
                else
                  if i.val < 137 then
                    [(135, 11), (131, 18), (130, 95), (126, 27), (106, 36), (105, 53), (100, 23),
                      (95, 81), (94, 61), (90, 15), (72, 70), (71, 40), (67, 58), (66, 88), (62,
                      36), (46, 38), (45, 48), (41, 100), (26, 85)]
                  else
                    [(135, 108), (131, 107), (126, 1), (94, 105), (62, 107)]
            else
              if i.val < 141 then
                if i.val < 139 then
                  [(136, 108), (132, 107), (127, 1), (95, 105), (63, 107)]
                else
                  if i.val < 140 then
                    [(137, 108), (133, 107), (128, 1), (96, 105), (64, 107)]
                  else
                    [(138, 108), (134, 107), (129, 1), (97, 105), (65, 107)]
              else
                if i.val < 142 then
                  [(135, 12), (131, 34), (130, 45), (126, 5), (106, 44), (105, 10), (100, 63), (99,
                    75), (95, 53), (94, 69), (90, 93), (72, 42), (71, 81), (67, 53), (66, 16), (62,
                    27), (46, 19), (45, 88), (41, 103), (26, 91)]
                else
                  if i.val < 143 then
                    [(141, 11), (136, 18), (135, 95), (130, 27), (113, 36), (112, 53), (106, 23),
                      (100, 81), (99, 61), (94, 15), (78, 70), (77, 40), (72, 58), (71, 88), (66,
                      36), (51, 38), (50, 48), (45, 100), (30, 85)]
                  else
                    [(141, 108), (136, 107), (130, 1), (99, 105), (66, 107)]
        else
          if i.val < 154 then
            if i.val < 149 then
              if i.val < 146 then
                if i.val < 145 then
                  [(142, 108), (137, 107), (131, 1), (100, 105), (67, 107)]
                else
                  [(143, 108), (138, 107), (132, 1), (101, 105), (68, 107)]
              else
                if i.val < 147 then
                  [(144, 108), (139, 107), (133, 1), (102, 105), (69, 107)]
                else
                  if i.val < 148 then
                    [(145, 108), (140, 107), (134, 1), (103, 105), (70, 107)]
                  else
                    [(141, 12), (136, 34), (135, 45), (130, 5), (113, 44), (112, 10), (106, 63),
                      (105, 75), (100, 53), (99, 69), (94, 93), (78, 42), (77, 81), (72, 53), (71,
                      16), (66, 27), (51, 19), (50, 88), (45, 103), (30, 91)]
            else
              if i.val < 151 then
                if i.val < 150 then
                  [(142, 12), (137, 34), (136, 45), (131, 5), (114, 44), (113, 10), (107, 63), (106,
                    75), (101, 53), (100, 69), (95, 93), (79, 42), (78, 81), (73, 53), (72, 16),
                    (67, 27), (52, 19), (51, 88), (46, 103), (31, 91)]
                else
                  [(148, 108), (142, 107), (135, 1), (105, 105), (71, 107)]
              else
                if i.val < 152 then
                  [(149, 108), (143, 107), (136, 1), (106, 105), (72, 107)]
                else
                  if i.val < 153 then
                    [(150, 108), (144, 107), (137, 1), (107, 105), (73, 107)]
                  else
                    [(151, 108), (145, 107), (138, 1), (108, 105), (74, 107)]
          else
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 155 then
                  [(152, 108), (146, 107), (139, 1), (109, 105), (75, 107)]
                else
                  [(153, 108), (147, 107), (140, 1), (110, 105), (76, 107)]
              else
                if i.val < 157 then
                  [(141, 102), (136, 9), (135, 104), (130, 13), (113, 100), (112, 87), (106, 104),
                    (105, 64), (100, 67), (99, 48), (94, 50), (78, 58), (77, 76), (72, 50), (71,
                    15), (66, 49), (51, 44), (50, 40), (45, 48), (30, 98)]
                else
                  if i.val < 158 then
                    [(142, 102), (137, 9), (136, 104), (131, 13), (114, 100), (113, 87), (107, 104),
                      (106, 64), (101, 67), (100, 48), (95, 50), (79, 58), (78, 76), (73, 50), (72,
                      15), (67, 49), (52, 44), (51, 40), (46, 48), (31, 98)]
                  else
                    [(156, 108), (149, 107), (141, 1), (112, 105), (77, 107)]
            else
              if i.val < 162 then
                if i.val < 160 then
                  [(157, 108), (150, 107), (142, 1), (113, 105), (78, 107)]
                else
                  if i.val < 161 then
                    [(158, 108), (151, 107), (143, 1), (114, 105), (79, 107)]
                  else
                    [(159, 108), (152, 107), (144, 1), (115, 105), (80, 107)]
              else
                if i.val < 163 then
                  [(160, 108), (153, 107), (145, 1), (116, 105), (81, 107)]
                else
                  if i.val < 164 then
                    [(161, 108), (154, 107), (146, 1), (117, 105), (82, 107)]
                  else
                    [(162, 108), (155, 107), (147, 1), (118, 105), (83, 107)]

def reductionIndex8 : Fin 165 → Fin 30 :=
  fun i ↦
    if i.val < 82 then
      if i.val < 41 then
        if i.val < 20 then
          if i.val < 10 then
            if i.val < 5 then
              if i.val < 2 then
                if i.val < 1 then
                  0
                else
                  26
              else
                if i.val < 3 then
                  27
                else
                  if i.val < 4 then
                    28
                  else
                    21
            else
              if i.val < 7 then
                if i.val < 6 then
                  22
                else
                  23
              else
                if i.val < 8 then
                  24
                else
                  if i.val < 9 then
                    25
                  else
                    0
          else
            if i.val < 15 then
              if i.val < 12 then
                if i.val < 11 then
                  14
                else
                  15
              else
                if i.val < 13 then
                  16
                else
                  if i.val < 14 then
                    17
                  else
                    18
            else
              if i.val < 17 then
                if i.val < 16 then
                  0
                else
                  19
              else
                if i.val < 18 then
                  20
                else
                  if i.val < 19 then
                    0
                  else
                    0
        else
          if i.val < 30 then
            if i.val < 25 then
              if i.val < 22 then
                if i.val < 21 then
                  6
                else
                  7
              else
                if i.val < 23 then
                  8
                else
                  if i.val < 24 then
                    9
                  else
                    1
            else
              if i.val < 27 then
                if i.val < 26 then
                  0
                else
                  2
              else
                if i.val < 28 then
                  3
                else
                  if i.val < 29 then
                    0
                  else
                    0
          else
            if i.val < 35 then
              if i.val < 32 then
                if i.val < 31 then
                  4
                else
                  5
              else
                if i.val < 33 then
                  0
                else
                  if i.val < 34 then
                    0
                  else
                    0
            else
              if i.val < 38 then
                if i.val < 36 then
                  6
                else
                  if i.val < 37 then
                    6
                  else
                    6
              else
                if i.val < 39 then
                  7
                else
                  if i.val < 40 then
                    1
                  else
                    0
      else
        if i.val < 61 then
          if i.val < 51 then
            if i.val < 46 then
              if i.val < 43 then
                if i.val < 42 then
                  2
                else
                  1
              else
                if i.val < 44 then
                  0
                else
                  if i.val < 45 then
                    0
                  else
                    2
            else
              if i.val < 48 then
                if i.val < 47 then
                  2
                else
                  0
              else
                if i.val < 49 then
                  0
                else
                  if i.val < 50 then
                    0
                  else
                    4
          else
            if i.val < 56 then
              if i.val < 53 then
                if i.val < 52 then
                  4
                else
                  0
              else
                if i.val < 54 then
                  0
                else
                  if i.val < 55 then
                    0
                  else
                    0
            else
              if i.val < 58 then
                if i.val < 57 then
                  6
                else
                  6
              else
                if i.val < 59 then
                  6
                else
                  if i.val < 60 then
                    6
                  else
                    1
        else
          if i.val < 71 then
            if i.val < 66 then
              if i.val < 63 then
                if i.val < 62 then
                  0
                else
                  2
              else
                if i.val < 64 then
                  1
                else
                  if i.val < 65 then
                    0
                  else
                    0
            else
              if i.val < 68 then
                if i.val < 67 then
                  2
                else
                  1
              else
                if i.val < 69 then
                  0
                else
                  if i.val < 70 then
                    0
                  else
                    0
          else
            if i.val < 76 then
              if i.val < 73 then
                if i.val < 72 then
                  2
                else
                  2
              else
                if i.val < 74 then
                  0
                else
                  if i.val < 75 then
                    0
                  else
                    0
            else
              if i.val < 79 then
                if i.val < 77 then
                  0
                else
                  if i.val < 78 then
                    4
                  else
                    4
              else
                if i.val < 80 then
                  0
                else
                  if i.val < 81 then
                    0
                  else
                    0
    else
      if i.val < 123 then
        if i.val < 102 then
          if i.val < 92 then
            if i.val < 87 then
              if i.val < 84 then
                if i.val < 83 then
                  0
                else
                  0
              else
                if i.val < 85 then
                  6
                else
                  if i.val < 86 then
                    6
                  else
                    6
            else
              if i.val < 89 then
                if i.val < 88 then
                  6
                else
                  1
              else
                if i.val < 90 then
                  0
                else
                  if i.val < 91 then
                    2
                  else
                    1
          else
            if i.val < 97 then
              if i.val < 94 then
                if i.val < 93 then
                  0
                else
                  0
              else
                if i.val < 95 then
                  2
                else
                  if i.val < 96 then
                    1
                  else
                    0
            else
              if i.val < 99 then
                if i.val < 98 then
                  0
                else
                  0
              else
                if i.val < 100 then
                  2
                else
                  if i.val < 101 then
                    1
                  else
                    0
        else
          if i.val < 112 then
            if i.val < 107 then
              if i.val < 104 then
                if i.val < 103 then
                  0
                else
                  0
              else
                if i.val < 105 then
                  0
                else
                  if i.val < 106 then
                    2
                  else
                    2
            else
              if i.val < 109 then
                if i.val < 108 then
                  0
                else
                  0
              else
                if i.val < 110 then
                  0
                else
                  if i.val < 111 then
                    0
                  else
                    0
          else
            if i.val < 117 then
              if i.val < 114 then
                if i.val < 113 then
                  4
                else
                  4
              else
                if i.val < 115 then
                  0
                else
                  if i.val < 116 then
                    0
                  else
                    0
            else
              if i.val < 120 then
                if i.val < 118 then
                  0
                else
                  if i.val < 119 then
                    0
                  else
                    0
              else
                if i.val < 121 then
                  10
                else
                  if i.val < 122 then
                    10
                  else
                    10
      else
        if i.val < 144 then
          if i.val < 133 then
            if i.val < 128 then
              if i.val < 125 then
                if i.val < 124 then
                  10
                else
                  1
              else
                if i.val < 126 then
                  0
                else
                  if i.val < 127 then
                    2
                  else
                    1
            else
              if i.val < 130 then
                if i.val < 129 then
                  0
                else
                  0
              else
                if i.val < 131 then
                  2
                else
                  if i.val < 132 then
                    1
                  else
                    0
          else
            if i.val < 138 then
              if i.val < 135 then
                if i.val < 134 then
                  0
                else
                  0
              else
                if i.val < 136 then
                  2
                else
                  if i.val < 137 then
                    1
                  else
                    0
            else
              if i.val < 141 then
                if i.val < 139 then
                  0
                else
                  if i.val < 140 then
                    0
                  else
                    0
              else
                if i.val < 142 then
                  2
                else
                  if i.val < 143 then
                    1
                  else
                    0
        else
          if i.val < 154 then
            if i.val < 149 then
              if i.val < 146 then
                if i.val < 145 then
                  0
                else
                  0
              else
                if i.val < 147 then
                  0
                else
                  if i.val < 148 then
                    0
                  else
                    2
            else
              if i.val < 151 then
                if i.val < 150 then
                  2
                else
                  0
              else
                if i.val < 152 then
                  0
                else
                  if i.val < 153 then
                    0
                  else
                    0
          else
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 155 then
                  0
                else
                  0
              else
                if i.val < 157 then
                  4
                else
                  if i.val < 158 then
                    4
                  else
                    0
            else
              if i.val < 162 then
                if i.val < 160 then
                  0
                else
                  if i.val < 161 then
                    0
                  else
                    0
              else
                if i.val < 163 then
                  0
                else
                  if i.val < 164 then
                    0
                  else
                    0

def reductionShift8 : Fin 165 → E4 :=
  fun i ↦
    if i.val < 82 then
      if i.val < 41 then
        if i.val < 20 then
          if i.val < 10 then
            if i.val < 5 then
              if i.val < 2 then
                if i.val < 1 then
                  (0, 0, 0, 0)
                else
                  (0, 0, 0, 0)
              else
                if i.val < 3 then
                  (0, 0, 0, 0)
                else
                  if i.val < 4 then
                    (0, 0, 0, 0)
                  else
                    (0, 0, 0, 1)
            else
              if i.val < 7 then
                if i.val < 6 then
                  (0, 0, 0, 1)
                else
                  (0, 0, 0, 1)
              else
                if i.val < 8 then
                  (0, 0, 0, 1)
                else
                  if i.val < 9 then
                    (0, 0, 0, 1)
                  else
                    (0, 0, 0, 6)
          else
            if i.val < 15 then
              if i.val < 12 then
                if i.val < 11 then
                  (0, 0, 0, 2)
                else
                  (0, 0, 0, 2)
              else
                if i.val < 13 then
                  (0, 0, 0, 2)
                else
                  if i.val < 14 then
                    (0, 0, 0, 2)
                  else
                    (0, 0, 0, 2)
            else
              if i.val < 17 then
                if i.val < 16 then
                  (0, 0, 1, 5)
                else
                  (0, 0, 0, 2)
              else
                if i.val < 18 then
                  (0, 0, 0, 2)
                else
                  if i.val < 19 then
                    (0, 1, 0, 5)
                  else
                    (1, 0, 0, 5)
        else
          if i.val < 30 then
            if i.val < 25 then
              if i.val < 22 then
                if i.val < 21 then
                  (0, 0, 0, 3)
                else
                  (0, 0, 0, 3)
              else
                if i.val < 23 then
                  (0, 0, 0, 3)
                else
                  if i.val < 24 then
                    (0, 0, 0, 3)
                  else
                    (0, 0, 0, 4)
            else
              if i.val < 27 then
                if i.val < 26 then
                  (0, 0, 2, 4)
                else
                  (0, 0, 0, 4)
              else
                if i.val < 28 then
                  (0, 0, 0, 4)
                else
                  if i.val < 29 then
                    (0, 1, 1, 4)
                  else
                    (1, 0, 1, 4)
          else
            if i.val < 35 then
              if i.val < 32 then
                if i.val < 31 then
                  (0, 0, 0, 4)
                else
                  (0, 0, 0, 4)
              else
                if i.val < 33 then
                  (0, 2, 0, 4)
                else
                  if i.val < 34 then
                    (1, 1, 0, 4)
                  else
                    (2, 0, 0, 4)
            else
              if i.val < 38 then
                if i.val < 36 then
                  (0, 0, 1, 2)
                else
                  if i.val < 37 then
                    (0, 1, 0, 2)
                  else
                    (1, 0, 0, 2)
              else
                if i.val < 39 then
                  (0, 1, 0, 2)
                else
                  if i.val < 40 then
                    (0, 0, 1, 3)
                  else
                    (0, 0, 3, 3)
      else
        if i.val < 61 then
          if i.val < 51 then
            if i.val < 46 then
              if i.val < 43 then
                if i.val < 42 then
                  (0, 0, 1, 3)
                else
                  (0, 1, 0, 3)
              else
                if i.val < 44 then
                  (0, 1, 2, 3)
                else
                  if i.val < 45 then
                    (1, 0, 2, 3)
                  else
                    (0, 1, 0, 3)
            else
              if i.val < 48 then
                if i.val < 47 then
                  (1, 0, 0, 3)
                else
                  (0, 2, 1, 3)
              else
                if i.val < 49 then
                  (1, 1, 1, 3)
                else
                  if i.val < 50 then
                    (2, 0, 1, 3)
                  else
                    (0, 1, 0, 3)
          else
            if i.val < 56 then
              if i.val < 53 then
                if i.val < 52 then
                  (1, 0, 0, 3)
                else
                  (0, 3, 0, 3)
              else
                if i.val < 54 then
                  (1, 2, 0, 3)
                else
                  if i.val < 55 then
                    (2, 1, 0, 3)
                  else
                    (3, 0, 0, 3)
            else
              if i.val < 58 then
                if i.val < 57 then
                  (0, 0, 2, 1)
                else
                  (0, 1, 1, 1)
              else
                if i.val < 59 then
                  (1, 0, 1, 1)
                else
                  if i.val < 60 then
                    (0, 2, 0, 1)
                  else
                    (0, 0, 2, 2)
        else
          if i.val < 71 then
            if i.val < 66 then
              if i.val < 63 then
                if i.val < 62 then
                  (0, 0, 4, 2)
                else
                  (0, 0, 2, 2)
              else
                if i.val < 64 then
                  (0, 1, 1, 2)
                else
                  if i.val < 65 then
                    (0, 1, 3, 2)
                  else
                    (1, 0, 3, 2)
            else
              if i.val < 68 then
                if i.val < 67 then
                  (0, 1, 1, 2)
                else
                  (0, 2, 0, 2)
              else
                if i.val < 69 then
                  (0, 2, 2, 2)
                else
                  if i.val < 70 then
                    (1, 1, 2, 2)
                  else
                    (2, 0, 2, 2)
          else
            if i.val < 76 then
              if i.val < 73 then
                if i.val < 72 then
                  (0, 2, 0, 2)
                else
                  (1, 1, 0, 2)
              else
                if i.val < 74 then
                  (0, 3, 1, 2)
                else
                  if i.val < 75 then
                    (1, 2, 1, 2)
                  else
                    (2, 1, 1, 2)
            else
              if i.val < 79 then
                if i.val < 77 then
                  (3, 0, 1, 2)
                else
                  if i.val < 78 then
                    (0, 2, 0, 2)
                  else
                    (1, 1, 0, 2)
              else
                if i.val < 80 then
                  (0, 4, 0, 2)
                else
                  if i.val < 81 then
                    (1, 3, 0, 2)
                  else
                    (2, 2, 0, 2)
    else
      if i.val < 123 then
        if i.val < 102 then
          if i.val < 92 then
            if i.val < 87 then
              if i.val < 84 then
                if i.val < 83 then
                  (3, 1, 0, 2)
                else
                  (4, 0, 0, 2)
              else
                if i.val < 85 then
                  (0, 0, 3, 0)
                else
                  if i.val < 86 then
                    (0, 1, 2, 0)
                  else
                    (1, 0, 2, 0)
            else
              if i.val < 89 then
                if i.val < 88 then
                  (0, 2, 1, 0)
                else
                  (0, 0, 3, 1)
              else
                if i.val < 90 then
                  (0, 0, 5, 1)
                else
                  if i.val < 91 then
                    (0, 0, 3, 1)
                  else
                    (0, 1, 2, 1)
          else
            if i.val < 97 then
              if i.val < 94 then
                if i.val < 93 then
                  (0, 1, 4, 1)
                else
                  (1, 0, 4, 1)
              else
                if i.val < 95 then
                  (0, 1, 2, 1)
                else
                  if i.val < 96 then
                    (0, 2, 1, 1)
                  else
                    (0, 2, 3, 1)
            else
              if i.val < 99 then
                if i.val < 98 then
                  (1, 1, 3, 1)
                else
                  (2, 0, 3, 1)
              else
                if i.val < 100 then
                  (0, 2, 1, 1)
                else
                  if i.val < 101 then
                    (0, 3, 0, 1)
                  else
                    (0, 3, 2, 1)
        else
          if i.val < 112 then
            if i.val < 107 then
              if i.val < 104 then
                if i.val < 103 then
                  (1, 2, 2, 1)
                else
                  (2, 1, 2, 1)
              else
                if i.val < 105 then
                  (3, 0, 2, 1)
                else
                  if i.val < 106 then
                    (0, 3, 0, 1)
                  else
                    (1, 2, 0, 1)
            else
              if i.val < 109 then
                if i.val < 108 then
                  (0, 4, 1, 1)
                else
                  (1, 3, 1, 1)
              else
                if i.val < 110 then
                  (2, 2, 1, 1)
                else
                  if i.val < 111 then
                    (3, 1, 1, 1)
                  else
                    (4, 0, 1, 1)
          else
            if i.val < 117 then
              if i.val < 114 then
                if i.val < 113 then
                  (0, 3, 0, 1)
                else
                  (1, 2, 0, 1)
              else
                if i.val < 115 then
                  (0, 5, 0, 1)
                else
                  if i.val < 116 then
                    (1, 4, 0, 1)
                  else
                    (2, 3, 0, 1)
            else
              if i.val < 120 then
                if i.val < 118 then
                  (3, 2, 0, 1)
                else
                  if i.val < 119 then
                    (4, 1, 0, 1)
                  else
                    (5, 0, 0, 1)
              else
                if i.val < 121 then
                  (0, 0, 3, 0)
                else
                  if i.val < 122 then
                    (0, 1, 2, 0)
                  else
                    (1, 0, 2, 0)
      else
        if i.val < 144 then
          if i.val < 133 then
            if i.val < 128 then
              if i.val < 125 then
                if i.val < 124 then
                  (0, 2, 1, 0)
                else
                  (0, 0, 4, 0)
              else
                if i.val < 126 then
                  (0, 0, 6, 0)
                else
                  if i.val < 127 then
                    (0, 0, 4, 0)
                  else
                    (0, 1, 3, 0)
            else
              if i.val < 130 then
                if i.val < 129 then
                  (0, 1, 5, 0)
                else
                  (1, 0, 5, 0)
              else
                if i.val < 131 then
                  (0, 1, 3, 0)
                else
                  if i.val < 132 then
                    (0, 2, 2, 0)
                  else
                    (0, 2, 4, 0)
          else
            if i.val < 138 then
              if i.val < 135 then
                if i.val < 134 then
                  (1, 1, 4, 0)
                else
                  (2, 0, 4, 0)
              else
                if i.val < 136 then
                  (0, 2, 2, 0)
                else
                  if i.val < 137 then
                    (0, 3, 1, 0)
                  else
                    (0, 3, 3, 0)
            else
              if i.val < 141 then
                if i.val < 139 then
                  (1, 2, 3, 0)
                else
                  if i.val < 140 then
                    (2, 1, 3, 0)
                  else
                    (3, 0, 3, 0)
              else
                if i.val < 142 then
                  (0, 3, 1, 0)
                else
                  if i.val < 143 then
                    (0, 4, 0, 0)
                  else
                    (0, 4, 2, 0)
        else
          if i.val < 154 then
            if i.val < 149 then
              if i.val < 146 then
                if i.val < 145 then
                  (1, 3, 2, 0)
                else
                  (2, 2, 2, 0)
              else
                if i.val < 147 then
                  (3, 1, 2, 0)
                else
                  if i.val < 148 then
                    (4, 0, 2, 0)
                  else
                    (0, 4, 0, 0)
            else
              if i.val < 151 then
                if i.val < 150 then
                  (1, 3, 0, 0)
                else
                  (0, 5, 1, 0)
              else
                if i.val < 152 then
                  (1, 4, 1, 0)
                else
                  if i.val < 153 then
                    (2, 3, 1, 0)
                  else
                    (3, 2, 1, 0)
          else
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 155 then
                  (4, 1, 1, 0)
                else
                  (5, 0, 1, 0)
              else
                if i.val < 157 then
                  (0, 4, 0, 0)
                else
                  if i.val < 158 then
                    (1, 3, 0, 0)
                  else
                    (0, 6, 0, 0)
            else
              if i.val < 162 then
                if i.val < 160 then
                  (1, 5, 0, 0)
                else
                  if i.val < 161 then
                    (2, 4, 0, 0)
                  else
                    (3, 3, 0, 0)
              else
                if i.val < 163 then
                  (4, 2, 0, 0)
                else
                  if i.val < 164 then
                    (5, 1, 0, 0)
                  else
                    (6, 0, 0, 0)

/-- Normalized top-degree functional, with value one on `y₂⁸`. -/
def socleDual : Fin 165 → k :=
  fun i ↦
    if i.val < 82 then
      if i.val < 41 then
        if i.val < 20 then
          if i.val < 10 then
            if i.val < 5 then
              if i.val < 2 then
                if i.val < 1 then
                  1
                else
                  45
              else
                if i.val < 3 then
                  18
                else
                  if i.val < 4 then
                    48
                  else
                    73
            else
              if i.val < 7 then
                if i.val < 6 then
                  63
                else
                  62
              else
                if i.val < 8 then
                  82
                else
                  if i.val < 9 then
                    80
                  else
                    11
          else
            if i.val < 15 then
              if i.val < 12 then
                if i.val < 11 then
                  24
                else
                  103
              else
                if i.val < 13 then
                  95
                else
                  if i.val < 14 then
                    28
                  else
                    6
            else
              if i.val < 17 then
                if i.val < 16 then
                  9
                else
                  1
              else
                if i.val < 18 then
                  60
                else
                  if i.val < 19 then
                    53
                  else
                    37
        else
          if i.val < 30 then
            if i.val < 25 then
              if i.val < 22 then
                if i.val < 21 then
                  79
                else
                  78
              else
                if i.val < 23 then
                  40
                else
                  if i.val < 24 then
                    90
                  else
                    55
            else
              if i.val < 27 then
                if i.val < 26 then
                  5
                else
                  68
              else
                if i.val < 28 then
                  70
                else
                  if i.val < 29 then
                    98
                  else
                    30
          else
            if i.val < 35 then
              if i.val < 32 then
                if i.val < 31 then
                  55
                else
                  78
              else
                if i.val < 33 then
                  54
                else
                  if i.val < 34 then
                    35
                  else
                    93
            else
              if i.val < 38 then
                if i.val < 36 then
                  4
                else
                  if i.val < 37 then
                    54
                  else
                    25
              else
                if i.val < 39 then
                  26
                else
                  if i.val < 40 then
                    3
                  else
                    4
      else
        if i.val < 61 then
          if i.val < 51 then
            if i.val < 46 then
              if i.val < 43 then
                if i.val < 42 then
                  19
                else
                  27
              else
                if i.val < 44 then
                  8
                else
                  if i.val < 45 then
                    16
                  else
                    43
            else
              if i.val < 48 then
                if i.val < 47 then
                  77
                else
                  37
              else
                if i.val < 49 then
                  54
                else
                  if i.val < 50 then
                    70
                  else
                    56
          else
            if i.val < 56 then
              if i.val < 53 then
                if i.val < 52 then
                  48
                else
                  23
              else
                if i.val < 54 then
                  18
                else
                  if i.val < 55 then
                    100
                  else
                    80
            else
              if i.val < 58 then
                if i.val < 57 then
                  84
                else
                  63
              else
                if i.val < 59 then
                  83
                else
                  if i.val < 60 then
                    5
                  else
                    20
        else
          if i.val < 71 then
            if i.val < 66 then
              if i.val < 63 then
                if i.val < 62 then
                  84
                else
                  22
              else
                if i.val < 64 then
                  41
                else
                  if i.val < 65 then
                    68
                  else
                    0
            else
              if i.val < 68 then
                if i.val < 67 then
                  73
                else
                  32
              else
                if i.val < 69 then
                  30
                else
                  if i.val < 70 then
                    70
                  else
                    12
          else
            if i.val < 76 then
              if i.val < 73 then
                if i.val < 72 then
                  55
                else
                  69
              else
                if i.val < 74 then
                  31
                else
                  if i.val < 75 then
                    9
                  else
                    98
            else
              if i.val < 79 then
                if i.val < 77 then
                  18
                else
                  if i.val < 78 then
                    5
                  else
                    64
              else
                if i.val < 80 then
                  32
                else
                  if i.val < 81 then
                    103
                  else
                    107
    else
      if i.val < 123 then
        if i.val < 102 then
          if i.val < 92 then
            if i.val < 87 then
              if i.val < 84 then
                if i.val < 83 then
                  65
                else
                  46
              else
                if i.val < 85 then
                  39
                else
                  if i.val < 86 then
                    71
                  else
                    82
            else
              if i.val < 89 then
                if i.val < 88 then
                  85
                else
                  86
              else
                if i.val < 90 then
                  75
                else
                  if i.val < 91 then
                    76
                  else
                    1
          else
            if i.val < 97 then
              if i.val < 94 then
                if i.val < 93 then
                  22
                else
                  19
              else
                if i.val < 95 then
                  82
                else
                  if i.val < 96 then
                    83
                  else
                    79
            else
              if i.val < 99 then
                if i.val < 98 then
                  7
                else
                  5
              else
                if i.val < 100 then
                  95
                else
                  if i.val < 101 then
                    32
                  else
                    30
        else
          if i.val < 112 then
            if i.val < 107 then
              if i.val < 104 then
                if i.val < 103 then
                  65
                else
                  60
              else
                if i.val < 105 then
                  68
                else
                  if i.val < 106 then
                    99
                  else
                    68
            else
              if i.val < 109 then
                if i.val < 108 then
                  49
                else
                  70
              else
                if i.val < 110 then
                  29
                else
                  if i.val < 111 then
                    0
                  else
                    71
          else
            if i.val < 117 then
              if i.val < 114 then
                if i.val < 113 then
                  74
                else
                  28
              else
                if i.val < 115 then
                  80
                else
                  if i.val < 116 then
                    99
                  else
                    72
            else
              if i.val < 120 then
                if i.val < 118 then
                  5
                else
                  if i.val < 119 then
                    14
                  else
                    46
              else
                if i.val < 121 then
                  10
                else
                  if i.val < 122 then
                    4
                  else
                    65
      else
        if i.val < 144 then
          if i.val < 133 then
            if i.val < 128 then
              if i.val < 125 then
                if i.val < 124 then
                  86
                else
                  7
              else
                if i.val < 126 then
                  105
                else
                  if i.val < 127 then
                    4
                  else
                    0
            else
              if i.val < 130 then
                if i.val < 129 then
                  65
                else
                  108
              else
                if i.val < 131 then
                  31
                else
                  if i.val < 132 then
                    60
                  else
                    68
          else
            if i.val < 138 then
              if i.val < 135 then
                if i.val < 134 then
                  100
                else
                  1
              else
                if i.val < 136 then
                  97
                else
                  if i.val < 137 then
                    5
                  else
                    69
            else
              if i.val < 141 then
                if i.val < 139 then
                  99
                else
                  if i.val < 140 then
                    107
                  else
                    88
              else
                if i.val < 142 then
                  101
                else
                  if i.val < 143 then
                    103
                  else
                    48
        else
          if i.val < 154 then
            if i.val < 149 then
              if i.val < 146 then
                if i.val < 145 then
                  63
                else
                  78
              else
                if i.val < 147 then
                  77
                else
                  if i.val < 148 then
                    28
                  else
                    58
            else
              if i.val < 151 then
                if i.val < 150 then
                  106
                else
                  90
              else
                if i.val < 152 then
                  47
                else
                  if i.val < 153 then
                    31
                  else
                    34
          else
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 155 then
                  46
                else
                  71
              else
                if i.val < 157 then
                  103
                else
                  if i.val < 158 then
                    79
                  else
                    25
            else
              if i.val < 162 then
                if i.val < 160 then
                  40
                else
                  if i.val < 161 then
                    90
                  else
                    13
              else
                if i.val < 163 then
                  72
                else
                  if i.val < 164 then
                    40
                  else
                    102

def socleDualAt (a : E4) : k :=
  if totalExp a = 8 then
    let key := sortKey a
    if key < 2015 then
      if key < 620 then
        if key < 233 then
          if key < 116 then
            if key < 53 then
              if key < 26 then
                if key < 17 then
                  if a = (8, 0, 0, 0) then 102 else 0
                else
                  if a = (7, 1, 0, 0) then 40 else 0
              else
                if key < 35 then
                  if a = (6, 2, 0, 0) then 72 else 0
                else
                  if key < 44 then
                    if a = (5, 3, 0, 0) then 13 else 0
                  else
                    if a = (4, 4, 0, 0) then 90 else 0
            else
              if key < 71 then
                if key < 62 then
                  if a = (3, 5, 0, 0) then 40 else 0
                else
                  if a = (2, 6, 0, 0) then 25 else 0
              else
                if key < 80 then
                  if a = (1, 7, 0, 0) then 79 else 0
                else
                  if key < 107 then
                    if a = (0, 8, 0, 0) then 103 else 0
                  else
                    if a = (7, 0, 1, 0) then 71 else 0
          else
            if key < 161 then
              if key < 134 then
                if key < 125 then
                  if a = (6, 1, 1, 0) then 46 else 0
                else
                  if a = (5, 2, 1, 0) then 34 else 0
              else
                if key < 143 then
                  if a = (4, 3, 1, 0) then 31 else 0
                else
                  if key < 152 then
                    if a = (3, 4, 1, 0) then 47 else 0
                  else
                    if a = (2, 5, 1, 0) then 90 else 0
            else
              if key < 206 then
                if key < 170 then
                  if a = (1, 6, 1, 0) then 106 else 0
                else
                  if a = (0, 7, 1, 0) then 58 else 0
              else
                if key < 215 then
                  if a = (6, 0, 2, 0) then 28 else 0
                else
                  if key < 224 then
                    if a = (5, 1, 2, 0) then 77 else 0
                  else
                    if a = (4, 2, 2, 0) then 78 else 0
        else
          if key < 404 then
            if key < 314 then
              if key < 251 then
                if key < 242 then
                  if a = (3, 3, 2, 0) then 63 else 0
                else
                  if a = (2, 4, 2, 0) then 48 else 0
              else
                if key < 260 then
                  if a = (1, 5, 2, 0) then 103 else 0
                else
                  if key < 305 then
                    if a = (0, 6, 2, 0) then 101 else 0
                  else
                    if a = (5, 0, 3, 0) then 88 else 0
            else
              if key < 332 then
                if key < 323 then
                  if a = (4, 1, 3, 0) then 107 else 0
                else
                  if a = (3, 2, 3, 0) then 99 else 0
              else
                if key < 341 then
                  if a = (2, 3, 3, 0) then 69 else 0
                else
                  if key < 350 then
                    if a = (1, 4, 3, 0) then 5 else 0
                  else
                    if a = (0, 5, 3, 0) then 97 else 0
          else
            if key < 503 then
              if key < 422 then
                if key < 413 then
                  if a = (4, 0, 4, 0) then 1 else 0
                else
                  if a = (3, 1, 4, 0) then 100 else 0
              else
                if key < 431 then
                  if a = (2, 2, 4, 0) then 68 else 0
                else
                  if key < 440 then
                    if a = (1, 3, 4, 0) then 60 else 0
                  else
                    if a = (0, 4, 4, 0) then 31 else 0
            else
              if key < 530 then
                if key < 512 then
                  if a = (3, 0, 5, 0) then 108 else 0
                else
                  if key < 521 then
                    if a = (2, 1, 5, 0) then 65 else 0
                  else
                    if a = (1, 2, 5, 0) then 0 else 0
              else
                if key < 602 then
                  if a = (0, 3, 5, 0) then 4 else 0
                else
                  if key < 611 then
                    if a = (2, 0, 6, 0) then 105 else 0
                  else
                    if a = (1, 1, 6, 0) then 7 else 0
      else
        if key < 1214 then
          if key < 1061 then
            if key < 1016 then
              if key < 710 then
                if key < 701 then
                  if a = (0, 2, 6, 0) then 86 else 0
                else
                  if a = (1, 0, 7, 0) then 65 else 0
              else
                if key < 800 then
                  if a = (0, 1, 7, 0) then 4 else 0
                else
                  if key < 1007 then
                    if a = (0, 0, 8, 0) then 10 else 0
                  else
                    if a = (7, 0, 0, 1) then 46 else 0
            else
              if key < 1034 then
                if key < 1025 then
                  if a = (6, 1, 0, 1) then 14 else 0
                else
                  if a = (5, 2, 0, 1) then 5 else 0
              else
                if key < 1043 then
                  if a = (4, 3, 0, 1) then 72 else 0
                else
                  if key < 1052 then
                    if a = (3, 4, 0, 1) then 99 else 0
                  else
                    if a = (2, 5, 0, 1) then 80 else 0
          else
            if key < 1133 then
              if key < 1106 then
                if key < 1070 then
                  if a = (1, 6, 0, 1) then 28 else 0
                else
                  if a = (0, 7, 0, 1) then 74 else 0
              else
                if key < 1115 then
                  if a = (6, 0, 1, 1) then 71 else 0
                else
                  if key < 1124 then
                    if a = (5, 1, 1, 1) then 0 else 0
                  else
                    if a = (4, 2, 1, 1) then 29 else 0
            else
              if key < 1151 then
                if key < 1142 then
                  if a = (3, 3, 1, 1) then 70 else 0
                else
                  if a = (2, 4, 1, 1) then 49 else 0
              else
                if key < 1160 then
                  if a = (1, 5, 1, 1) then 68 else 0
                else
                  if key < 1205 then
                    if a = (0, 6, 1, 1) then 99 else 0
                  else
                    if a = (5, 0, 2, 1) then 68 else 0
        else
          if key < 1403 then
            if key < 1304 then
              if key < 1232 then
                if key < 1223 then
                  if a = (4, 1, 2, 1) then 60 else 0
                else
                  if a = (3, 2, 2, 1) then 65 else 0
              else
                if key < 1241 then
                  if a = (2, 3, 2, 1) then 30 else 0
                else
                  if key < 1250 then
                    if a = (1, 4, 2, 1) then 32 else 0
                  else
                    if a = (0, 5, 2, 1) then 95 else 0
            else
              if key < 1322 then
                if key < 1313 then
                  if a = (4, 0, 3, 1) then 5 else 0
                else
                  if a = (3, 1, 3, 1) then 7 else 0
              else
                if key < 1331 then
                  if a = (2, 2, 3, 1) then 79 else 0
                else
                  if key < 1340 then
                    if a = (1, 3, 3, 1) then 83 else 0
                  else
                    if a = (0, 4, 3, 1) then 82 else 0
          else
            if key < 1511 then
              if key < 1421 then
                if key < 1412 then
                  if a = (3, 0, 4, 1) then 19 else 0
                else
                  if a = (2, 1, 4, 1) then 22 else 0
              else
                if key < 1430 then
                  if a = (1, 2, 4, 1) then 1 else 0
                else
                  if key < 1502 then
                    if a = (0, 3, 4, 1) then 76 else 0
                  else
                    if a = (2, 0, 5, 1) then 75 else 0
            else
              if key < 1610 then
                if key < 1520 then
                  if a = (1, 1, 5, 1) then 86 else 0
                else
                  if key < 1601 then
                    if a = (0, 2, 5, 1) then 85 else 0
                  else
                    if a = (1, 0, 6, 1) then 82 else 0
              else
                if key < 1700 then
                  if a = (0, 1, 6, 1) then 71 else 0
                else
                  if key < 2006 then
                    if a = (0, 0, 7, 1) then 39 else 0
                  else
                    if a = (6, 0, 0, 2) then 46 else 0
    else
      if key < 3230 then
        if key < 2330 then
          if key < 2141 then
            if key < 2060 then
              if key < 2033 then
                if key < 2024 then
                  if a = (5, 1, 0, 2) then 65 else 0
                else
                  if a = (4, 2, 0, 2) then 107 else 0
              else
                if key < 2042 then
                  if a = (3, 3, 0, 2) then 103 else 0
                else
                  if key < 2051 then
                    if a = (2, 4, 0, 2) then 32 else 0
                  else
                    if a = (1, 5, 0, 2) then 64 else 0
            else
              if key < 2114 then
                if key < 2105 then
                  if a = (0, 6, 0, 2) then 5 else 0
                else
                  if a = (5, 0, 1, 2) then 18 else 0
              else
                if key < 2123 then
                  if a = (4, 1, 1, 2) then 98 else 0
                else
                  if key < 2132 then
                    if a = (3, 2, 1, 2) then 9 else 0
                  else
                    if a = (2, 3, 1, 2) then 31 else 0
          else
            if key < 2231 then
              if key < 2204 then
                if key < 2150 then
                  if a = (1, 4, 1, 2) then 69 else 0
                else
                  if a = (0, 5, 1, 2) then 55 else 0
              else
                if key < 2213 then
                  if a = (4, 0, 2, 2) then 12 else 0
                else
                  if key < 2222 then
                    if a = (3, 1, 2, 2) then 70 else 0
                  else
                    if a = (2, 2, 2, 2) then 30 else 0
            else
              if key < 2303 then
                if key < 2240 then
                  if a = (1, 3, 2, 2) then 32 else 0
                else
                  if a = (0, 4, 2, 2) then 73 else 0
              else
                if key < 2312 then
                  if a = (3, 0, 3, 2) then 0 else 0
                else
                  if key < 2321 then
                    if a = (2, 1, 3, 2) then 68 else 0
                  else
                    if a = (1, 2, 3, 2) then 41 else 0
        else
          if key < 3032 then
            if key < 2510 then
              if key < 2411 then
                if key < 2402 then
                  if a = (0, 3, 3, 2) then 22 else 0
                else
                  if a = (2, 0, 4, 2) then 84 else 0
              else
                if key < 2420 then
                  if a = (1, 1, 4, 2) then 20 else 0
                else
                  if key < 2501 then
                    if a = (0, 2, 4, 2) then 5 else 0
                  else
                    if a = (1, 0, 5, 2) then 83 else 0
            else
              if key < 3005 then
                if key < 2600 then
                  if a = (0, 1, 5, 2) then 63 else 0
                else
                  if a = (0, 0, 6, 2) then 84 else 0
              else
                if key < 3014 then
                  if a = (5, 0, 0, 3) then 80 else 0
                else
                  if key < 3023 then
                    if a = (4, 1, 0, 3) then 100 else 0
                  else
                    if a = (3, 2, 0, 3) then 18 else 0
          else
            if key < 3122 then
              if key < 3050 then
                if key < 3041 then
                  if a = (2, 3, 0, 3) then 23 else 0
                else
                  if a = (1, 4, 0, 3) then 48 else 0
              else
                if key < 3104 then
                  if a = (0, 5, 0, 3) then 56 else 0
                else
                  if key < 3113 then
                    if a = (4, 0, 1, 3) then 70 else 0
                  else
                    if a = (3, 1, 1, 3) then 54 else 0
            else
              if key < 3203 then
                if key < 3131 then
                  if a = (2, 2, 1, 3) then 37 else 0
                else
                  if key < 3140 then
                    if a = (1, 3, 1, 3) then 77 else 0
                  else
                    if a = (0, 4, 1, 3) then 43 else 0
              else
                if key < 3212 then
                  if a = (3, 0, 2, 3) then 16 else 0
                else
                  if key < 3221 then
                    if a = (2, 1, 2, 3) then 8 else 0
                  else
                    if a = (1, 2, 2, 3) then 27 else 0
      else
        if key < 4400 then
          if key < 4031 then
            if key < 3410 then
              if key < 3311 then
                if key < 3302 then
                  if a = (0, 3, 2, 3) then 19 else 0
                else
                  if a = (2, 0, 3, 3) then 4 else 0
              else
                if key < 3320 then
                  if a = (1, 1, 3, 3) then 3 else 0
                else
                  if key < 3401 then
                    if a = (0, 2, 3, 3) then 26 else 0
                  else
                    if a = (1, 0, 4, 3) then 25 else 0
            else
              if key < 4004 then
                if key < 3500 then
                  if a = (0, 1, 4, 3) then 54 else 0
                else
                  if a = (0, 0, 5, 3) then 4 else 0
              else
                if key < 4013 then
                  if a = (4, 0, 0, 4) then 93 else 0
                else
                  if key < 4022 then
                    if a = (3, 1, 0, 4) then 35 else 0
                  else
                    if a = (2, 2, 0, 4) then 54 else 0
          else
            if key < 4130 then
              if key < 4103 then
                if key < 4040 then
                  if a = (1, 3, 0, 4) then 78 else 0
                else
                  if a = (0, 4, 0, 4) then 55 else 0
              else
                if key < 4112 then
                  if a = (3, 0, 1, 4) then 30 else 0
                else
                  if key < 4121 then
                    if a = (2, 1, 1, 4) then 98 else 0
                  else
                    if a = (1, 2, 1, 4) then 70 else 0
            else
              if key < 4220 then
                if key < 4202 then
                  if a = (0, 3, 1, 4) then 68 else 0
                else
                  if key < 4211 then
                    if a = (2, 0, 2, 4) then 5 else 0
                  else
                    if a = (1, 1, 2, 4) then 55 else 0
              else
                if key < 4301 then
                  if a = (0, 2, 2, 4) then 90 else 0
                else
                  if key < 4310 then
                    if a = (1, 0, 3, 4) then 40 else 0
                  else
                    if a = (0, 1, 3, 4) then 78 else 0
        else
          if key < 5300 then
            if key < 5102 then
              if key < 5012 then
                if key < 5003 then
                  if a = (0, 0, 4, 4) then 79 else 0
                else
                  if a = (3, 0, 0, 5) then 37 else 0
              else
                if key < 5021 then
                  if a = (2, 1, 0, 5) then 53 else 0
                else
                  if key < 5030 then
                    if a = (1, 2, 0, 5) then 60 else 0
                  else
                    if a = (0, 3, 0, 5) then 1 else 0
            else
              if key < 5120 then
                if key < 5111 then
                  if a = (2, 0, 1, 5) then 9 else 0
                else
                  if a = (1, 1, 1, 5) then 6 else 0
              else
                if key < 5201 then
                  if a = (0, 2, 1, 5) then 28 else 0
                else
                  if key < 5210 then
                    if a = (1, 0, 2, 5) then 95 else 0
                  else
                    if a = (0, 1, 2, 5) then 103 else 0
          else
            if key < 6110 then
              if key < 6011 then
                if key < 6002 then
                  if a = (0, 0, 3, 5) then 24 else 0
                else
                  if a = (2, 0, 0, 6) then 11 else 0
              else
                if key < 6020 then
                  if a = (1, 1, 0, 6) then 80 else 0
                else
                  if key < 6101 then
                    if a = (0, 2, 0, 6) then 82 else 0
                  else
                    if a = (1, 0, 1, 6) then 62 else 0
            else
              if key < 7010 then
                if key < 6200 then
                  if a = (0, 1, 1, 6) then 63 else 0
                else
                  if key < 7001 then
                    if a = (0, 0, 2, 6) then 73 else 0
                  else
                    if a = (1, 0, 0, 7) then 48 else 0
              else
                if key < 7100 then
                  if a = (0, 1, 0, 7) then 18 else 0
                else
                  if key < 8000 then
                    if a = (0, 0, 1, 7) then 45 else 0
                  else
                    if a = (0, 0, 0, 8) then 1 else 0
  else 0

/-- Degree-9 monomials in increasing reverse lexicographic order. -/
def basis9 : Fin 220 → E4 :=
  fun i ↦
    if i.val < 110 then
      if i.val < 55 then
        if i.val < 27 then
          if i.val < 13 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  (0, 0, 0, 9)
                else
                  if i.val < 2 then
                    (0, 0, 1, 8)
                  else
                    (0, 1, 0, 8)
              else
                if i.val < 4 then
                  (1, 0, 0, 8)
                else
                  if i.val < 5 then
                    (0, 0, 2, 7)
                  else
                    (0, 1, 1, 7)
            else
              if i.val < 9 then
                if i.val < 7 then
                  (1, 0, 1, 7)
                else
                  if i.val < 8 then
                    (0, 2, 0, 7)
                  else
                    (1, 1, 0, 7)
              else
                if i.val < 11 then
                  if i.val < 10 then
                    (2, 0, 0, 7)
                  else
                    (0, 0, 3, 6)
                else
                  if i.val < 12 then
                    (0, 1, 2, 6)
                  else
                    (1, 0, 2, 6)
          else
            if i.val < 20 then
              if i.val < 16 then
                if i.val < 14 then
                  (0, 2, 1, 6)
                else
                  if i.val < 15 then
                    (1, 1, 1, 6)
                  else
                    (2, 0, 1, 6)
              else
                if i.val < 18 then
                  if i.val < 17 then
                    (0, 3, 0, 6)
                  else
                    (1, 2, 0, 6)
                else
                  if i.val < 19 then
                    (2, 1, 0, 6)
                  else
                    (3, 0, 0, 6)
            else
              if i.val < 23 then
                if i.val < 21 then
                  (0, 0, 4, 5)
                else
                  if i.val < 22 then
                    (0, 1, 3, 5)
                  else
                    (1, 0, 3, 5)
              else
                if i.val < 25 then
                  if i.val < 24 then
                    (0, 2, 2, 5)
                  else
                    (1, 1, 2, 5)
                else
                  if i.val < 26 then
                    (2, 0, 2, 5)
                  else
                    (0, 3, 1, 5)
        else
          if i.val < 41 then
            if i.val < 34 then
              if i.val < 30 then
                if i.val < 28 then
                  (1, 2, 1, 5)
                else
                  if i.val < 29 then
                    (2, 1, 1, 5)
                  else
                    (3, 0, 1, 5)
              else
                if i.val < 32 then
                  if i.val < 31 then
                    (0, 4, 0, 5)
                  else
                    (1, 3, 0, 5)
                else
                  if i.val < 33 then
                    (2, 2, 0, 5)
                  else
                    (3, 1, 0, 5)
            else
              if i.val < 37 then
                if i.val < 35 then
                  (4, 0, 0, 5)
                else
                  if i.val < 36 then
                    (0, 0, 5, 4)
                  else
                    (0, 1, 4, 4)
              else
                if i.val < 39 then
                  if i.val < 38 then
                    (1, 0, 4, 4)
                  else
                    (0, 2, 3, 4)
                else
                  if i.val < 40 then
                    (1, 1, 3, 4)
                  else
                    (2, 0, 3, 4)
          else
            if i.val < 48 then
              if i.val < 44 then
                if i.val < 42 then
                  (0, 3, 2, 4)
                else
                  if i.val < 43 then
                    (1, 2, 2, 4)
                  else
                    (2, 1, 2, 4)
              else
                if i.val < 46 then
                  if i.val < 45 then
                    (3, 0, 2, 4)
                  else
                    (0, 4, 1, 4)
                else
                  if i.val < 47 then
                    (1, 3, 1, 4)
                  else
                    (2, 2, 1, 4)
            else
              if i.val < 51 then
                if i.val < 49 then
                  (3, 1, 1, 4)
                else
                  if i.val < 50 then
                    (4, 0, 1, 4)
                  else
                    (0, 5, 0, 4)
              else
                if i.val < 53 then
                  if i.val < 52 then
                    (1, 4, 0, 4)
                  else
                    (2, 3, 0, 4)
                else
                  if i.val < 54 then
                    (3, 2, 0, 4)
                  else
                    (4, 1, 0, 4)
      else
        if i.val < 82 then
          if i.val < 68 then
            if i.val < 61 then
              if i.val < 58 then
                if i.val < 56 then
                  (5, 0, 0, 4)
                else
                  if i.val < 57 then
                    (0, 0, 6, 3)
                  else
                    (0, 1, 5, 3)
              else
                if i.val < 59 then
                  (1, 0, 5, 3)
                else
                  if i.val < 60 then
                    (0, 2, 4, 3)
                  else
                    (1, 1, 4, 3)
            else
              if i.val < 64 then
                if i.val < 62 then
                  (2, 0, 4, 3)
                else
                  if i.val < 63 then
                    (0, 3, 3, 3)
                  else
                    (1, 2, 3, 3)
              else
                if i.val < 66 then
                  if i.val < 65 then
                    (2, 1, 3, 3)
                  else
                    (3, 0, 3, 3)
                else
                  if i.val < 67 then
                    (0, 4, 2, 3)
                  else
                    (1, 3, 2, 3)
          else
            if i.val < 75 then
              if i.val < 71 then
                if i.val < 69 then
                  (2, 2, 2, 3)
                else
                  if i.val < 70 then
                    (3, 1, 2, 3)
                  else
                    (4, 0, 2, 3)
              else
                if i.val < 73 then
                  if i.val < 72 then
                    (0, 5, 1, 3)
                  else
                    (1, 4, 1, 3)
                else
                  if i.val < 74 then
                    (2, 3, 1, 3)
                  else
                    (3, 2, 1, 3)
            else
              if i.val < 78 then
                if i.val < 76 then
                  (4, 1, 1, 3)
                else
                  if i.val < 77 then
                    (5, 0, 1, 3)
                  else
                    (0, 6, 0, 3)
              else
                if i.val < 80 then
                  if i.val < 79 then
                    (1, 5, 0, 3)
                  else
                    (2, 4, 0, 3)
                else
                  if i.val < 81 then
                    (3, 3, 0, 3)
                  else
                    (4, 2, 0, 3)
        else
          if i.val < 96 then
            if i.val < 89 then
              if i.val < 85 then
                if i.val < 83 then
                  (5, 1, 0, 3)
                else
                  if i.val < 84 then
                    (6, 0, 0, 3)
                  else
                    (0, 0, 7, 2)
              else
                if i.val < 87 then
                  if i.val < 86 then
                    (0, 1, 6, 2)
                  else
                    (1, 0, 6, 2)
                else
                  if i.val < 88 then
                    (0, 2, 5, 2)
                  else
                    (1, 1, 5, 2)
            else
              if i.val < 92 then
                if i.val < 90 then
                  (2, 0, 5, 2)
                else
                  if i.val < 91 then
                    (0, 3, 4, 2)
                  else
                    (1, 2, 4, 2)
              else
                if i.val < 94 then
                  if i.val < 93 then
                    (2, 1, 4, 2)
                  else
                    (3, 0, 4, 2)
                else
                  if i.val < 95 then
                    (0, 4, 3, 2)
                  else
                    (1, 3, 3, 2)
          else
            if i.val < 103 then
              if i.val < 99 then
                if i.val < 97 then
                  (2, 2, 3, 2)
                else
                  if i.val < 98 then
                    (3, 1, 3, 2)
                  else
                    (4, 0, 3, 2)
              else
                if i.val < 101 then
                  if i.val < 100 then
                    (0, 5, 2, 2)
                  else
                    (1, 4, 2, 2)
                else
                  if i.val < 102 then
                    (2, 3, 2, 2)
                  else
                    (3, 2, 2, 2)
            else
              if i.val < 106 then
                if i.val < 104 then
                  (4, 1, 2, 2)
                else
                  if i.val < 105 then
                    (5, 0, 2, 2)
                  else
                    (0, 6, 1, 2)
              else
                if i.val < 108 then
                  if i.val < 107 then
                    (1, 5, 1, 2)
                  else
                    (2, 4, 1, 2)
                else
                  if i.val < 109 then
                    (3, 3, 1, 2)
                  else
                    (4, 2, 1, 2)
    else
      if i.val < 165 then
        if i.val < 137 then
          if i.val < 123 then
            if i.val < 116 then
              if i.val < 113 then
                if i.val < 111 then
                  (5, 1, 1, 2)
                else
                  if i.val < 112 then
                    (6, 0, 1, 2)
                  else
                    (0, 7, 0, 2)
              else
                if i.val < 114 then
                  (1, 6, 0, 2)
                else
                  if i.val < 115 then
                    (2, 5, 0, 2)
                  else
                    (3, 4, 0, 2)
            else
              if i.val < 119 then
                if i.val < 117 then
                  (4, 3, 0, 2)
                else
                  if i.val < 118 then
                    (5, 2, 0, 2)
                  else
                    (6, 1, 0, 2)
              else
                if i.val < 121 then
                  if i.val < 120 then
                    (7, 0, 0, 2)
                  else
                    (0, 0, 8, 1)
                else
                  if i.val < 122 then
                    (0, 1, 7, 1)
                  else
                    (1, 0, 7, 1)
          else
            if i.val < 130 then
              if i.val < 126 then
                if i.val < 124 then
                  (0, 2, 6, 1)
                else
                  if i.val < 125 then
                    (1, 1, 6, 1)
                  else
                    (2, 0, 6, 1)
              else
                if i.val < 128 then
                  if i.val < 127 then
                    (0, 3, 5, 1)
                  else
                    (1, 2, 5, 1)
                else
                  if i.val < 129 then
                    (2, 1, 5, 1)
                  else
                    (3, 0, 5, 1)
            else
              if i.val < 133 then
                if i.val < 131 then
                  (0, 4, 4, 1)
                else
                  if i.val < 132 then
                    (1, 3, 4, 1)
                  else
                    (2, 2, 4, 1)
              else
                if i.val < 135 then
                  if i.val < 134 then
                    (3, 1, 4, 1)
                  else
                    (4, 0, 4, 1)
                else
                  if i.val < 136 then
                    (0, 5, 3, 1)
                  else
                    (1, 4, 3, 1)
        else
          if i.val < 151 then
            if i.val < 144 then
              if i.val < 140 then
                if i.val < 138 then
                  (2, 3, 3, 1)
                else
                  if i.val < 139 then
                    (3, 2, 3, 1)
                  else
                    (4, 1, 3, 1)
              else
                if i.val < 142 then
                  if i.val < 141 then
                    (5, 0, 3, 1)
                  else
                    (0, 6, 2, 1)
                else
                  if i.val < 143 then
                    (1, 5, 2, 1)
                  else
                    (2, 4, 2, 1)
            else
              if i.val < 147 then
                if i.val < 145 then
                  (3, 3, 2, 1)
                else
                  if i.val < 146 then
                    (4, 2, 2, 1)
                  else
                    (5, 1, 2, 1)
              else
                if i.val < 149 then
                  if i.val < 148 then
                    (6, 0, 2, 1)
                  else
                    (0, 7, 1, 1)
                else
                  if i.val < 150 then
                    (1, 6, 1, 1)
                  else
                    (2, 5, 1, 1)
          else
            if i.val < 158 then
              if i.val < 154 then
                if i.val < 152 then
                  (3, 4, 1, 1)
                else
                  if i.val < 153 then
                    (4, 3, 1, 1)
                  else
                    (5, 2, 1, 1)
              else
                if i.val < 156 then
                  if i.val < 155 then
                    (6, 1, 1, 1)
                  else
                    (7, 0, 1, 1)
                else
                  if i.val < 157 then
                    (0, 8, 0, 1)
                  else
                    (1, 7, 0, 1)
            else
              if i.val < 161 then
                if i.val < 159 then
                  (2, 6, 0, 1)
                else
                  if i.val < 160 then
                    (3, 5, 0, 1)
                  else
                    (4, 4, 0, 1)
              else
                if i.val < 163 then
                  if i.val < 162 then
                    (5, 3, 0, 1)
                  else
                    (6, 2, 0, 1)
                else
                  if i.val < 164 then
                    (7, 1, 0, 1)
                  else
                    (8, 0, 0, 1)
      else
        if i.val < 192 then
          if i.val < 178 then
            if i.val < 171 then
              if i.val < 168 then
                if i.val < 166 then
                  (0, 0, 9, 0)
                else
                  if i.val < 167 then
                    (0, 1, 8, 0)
                  else
                    (1, 0, 8, 0)
              else
                if i.val < 169 then
                  (0, 2, 7, 0)
                else
                  if i.val < 170 then
                    (1, 1, 7, 0)
                  else
                    (2, 0, 7, 0)
            else
              if i.val < 174 then
                if i.val < 172 then
                  (0, 3, 6, 0)
                else
                  if i.val < 173 then
                    (1, 2, 6, 0)
                  else
                    (2, 1, 6, 0)
              else
                if i.val < 176 then
                  if i.val < 175 then
                    (3, 0, 6, 0)
                  else
                    (0, 4, 5, 0)
                else
                  if i.val < 177 then
                    (1, 3, 5, 0)
                  else
                    (2, 2, 5, 0)
          else
            if i.val < 185 then
              if i.val < 181 then
                if i.val < 179 then
                  (3, 1, 5, 0)
                else
                  if i.val < 180 then
                    (4, 0, 5, 0)
                  else
                    (0, 5, 4, 0)
              else
                if i.val < 183 then
                  if i.val < 182 then
                    (1, 4, 4, 0)
                  else
                    (2, 3, 4, 0)
                else
                  if i.val < 184 then
                    (3, 2, 4, 0)
                  else
                    (4, 1, 4, 0)
            else
              if i.val < 188 then
                if i.val < 186 then
                  (5, 0, 4, 0)
                else
                  if i.val < 187 then
                    (0, 6, 3, 0)
                  else
                    (1, 5, 3, 0)
              else
                if i.val < 190 then
                  if i.val < 189 then
                    (2, 4, 3, 0)
                  else
                    (3, 3, 3, 0)
                else
                  if i.val < 191 then
                    (4, 2, 3, 0)
                  else
                    (5, 1, 3, 0)
        else
          if i.val < 206 then
            if i.val < 199 then
              if i.val < 195 then
                if i.val < 193 then
                  (6, 0, 3, 0)
                else
                  if i.val < 194 then
                    (0, 7, 2, 0)
                  else
                    (1, 6, 2, 0)
              else
                if i.val < 197 then
                  if i.val < 196 then
                    (2, 5, 2, 0)
                  else
                    (3, 4, 2, 0)
                else
                  if i.val < 198 then
                    (4, 3, 2, 0)
                  else
                    (5, 2, 2, 0)
            else
              if i.val < 202 then
                if i.val < 200 then
                  (6, 1, 2, 0)
                else
                  if i.val < 201 then
                    (7, 0, 2, 0)
                  else
                    (0, 8, 1, 0)
              else
                if i.val < 204 then
                  if i.val < 203 then
                    (1, 7, 1, 0)
                  else
                    (2, 6, 1, 0)
                else
                  if i.val < 205 then
                    (3, 5, 1, 0)
                  else
                    (4, 4, 1, 0)
          else
            if i.val < 213 then
              if i.val < 209 then
                if i.val < 207 then
                  (5, 3, 1, 0)
                else
                  if i.val < 208 then
                    (6, 2, 1, 0)
                  else
                    (7, 1, 1, 0)
              else
                if i.val < 211 then
                  if i.val < 210 then
                    (8, 0, 1, 0)
                  else
                    (0, 9, 0, 0)
                else
                  if i.val < 212 then
                    (1, 8, 0, 0)
                  else
                    (2, 7, 0, 0)
            else
              if i.val < 216 then
                if i.val < 214 then
                  (3, 6, 0, 0)
                else
                  if i.val < 215 then
                    (4, 5, 0, 0)
                  else
                    (5, 4, 0, 0)
              else
                if i.val < 218 then
                  if i.val < 217 then
                    (6, 3, 0, 0)
                  else
                    (7, 2, 0, 0)
                else
                  if i.val < 219 then
                    (8, 1, 0, 0)
                  else
                    (9, 0, 0, 0)

def reductionRow9 : Fin 220 → List (Fin 220 × k) :=
  fun i ↦
    if i.val < 110 then
      if i.val < 55 then
        if i.val < 27 then
          if i.val < 13 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  []
                else
                  if i.val < 2 then
                    [(0, 45)]
                  else
                    [(0, 18)]
              else
                if i.val < 4 then
                  [(0, 48)]
                else
                  if i.val < 5 then
                    [(3, 103), (2, 4), (1, 11), (0, 12)]
                  else
                    [(3, 49), (2, 84), (1, 19), (0, 31)]
            else
              if i.val < 9 then
                if i.val < 7 then
                  [(3, 91), (2, 61), (1, 53), (0, 59)]
                else
                  if i.val < 8 then
                    [(3, 51), (2, 3), (1, 61), (0, 67)]
                  else
                    [(3, 3), (2, 13), (1, 53), (0, 42)]
              else
                if i.val < 11 then
                  if i.val < 10 then
                    [(7, 108), (6, 107), (4, 1), (2, 105), (0, 107)]
                  else
                    [(8, 12), (7, 43), (6, 30), (5, 72), (4, 83), (3, 29), (2, 72), (1, 90), (0,
                      107)]
                else
                  if i.val < 12 then
                    [(8, 57), (7, 21), (6, 9), (5, 23), (4, 70), (3, 5), (2, 95), (1, 29), (0, 17)]
                  else
                    [(8, 48), (7, 25), (6, 63), (5, 41), (4, 33), (3, 22), (2, 75), (1, 19), (0,
                      31)]
          else
            if i.val < 20 then
              if i.val < 16 then
                if i.val < 14 then
                  [(8, 95), (7, 98), (6, 21), (5, 44), (4, 94), (3, 87), (2, 32), (1, 57), (0, 38)]
                else
                  if i.val < 15 then
                    [(8, 62), (7, 48), (6, 95), (5, 59), (4, 29), (3, 97), (2, 66), (1, 93), (0,
                      95)]
                  else
                    [(13, 108), (12, 107), (10, 1), (5, 105), (1, 107)]
              else
                if i.val < 18 then
                  if i.val < 17 then
                    [(8, 103), (7, 54), (6, 45), (5, 87), (4, 87), (3, 52), (2, 95), (1, 93), (0,
                      72)]
                  else
                    [(8, 103), (7, 3), (6, 60), (5, 71), (4, 45), (3, 54), (2, 44), (1, 88), (0, 2)]
                else
                  if i.val < 19 then
                    [(16, 108), (14, 107), (11, 1), (7, 105), (2, 107)]
                  else
                    [(17, 108), (15, 107), (12, 1), (8, 105), (3, 107)]
            else
              if i.val < 23 then
                if i.val < 21 then
                  [(17, 70), (16, 48), (14, 43), (13, 1), (12, 103), (11, 108), (10, 50), (8, 55),
                    (7, 76), (6, 78), (5, 96), (4, 55), (3, 23), (2, 98), (1, 102), (0, 70)]
                else
                  if i.val < 22 then
                    [(17, 58), (16, 87), (14, 103), (13, 22), (12, 46), (11, 17), (10, 71), (8, 52),
                      (7, 28), (6, 53), (5, 36), (4, 27), (3, 97), (2, 11), (1, 64), (0, 72)]
                  else
                    [(17, 84), (16, 29), (14, 63), (13, 50), (12, 21), (11, 8), (10, 70), (8, 39),
                      (7, 10), (6, 54), (5, 22), (4, 1), (3, 97), (2, 64), (1, 17), (0, 79)]
              else
                if i.val < 25 then
                  if i.val < 24 then
                    [(17, 3), (16, 39), (14, 10), (13, 19), (12, 95), (11, 51), (10, 80), (8, 1),
                      (7, 47), (6, 60), (5, 42), (4, 85), (3, 23), (2, 2), (1, 26), (0, 18)]
                  else
                    [(23, 11), (22, 18), (21, 95), (20, 27), (17, 36), (16, 53), (14, 23), (12, 81),
                      (11, 61), (10, 15), (8, 70), (7, 40), (6, 58), (5, 88), (4, 36), (3, 38), (2,
                      48), (1, 100), (0, 85)]
                else
                  if i.val < 26 then
                    [(23, 108), (22, 107), (20, 1), (11, 105), (4, 107)]
                  else
                    [(23, 12), (22, 34), (21, 45), (20, 5), (17, 44), (16, 10), (14, 63), (13, 75),
                      (12, 53), (11, 69), (10, 93), (8, 42), (7, 81), (6, 53), (5, 16), (4, 27), (3,
                      19), (2, 88), (1, 103), (0, 91)]
        else
          if i.val < 41 then
            if i.val < 34 then
              if i.val < 30 then
                if i.val < 28 then
                  [(23, 30), (22, 26), (21, 103), (20, 46), (17, 11), (16, 72), (14, 32), (13, 55),
                    (12, 15), (11, 106), (10, 60), (8, 26), (7, 87), (6, 87), (5, 18), (4, 101), (3,
                    31), (2, 35), (1, 14), (0, 104)]
                else
                  if i.val < 29 then
                    [(26, 108), (24, 107), (21, 1), (13, 105), (5, 107)]
                  else
                    [(27, 108), (25, 107), (22, 1), (14, 105), (6, 107)]
              else
                if i.val < 32 then
                  if i.val < 31 then
                    [(23, 102), (22, 9), (21, 104), (20, 13), (17, 100), (16, 87), (14, 104), (13,
                      64), (12, 67), (11, 48), (10, 50), (8, 58), (7, 76), (6, 50), (5, 15), (4,
                      49), (3, 44), (2, 40), (1, 48), (0, 98)]
                  else
                    [(23, 18), (22, 34), (21, 17), (20, 29), (17, 19), (16, 89), (14, 96), (13, 97),
                      (12, 95), (11, 15), (10, 105), (8, 33), (7, 54), (6, 84), (5, 96), (4, 105),
                      (3, 18), (2, 13), (1, 58), (0, 19)]
                else
                  if i.val < 33 then
                    [(30, 108), (27, 107), (23, 1), (16, 105), (7, 107)]
                  else
                    [(31, 108), (28, 107), (24, 1), (17, 105), (8, 107)]
            else
              if i.val < 37 then
                if i.val < 35 then
                  [(32, 108), (29, 107), (25, 1), (18, 105), (9, 107)]
                else
                  if i.val < 36 then
                    [(27, 70), (26, 48), (24, 43), (23, 1), (22, 103), (21, 108), (20, 50), (14,
                      55), (13, 76), (12, 78), (11, 96), (10, 55), (6, 23), (5, 98), (4, 102), (1,
                      70)]
                  else
                    [(31, 70), (30, 48), (27, 43), (26, 1), (24, 103), (23, 108), (21, 50), (17,
                      55), (16, 76), (14, 78), (13, 96), (11, 55), (8, 23), (7, 98), (5, 102), (2,
                      70)]
              else
                if i.val < 39 then
                  if i.val < 38 then
                    [(32, 70), (31, 48), (28, 43), (27, 1), (25, 103), (24, 108), (22, 50), (18,
                      55), (17, 76), (15, 78), (14, 96), (12, 55), (9, 23), (8, 98), (6, 102), (3,
                      70)]
                  else
                    [(31, 58), (30, 87), (27, 103), (26, 22), (24, 46), (23, 17), (21, 71), (17,
                      52), (16, 28), (14, 53), (13, 36), (11, 27), (8, 97), (7, 11), (5, 64), (2,
                      72)]
                else
                  if i.val < 40 then
                    [(38, 11), (37, 18), (36, 95), (35, 27), (27, 36), (26, 53), (24, 23), (22, 81),
                      (21, 61), (20, 15), (14, 70), (13, 40), (12, 58), (11, 88), (10, 36), (6, 38),
                      (5, 48), (4, 100), (1, 85)]
                  else
                    [(38, 108), (37, 107), (35, 1), (21, 105), (10, 107)]
          else
            if i.val < 48 then
              if i.val < 44 then
                if i.val < 42 then
                  [(38, 12), (37, 34), (36, 45), (35, 5), (27, 44), (26, 10), (24, 63), (23, 75),
                    (22, 53), (21, 69), (20, 93), (14, 42), (13, 81), (12, 53), (11, 16), (10, 27),
                    (6, 19), (5, 88), (4, 103), (1, 91)]
                else
                  if i.val < 43 then
                    [(41, 11), (39, 18), (38, 95), (36, 27), (31, 36), (30, 53), (27, 23), (24, 81),
                      (23, 61), (21, 15), (17, 70), (16, 40), (14, 58), (13, 88), (11, 36), (8, 38),
                      (7, 48), (5, 100), (2, 85)]
                  else
                    [(41, 108), (39, 107), (36, 1), (23, 105), (11, 107)]
              else
                if i.val < 46 then
                  if i.val < 45 then
                    [(42, 108), (40, 107), (37, 1), (24, 105), (12, 107)]
                  else
                    [(41, 12), (39, 34), (38, 45), (36, 5), (31, 44), (30, 10), (27, 63), (26, 75),
                      (24, 53), (23, 69), (21, 93), (17, 42), (16, 81), (14, 53), (13, 16), (11,
                      27), (8, 19), (7, 88), (5, 103), (2, 91)]
                else
                  if i.val < 47 then
                    [(42, 12), (40, 34), (39, 45), (37, 5), (32, 44), (31, 10), (28, 63), (27, 75),
                      (25, 53), (24, 69), (22, 93), (18, 42), (17, 81), (15, 53), (14, 16), (12,
                      27), (9, 19), (8, 88), (6, 103), (3, 91)]
                  else
                    [(45, 108), (42, 107), (38, 1), (26, 105), (13, 107)]
            else
              if i.val < 51 then
                if i.val < 49 then
                  [(46, 108), (43, 107), (39, 1), (27, 105), (14, 107)]
                else
                  if i.val < 50 then
                    [(47, 108), (44, 107), (40, 1), (28, 105), (15, 107)]
                  else
                    [(41, 102), (39, 9), (38, 104), (36, 13), (31, 100), (30, 87), (27, 104), (26,
                      64), (24, 67), (23, 48), (21, 50), (17, 58), (16, 76), (14, 50), (13, 15),
                      (11, 49), (8, 44), (7, 40), (5, 48), (2, 98)]
              else
                if i.val < 53 then
                  if i.val < 52 then
                    [(42, 102), (40, 9), (39, 104), (37, 13), (32, 100), (31, 87), (28, 104), (27,
                      64), (25, 67), (24, 48), (22, 50), (18, 58), (17, 76), (15, 50), (14, 15),
                      (12, 49), (9, 44), (8, 40), (6, 48), (3, 98)]
                  else
                    [(50, 108), (46, 107), (41, 1), (30, 105), (16, 107)]
                else
                  if i.val < 54 then
                    [(51, 108), (47, 107), (42, 1), (31, 105), (17, 107)]
                  else
                    [(52, 108), (48, 107), (43, 1), (32, 105), (18, 107)]
      else
        if i.val < 82 then
          if i.val < 68 then
            if i.val < 61 then
              if i.val < 58 then
                if i.val < 56 then
                  [(53, 108), (49, 107), (44, 1), (33, 105), (19, 107)]
                else
                  if i.val < 57 then
                    [(42, 70), (41, 48), (39, 43), (38, 1), (37, 103), (36, 108), (35, 50), (24,
                      55), (23, 76), (22, 78), (21, 96), (20, 55), (12, 23), (11, 98), (10, 102),
                      (4, 70)]
                  else
                    [(46, 70), (45, 48), (42, 43), (41, 1), (39, 103), (38, 108), (36, 50), (27,
                      55), (26, 76), (24, 78), (23, 96), (21, 55), (14, 23), (13, 98), (11, 102),
                      (5, 70)]
              else
                if i.val < 59 then
                  [(47, 70), (46, 48), (43, 43), (42, 1), (40, 103), (39, 108), (37, 50), (28, 55),
                    (27, 76), (25, 78), (24, 96), (22, 55), (15, 23), (14, 98), (12, 102), (6, 70)]
                else
                  if i.val < 60 then
                    [(51, 70), (50, 48), (46, 43), (45, 1), (42, 103), (41, 108), (38, 50), (31,
                      55), (30, 76), (27, 78), (26, 96), (23, 55), (17, 23), (16, 98), (13, 102),
                      (7, 70)]
                  else
                    [(59, 11), (58, 18), (57, 95), (56, 27), (42, 36), (41, 53), (39, 23), (37, 81),
                      (36, 61), (35, 15), (24, 70), (23, 40), (22, 58), (21, 88), (20, 36), (12,
                      38), (11, 48), (10, 100), (4, 85)]
            else
              if i.val < 64 then
                if i.val < 62 then
                  [(59, 108), (58, 107), (56, 1), (36, 105), (20, 107)]
                else
                  if i.val < 63 then
                    [(59, 12), (58, 34), (57, 45), (56, 5), (42, 44), (41, 10), (39, 63), (38, 75),
                      (37, 53), (36, 69), (35, 93), (24, 42), (23, 81), (22, 53), (21, 16), (20,
                      27), (12, 19), (11, 88), (10, 103), (4, 91)]
                  else
                    [(62, 11), (60, 18), (59, 95), (57, 27), (46, 36), (45, 53), (42, 23), (39, 81),
                      (38, 61), (36, 15), (27, 70), (26, 40), (24, 58), (23, 88), (21, 36), (14,
                      38), (13, 48), (11, 100), (5, 85)]
              else
                if i.val < 66 then
                  if i.val < 65 then
                    [(62, 108), (60, 107), (57, 1), (38, 105), (21, 107)]
                  else
                    [(63, 108), (61, 107), (58, 1), (39, 105), (22, 107)]
                else
                  if i.val < 67 then
                    [(62, 12), (60, 34), (59, 45), (57, 5), (46, 44), (45, 10), (42, 63), (41, 75),
                      (39, 53), (38, 69), (36, 93), (27, 42), (26, 81), (24, 53), (23, 16), (21,
                      27), (14, 19), (13, 88), (11, 103), (5, 91)]
                  else
                    [(66, 11), (63, 18), (62, 95), (59, 27), (51, 36), (50, 53), (46, 23), (42, 81),
                      (41, 61), (38, 15), (31, 70), (30, 40), (27, 58), (26, 88), (23, 36), (17,
                      38), (16, 48), (13, 100), (7, 85)]
          else
            if i.val < 75 then
              if i.val < 71 then
                if i.val < 69 then
                  [(66, 108), (63, 107), (59, 1), (41, 105), (23, 107)]
                else
                  if i.val < 70 then
                    [(67, 108), (64, 107), (60, 1), (42, 105), (24, 107)]
                  else
                    [(68, 108), (65, 107), (61, 1), (43, 105), (25, 107)]
              else
                if i.val < 73 then
                  if i.val < 72 then
                    [(66, 12), (63, 34), (62, 45), (59, 5), (51, 44), (50, 10), (46, 63), (45, 75),
                      (42, 53), (41, 69), (38, 93), (31, 42), (30, 81), (27, 53), (26, 16), (23,
                      27), (17, 19), (16, 88), (13, 103), (7, 91)]
                  else
                    [(67, 12), (64, 34), (63, 45), (60, 5), (52, 44), (51, 10), (47, 63), (46, 75),
                      (43, 53), (42, 69), (39, 93), (32, 42), (31, 81), (28, 53), (27, 16), (24,
                      27), (18, 19), (17, 88), (14, 103), (8, 91)]
                else
                  if i.val < 74 then
                    [(71, 108), (67, 107), (62, 1), (45, 105), (26, 107)]
                  else
                    [(72, 108), (68, 107), (63, 1), (46, 105), (27, 107)]
            else
              if i.val < 78 then
                if i.val < 76 then
                  [(73, 108), (69, 107), (64, 1), (47, 105), (28, 107)]
                else
                  if i.val < 77 then
                    [(74, 108), (70, 107), (65, 1), (48, 105), (29, 107)]
                  else
                    [(66, 102), (63, 9), (62, 104), (59, 13), (51, 100), (50, 87), (46, 104), (45,
                      64), (42, 67), (41, 48), (38, 50), (31, 58), (30, 76), (27, 50), (26, 15),
                      (23, 49), (17, 44), (16, 40), (13, 48), (7, 98)]
              else
                if i.val < 80 then
                  if i.val < 79 then
                    [(67, 102), (64, 9), (63, 104), (60, 13), (52, 100), (51, 87), (47, 104), (46,
                      64), (43, 67), (42, 48), (39, 50), (32, 58), (31, 76), (28, 50), (27, 15),
                      (24, 49), (18, 44), (17, 40), (14, 48), (8, 98)]
                  else
                    [(77, 108), (72, 107), (66, 1), (50, 105), (30, 107)]
                else
                  if i.val < 81 then
                    [(78, 108), (73, 107), (67, 1), (51, 105), (31, 107)]
                  else
                    [(79, 108), (74, 107), (68, 1), (52, 105), (32, 107)]
        else
          if i.val < 96 then
            if i.val < 89 then
              if i.val < 85 then
                if i.val < 83 then
                  [(80, 108), (75, 107), (69, 1), (53, 105), (33, 107)]
                else
                  if i.val < 84 then
                    [(81, 108), (76, 107), (70, 1), (54, 105), (34, 107)]
                  else
                    [(63, 70), (62, 48), (60, 43), (59, 1), (58, 103), (57, 108), (56, 50), (39,
                      55), (38, 76), (37, 78), (36, 96), (35, 55), (22, 23), (21, 98), (20, 102),
                      (10, 70)]
              else
                if i.val < 87 then
                  if i.val < 86 then
                    [(67, 70), (66, 48), (63, 43), (62, 1), (60, 103), (59, 108), (57, 50), (42,
                      55), (41, 76), (39, 78), (38, 96), (36, 55), (24, 23), (23, 98), (21, 102),
                      (11, 70)]
                  else
                    [(68, 70), (67, 48), (64, 43), (63, 1), (61, 103), (60, 108), (58, 50), (43,
                      55), (42, 76), (40, 78), (39, 96), (37, 55), (25, 23), (24, 98), (22, 102),
                      (12, 70)]
                else
                  if i.val < 88 then
                    [(72, 70), (71, 48), (67, 43), (66, 1), (63, 103), (62, 108), (59, 50), (46,
                      55), (45, 76), (42, 78), (41, 96), (38, 55), (27, 23), (26, 98), (23, 102),
                      (13, 70)]
                  else
                    [(87, 11), (86, 18), (85, 95), (84, 27), (63, 36), (62, 53), (60, 23), (58, 81),
                      (57, 61), (56, 15), (39, 70), (38, 40), (37, 58), (36, 88), (35, 36), (22,
                      38), (21, 48), (20, 100), (10, 85)]
            else
              if i.val < 92 then
                if i.val < 90 then
                  [(87, 108), (86, 107), (84, 1), (57, 105), (35, 107)]
                else
                  if i.val < 91 then
                    [(87, 12), (86, 34), (85, 45), (84, 5), (63, 44), (62, 10), (60, 63), (59, 75),
                      (58, 53), (57, 69), (56, 93), (39, 42), (38, 81), (37, 53), (36, 16), (35,
                      27), (22, 19), (21, 88), (20, 103), (10, 91)]
                  else
                    [(90, 11), (88, 18), (87, 95), (85, 27), (67, 36), (66, 53), (63, 23), (60, 81),
                      (59, 61), (57, 15), (42, 70), (41, 40), (39, 58), (38, 88), (36, 36), (24,
                      38), (23, 48), (21, 100), (11, 85)]
              else
                if i.val < 94 then
                  if i.val < 93 then
                    [(90, 108), (88, 107), (85, 1), (59, 105), (36, 107)]
                  else
                    [(91, 108), (89, 107), (86, 1), (60, 105), (37, 107)]
                else
                  if i.val < 95 then
                    [(90, 12), (88, 34), (87, 45), (85, 5), (67, 44), (66, 10), (63, 63), (62, 75),
                      (60, 53), (59, 69), (57, 93), (42, 42), (41, 81), (39, 53), (38, 16), (36,
                      27), (24, 19), (23, 88), (21, 103), (11, 91)]
                  else
                    [(94, 11), (91, 18), (90, 95), (87, 27), (72, 36), (71, 53), (67, 23), (63, 81),
                      (62, 61), (59, 15), (46, 70), (45, 40), (42, 58), (41, 88), (38, 36), (27,
                      38), (26, 48), (23, 100), (13, 85)]
          else
            if i.val < 103 then
              if i.val < 99 then
                if i.val < 97 then
                  [(94, 108), (91, 107), (87, 1), (62, 105), (38, 107)]
                else
                  if i.val < 98 then
                    [(95, 108), (92, 107), (88, 1), (63, 105), (39, 107)]
                  else
                    [(96, 108), (93, 107), (89, 1), (64, 105), (40, 107)]
              else
                if i.val < 101 then
                  if i.val < 100 then
                    [(94, 12), (91, 34), (90, 45), (87, 5), (72, 44), (71, 10), (67, 63), (66, 75),
                      (63, 53), (62, 69), (59, 93), (46, 42), (45, 81), (42, 53), (41, 16), (38,
                      27), (27, 19), (26, 88), (23, 103), (13, 91)]
                  else
                    [(99, 11), (95, 18), (94, 95), (90, 27), (78, 36), (77, 53), (72, 23), (67, 81),
                      (66, 61), (62, 15), (51, 70), (50, 40), (46, 58), (45, 88), (41, 36), (31,
                      38), (30, 48), (26, 100), (16, 85)]
                else
                  if i.val < 102 then
                    [(99, 108), (95, 107), (90, 1), (66, 105), (41, 107)]
                  else
                    [(100, 108), (96, 107), (91, 1), (67, 105), (42, 107)]
            else
              if i.val < 106 then
                if i.val < 104 then
                  [(101, 108), (97, 107), (92, 1), (68, 105), (43, 107)]
                else
                  if i.val < 105 then
                    [(102, 108), (98, 107), (93, 1), (69, 105), (44, 107)]
                  else
                    [(99, 12), (95, 34), (94, 45), (90, 5), (78, 44), (77, 10), (72, 63), (71, 75),
                      (67, 53), (66, 69), (62, 93), (51, 42), (50, 81), (46, 53), (45, 16), (41,
                      27), (31, 19), (30, 88), (26, 103), (16, 91)]
              else
                if i.val < 108 then
                  if i.val < 107 then
                    [(100, 12), (96, 34), (95, 45), (91, 5), (79, 44), (78, 10), (73, 63), (72, 75),
                      (68, 53), (67, 69), (63, 93), (52, 42), (51, 81), (47, 53), (46, 16), (42,
                      27), (32, 19), (31, 88), (27, 103), (17, 91)]
                  else
                    [(105, 108), (100, 107), (94, 1), (71, 105), (45, 107)]
                else
                  if i.val < 109 then
                    [(106, 108), (101, 107), (95, 1), (72, 105), (46, 107)]
                  else
                    [(107, 108), (102, 107), (96, 1), (73, 105), (47, 107)]
    else
      if i.val < 165 then
        if i.val < 137 then
          if i.val < 123 then
            if i.val < 116 then
              if i.val < 113 then
                if i.val < 111 then
                  [(108, 108), (103, 107), (97, 1), (74, 105), (48, 107)]
                else
                  if i.val < 112 then
                    [(109, 108), (104, 107), (98, 1), (75, 105), (49, 107)]
                  else
                    [(99, 102), (95, 9), (94, 104), (90, 13), (78, 100), (77, 87), (72, 104), (71,
                      64), (67, 67), (66, 48), (62, 50), (51, 58), (50, 76), (46, 50), (45, 15),
                      (41, 49), (31, 44), (30, 40), (26, 48), (16, 98)]
              else
                if i.val < 114 then
                  [(100, 102), (96, 9), (95, 104), (91, 13), (79, 100), (78, 87), (73, 104), (72,
                    64), (68, 67), (67, 48), (63, 50), (52, 58), (51, 76), (47, 50), (46, 15), (42,
                    49), (32, 44), (31, 40), (27, 48), (17, 98)]
                else
                  if i.val < 115 then
                    [(112, 108), (106, 107), (99, 1), (77, 105), (50, 107)]
                  else
                    [(113, 108), (107, 107), (100, 1), (78, 105), (51, 107)]
            else
              if i.val < 119 then
                if i.val < 117 then
                  [(114, 108), (108, 107), (101, 1), (79, 105), (52, 107)]
                else
                  if i.val < 118 then
                    [(115, 108), (109, 107), (102, 1), (80, 105), (53, 107)]
                  else
                    [(116, 108), (110, 107), (103, 1), (81, 105), (54, 107)]
              else
                if i.val < 121 then
                  if i.val < 120 then
                    [(117, 108), (111, 107), (104, 1), (82, 105), (55, 107)]
                  else
                    [(91, 70), (90, 48), (88, 43), (87, 1), (86, 103), (85, 108), (84, 50), (60,
                      55), (59, 76), (58, 78), (57, 96), (56, 55), (37, 23), (36, 98), (35, 102),
                      (20, 70)]
                else
                  if i.val < 122 then
                    [(95, 70), (94, 48), (91, 43), (90, 1), (88, 103), (87, 108), (85, 50), (63,
                      55), (62, 76), (60, 78), (59, 96), (57, 55), (39, 23), (38, 98), (36, 102),
                      (21, 70)]
                  else
                    [(96, 70), (95, 48), (92, 43), (91, 1), (89, 103), (88, 108), (86, 50), (64,
                      55), (63, 76), (61, 78), (60, 96), (58, 55), (40, 23), (39, 98), (37, 102),
                      (22, 70)]
          else
            if i.val < 130 then
              if i.val < 126 then
                if i.val < 124 then
                  [(100, 70), (99, 48), (95, 43), (94, 1), (91, 103), (90, 108), (87, 50), (67, 55),
                    (66, 76), (63, 78), (62, 96), (59, 55), (42, 23), (41, 98), (38, 102), (23, 70)]
                else
                  if i.val < 125 then
                    [(123, 11), (122, 18), (121, 95), (120, 27), (91, 36), (90, 53), (88, 23), (86,
                      81), (85, 61), (84, 15), (60, 70), (59, 40), (58, 58), (57, 88), (56, 36),
                      (37, 38), (36, 48), (35, 100), (20, 85)]
                  else
                    [(123, 108), (122, 107), (120, 1), (85, 105), (56, 107)]
              else
                if i.val < 128 then
                  if i.val < 127 then
                    [(123, 12), (122, 34), (121, 45), (120, 5), (91, 44), (90, 10), (88, 63), (87,
                      75), (86, 53), (85, 69), (84, 93), (60, 42), (59, 81), (58, 53), (57, 16),
                      (56, 27), (37, 19), (36, 88), (35, 103), (20, 91)]
                  else
                    [(126, 11), (124, 18), (123, 95), (121, 27), (95, 36), (94, 53), (91, 23), (88,
                      81), (87, 61), (85, 15), (63, 70), (62, 40), (60, 58), (59, 88), (57, 36),
                      (39, 38), (38, 48), (36, 100), (21, 85)]
                else
                  if i.val < 129 then
                    [(126, 108), (124, 107), (121, 1), (87, 105), (57, 107)]
                  else
                    [(127, 108), (125, 107), (122, 1), (88, 105), (58, 107)]
            else
              if i.val < 133 then
                if i.val < 131 then
                  [(126, 12), (124, 34), (123, 45), (121, 5), (95, 44), (94, 10), (91, 63), (90,
                    75), (88, 53), (87, 69), (85, 93), (63, 42), (62, 81), (60, 53), (59, 16), (57,
                    27), (39, 19), (38, 88), (36, 103), (21, 91)]
                else
                  if i.val < 132 then
                    [(130, 11), (127, 18), (126, 95), (123, 27), (100, 36), (99, 53), (95, 23), (91,
                      81), (90, 61), (87, 15), (67, 70), (66, 40), (63, 58), (62, 88), (59, 36),
                      (42, 38), (41, 48), (38, 100), (23, 85)]
                  else
                    [(130, 108), (127, 107), (123, 1), (90, 105), (59, 107)]
              else
                if i.val < 135 then
                  if i.val < 134 then
                    [(131, 108), (128, 107), (124, 1), (91, 105), (60, 107)]
                  else
                    [(132, 108), (129, 107), (125, 1), (92, 105), (61, 107)]
                else
                  if i.val < 136 then
                    [(130, 12), (127, 34), (126, 45), (123, 5), (100, 44), (99, 10), (95, 63), (94,
                      75), (91, 53), (90, 69), (87, 93), (67, 42), (66, 81), (63, 53), (62, 16),
                      (59, 27), (42, 19), (41, 88), (38, 103), (23, 91)]
                  else
                    [(135, 11), (131, 18), (130, 95), (126, 27), (106, 36), (105, 53), (100, 23),
                      (95, 81), (94, 61), (90, 15), (72, 70), (71, 40), (67, 58), (66, 88), (62,
                      36), (46, 38), (45, 48), (41, 100), (26, 85)]
        else
          if i.val < 151 then
            if i.val < 144 then
              if i.val < 140 then
                if i.val < 138 then
                  [(135, 108), (131, 107), (126, 1), (94, 105), (62, 107)]
                else
                  if i.val < 139 then
                    [(136, 108), (132, 107), (127, 1), (95, 105), (63, 107)]
                  else
                    [(137, 108), (133, 107), (128, 1), (96, 105), (64, 107)]
              else
                if i.val < 142 then
                  if i.val < 141 then
                    [(138, 108), (134, 107), (129, 1), (97, 105), (65, 107)]
                  else
                    [(135, 12), (131, 34), (130, 45), (126, 5), (106, 44), (105, 10), (100, 63),
                      (99, 75), (95, 53), (94, 69), (90, 93), (72, 42), (71, 81), (67, 53), (66,
                      16), (62, 27), (46, 19), (45, 88), (41, 103), (26, 91)]
                else
                  if i.val < 143 then
                    [(141, 11), (136, 18), (135, 95), (130, 27), (113, 36), (112, 53), (106, 23),
                      (100, 81), (99, 61), (94, 15), (78, 70), (77, 40), (72, 58), (71, 88), (66,
                      36), (51, 38), (50, 48), (45, 100), (30, 85)]
                  else
                    [(141, 108), (136, 107), (130, 1), (99, 105), (66, 107)]
            else
              if i.val < 147 then
                if i.val < 145 then
                  [(142, 108), (137, 107), (131, 1), (100, 105), (67, 107)]
                else
                  if i.val < 146 then
                    [(143, 108), (138, 107), (132, 1), (101, 105), (68, 107)]
                  else
                    [(144, 108), (139, 107), (133, 1), (102, 105), (69, 107)]
              else
                if i.val < 149 then
                  if i.val < 148 then
                    [(145, 108), (140, 107), (134, 1), (103, 105), (70, 107)]
                  else
                    [(141, 12), (136, 34), (135, 45), (130, 5), (113, 44), (112, 10), (106, 63),
                      (105, 75), (100, 53), (99, 69), (94, 93), (78, 42), (77, 81), (72, 53), (71,
                      16), (66, 27), (51, 19), (50, 88), (45, 103), (30, 91)]
                else
                  if i.val < 150 then
                    [(142, 12), (137, 34), (136, 45), (131, 5), (114, 44), (113, 10), (107, 63),
                      (106, 75), (101, 53), (100, 69), (95, 93), (79, 42), (78, 81), (73, 53), (72,
                      16), (67, 27), (52, 19), (51, 88), (46, 103), (31, 91)]
                  else
                    [(148, 108), (142, 107), (135, 1), (105, 105), (71, 107)]
          else
            if i.val < 158 then
              if i.val < 154 then
                if i.val < 152 then
                  [(149, 108), (143, 107), (136, 1), (106, 105), (72, 107)]
                else
                  if i.val < 153 then
                    [(150, 108), (144, 107), (137, 1), (107, 105), (73, 107)]
                  else
                    [(151, 108), (145, 107), (138, 1), (108, 105), (74, 107)]
              else
                if i.val < 156 then
                  if i.val < 155 then
                    [(152, 108), (146, 107), (139, 1), (109, 105), (75, 107)]
                  else
                    [(153, 108), (147, 107), (140, 1), (110, 105), (76, 107)]
                else
                  if i.val < 157 then
                    [(141, 102), (136, 9), (135, 104), (130, 13), (113, 100), (112, 87), (106, 104),
                      (105, 64), (100, 67), (99, 48), (94, 50), (78, 58), (77, 76), (72, 50), (71,
                      15), (66, 49), (51, 44), (50, 40), (45, 48), (30, 98)]
                  else
                    [(142, 102), (137, 9), (136, 104), (131, 13), (114, 100), (113, 87), (107, 104),
                      (106, 64), (101, 67), (100, 48), (95, 50), (79, 58), (78, 76), (73, 50), (72,
                      15), (67, 49), (52, 44), (51, 40), (46, 48), (31, 98)]
            else
              if i.val < 161 then
                if i.val < 159 then
                  [(156, 108), (149, 107), (141, 1), (112, 105), (77, 107)]
                else
                  if i.val < 160 then
                    [(157, 108), (150, 107), (142, 1), (113, 105), (78, 107)]
                  else
                    [(158, 108), (151, 107), (143, 1), (114, 105), (79, 107)]
              else
                if i.val < 163 then
                  if i.val < 162 then
                    [(159, 108), (152, 107), (144, 1), (115, 105), (80, 107)]
                  else
                    [(160, 108), (153, 107), (145, 1), (116, 105), (81, 107)]
                else
                  if i.val < 164 then
                    [(161, 108), (154, 107), (146, 1), (117, 105), (82, 107)]
                  else
                    [(162, 108), (155, 107), (147, 1), (118, 105), (83, 107)]
      else
        if i.val < 192 then
          if i.val < 178 then
            if i.val < 171 then
              if i.val < 168 then
                if i.val < 166 then
                  [(91, 14), (90, 69), (88, 105), (87, 79), (86, 2), (85, 64), (84, 65), (60, 65),
                    (59, 83), (58, 70), (57, 13), (56, 20), (37, 93), (36, 85), (35, 32), (20, 2)]
                else
                  if i.val < 167 then
                    [(95, 14), (94, 69), (91, 105), (90, 79), (88, 2), (87, 64), (85, 65), (63, 65),
                      (62, 83), (60, 70), (59, 13), (57, 20), (39, 93), (38, 85), (36, 32), (21, 2)]
                  else
                    [(96, 14), (95, 69), (92, 105), (91, 79), (89, 2), (88, 64), (86, 65), (64, 65),
                      (63, 83), (61, 70), (60, 13), (58, 20), (40, 93), (39, 85), (37, 32), (22, 2)]
              else
                if i.val < 169 then
                  [(100, 14), (99, 69), (95, 105), (94, 79), (91, 2), (90, 64), (87, 65), (67, 65),
                    (66, 83), (63, 70), (62, 13), (59, 20), (42, 93), (41, 85), (38, 32), (23, 2)]
                else
                  if i.val < 170 then
                    [(168, 11), (167, 18), (166, 95), (165, 27), (127, 36), (126, 53), (124, 23),
                      (122, 81), (121, 61), (120, 15), (88, 70), (87, 40), (86, 58), (85, 88), (84,
                      36), (58, 38), (57, 48), (56, 100), (35, 85)]
                  else
                    [(168, 108), (167, 107), (165, 1), (121, 105), (84, 107)]
            else
              if i.val < 174 then
                if i.val < 172 then
                  [(168, 12), (167, 34), (166, 45), (165, 5), (127, 44), (126, 10), (124, 63), (123,
                    75), (122, 53), (121, 69), (120, 93), (88, 42), (87, 81), (86, 53), (85, 16),
                    (84, 27), (58, 19), (57, 88), (56, 103), (35, 91)]
                else
                  if i.val < 173 then
                    [(171, 11), (169, 18), (168, 95), (166, 27), (131, 36), (130, 53), (127, 23),
                      (124, 81), (123, 61), (121, 15), (91, 70), (90, 40), (88, 58), (87, 88), (85,
                      36), (60, 38), (59, 48), (57, 100), (36, 85)]
                  else
                    [(171, 108), (169, 107), (166, 1), (123, 105), (85, 107)]
              else
                if i.val < 176 then
                  if i.val < 175 then
                    [(172, 108), (170, 107), (167, 1), (124, 105), (86, 107)]
                  else
                    [(171, 12), (169, 34), (168, 45), (166, 5), (131, 44), (130, 10), (127, 63),
                      (126, 75), (124, 53), (123, 69), (121, 93), (91, 42), (90, 81), (88, 53), (87,
                      16), (85, 27), (60, 19), (59, 88), (57, 103), (36, 91)]
                else
                  if i.val < 177 then
                    [(175, 11), (172, 18), (171, 95), (168, 27), (136, 36), (135, 53), (131, 23),
                      (127, 81), (126, 61), (123, 15), (95, 70), (94, 40), (91, 58), (90, 88), (87,
                      36), (63, 38), (62, 48), (59, 100), (38, 85)]
                  else
                    [(175, 108), (172, 107), (168, 1), (126, 105), (87, 107)]
          else
            if i.val < 185 then
              if i.val < 181 then
                if i.val < 179 then
                  [(176, 108), (173, 107), (169, 1), (127, 105), (88, 107)]
                else
                  if i.val < 180 then
                    [(177, 108), (174, 107), (170, 1), (128, 105), (89, 107)]
                  else
                    [(175, 12), (172, 34), (171, 45), (168, 5), (136, 44), (135, 10), (131, 63),
                      (130, 75), (127, 53), (126, 69), (123, 93), (95, 42), (94, 81), (91, 53), (90,
                      16), (87, 27), (63, 19), (62, 88), (59, 103), (38, 91)]
              else
                if i.val < 183 then
                  if i.val < 182 then
                    [(180, 11), (176, 18), (175, 95), (171, 27), (142, 36), (141, 53), (136, 23),
                      (131, 81), (130, 61), (126, 15), (100, 70), (99, 40), (95, 58), (94, 88), (90,
                      36), (67, 38), (66, 48), (62, 100), (41, 85)]
                  else
                    [(180, 108), (176, 107), (171, 1), (130, 105), (90, 107)]
                else
                  if i.val < 184 then
                    [(181, 108), (177, 107), (172, 1), (131, 105), (91, 107)]
                  else
                    [(182, 108), (178, 107), (173, 1), (132, 105), (92, 107)]
            else
              if i.val < 188 then
                if i.val < 186 then
                  [(183, 108), (179, 107), (174, 1), (133, 105), (93, 107)]
                else
                  if i.val < 187 then
                    [(180, 12), (176, 34), (175, 45), (171, 5), (142, 44), (141, 10), (136, 63),
                      (135, 75), (131, 53), (130, 69), (126, 93), (100, 42), (99, 81), (95, 53),
                      (94, 16), (90, 27), (67, 19), (66, 88), (62, 103), (41, 91)]
                  else
                    [(186, 11), (181, 18), (180, 95), (175, 27), (149, 36), (148, 53), (142, 23),
                      (136, 81), (135, 61), (130, 15), (106, 70), (105, 40), (100, 58), (99, 88),
                      (94, 36), (72, 38), (71, 48), (66, 100), (45, 85)]
              else
                if i.val < 190 then
                  if i.val < 189 then
                    [(186, 108), (181, 107), (175, 1), (135, 105), (94, 107)]
                  else
                    [(187, 108), (182, 107), (176, 1), (136, 105), (95, 107)]
                else
                  if i.val < 191 then
                    [(188, 108), (183, 107), (177, 1), (137, 105), (96, 107)]
                  else
                    [(189, 108), (184, 107), (178, 1), (138, 105), (97, 107)]
        else
          if i.val < 206 then
            if i.val < 199 then
              if i.val < 195 then
                if i.val < 193 then
                  [(190, 108), (185, 107), (179, 1), (139, 105), (98, 107)]
                else
                  if i.val < 194 then
                    [(186, 12), (181, 34), (180, 45), (175, 5), (149, 44), (148, 10), (142, 63),
                      (141, 75), (136, 53), (135, 69), (130, 93), (106, 42), (105, 81), (100, 53),
                      (99, 16), (94, 27), (72, 19), (71, 88), (66, 103), (45, 91)]
                  else
                    [(193, 11), (187, 18), (186, 95), (180, 27), (157, 36), (156, 53), (149, 23),
                      (142, 81), (141, 61), (135, 15), (113, 70), (112, 40), (106, 58), (105, 88),
                      (99, 36), (78, 38), (77, 48), (71, 100), (50, 85)]
              else
                if i.val < 197 then
                  if i.val < 196 then
                    [(193, 108), (187, 107), (180, 1), (141, 105), (99, 107)]
                  else
                    [(194, 108), (188, 107), (181, 1), (142, 105), (100, 107)]
                else
                  if i.val < 198 then
                    [(195, 108), (189, 107), (182, 1), (143, 105), (101, 107)]
                  else
                    [(196, 108), (190, 107), (183, 1), (144, 105), (102, 107)]
            else
              if i.val < 202 then
                if i.val < 200 then
                  [(197, 108), (191, 107), (184, 1), (145, 105), (103, 107)]
                else
                  if i.val < 201 then
                    [(198, 108), (192, 107), (185, 1), (146, 105), (104, 107)]
                  else
                    [(193, 12), (187, 34), (186, 45), (180, 5), (157, 44), (156, 10), (149, 63),
                      (148, 75), (142, 53), (141, 69), (135, 93), (113, 42), (112, 81), (106, 53),
                      (105, 16), (99, 27), (78, 19), (77, 88), (71, 103), (50, 91)]
              else
                if i.val < 204 then
                  if i.val < 203 then
                    [(194, 12), (188, 34), (187, 45), (181, 5), (158, 44), (157, 10), (150, 63),
                      (149, 75), (143, 53), (142, 69), (136, 93), (114, 42), (113, 81), (107, 53),
                      (106, 16), (100, 27), (79, 19), (78, 88), (72, 103), (51, 91)]
                  else
                    [(201, 108), (194, 107), (186, 1), (148, 105), (105, 107)]
                else
                  if i.val < 205 then
                    [(202, 108), (195, 107), (187, 1), (149, 105), (106, 107)]
                  else
                    [(203, 108), (196, 107), (188, 1), (150, 105), (107, 107)]
          else
            if i.val < 213 then
              if i.val < 209 then
                if i.val < 207 then
                  [(204, 108), (197, 107), (189, 1), (151, 105), (108, 107)]
                else
                  if i.val < 208 then
                    [(205, 108), (198, 107), (190, 1), (152, 105), (109, 107)]
                  else
                    [(206, 108), (199, 107), (191, 1), (153, 105), (110, 107)]
              else
                if i.val < 211 then
                  if i.val < 210 then
                    [(207, 108), (200, 107), (192, 1), (154, 105), (111, 107)]
                  else
                    [(193, 102), (187, 9), (186, 104), (180, 13), (157, 100), (156, 87), (149, 104),
                      (148, 64), (142, 67), (141, 48), (135, 50), (113, 58), (112, 76), (106, 50),
                      (105, 15), (99, 49), (78, 44), (77, 40), (71, 48), (50, 98)]
                else
                  if i.val < 212 then
                    [(194, 102), (188, 9), (187, 104), (181, 13), (158, 100), (157, 87), (150, 104),
                      (149, 64), (143, 67), (142, 48), (136, 50), (114, 58), (113, 76), (107, 50),
                      (106, 15), (100, 49), (79, 44), (78, 40), (72, 48), (51, 98)]
                  else
                    [(210, 108), (202, 107), (193, 1), (156, 105), (112, 107)]
            else
              if i.val < 216 then
                if i.val < 214 then
                  [(211, 108), (203, 107), (194, 1), (157, 105), (113, 107)]
                else
                  if i.val < 215 then
                    [(212, 108), (204, 107), (195, 1), (158, 105), (114, 107)]
                  else
                    [(213, 108), (205, 107), (196, 1), (159, 105), (115, 107)]
              else
                if i.val < 218 then
                  if i.val < 217 then
                    [(214, 108), (206, 107), (197, 1), (160, 105), (116, 107)]
                  else
                    [(215, 108), (207, 107), (198, 1), (161, 105), (117, 107)]
                else
                  if i.val < 219 then
                    [(216, 108), (208, 107), (199, 1), (162, 105), (118, 107)]
                  else
                    [(217, 108), (209, 107), (200, 1), (163, 105), (119, 107)]

def reductionIndex9 : Fin 220 → Fin 30 :=
  fun i ↦
    if i.val < 110 then
      if i.val < 55 then
        if i.val < 27 then
          if i.val < 13 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  29
                else
                  if i.val < 2 then
                    26
                  else
                    27
              else
                if i.val < 4 then
                  28
                else
                  if i.val < 5 then
                    21
                  else
                    22
            else
              if i.val < 9 then
                if i.val < 7 then
                  23
                else
                  if i.val < 8 then
                    24
                  else
                    25
              else
                if i.val < 11 then
                  if i.val < 10 then
                    0
                  else
                    14
                else
                  if i.val < 12 then
                    15
                  else
                    16
          else
            if i.val < 20 then
              if i.val < 16 then
                if i.val < 14 then
                  17
                else
                  if i.val < 15 then
                    18
                  else
                    0
              else
                if i.val < 18 then
                  if i.val < 17 then
                    19
                  else
                    20
                else
                  if i.val < 19 then
                    0
                  else
                    0
            else
              if i.val < 23 then
                if i.val < 21 then
                  6
                else
                  if i.val < 22 then
                    7
                  else
                    8
              else
                if i.val < 25 then
                  if i.val < 24 then
                    9
                  else
                    1
                else
                  if i.val < 26 then
                    0
                  else
                    2
        else
          if i.val < 41 then
            if i.val < 34 then
              if i.val < 30 then
                if i.val < 28 then
                  3
                else
                  if i.val < 29 then
                    0
                  else
                    0
              else
                if i.val < 32 then
                  if i.val < 31 then
                    4
                  else
                    5
                else
                  if i.val < 33 then
                    0
                  else
                    0
            else
              if i.val < 37 then
                if i.val < 35 then
                  0
                else
                  if i.val < 36 then
                    6
                  else
                    6
              else
                if i.val < 39 then
                  if i.val < 38 then
                    6
                  else
                    7
                else
                  if i.val < 40 then
                    1
                  else
                    0
          else
            if i.val < 48 then
              if i.val < 44 then
                if i.val < 42 then
                  2
                else
                  if i.val < 43 then
                    1
                  else
                    0
              else
                if i.val < 46 then
                  if i.val < 45 then
                    0
                  else
                    2
                else
                  if i.val < 47 then
                    2
                  else
                    0
            else
              if i.val < 51 then
                if i.val < 49 then
                  0
                else
                  if i.val < 50 then
                    0
                  else
                    4
              else
                if i.val < 53 then
                  if i.val < 52 then
                    4
                  else
                    0
                else
                  if i.val < 54 then
                    0
                  else
                    0
      else
        if i.val < 82 then
          if i.val < 68 then
            if i.val < 61 then
              if i.val < 58 then
                if i.val < 56 then
                  0
                else
                  if i.val < 57 then
                    6
                  else
                    6
              else
                if i.val < 59 then
                  6
                else
                  if i.val < 60 then
                    6
                  else
                    1
            else
              if i.val < 64 then
                if i.val < 62 then
                  0
                else
                  if i.val < 63 then
                    2
                  else
                    1
              else
                if i.val < 66 then
                  if i.val < 65 then
                    0
                  else
                    0
                else
                  if i.val < 67 then
                    2
                  else
                    1
          else
            if i.val < 75 then
              if i.val < 71 then
                if i.val < 69 then
                  0
                else
                  if i.val < 70 then
                    0
                  else
                    0
              else
                if i.val < 73 then
                  if i.val < 72 then
                    2
                  else
                    2
                else
                  if i.val < 74 then
                    0
                  else
                    0
            else
              if i.val < 78 then
                if i.val < 76 then
                  0
                else
                  if i.val < 77 then
                    0
                  else
                    4
              else
                if i.val < 80 then
                  if i.val < 79 then
                    4
                  else
                    0
                else
                  if i.val < 81 then
                    0
                  else
                    0
        else
          if i.val < 96 then
            if i.val < 89 then
              if i.val < 85 then
                if i.val < 83 then
                  0
                else
                  if i.val < 84 then
                    0
                  else
                    6
              else
                if i.val < 87 then
                  if i.val < 86 then
                    6
                  else
                    6
                else
                  if i.val < 88 then
                    6
                  else
                    1
            else
              if i.val < 92 then
                if i.val < 90 then
                  0
                else
                  if i.val < 91 then
                    2
                  else
                    1
              else
                if i.val < 94 then
                  if i.val < 93 then
                    0
                  else
                    0
                else
                  if i.val < 95 then
                    2
                  else
                    1
          else
            if i.val < 103 then
              if i.val < 99 then
                if i.val < 97 then
                  0
                else
                  if i.val < 98 then
                    0
                  else
                    0
              else
                if i.val < 101 then
                  if i.val < 100 then
                    2
                  else
                    1
                else
                  if i.val < 102 then
                    0
                  else
                    0
            else
              if i.val < 106 then
                if i.val < 104 then
                  0
                else
                  if i.val < 105 then
                    0
                  else
                    2
              else
                if i.val < 108 then
                  if i.val < 107 then
                    2
                  else
                    0
                else
                  if i.val < 109 then
                    0
                  else
                    0
    else
      if i.val < 165 then
        if i.val < 137 then
          if i.val < 123 then
            if i.val < 116 then
              if i.val < 113 then
                if i.val < 111 then
                  0
                else
                  if i.val < 112 then
                    0
                  else
                    4
              else
                if i.val < 114 then
                  4
                else
                  if i.val < 115 then
                    0
                  else
                    0
            else
              if i.val < 119 then
                if i.val < 117 then
                  0
                else
                  if i.val < 118 then
                    0
                  else
                    0
              else
                if i.val < 121 then
                  if i.val < 120 then
                    0
                  else
                    6
                else
                  if i.val < 122 then
                    6
                  else
                    6
          else
            if i.val < 130 then
              if i.val < 126 then
                if i.val < 124 then
                  6
                else
                  if i.val < 125 then
                    1
                  else
                    0
              else
                if i.val < 128 then
                  if i.val < 127 then
                    2
                  else
                    1
                else
                  if i.val < 129 then
                    0
                  else
                    0
            else
              if i.val < 133 then
                if i.val < 131 then
                  2
                else
                  if i.val < 132 then
                    1
                  else
                    0
              else
                if i.val < 135 then
                  if i.val < 134 then
                    0
                  else
                    0
                else
                  if i.val < 136 then
                    2
                  else
                    1
        else
          if i.val < 151 then
            if i.val < 144 then
              if i.val < 140 then
                if i.val < 138 then
                  0
                else
                  if i.val < 139 then
                    0
                  else
                    0
              else
                if i.val < 142 then
                  if i.val < 141 then
                    0
                  else
                    2
                else
                  if i.val < 143 then
                    1
                  else
                    0
            else
              if i.val < 147 then
                if i.val < 145 then
                  0
                else
                  if i.val < 146 then
                    0
                  else
                    0
              else
                if i.val < 149 then
                  if i.val < 148 then
                    0
                  else
                    2
                else
                  if i.val < 150 then
                    2
                  else
                    0
          else
            if i.val < 158 then
              if i.val < 154 then
                if i.val < 152 then
                  0
                else
                  if i.val < 153 then
                    0
                  else
                    0
              else
                if i.val < 156 then
                  if i.val < 155 then
                    0
                  else
                    0
                else
                  if i.val < 157 then
                    4
                  else
                    4
            else
              if i.val < 161 then
                if i.val < 159 then
                  0
                else
                  if i.val < 160 then
                    0
                  else
                    0
              else
                if i.val < 163 then
                  if i.val < 162 then
                    0
                  else
                    0
                else
                  if i.val < 164 then
                    0
                  else
                    0
      else
        if i.val < 192 then
          if i.val < 178 then
            if i.val < 171 then
              if i.val < 168 then
                if i.val < 166 then
                  10
                else
                  if i.val < 167 then
                    10
                  else
                    10
              else
                if i.val < 169 then
                  10
                else
                  if i.val < 170 then
                    1
                  else
                    0
            else
              if i.val < 174 then
                if i.val < 172 then
                  2
                else
                  if i.val < 173 then
                    1
                  else
                    0
              else
                if i.val < 176 then
                  if i.val < 175 then
                    0
                  else
                    2
                else
                  if i.val < 177 then
                    1
                  else
                    0
          else
            if i.val < 185 then
              if i.val < 181 then
                if i.val < 179 then
                  0
                else
                  if i.val < 180 then
                    0
                  else
                    2
              else
                if i.val < 183 then
                  if i.val < 182 then
                    1
                  else
                    0
                else
                  if i.val < 184 then
                    0
                  else
                    0
            else
              if i.val < 188 then
                if i.val < 186 then
                  0
                else
                  if i.val < 187 then
                    2
                  else
                    1
              else
                if i.val < 190 then
                  if i.val < 189 then
                    0
                  else
                    0
                else
                  if i.val < 191 then
                    0
                  else
                    0
        else
          if i.val < 206 then
            if i.val < 199 then
              if i.val < 195 then
                if i.val < 193 then
                  0
                else
                  if i.val < 194 then
                    2
                  else
                    1
              else
                if i.val < 197 then
                  if i.val < 196 then
                    0
                  else
                    0
                else
                  if i.val < 198 then
                    0
                  else
                    0
            else
              if i.val < 202 then
                if i.val < 200 then
                  0
                else
                  if i.val < 201 then
                    0
                  else
                    2
              else
                if i.val < 204 then
                  if i.val < 203 then
                    2
                  else
                    0
                else
                  if i.val < 205 then
                    0
                  else
                    0
          else
            if i.val < 213 then
              if i.val < 209 then
                if i.val < 207 then
                  0
                else
                  if i.val < 208 then
                    0
                  else
                    0
              else
                if i.val < 211 then
                  if i.val < 210 then
                    0
                  else
                    4
                else
                  if i.val < 212 then
                    4
                  else
                    0
            else
              if i.val < 216 then
                if i.val < 214 then
                  0
                else
                  if i.val < 215 then
                    0
                  else
                    0
              else
                if i.val < 218 then
                  if i.val < 217 then
                    0
                  else
                    0
                else
                  if i.val < 219 then
                    0
                  else
                    0

def reductionShift9 : Fin 220 → E4 :=
  fun i ↦
    if i.val < 110 then
      if i.val < 55 then
        if i.val < 27 then
          if i.val < 13 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  (0, 0, 0, 0)
                else
                  if i.val < 2 then
                    (0, 0, 0, 1)
                  else
                    (0, 0, 0, 1)
              else
                if i.val < 4 then
                  (0, 0, 0, 1)
                else
                  if i.val < 5 then
                    (0, 0, 0, 2)
                  else
                    (0, 0, 0, 2)
            else
              if i.val < 9 then
                if i.val < 7 then
                  (0, 0, 0, 2)
                else
                  if i.val < 8 then
                    (0, 0, 0, 2)
                  else
                    (0, 0, 0, 2)
              else
                if i.val < 11 then
                  if i.val < 10 then
                    (0, 0, 0, 7)
                  else
                    (0, 0, 0, 3)
                else
                  if i.val < 12 then
                    (0, 0, 0, 3)
                  else
                    (0, 0, 0, 3)
          else
            if i.val < 20 then
              if i.val < 16 then
                if i.val < 14 then
                  (0, 0, 0, 3)
                else
                  if i.val < 15 then
                    (0, 0, 0, 3)
                  else
                    (0, 0, 1, 6)
              else
                if i.val < 18 then
                  if i.val < 17 then
                    (0, 0, 0, 3)
                  else
                    (0, 0, 0, 3)
                else
                  if i.val < 19 then
                    (0, 1, 0, 6)
                  else
                    (1, 0, 0, 6)
            else
              if i.val < 23 then
                if i.val < 21 then
                  (0, 0, 0, 4)
                else
                  if i.val < 22 then
                    (0, 0, 0, 4)
                  else
                    (0, 0, 0, 4)
              else
                if i.val < 25 then
                  if i.val < 24 then
                    (0, 0, 0, 4)
                  else
                    (0, 0, 0, 5)
                else
                  if i.val < 26 then
                    (0, 0, 2, 5)
                  else
                    (0, 0, 0, 5)
        else
          if i.val < 41 then
            if i.val < 34 then
              if i.val < 30 then
                if i.val < 28 then
                  (0, 0, 0, 5)
                else
                  if i.val < 29 then
                    (0, 1, 1, 5)
                  else
                    (1, 0, 1, 5)
              else
                if i.val < 32 then
                  if i.val < 31 then
                    (0, 0, 0, 5)
                  else
                    (0, 0, 0, 5)
                else
                  if i.val < 33 then
                    (0, 2, 0, 5)
                  else
                    (1, 1, 0, 5)
            else
              if i.val < 37 then
                if i.val < 35 then
                  (2, 0, 0, 5)
                else
                  if i.val < 36 then
                    (0, 0, 1, 3)
                  else
                    (0, 1, 0, 3)
              else
                if i.val < 39 then
                  if i.val < 38 then
                    (1, 0, 0, 3)
                  else
                    (0, 1, 0, 3)
                else
                  if i.val < 40 then
                    (0, 0, 1, 4)
                  else
                    (0, 0, 3, 4)
          else
            if i.val < 48 then
              if i.val < 44 then
                if i.val < 42 then
                  (0, 0, 1, 4)
                else
                  if i.val < 43 then
                    (0, 1, 0, 4)
                  else
                    (0, 1, 2, 4)
              else
                if i.val < 46 then
                  if i.val < 45 then
                    (1, 0, 2, 4)
                  else
                    (0, 1, 0, 4)
                else
                  if i.val < 47 then
                    (1, 0, 0, 4)
                  else
                    (0, 2, 1, 4)
            else
              if i.val < 51 then
                if i.val < 49 then
                  (1, 1, 1, 4)
                else
                  if i.val < 50 then
                    (2, 0, 1, 4)
                  else
                    (0, 1, 0, 4)
              else
                if i.val < 53 then
                  if i.val < 52 then
                    (1, 0, 0, 4)
                  else
                    (0, 3, 0, 4)
                else
                  if i.val < 54 then
                    (1, 2, 0, 4)
                  else
                    (2, 1, 0, 4)
      else
        if i.val < 82 then
          if i.val < 68 then
            if i.val < 61 then
              if i.val < 58 then
                if i.val < 56 then
                  (3, 0, 0, 4)
                else
                  if i.val < 57 then
                    (0, 0, 2, 2)
                  else
                    (0, 1, 1, 2)
              else
                if i.val < 59 then
                  (1, 0, 1, 2)
                else
                  if i.val < 60 then
                    (0, 2, 0, 2)
                  else
                    (0, 0, 2, 3)
            else
              if i.val < 64 then
                if i.val < 62 then
                  (0, 0, 4, 3)
                else
                  if i.val < 63 then
                    (0, 0, 2, 3)
                  else
                    (0, 1, 1, 3)
              else
                if i.val < 66 then
                  if i.val < 65 then
                    (0, 1, 3, 3)
                  else
                    (1, 0, 3, 3)
                else
                  if i.val < 67 then
                    (0, 1, 1, 3)
                  else
                    (0, 2, 0, 3)
          else
            if i.val < 75 then
              if i.val < 71 then
                if i.val < 69 then
                  (0, 2, 2, 3)
                else
                  if i.val < 70 then
                    (1, 1, 2, 3)
                  else
                    (2, 0, 2, 3)
              else
                if i.val < 73 then
                  if i.val < 72 then
                    (0, 2, 0, 3)
                  else
                    (1, 1, 0, 3)
                else
                  if i.val < 74 then
                    (0, 3, 1, 3)
                  else
                    (1, 2, 1, 3)
            else
              if i.val < 78 then
                if i.val < 76 then
                  (2, 1, 1, 3)
                else
                  if i.val < 77 then
                    (3, 0, 1, 3)
                  else
                    (0, 2, 0, 3)
              else
                if i.val < 80 then
                  if i.val < 79 then
                    (1, 1, 0, 3)
                  else
                    (0, 4, 0, 3)
                else
                  if i.val < 81 then
                    (1, 3, 0, 3)
                  else
                    (2, 2, 0, 3)
        else
          if i.val < 96 then
            if i.val < 89 then
              if i.val < 85 then
                if i.val < 83 then
                  (3, 1, 0, 3)
                else
                  if i.val < 84 then
                    (4, 0, 0, 3)
                  else
                    (0, 0, 3, 1)
              else
                if i.val < 87 then
                  if i.val < 86 then
                    (0, 1, 2, 1)
                  else
                    (1, 0, 2, 1)
                else
                  if i.val < 88 then
                    (0, 2, 1, 1)
                  else
                    (0, 0, 3, 2)
            else
              if i.val < 92 then
                if i.val < 90 then
                  (0, 0, 5, 2)
                else
                  if i.val < 91 then
                    (0, 0, 3, 2)
                  else
                    (0, 1, 2, 2)
              else
                if i.val < 94 then
                  if i.val < 93 then
                    (0, 1, 4, 2)
                  else
                    (1, 0, 4, 2)
                else
                  if i.val < 95 then
                    (0, 1, 2, 2)
                  else
                    (0, 2, 1, 2)
          else
            if i.val < 103 then
              if i.val < 99 then
                if i.val < 97 then
                  (0, 2, 3, 2)
                else
                  if i.val < 98 then
                    (1, 1, 3, 2)
                  else
                    (2, 0, 3, 2)
              else
                if i.val < 101 then
                  if i.val < 100 then
                    (0, 2, 1, 2)
                  else
                    (0, 3, 0, 2)
                else
                  if i.val < 102 then
                    (0, 3, 2, 2)
                  else
                    (1, 2, 2, 2)
            else
              if i.val < 106 then
                if i.val < 104 then
                  (2, 1, 2, 2)
                else
                  if i.val < 105 then
                    (3, 0, 2, 2)
                  else
                    (0, 3, 0, 2)
              else
                if i.val < 108 then
                  if i.val < 107 then
                    (1, 2, 0, 2)
                  else
                    (0, 4, 1, 2)
                else
                  if i.val < 109 then
                    (1, 3, 1, 2)
                  else
                    (2, 2, 1, 2)
    else
      if i.val < 165 then
        if i.val < 137 then
          if i.val < 123 then
            if i.val < 116 then
              if i.val < 113 then
                if i.val < 111 then
                  (3, 1, 1, 2)
                else
                  if i.val < 112 then
                    (4, 0, 1, 2)
                  else
                    (0, 3, 0, 2)
              else
                if i.val < 114 then
                  (1, 2, 0, 2)
                else
                  if i.val < 115 then
                    (0, 5, 0, 2)
                  else
                    (1, 4, 0, 2)
            else
              if i.val < 119 then
                if i.val < 117 then
                  (2, 3, 0, 2)
                else
                  if i.val < 118 then
                    (3, 2, 0, 2)
                  else
                    (4, 1, 0, 2)
              else
                if i.val < 121 then
                  if i.val < 120 then
                    (5, 0, 0, 2)
                  else
                    (0, 0, 4, 0)
                else
                  if i.val < 122 then
                    (0, 1, 3, 0)
                  else
                    (1, 0, 3, 0)
          else
            if i.val < 130 then
              if i.val < 126 then
                if i.val < 124 then
                  (0, 2, 2, 0)
                else
                  if i.val < 125 then
                    (0, 0, 4, 1)
                  else
                    (0, 0, 6, 1)
              else
                if i.val < 128 then
                  if i.val < 127 then
                    (0, 0, 4, 1)
                  else
                    (0, 1, 3, 1)
                else
                  if i.val < 129 then
                    (0, 1, 5, 1)
                  else
                    (1, 0, 5, 1)
            else
              if i.val < 133 then
                if i.val < 131 then
                  (0, 1, 3, 1)
                else
                  if i.val < 132 then
                    (0, 2, 2, 1)
                  else
                    (0, 2, 4, 1)
              else
                if i.val < 135 then
                  if i.val < 134 then
                    (1, 1, 4, 1)
                  else
                    (2, 0, 4, 1)
                else
                  if i.val < 136 then
                    (0, 2, 2, 1)
                  else
                    (0, 3, 1, 1)
        else
          if i.val < 151 then
            if i.val < 144 then
              if i.val < 140 then
                if i.val < 138 then
                  (0, 3, 3, 1)
                else
                  if i.val < 139 then
                    (1, 2, 3, 1)
                  else
                    (2, 1, 3, 1)
              else
                if i.val < 142 then
                  if i.val < 141 then
                    (3, 0, 3, 1)
                  else
                    (0, 3, 1, 1)
                else
                  if i.val < 143 then
                    (0, 4, 0, 1)
                  else
                    (0, 4, 2, 1)
            else
              if i.val < 147 then
                if i.val < 145 then
                  (1, 3, 2, 1)
                else
                  if i.val < 146 then
                    (2, 2, 2, 1)
                  else
                    (3, 1, 2, 1)
              else
                if i.val < 149 then
                  if i.val < 148 then
                    (4, 0, 2, 1)
                  else
                    (0, 4, 0, 1)
                else
                  if i.val < 150 then
                    (1, 3, 0, 1)
                  else
                    (0, 5, 1, 1)
          else
            if i.val < 158 then
              if i.val < 154 then
                if i.val < 152 then
                  (1, 4, 1, 1)
                else
                  if i.val < 153 then
                    (2, 3, 1, 1)
                  else
                    (3, 2, 1, 1)
              else
                if i.val < 156 then
                  if i.val < 155 then
                    (4, 1, 1, 1)
                  else
                    (5, 0, 1, 1)
                else
                  if i.val < 157 then
                    (0, 4, 0, 1)
                  else
                    (1, 3, 0, 1)
            else
              if i.val < 161 then
                if i.val < 159 then
                  (0, 6, 0, 1)
                else
                  if i.val < 160 then
                    (1, 5, 0, 1)
                  else
                    (2, 4, 0, 1)
              else
                if i.val < 163 then
                  if i.val < 162 then
                    (3, 3, 0, 1)
                  else
                    (4, 2, 0, 1)
                else
                  if i.val < 164 then
                    (5, 1, 0, 1)
                  else
                    (6, 0, 0, 1)
      else
        if i.val < 192 then
          if i.val < 178 then
            if i.val < 171 then
              if i.val < 168 then
                if i.val < 166 then
                  (0, 0, 4, 0)
                else
                  if i.val < 167 then
                    (0, 1, 3, 0)
                  else
                    (1, 0, 3, 0)
              else
                if i.val < 169 then
                  (0, 2, 2, 0)
                else
                  if i.val < 170 then
                    (0, 0, 5, 0)
                  else
                    (0, 0, 7, 0)
            else
              if i.val < 174 then
                if i.val < 172 then
                  (0, 0, 5, 0)
                else
                  if i.val < 173 then
                    (0, 1, 4, 0)
                  else
                    (0, 1, 6, 0)
              else
                if i.val < 176 then
                  if i.val < 175 then
                    (1, 0, 6, 0)
                  else
                    (0, 1, 4, 0)
                else
                  if i.val < 177 then
                    (0, 2, 3, 0)
                  else
                    (0, 2, 5, 0)
          else
            if i.val < 185 then
              if i.val < 181 then
                if i.val < 179 then
                  (1, 1, 5, 0)
                else
                  if i.val < 180 then
                    (2, 0, 5, 0)
                  else
                    (0, 2, 3, 0)
              else
                if i.val < 183 then
                  if i.val < 182 then
                    (0, 3, 2, 0)
                  else
                    (0, 3, 4, 0)
                else
                  if i.val < 184 then
                    (1, 2, 4, 0)
                  else
                    (2, 1, 4, 0)
            else
              if i.val < 188 then
                if i.val < 186 then
                  (3, 0, 4, 0)
                else
                  if i.val < 187 then
                    (0, 3, 2, 0)
                  else
                    (0, 4, 1, 0)
              else
                if i.val < 190 then
                  if i.val < 189 then
                    (0, 4, 3, 0)
                  else
                    (1, 3, 3, 0)
                else
                  if i.val < 191 then
                    (2, 2, 3, 0)
                  else
                    (3, 1, 3, 0)
        else
          if i.val < 206 then
            if i.val < 199 then
              if i.val < 195 then
                if i.val < 193 then
                  (4, 0, 3, 0)
                else
                  if i.val < 194 then
                    (0, 4, 1, 0)
                  else
                    (0, 5, 0, 0)
              else
                if i.val < 197 then
                  if i.val < 196 then
                    (0, 5, 2, 0)
                  else
                    (1, 4, 2, 0)
                else
                  if i.val < 198 then
                    (2, 3, 2, 0)
                  else
                    (3, 2, 2, 0)
            else
              if i.val < 202 then
                if i.val < 200 then
                  (4, 1, 2, 0)
                else
                  if i.val < 201 then
                    (5, 0, 2, 0)
                  else
                    (0, 5, 0, 0)
              else
                if i.val < 204 then
                  if i.val < 203 then
                    (1, 4, 0, 0)
                  else
                    (0, 6, 1, 0)
                else
                  if i.val < 205 then
                    (1, 5, 1, 0)
                  else
                    (2, 4, 1, 0)
          else
            if i.val < 213 then
              if i.val < 209 then
                if i.val < 207 then
                  (3, 3, 1, 0)
                else
                  if i.val < 208 then
                    (4, 2, 1, 0)
                  else
                    (5, 1, 1, 0)
              else
                if i.val < 211 then
                  if i.val < 210 then
                    (6, 0, 1, 0)
                  else
                    (0, 5, 0, 0)
                else
                  if i.val < 212 then
                    (1, 4, 0, 0)
                  else
                    (0, 7, 0, 0)
            else
              if i.val < 216 then
                if i.val < 214 then
                  (1, 6, 0, 0)
                else
                  if i.val < 215 then
                    (2, 5, 0, 0)
                  else
                    (3, 4, 0, 0)
              else
                if i.val < 218 then
                  if i.val < 217 then
                    (4, 3, 0, 0)
                  else
                    (5, 2, 0, 0)
                else
                  if i.val < 219 then
                    (6, 1, 0, 0)
                  else
                    (7, 0, 0, 0)

def rowSparse {n : ℕ} (B : Fin n → E4) (row : List (Fin n × k)) : Sparse4 :=
  row.map (fun t ↦ (B t.1, t.2))

def leadingExp (g : Sparse4) : E4 := (g.headD ((0, 0, 0, 0), 0)).1

private theorem groebner_leading : ∀ i : Fin 30,
    groebnerSparse i = (leadingExp (groebnerSparse i), 1) :: (groebnerSparse i).tail := by
  decide +kernel

def reductionCheck8 (i : Fin 165) : Bool :=
  decide (basis8 i = addExp (reductionShift8 i)
      (leadingExp (groebnerSparse (reductionIndex8 i))) ∧
    rowSparse basis8 (reductionRow8 i) = sparseNeg
      (sparseMul [(reductionShift8 i, 1)] (groebnerSparse (reductionIndex8 i)).tail))

def reductionCheck9 (i : Fin 220) : Bool :=
  decide (basis9 i = addExp (reductionShift9 i)
      (leadingExp (groebnerSparse (reductionIndex9 i))) ∧
    rowSparse basis9 (reductionRow9 i) = sparseNeg
      (sparseMul [(reductionShift9 i, 1)] (groebnerSparse (reductionIndex9 i)).tail))

private theorem reduction_check_8_0 :
    ∀ j : Fin 20, j.val + 0 ≠ 0 → reductionCheck8 ⟨j.val + 0, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_20 :
    ∀ j : Fin 20, j.val + 20 ≠ 0 → reductionCheck8 ⟨j.val + 20, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_40 :
    ∀ j : Fin 20, j.val + 40 ≠ 0 → reductionCheck8 ⟨j.val + 40, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_60 :
    ∀ j : Fin 20, j.val + 60 ≠ 0 → reductionCheck8 ⟨j.val + 60, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_80 :
    ∀ j : Fin 20, j.val + 80 ≠ 0 → reductionCheck8 ⟨j.val + 80, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_100 :
    ∀ j : Fin 20, j.val + 100 ≠ 0 → reductionCheck8 ⟨j.val + 100, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_120 :
    ∀ j : Fin 20, j.val + 120 ≠ 0 → reductionCheck8 ⟨j.val + 120, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_140 :
    ∀ j : Fin 20, j.val + 140 ≠ 0 → reductionCheck8 ⟨j.val + 140, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_8_160 :
    ∀ j : Fin 5, j.val + 160 ≠ 0 → reductionCheck8 ⟨j.val + 160, by omega⟩ = true := by
  decide +kernel

theorem reduction_checks8 (i : Fin 165) (hi : i ≠ 0) : reductionCheck8 i = true := by
  by_cases h0 : i.val < 20
  · exact reduction_check_8_0 ⟨i.val, by omega⟩ (by simpa using hi)
  by_cases h20 : i.val < 40
  · have he : (⟨i.val - 20 + 20, by omega⟩ : Fin 165) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_20 ⟨i.val - 20, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h40 : i.val < 60
  · have he : (⟨i.val - 40 + 40, by omega⟩ : Fin 165) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_40 ⟨i.val - 40, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h60 : i.val < 80
  · have he : (⟨i.val - 60 + 60, by omega⟩ : Fin 165) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_60 ⟨i.val - 60, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h80 : i.val < 100
  · have he : (⟨i.val - 80 + 80, by omega⟩ : Fin 165) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_80 ⟨i.val - 80, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h100 : i.val < 120
  · have he : (⟨i.val - 100 + 100, by omega⟩ : Fin 165) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_100 ⟨i.val - 100, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h120 : i.val < 140
  · have he : (⟨i.val - 120 + 120, by omega⟩ : Fin 165) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_120 ⟨i.val - 120, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  by_cases h140 : i.val < 160
  · have he : (⟨i.val - 140 + 140, by omega⟩ : Fin 165) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_8_140 ⟨i.val - 140, by omega⟩
      (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  have he : (⟨i.val - 160 + 160, by omega⟩ : Fin 165) = i := Fin.ext (Nat.sub_add_cancel (by omega))
  simpa only [he] using reduction_check_8_160 ⟨i.val - 160, by omega⟩
    (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
private theorem reduction_check_9_0 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 0, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_20 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 20, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_40 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 40, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_60 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 60, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_80 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 80, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_100 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 100, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_120 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 120, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_140 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 140, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_160 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 160, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_180 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 180, by omega⟩ = true := by
  decide +kernel

private theorem reduction_check_9_200 :
    ∀ j : Fin 20, reductionCheck9 ⟨j.val + 200, by omega⟩ = true := by
  decide +kernel

theorem reduction_checks9 (i : Fin 220) : reductionCheck9 i = true := by
  by_cases h0 : i.val < 20
  · exact reduction_check_9_0 ⟨i.val, by omega⟩
  by_cases h20 : i.val < 40
  · have he : (⟨i.val - 20 + 20, by omega⟩ : Fin 220) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_20 ⟨i.val - 20, by omega⟩
  by_cases h40 : i.val < 60
  · have he : (⟨i.val - 40 + 40, by omega⟩ : Fin 220) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_40 ⟨i.val - 40, by omega⟩
  by_cases h60 : i.val < 80
  · have he : (⟨i.val - 60 + 60, by omega⟩ : Fin 220) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_60 ⟨i.val - 60, by omega⟩
  by_cases h80 : i.val < 100
  · have he : (⟨i.val - 80 + 80, by omega⟩ : Fin 220) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_80 ⟨i.val - 80, by omega⟩
  by_cases h100 : i.val < 120
  · have he : (⟨i.val - 100 + 100, by omega⟩ : Fin 220) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_100 ⟨i.val - 100, by omega⟩
  by_cases h120 : i.val < 140
  · have he : (⟨i.val - 120 + 120, by omega⟩ : Fin 220) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_120 ⟨i.val - 120, by omega⟩
  by_cases h140 : i.val < 160
  · have he : (⟨i.val - 140 + 140, by omega⟩ : Fin 220) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_140 ⟨i.val - 140, by omega⟩
  by_cases h160 : i.val < 180
  · have he : (⟨i.val - 160 + 160, by omega⟩ : Fin 220) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_160 ⟨i.val - 160, by omega⟩
  by_cases h180 : i.val < 200
  · have he : (⟨i.val - 180 + 180, by omega⟩ : Fin 220) = i :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    simpa only [he] using reduction_check_9_180 ⟨i.val - 180, by omega⟩
  have he : (⟨i.val - 200 + 200, by omega⟩ : Fin 220) = i := Fin.ext (Nat.sub_add_cancel (by omega))
  simpa only [he] using reduction_check_9_200 ⟨i.val - 200, by omega⟩

/-- Apply the top-degree coefficient functional to a sparse polynomial. -/
def sparseSocle (p : Sparse4) : k :=
  (p.map (fun t ↦ t.2 * socleDualAt t.1)).sum

/-- The coefficient functional on a monomial multiple of a seed equation. -/
def shiftedSocle (i : Fin 6) (a : E4) : k :=
  ((gen4Sparse i).map (fun t ↦ t.2 * socleDualAt (addExp a t.1))).sum

theorem socleDual_normalized : socleDual 0 = 1 := rfl

theorem socleDualAt_basis : ∀ i : Fin 165, socleDualAt (basis8 i) = socleDual i := by
  decide +kernel

private theorem socle_pfaffian_check_0 : ∀ (a b c d : Fin 5),
    (if a.val + b.val + c.val + d.val = 4 then
      decide (shiftedSocle 0 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
  decide +kernel

private theorem socle_pfaffian_check_1 : ∀ (a b c d : Fin 5),
    (if a.val + b.val + c.val + d.val = 4 then
      decide (shiftedSocle 1 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
  decide +kernel

private theorem socle_pfaffian_check_2 : ∀ (a b c d : Fin 5),
    (if a.val + b.val + c.val + d.val = 4 then
      decide (shiftedSocle 2 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
  decide +kernel

private theorem socle_pfaffian_check_3 : ∀ (a b c d : Fin 5),
    (if a.val + b.val + c.val + d.val = 4 then
      decide (shiftedSocle 3 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
  decide +kernel

private theorem socle_pfaffian_check_4 : ∀ (a b c d : Fin 5),
    (if a.val + b.val + c.val + d.val = 4 then
      decide (shiftedSocle 4 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
  decide +kernel

/-- All degree-eight multiples of the five quartic Pfaffians are annihilated. -/
theorem socle_annihilates_pfaffians :
    ∀ (i : Fin 5) (a b c d : Fin 5), a.val + b.val + c.val + d.val = 4 →
      shiftedSocle i.castSucc (a.val, b.val, c.val, d.val) = 0 := by
  intro i a b c d h
  fin_cases i
  · change shiftedSocle (0 : Fin 6) (a.val, b.val, c.val, d.val) = 0
    simpa only [ite_eq_left h, decide_eq_true_eq] using socle_pfaffian_check_0 a b c d
  · change shiftedSocle (1 : Fin 6) (a.val, b.val, c.val, d.val) = 0
    simpa only [ite_eq_left h, decide_eq_true_eq] using socle_pfaffian_check_1 a b c d
  · change shiftedSocle (2 : Fin 6) (a.val, b.val, c.val, d.val) = 0
    simpa only [ite_eq_left h, decide_eq_true_eq] using socle_pfaffian_check_2 a b c d
  · change shiftedSocle (3 : Fin 6) (a.val, b.val, c.val, d.val) = 0
    simpa only [ite_eq_left h, decide_eq_true_eq] using socle_pfaffian_check_3 a b c d
  · change shiftedSocle (4 : Fin 6) (a.val, b.val, c.val, d.val) = 0
    simpa only [ite_eq_left h, decide_eq_true_eq] using socle_pfaffian_check_4 a b c d

/-- All degree-eight multiples of the contact quadric are annihilated. -/
theorem socle_annihilates_quadric :
    ∀ (a b c d : Fin 7), a.val + b.val + c.val + d.val = 6 →
      shiftedSocle 5 (a.val, b.val, c.val, d.val) = 0 := by
  have hc : ∀ (a b c d : Fin 7),
      (if a.val + b.val + c.val + d.val = 6 then
        decide (shiftedSocle 5 (a.val, b.val, c.val, d.val) = 0) else true) = true := by
    decide +kernel
  intro a b c d h
  simpa only [ite_eq_left h, decide_eq_true_eq] using hc a b c d

private theorem reduction_rows_lt8 :
    ∀ i : Fin 165, (reductionRow8 i).all (fun t ↦ decide (t.1 < i)) = true := by
  decide +kernel

private theorem reduction_rows_lt9 :
    ∀ i : Fin 220, (reductionRow9 i).all (fun t ↦ decide (t.1 < i)) = true := by
  decide +kernel

private theorem reduction_dual8 :
    ∀ i : Fin 165, i ≠ 0 → socleDual i =
      ((reductionRow8 i).map (fun t ↦ t.2 * socleDual t.1)).sum := by
  decide +kernel

private theorem reduction_identity (g : Sparse4) (e a : E4) (row : Sparse4)
    (hg : g = (leadingExp g, 1) :: g.tail) (he : e = addExp a (leadingExp g))
    (hr : row = sparseNeg (sparseMul [(a, 1)] g.tail)) :
    sparsePoly [(e, 1)] = sparsePoly row + sparsePoly [(a, 1)] * sparsePoly g := by
  have hgp : sparsePoly g = monomial (exp4 (leadingExp g)) 1 + sparsePoly g.tail := by
    rw [hg, sparsePoly_cons]
    simp [leadingExp]
  have hm : sparsePoly [(a, 1)] * monomial (exp4 (leadingExp g)) 1 =
      sparsePoly [(e, 1)] := by
    simp only [sparsePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, monomial_mul_monomial, mul_one, ← exp4_add, ← he]
  rw [hr, sparsePoly_neg, sparsePoly_mul, hgp, mul_add, hm]
  ring

/-- Every row of the degree-eight certificate is an identity in the polynomial ring. -/
theorem reduction_identity8 (i : Fin 165) (hi : i ≠ 0) :
    sparsePoly [(basis8 i, 1)] = sparsePoly (rowSparse basis8 (reductionRow8 i)) +
      sparsePoly [(reductionShift8 i, 1)] * sparsePoly (groebnerSparse (reductionIndex8 i)) := by
  have h : basis8 i = addExp (reductionShift8 i)
      (leadingExp (groebnerSparse (reductionIndex8 i))) ∧
      rowSparse basis8 (reductionRow8 i) = sparseNeg
        (sparseMul [(reductionShift8 i, 1)]
          (groebnerSparse (reductionIndex8 i)).tail) :=
    of_decide_eq_true (reduction_checks8 i hi)
  exact reduction_identity _ _ _ _ (groebner_leading _) h.1 h.2

/-- Every row of the degree-nine certificate is an identity in the polynomial ring. -/
theorem reduction_identity9 (i : Fin 220) :
    sparsePoly [(basis9 i, 1)] = sparsePoly (rowSparse basis9 (reductionRow9 i)) +
      sparsePoly [(reductionShift9 i, 1)] * sparsePoly (groebnerSparse (reductionIndex9 i)) := by
  have h : basis9 i = addExp (reductionShift9 i)
      (leadingExp (groebnerSparse (reductionIndex9 i))) ∧
      rowSparse basis9 (reductionRow9 i) = sparseNeg
        (sparseMul [(reductionShift9 i, 1)]
          (groebnerSparse (reductionIndex9 i)).tail) :=
    of_decide_eq_true (reduction_checks9 i)
  exact reduction_identity _ _ _ _ (groebner_leading _) h.1 h.2

/-- The actual Artinian quotient of the reduced seed equations. -/
abbrev ArtinianSeed := S4 k ⧸ seedIdeal4

noncomputable def artinianMonomial (a : E4) : ArtinianSeed :=
  (Ideal.Quotient.mkₐ k seedIdeal4) (monomial (exp4 a) 1)

private theorem mk_monomial (a : E4) (c : k) :
    (Ideal.Quotient.mkₐ k seedIdeal4) (monomial (exp4 a) c) = c • artinianMonomial a := by
  have he : monomial (exp4 a) c = c • (monomial (exp4 a) 1 : S4 k) := by
    simp [smul_monomial]
  rw [he, map_smul]
  rfl

private theorem mk_row {n : ℕ} (B : Fin n → E4) (row : List (Fin n × k)) :
    (Ideal.Quotient.mkₐ k seedIdeal4) (sparsePoly (rowSparse B row)) =
      (row.map (fun t ↦ t.2 • artinianMonomial (B t.1))).sum := by
  induction row with
  | nil => simp [rowSparse, sparsePoly]
  | cons t row ih =>
    change (Ideal.Quotient.mkₐ k seedIdeal4)
      (monomial (exp4 (B t.1)) t.2 + sparsePoly (rowSparse B row)) =
      t.2 • artinianMonomial (B t.1) +
        (row.map (fun t ↦ t.2 • artinianMonomial (B t.1))).sum
    rw [map_add, ih, mk_monomial]

private theorem quotient_reduction8 (i : Fin 165) (hi : i ≠ 0) :
    artinianMonomial (basis8 i) =
      ((reductionRow8 i).map (fun t ↦ t.2 • artinianMonomial (basis8 t.1))).sum := by
  have h := congrArg (Ideal.Quotient.mkₐ k seedIdeal4) (reduction_identity8 i hi)
  have hg : (Ideal.Quotient.mkₐ k seedIdeal4)
      (sparsePoly (groebnerSparse (reductionIndex8 i))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (groebner_mem _)
  rw [map_add, map_mul, hg, mul_zero, add_zero, mk_row] at h
  simpa only [sparsePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, artinianMonomial] using h

private theorem quotient_reduction9 (i : Fin 220) :
    artinianMonomial (basis9 i) =
      ((reductionRow9 i).map (fun t ↦ t.2 • artinianMonomial (basis9 t.1))).sum := by
  have h := congrArg (Ideal.Quotient.mkₐ k seedIdeal4) (reduction_identity9 i)
  have hg : (Ideal.Quotient.mkₐ k seedIdeal4)
      (sparsePoly (groebnerSparse (reductionIndex9 i))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (groebner_mem _)
  rw [map_add, map_mul, hg, mul_zero, add_zero, mk_row] at h
  simpa only [sparsePoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, artinianMonomial] using h

/-- All 220 degree-nine monomials vanish in the actual seed quotient. -/
theorem artinian_degree9_zero (i : Fin 220) : artinianMonomial (basis9 i) = 0 := by
  apply triangular_zero (fun j ↦ artinianMonomial (basis9 j)) reductionRow9 _ quotient_reduction9 i
  intro j t ht
  have h : ∀ t ∈ reductionRow9 j, t.1 < j := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using reduction_rows_lt9 j
  exact h t ht

/-- Every degree-eight monomial is its certified socle coefficient times `y₂⁸`. -/
theorem artinian_degree8_socle (i : Fin 165) :
    artinianMonomial (basis8 i) = socleDual i • artinianMonomial (basis8 0) := by
  apply triangular_socle (fun j ↦ artinianMonomial (basis8 j)) reductionRow8 socleDual _
    quotient_reduction8 reduction_dual8 socleDual_normalized i
  intro j t ht
  have h : ∀ t ∈ reductionRow8 j, t.1 < j := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using reduction_rows_lt8 j
  exact h t ht

/-- The explicit coefficient functional, on the polynomial ring before descent. -/
noncomputable def socleFunctional : S4 k →ₗ[k] k :=
  (Finsupp.linearCombination k (fun e : Fin 4 →₀ ℕ ↦
    socleDualAt (e 0, e 1, e 2, e 3))).comp
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem socleFunctional_monomial (a : E4) (c : k) :
    socleFunctional (monomial (exp4 a) c) = c * socleDualAt a := by
  change Finsupp.linearCombination k
    (fun e : Fin 4 →₀ ℕ ↦ socleDualAt (e 0, e 1, e 2, e 3))
      (Finsupp.single (exp4 a) c) = _
  rw [Finsupp.linearCombination_single]
  rfl

private theorem socleDualAt_wrong_degree (a : E4) (ha : totalExp a ≠ 8) :
    socleDualAt a = 0 := by
  simp [socleDualAt, ha]

/-- Normalization is checked in the original polynomial ring. -/
theorem socleFunctional_normalized :
    socleFunctional (monomial (exp4 (0, 0, 0, 8)) 1) = 1 := by
  rw [socleFunctional_monomial]
  rfl

private theorem socleFunctional_mul (a : E4) (c : k) (p : Sparse4) :
    socleFunctional (monomial (exp4 a) c * sparsePoly p) =
      c * (p.map (fun t ↦ t.2 * socleDualAt (addExp a t.1))).sum := by
  induction p with
  | nil => simp [sparsePoly]
  | cons t p ih =>
    rcases t with ⟨b, d⟩
    rw [sparsePoly_cons, mul_add, map_add, monomial_mul_monomial, ← exp4_add,
      socleFunctional_monomial, ih]
    simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]

def generatorDegree (j : Fin 6) : ℕ := if j.val = 5 then 2 else 4

private theorem generator_degrees : ∀ j : Fin 6,
    (gen4Sparse j).all (fun t ↦ decide (totalExp t.1 = generatorDegree j)) = true := by
  decide +kernel

private theorem totalExp_add (a b : E4) :
    totalExp (addExp a b) = totalExp a + totalExp b := by
  dsimp [totalExp, addExp]
  omega

private theorem shiftedSocle_zero (j : Fin 6) (a : E4) : shiftedSocle j a = 0 := by
  by_cases hd : totalExp a + generatorDegree j = 8
  · rcases a with ⟨a, b, c, d⟩
    by_cases hj : j.val = 5
    · have hj' : j = 5 := Fin.ext hj
      subst j
      change a + b + c + d + 2 = 8 at hd
      have ha : a + b + c + d = 6 := by omega
      exact socle_annihilates_quadric ⟨a, by omega⟩ ⟨b, by omega⟩
        ⟨c, by omega⟩ ⟨d, by omega⟩ ha
    · have hj' : j.val < 5 := by omega
      have ha : a + b + c + d = 4 := by
        simp only [totalExp, generatorDegree, ite_eq_right hj] at hd
        omega
      have he : (⟨j.val, hj'⟩ : Fin 5).castSucc = j := Fin.ext rfl
      rw [← he]
      exact socle_annihilates_pfaffians ⟨j.val, hj'⟩ ⟨a, by omega⟩ ⟨b, by omega⟩
        ⟨c, by omega⟩ ⟨d, by omega⟩ ha
  · unfold shiftedSocle
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    have hdeg : ∀ t ∈ gen4Sparse j, totalExp t.1 = generatorDegree j := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using generator_degrees j
    rw [socleDualAt_wrong_degree _ (by rw [totalExp_add, hdeg t ht]; exact hd), mul_zero]

/-- The functional annihilates arbitrary polynomial multiples of each curve equation. -/
theorem socleFunctional_generator_mul (j : Fin 6) (p : S4 k) :
    socleFunctional (p * sparsePoly (gen4Sparse j)) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have he : exp4 (m 0, m 1, m 2, m 3) = m := by
      ext i
      fin_cases i <;> rfl
    rw [← he, socleFunctional_mul]
    change c * shiftedSocle j (m 0, m 1, m 2, m 3) = 0
    rw [shiftedSocle_zero, mul_zero]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

/-- Vanishing on the entire ideal, rather than just on a displayed list of relations. -/
theorem socleFunctional_mem (p : S4 k) (hp : p ∈ seedIdeal4) : socleFunctional p = 0 := by
  change p ∈ Ideal.span (Set.range (fun j : Fin 6 ↦ sparsePoly (gen4Sparse j))) at hp
  obtain ⟨w, hw⟩ := (Ideal.mem_span_range_iff_exists_fun
    (v := fun j : Fin 6 ↦ sparsePoly (gen4Sparse j))).mp hp
  rw [← hw, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact socleFunctional_generator_mul j (w j)

/-- The top monomial is nonzero in the actual Artinian quotient. -/
theorem artinian_socle_ne_zero : artinianMonomial (0, 0, 0, 8) ≠ 0 := by
  intro h
  have he : (Ideal.Quotient.mkₐ k seedIdeal4)
      (monomial (exp4 (0, 0, 0, 8)) 1) =
      Ideal.Quotient.mk seedIdeal4 (monomial (exp4 (0, 0, 0, 8)) 1) := rfl
  change (Ideal.Quotient.mkₐ k seedIdeal4) (monomial (exp4 (0, 0, 0, 8)) 1) = 0 at h
  rw [he] at h
  have hp := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hv := socleFunctional_mem _ hp
  rw [socleFunctional_normalized] at hv
  exact one_ne_zero hv

/-- Identify the certified ideal with the eliminated equations from the imported seed. -/
theorem seedIdeal4_eq : seedIdeal4 = Ideal.span (Set.range seedGenerators4) := by
  have he : seedGenerators4 = fun j ↦ sparsePoly (gen4Sparse j) :=
    funext seedGenerators4_eq
  rw [he]
  rfl

/-- The finite top piece of the actual Artinian quotient. -/
noncomputable def artinianTop8 : Submodule k ArtinianSeed :=
  Submodule.span k (Set.range (fun i : Fin 165 ↦ artinianMonomial (basis8 i)))

theorem artinianTop8_eq_span :
    artinianTop8 = Submodule.span k {artinianMonomial (0, 0, 0, 8)} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change artinianMonomial (basis8 i) ∈
      Submodule.span k {artinianMonomial (0, 0, 0, 8)}
    rw [artinian_degree8_socle i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by rfl))
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨0, rfl⟩

private theorem finrank_span_singleton_aux {K V : Type*}
    {s1 : Semiring K} [d2 : DivisionRing K] (hs : s1 = d2.toSemiring)
    [AddCommGroup V] [m1 : @Module K V s1 _]
    {S : @Submodule K V s1 _ m1} {v : V}
    (hS : S = @Submodule.span K V s1 _ m1 {v}) (hv : v ≠ 0) :
    @Module.finrank K S s1 _ _ = 1 := by
  subst hs
  subst hS
  exact @finrank_span_singleton K V d2 _ m1 v hv

/-- Unconditional dimension one, with the explicit nonzero socle generator. -/
theorem artinianTop8_finrank : Module.finrank k artinianTop8 = 1 :=
  @finrank_span_singleton_aux k ArtinianSeed
    (inferInstance : Semiring k) (@ZMod.instField 109 k_prime).toDivisionRing
    rfl
    _ _ artinianTop8 (artinianMonomial (0, 0, 0, 8))
    artinianTop8_eq_span artinian_socle_ne_zero

private theorem basis8_degree : ∀ i : Fin 165, totalExp (basis8 i) = 8 := by
  decide +kernel

/-- Rank in the displayed reverse lexicographic enumeration of a fixed degree. -/
def monomialRank (a : E4) : ℕ :=
  let r := a.1 + a.2.1 + a.2.2.1
  let t := a.1 + a.2.1
  r * (r + 1) * (r + 2) / 6 + t * (t + 1) / 2 + a.1

private theorem basis8_complete : ∀ (a b c d : Fin 9),
    a.val + b.val + c.val + d.val = 8 →
      ∃ i : Fin 165, basis8 i = (a.val, b.val, c.val, d.val) := by
  have hc : ∀ (a b c d : Fin 9),
      (if a.val + b.val + c.val + d.val = 8 then
        if h : monomialRank (a.val, b.val, c.val, d.val) < 165 then
          decide (basis8 ⟨monomialRank (a.val, b.val, c.val, d.val), h⟩ =
            (a.val, b.val, c.val, d.val))
        else false
      else true) = true := by
    decide +kernel
  intro a b c d h
  have hh := hc a b c d
  rw [ite_eq_left h] at hh
  split at hh
  · exact ⟨_, of_decide_eq_true hh⟩
  · exact False.elim (Bool.false_ne_true hh)

private theorem basis9_complete : ∀ (a b c d : Fin 10),
    a.val + b.val + c.val + d.val = 9 →
      ∃ i : Fin 220, basis9 i = (a.val, b.val, c.val, d.val) := by
  have hc : ∀ (a b c d : Fin 10),
      (if a.val + b.val + c.val + d.val = 9 then
        if h : monomialRank (a.val, b.val, c.val, d.val) < 220 then
          decide (basis9 ⟨monomialRank (a.val, b.val, c.val, d.val), h⟩ =
            (a.val, b.val, c.val, d.val))
        else false
      else true) = true := by
    decide +kernel
  intro a b c d h
  have hh := hc a b c d
  rw [ite_eq_left h] at hh
  split at hh
  · exact ⟨_, of_decide_eq_true hh⟩
  · exact False.elim (Bool.false_ne_true hh)

/-- Homogeneous pieces of the actual Artinian quotient, defined by monomial spans. -/
noncomputable def artinianDegree (d : ℕ) : Submodule k ArtinianSeed :=
  Submodule.span k {q | ∃ a : E4, totalExp a = d ∧ q = artinianMonomial a}

theorem artinianDegree8_eq_top : artinianDegree 8 = artinianTop8 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b, c, d⟩, ha, rfl⟩
    dsimp [totalExp] at ha
    obtain ⟨i, hi⟩ := basis8_complete ⟨a, by omega⟩ ⟨b, by omega⟩
      ⟨c, by omega⟩ ⟨d, by omega⟩ ha
    rw [← hi]
    exact Submodule.subset_span ⟨i, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨basis8 i, basis8_degree i, rfl⟩

/-- Dimension one for the full degree-eight piece, with no additional hypotheses. -/
theorem artinianDegree8_finrank : Module.finrank k (artinianDegree 8) = 1 := by
  rw [artinianDegree8_eq_top]
  exact artinianTop8_finrank

private theorem artinian_monomial_degree9 (a : E4) (ha : totalExp a = 9) :
    artinianMonomial a = 0 := by
  rcases a with ⟨a, b, c, d⟩
  dsimp [totalExp] at ha
  obtain ⟨i, hi⟩ := basis9_complete ⟨a, by omega⟩ ⟨b, by omega⟩
    ⟨c, by omega⟩ ⟨d, by omega⟩ ha
  rw [← hi]
  exact artinian_degree9_zero i

private theorem artinianMonomial_add (a b : E4) :
    artinianMonomial (addExp a b) = artinianMonomial a * artinianMonomial b := by
  unfold artinianMonomial
  rw [← map_mul, monomial_mul_monomial, ← exp4_add, mul_one]

/-- All degrees above eight vanish, rather than just the displayed degree-nine table. -/
theorem artinianMonomial_zero_above (a : E4) (ha : 9 ≤ totalExp a) :
    artinianMonomial a = 0 := by
  suffices hh : ∀ n, 9 ≤ n → ∀ a : E4, totalExp a = n → artinianMonomial a = 0 from
    hh _ ha a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a ha
    by_cases h9 : n = 9
    · exact artinian_monomial_degree9 a (ha.trans h9)
    have hs (e f : E4) (he : a = addExp e f) (hf : totalExp f < n)
        (hf9 : 9 ≤ totalExp f) : artinianMonomial a = 0 := by
      rw [he, artinianMonomial_add, ih _ hf hf9 f rfl, mul_zero]
    rcases a with ⟨a, b, c, d⟩
    cases a with
    | succ a =>
      apply hs (1, 0, 0, 0) (a, b, c, d) (by simp [addExp, Nat.add_comm]) <;>
        dsimp [totalExp] at ha ⊢ <;> omega
    | zero =>
      cases b with
      | succ b =>
        apply hs (0, 1, 0, 0) (0, b, c, d) (by simp [addExp, Nat.add_comm]) <;>
          dsimp [totalExp] at ha ⊢ <;> omega
      | zero =>
        cases c with
        | succ c =>
          apply hs (0, 0, 1, 0) (0, 0, c, d) (by simp [addExp, Nat.add_comm]) <;>
            dsimp [totalExp] at ha ⊢ <;> omega
        | zero =>
          cases d with
          | succ d =>
            apply hs (0, 0, 0, 1) (0, 0, 0, d) (by simp [addExp, Nat.add_comm]) <;>
              dsimp [totalExp] at ha ⊢ <;> omega
          | zero => simp [totalExp] at ha; omega

/-- The entire homogeneous Artinian piece is zero in every degree at least nine. -/
theorem artinianDegree_eq_bot {d : ℕ} (hd : 9 ≤ d) : artinianDegree d = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  rw [artinianMonomial_zero_above a (by omega)]
  exact Submodule.zero_mem _

end ArtinianData

end QcrSeedTrace
