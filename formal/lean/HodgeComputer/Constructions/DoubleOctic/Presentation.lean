import HodgeComputer.Constructions.DoubleOctic.Grading
import HodgeComputer.Constructions.DoubleOctic.Bezout
import HodgeComputer.Constructions.DoubleOctic.Koszul

/-!
# The graded moving presentation

Compute the bidegree of the determinant, identify the possible skew
boundaries, and apply Koszul cancellation to the actual spatial partials.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Presentation

open MvPolynomial DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.Homotopy DoubleOctic.Separation
  DoubleOctic.CliffordMatrix DoubleOctic.Koszul RingTheory.Sequence
noncomputable section

def column : Fin 5 → Grade := ![(4, 1), (4, 0), (4, 0), (2, 0), (6, 0)]

def octic : Grade := (8, 0)

def row : Fin 5 → Grade := Fin.lastCases 0 varWt

def pair (i j : Fin 5) : Grade := column i + column j - octic

theorem pair_symm (i j : Fin 5) : pair i j = pair j i := by
  rw [pair, pair, add_comm]

theorem determinant_weight : (∑ i, column i) - (∑ i, row i) = ((16, 1) : Grade) := by
  have hr : row = ![(1,0), (1,0), (1,1), (1,1), (0,0)] := by
    funext i
    cases i using Fin.lastCases
    · rw [row, Fin.lastCases_last]; rfl
    · rename_i i
      rw [row, Fin.lastCases_castSucc]
      fin_cases i <;> simp [varWt, wt]
  rw [hr]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty]
  decide

variable {K L : Type*} [Field K] [Field L]

/-- Degrees and signs of a,b,c,h,k. -/
def Shape (Y : Fin 5 → Poly K) := ∀ i, Pure (column i) (Y i)

theorem pure_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (Poly K))
    (v w : n → Grade) (h : ∀ i j, Pure (v i - w j) (A i j)) :
    Pure ((∑ i, v i) - ∑ i, w i) A.det := by
  rw [Matrix.det_apply]
  apply pure_sum
  intro σ _
  have hp := pure_prod Finset.univ (fun i => A (σ i) i) (fun i => v (σ i) - w i)
    (fun i => h (σ i) i)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ v] at hp
  exact hp.smul _

theorem Shape.determinant {Y : Fin 5 → Poly K} (h : Shape Y)
    (d : Derivation ℤ K K) : Pure (16, 1) (jac (five d) Y).det := by
  rw [← determinant_weight]
  apply pure_det
  intro i j
  change Pure (column i - row j) (five d j (Y i))
  cases j using Fin.lastCases
  · rw [five_last, row, Fin.lastCases_last, sub_zero]
    exact (h i).vertical d
  · rw [five_spatial, row, Fin.lastCases_castSucc]
    exact (h i).partialD _

theorem Shape.grad_weight {Y : Fin 5 → Poly K} (h : Shape Y) (i : Fin 5) :
    Pure (octic - column i) (grad Y i) := by
  fin_cases i
  · change Pure (octic - column 0) (grad Y 0)
    rw [show octic - column 0 = column 0 by decide]
    change Pure (column 0) (-2 * Y 0)
    have h₀ : Pure (column 0) (Y 0) := h 0
    rw [neg_mul, two_mul]
    exact (h₀.add h₀).neg
  · change Pure (octic - column 1) (grad Y 1)
    rw [show octic - column 1 = column 2 by decide]; exact h 2
  · change Pure (octic - column 2) (grad Y 2)
    rw [show octic - column 2 = column 1 by decide]; exact h 1
  · change Pure (octic - column 3) (grad Y 3)
    rw [show octic - column 3 = column 4 by decide]; exact h 4
  · change Pure (octic - column 4) (grad Y 4)
    rw [show octic - column 4 = column 3 by decide]; exact h 3

def linearization (Y : Fin 5 → Poly K) : Module.Dual (Poly K) (Fin 5 → Poly K) where
  toFun z := grad Y ⬝ᵥ z
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c z := by rw [RingHom.id_apply, dotProduct_smul]

theorem linearization_basis (Y : Fin 5 → Poly K) (j : Fin 5) :
    linearization Y (Pi.basisFun (Poly K) (Fin 5) j) = grad Y j := by
  rw [Pi.basisFun_apply]
  exact dotProduct_single_one (grad Y) j

theorem linearization_deriv (Y : Fin 5 → Poly K) (d : Derivation ℤ (Poly K) (Poly K)) :
    linearization Y (fun i => d (Y i)) = d (quad Y) := chain d Y

/-- A homogeneous skew boundary has coefficients in only a small
number of specified bidegrees. -/
def Boundary (Y z : Fin 5 → Poly K) :=
  ∃ C : Matrix (Fin 5) (Fin 5) (Poly K),
    (∀ i, C i i = 0) ∧ (∀ i j, C i j = -C j i) ∧ (∀ i j, Pure (pair i j) (C i j)) ∧
      ∀ i, z i = ∑ j, grad Y j * C i j

theorem graded_boundary {Y z : Fin 5 → Poly K} (hY : Shape Y) (hz : Shape z)
    {B : ExteriorAlgebra (Poly K) (Fin 5 → Poly K)}
    (h : CliffordAlgebra.contractLeft (linearization Y) B = ExteriorAlgebra.ι (Poly K) z) :
    Boundary Y z := by
  obtain ⟨A, hd, hs, he⟩ := boundary_matrix (linearization Y) h
  refine ⟨Matrix.of (fun i j => cut (pair i j) (A i j)), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Matrix.of_apply, hd, map_zero]
  · intro i j
    rw [Matrix.of_apply, Matrix.of_apply, pair_symm, hs, map_neg]
  · exact fun _ _ => pure_cut _ _
  · intro i
    have hi := congrArg (cut (column i) (K := K)) (he i)
    rw [(hz i).cut_eq, map_sum] at hi
    refine hi.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [linearization_basis, (hY.grad_weight j).cut_mul, Matrix.of_apply,
      show column i - (octic - column j) = pair i j by unfold pair; abel]

theorem gradient_list (f : Poly K) :
    gradient f = Ideal.ofList [partialD K 0 f, partialD K 1 f, partialD K 2 f, partialD K 3 f] := by
  have hr : Set.range (fun i => partialD K i f) =
      {p | p ∈ [partialD K 0 f, partialD K 1 f, partialD K 2 f, partialD K 3 f]} := by
    ext p
    simp [Set.mem_range, Fin.exists_fin_succ, eq_comm]
  exact congrArg Ideal.span hr

theorem gradient_map [Algebra K L] (f : Poly K) :
    gradient (MvPolynomial.map (algebraMap K L) f) =
      Ideal.map (MvPolynomial.map (algebraMap K L)) (gradient f) := by
  rw [gradient, gradient, Ideal.map_span, ← Set.range_comp]
  congr 2
  exact funext fun _ => MvPolynomial.pderiv_map

/-- The order is reversed to match successive left exterior products. -/
def RegularGradient (f : Poly K) : Prop :=
  IsWeaklyRegular (Poly K)
    [partialD K 3 f, partialD K 2 f, partialD K 1 f, partialD K 0 f]

theorem survives {Y : Fin 5 → Poly K} (hY : Shape Y)
    (d : Derivation ℤ K K) (hk : vertical d (quad Y) = 0)
    (hreg : RegularGradient (quad Y)) (hb : ¬Boundary Y (fun i => vertical d (Y i))) :
    (jac (five d) Y).det ∉ gradient (quad Y) := by
  let A := fun (j : Fin 4) (i : Fin 5) => partialD K j (Y i)
  let z := fun i => vertical d (Y i)
  have hz : Shape z := fun i => (hY i).vertical d
  have he (j : Fin 4) : linearization Y (A j) = partialD K j (quad Y) :=
    linearization_deriv Y _
  have hr : IsWeaklyRegular (Poly K)
      [linearization Y (A 3), linearization Y (A 2), linearization Y (A 1), linearization Y (A 0)] :=
    by rw [he, he, he, he]; exact hreg
  have hh : linearization Y z = 0 := (linearization_deriv Y _).trans hk
  have hn := determinant_ne (linearization Y) (A 0) (A 1) (A 2) (A 3) z hr hh
    (fun _ h => hb (graded_boundary hY hz h))
  have hmat : (jac (five d) Y).transpose = Matrix.of ![A 0, A 1, A 2, A 3, z] := by
    ext i j
    fin_cases i <;> rfl
  rw [he, he, he, he] at hn
  rw [← Matrix.det_transpose, hmat, gradient_list]
  exact hn

section Seed
universe u
variable {K L : Type u} [Field K] [Field L] [CharZero K] [CharZero L]
  [Algebra K L] [Algebra.EssFiniteType K L] {F : Type*} [Field F]
  [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

open DoubleOctic.SeedRelation DoubleOctic.Parameters

/-- The polynomial hypotheses needed of a presentation with one moving
parameter. No determinant, residue, or rational primitive is assumed. -/
structure Moving (K L : Type u) [Field K] [Field L] [Algebra K L] (f : Poly K) where
  Y : Fin 5 → Poly L
  d : Derivation K L L
  degree : Shape Y
  equation : quad Y = MvPolynomial.map (algebraMap K L) f
  nonzero : Y 3 ≠ 0
  coprime : IsRelPrime (Y 1) (Y 3)
  motion : ¬Boundary Y (fun i => vertical (d.restrictScalars ℤ) (Y i))

/-- The seed relation of Section 5. Its numerator is odd of degree 16
and survives modulo the Jacobian ideal. -/
theorem seed (hL : Algebra.trdeg K L ≤ 1) (f : Poly K)
    (hI : (gradient f).radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom)
    (hreg : RegularGradient (MvPolynomial.map (algebraMap K L) f)) (m : Moving K L f) :
    ∃ (G : Poly K) (w : Fin 4 → F), Pure (16, 1) G ∧ G ∉ gradient f ∧
      let H := algebraMap (Poly K) F f
      (∑ j, dx K F j (w j)) - (∑ j, dx K F j H * w j) / (2 * H) =
        algebraMap (Poly K) F G / H ^ 2 := by
  have hv : vertical (m.d.restrictScalars ℤ) (quad m.Y) = 0 := by
    rw [m.equation]
    exact vertical_map_zero _ (fun x => m.d.map_algebraMap x) f
  rw [← m.equation] at hreg
  have h := survives m.degree _ hv hreg m.motion
  rw [m.equation, gradient_map] at h
  obtain ⟨ℓ, w, hg, he⟩ := relation (F := F) hL m.d f hI m.Y m.equation
    (DoubleOctic.Bezout.bezout hL m.nonzero m.coprime) h
  exact ⟨_, w, (m.degree.determinant (m.d.restrictScalars ℤ)).project ℓ, hg, he⟩

end Seed
end
end DoubleOctic.Presentation
