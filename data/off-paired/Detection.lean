import HodgeComputer.Constructions.DoubleOctic.Koszul

/-!
# Detecting a motion by its determinant

The four contractions need only generate an ideal containing a regular
sequence of length four. Change the rows to realize that sequence, and
apply the adjugate to control the determinant. A zero fifth column gives
the corresponding statement on relations among four generators.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired

open RingTheory.Sequence DoubleOctic.Koszul ExteriorAlgebra

variable {R : Type*} [CommRing R]

def DepthFour (f : Fin 4 → R) : Prop :=
  ∃ y : Fin 4 → R, (∀ i, y i ∈ Ideal.span (Set.range f)) ∧
    IsWeaklyRegular R [y 3, y 2, y 1, y 0]

namespace Detection

abbrev Mat (R : Type*) := Matrix (Fin 5) (Fin 5) R

theorem row (g : Module.Dual R (Fin 5 → R)) (D A : Mat R) (i : Fin 5) :
    g ((D*A) i) = ∑ j, D i j * g (A j) := by
  have h : (D*A) i = ∑ j, D i j • A j := by
    ext k
    simp [Matrix.mul_apply,Finset.sum_apply]
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun j _ => g.map_smul _ _

theorem adjugate (g : Module.Dual R (Fin 5 → R)) (D A : Mat R) (I : Ideal R)
    (h : ∀ i, g ((D*A) i) ∈ I) (k : Fin 5) : D.det * g (A k) ∈ I := by
  have hm : g ((D.adjugate * (D*A)) k) ∈ I := by
    rw [row]
    exact Ideal.sum_mem I fun i _ => I.mul_mem_left _ (h i)
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,Matrix.one_mul] at hm
  have he : (D.det • A) k = D.det • A k := rfl
  rwa [he,map_smul,smul_eq_mul] at hm

variable {f : Fin 4 → R}

/-- A nonboundary last row gives a nonzero determinant modulo the first
four contractions. -/
theorem detect (g : Module.Dual R (Fin 5 → R)) (A : Mat R)
    (hf : DepthFour f) (ha : ∀ i : Fin 4, g (A i.castSucc) = f i)
    (hz : g (A (Fin.last 4)) = 0)
    (hb : ∀ B : ExteriorAlgebra R (Fin 5 → R),
      CliffordAlgebra.contractLeft g B ≠ ι R (A (Fin.last 4))) :
    A.det ∉ Ideal.span (Set.range f) := by
  obtain ⟨y,hy,hr⟩ := hf
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hy i)
  let D : Mat R := Matrix.of (Fin.lastCases (Pi.single (Fin.last 4) 1)
    (fun i => Fin.lastCases 0 (c i)))
  let B := D*A
  have h1 (i : Fin 4) : g (B i.castSucc) = y i := by
    rw [show B = D*A by rfl, row, Fin.sum_univ_castSucc]
    simp only [D,Matrix.of_apply,Fin.lastCases_castSucc,Fin.lastCases_last,ha,zero_mul,add_zero]
    exact hc i
  have h4 : B (Fin.last 4) = A (Fin.last 4) := by
    ext k
    simp only [B,D,Matrix.mul_apply,Matrix.of_apply,Fin.lastCases_last]
    simp [Pi.single_apply]
  let I := Ideal.ofList [y 0,y 1,y 2,y 3]
  have hj (i : Fin 5) : g (B i) ∈ I := by
    cases i using Fin.lastCases with
    | last => rw [h4,hz]; exact I.zero_mem
    | cast i =>
      rw [h1]
      apply Ideal.subset_span
      fin_cases i <;> simp
  have e₀ : g (B 0) = y 0 := h1 0
  have e₁ : g (B 1) = y 1 := h1 1
  have e₂ : g (B 2) = y 2 := h1 2
  have e₃ : g (B 3) = y 3 := h1 3
  have hp : IsWeaklyRegular R [g (B 3),g (B 2),g (B 1),g (B 0)] := by
    rw [e₃,e₂,e₁,e₀]
    exact hr
  have hn := determinant_ne g (B 0) (B 1) (B 2) (B 3) (B (Fin.last 4)) hp
    (by rw [h4,hz]) (by rw [h4]; exact hb)
  have he : Matrix.of ![B 0,B 1,B 2,B 3,B (Fin.last 4)] = B := by
    ext i j
    fin_cases i <;> rfl
  rw [he,e₀,e₁,e₂,e₃] at hn
  intro hd
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
  apply hn
  change (D*A).det ∈ I
  rw [Matrix.det_mul,← hu, Finset.mul_sum]
  refine I.sum_mem fun i _ => ?_
  rw [mul_left_comm, ← ha]
  exact I.mul_mem_left _ (adjugate g D A I hj i.castSucc)

/-- A first syzygy among the four elements is a sum of Koszul relations. -/
theorem skew (hf : DepthFour f) {z : Fin 4 → R}
    (hz : ∑ j, f j * z j = 0) :
    ∃ C : Matrix (Fin 4) (Fin 4) R, (∀ i, C i i = 0) ∧ (∀ i j, C i j = -C j i) ∧
      ∀ i, z i = ∑ j, f j * C i j := by
  let v : Fin 5 → R := Fin.lastCases 0 f
  let g : Module.Dual R (Fin 5 → R) := {
    toFun := fun x => v ⬝ᵥ x
    map_add' := dotProduct_add _
    map_smul' := fun c x => dotProduct_smul c v x }
  let A : Mat R := Matrix.of (Fin.lastCases (Fin.lastCases 0 z)
    (fun i : Fin 4 => Pi.single i.castSucc 1))
  have h (j : Fin 5) : g (Pi.basisFun R (Fin 5) j) = v j := by
    rw [Pi.basisFun_apply]
    exact dotProduct_single_one v j
  have ha (i : Fin 4) : g (A i.castSucc) = f i := by
    rw [show A i.castSucc = Pi.basisFun R (Fin 5) i.castSucc by
      ext j; simp only [A,Matrix.of_apply,Fin.lastCases_castSucc,Pi.basisFun_apply], h]
    simp [v]
  have hz' : g (A (Fin.last 4)) = 0 := by
    change v ⬝ᵥ A (Fin.last 4) = 0
    rw [dotProduct,Fin.sum_univ_castSucc]
    simp only [A,v,Matrix.of_apply,Fin.lastCases_last,Fin.lastCases_castSucc,hz,zero_mul,zero_add]
  have hd : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last 4)
    intro i
    cases i using Fin.lastCases with
    | last => simp only [A,Matrix.of_apply,Fin.lastCases_last]
    | cast i =>
      simp only [A,Matrix.of_apply,Fin.lastCases_castSucc]
      exact Pi.single_eq_of_ne (show Fin.last 4 ≠ i.castSucc by fin_cases i <;> decide) _
  have hb : ∃ B : ExteriorAlgebra R (Fin 5 → R),
      CliffordAlgebra.contractLeft g B = ι R (A (Fin.last 4)) := by
    by_contra! hn
    exact detect g A hf ha hz' hn (by rw [hd]; exact Ideal.zero_mem _)
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hd₀,hs,he⟩ := boundary_matrix g hB
  refine ⟨C.submatrix Fin.castSucc Fin.castSucc,fun i => hd₀ i.castSucc,
    fun i j => hs i.castSucc j.castSucc, fun i => ?_⟩
  have e := he i.castSucc
  rw [Fin.sum_univ_castSucc] at e
  simpa only [A,v,h,Matrix.of_apply,Fin.lastCases_last,Fin.lastCases_castSucc,
    zero_mul,add_zero,Matrix.submatrix_apply] using e

end Detection
end OffPaired
