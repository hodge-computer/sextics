import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# A determinant surviving the Jacobian quotient

Section 5 uses the Koszul complex of the five coefficients of the
linearized presentation. Wedging with the four derivative columns
detects a nonboundary modulo a regular sequence. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Koszul

open scoped Pointwise
open RingTheory.Sequence ExteriorAlgebra

noncomputable section
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A cycle giving a nonzero homology class after reduction modulo I. -/
def survives (d : Module.End R M) (I : Ideal R) (z : M) : Prop :=
  d z ∈ (I • ⊤ : Submodule R M) ∧ ∀ b, z - d b ∉ (I • ⊤ : Submodule R M)

/-- One step of the connecting-map calculation. -/
theorem wedge_step (d X : Module.End R M) (I : Ideal R) (t : R)
    (hd : ∀ b, d (d b) = 0) (hX : ∀ b, d (X b) = t • b - X (d b))
    (hreg : IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) t)
    {z : M} (hz : survives d I z) :
    survives d (I ⊔ Ideal.span {t}) (X z) := by
  let N : Submodule R M := I • ⊤
  have hdz : X (d z) ∈ N := Submodule.smul_top_le_comap_smul_top I X hz.1
  unfold survives
  rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul]
  constructor
  · rw [hX, sub_eq_neg_add]
    exact Submodule.add_mem_sup (N.neg_mem hdz) (Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.mem_top))
  intro b hb
  obtain ⟨y, hy, w, hw, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  have eq := congrArg d he
  rw [map_add, map_smul, map_sub, hd, sub_zero, hX] at eq
  have hm : t • (z - d c) ∈ N := by
    have e : t • (z - d c) = d y + X (d z) := by
      rw [smul_sub]
      have heq := eq_sub_iff_add_eq.mp eq
      rw [← heq]
      abel
    rw [e]
    exact N.add_mem (Submodule.smul_top_le_comap_smul_top I d hy) hdz
  have hc : N.mkQ (z - d c) = 0 := by
    apply hreg
    change t • N.mkQ (z - d c) = t • (0 : M ⧸ N)
    rw [← map_smul, smul_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hm
  exact hz.2 c ((Submodule.Quotient.mk_eq_zero N).mp hc)

/-- Ordered multiplication is exterior multiplication in the zero quadratic form. -/
theorem wedge_column (g : Module.Dual R M) (a : M) (I : Ideal R)
    (hreg : IsSMulRegular (ExteriorAlgebra R M ⧸
      (I • ⊤ : Submodule R (ExteriorAlgebra R M))) (g a))
    {z : ExteriorAlgebra R M} (hz : survives (CliffordAlgebra.contractLeft g) I z) :
    survives (CliffordAlgebra.contractLeft g) (I ⊔ Ideal.span {g a}) (ι R a * z) :=
  wedge_step (CliffordAlgebra.contractLeft g) (LinearMap.mulLeft R (ι R a)) I (g a)
    (CliffordAlgebra.contractLeft_contractLeft g) (CliffordAlgebra.contractLeft_ι_mul g a)
    hreg hz

private theorem det_formula {n : ℕ} (A : Fin n → Fin n → R) :
    ιMulti R n A = (Matrix.of A).det • ιMulti R n (Pi.basisFun R (Fin n)) := by
  let b := Pi.basisFun R (Fin n)
  let W := ιMulti R n (M := Fin n → R)
  let L := LinearMap.toSpanSingleton R _ (W b)
  have e : W = L.compAlternatingMap b.det := by
    refine b.ext_alternating fun v h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp h)
    change W (b ∘ σ) = (L.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [L, LinearMap.toSpanSingleton_apply, Module.Basis.det_self]
  change W A = _
  rw [e]
  change (Pi.basisFun R (Fin n)).det A • W b = _
  rw [Pi.basisFun_det_apply]

private theorem iterate_wedge (g : Module.Dual R M) (s : List M)
    (h : IsWeaklyRegular (ExteriorAlgebra R M) (s.reverse.map g)) (z : ExteriorAlgebra R M)
    (hz : survives (CliffordAlgebra.contractLeft g) (⊥ : Ideal R) z) :
    survives (CliffordAlgebra.contractLeft g) (Ideal.ofList (s.map g))
      ((s.map (ι R)).prod * z) := by
  induction s with
  | nil => simpa using hz
  | cons a s ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, List.map_reverse] at h
    have hid : Ideal.ofList (s.map g).reverse = Ideal.ofList (s.map g) := by
      unfold Ideal.ofList
      simp
    rw [hid] at h
    rw [List.map_cons, List.map_cons, List.prod_cons, mul_assoc, Ideal.ofList_cons, sup_comm]
    exact wedge_column g a _ h.2 (ih (by rw [List.map_reverse]; exact h.1))

/-- A regular sequence of four contractions detects any nonboundary relation
via the determinant, taken with derivative vectors as rows. -/
theorem determinant_ne (g : Module.Dual R (Fin 5 → R)) (a b c e z : Fin 5 → R)
    (h : IsWeaklyRegular R [g e, g c, g b, g a])
    (hz : g z = 0)
    (hb : ∀ B : ExteriorAlgebra R (Fin 5 → R),
      CliffordAlgebra.contractLeft g B ≠ ι R z) :
    (Matrix.of ![a, b, c, e, z]).det ∉ Ideal.ofList [g a, g b, g c, g e] := by
  let E := ExteriorAlgebra R (Fin 5 → R)
  let : Module.Free R E := Module.Free.of_basis (Pi.basisFun R (Fin 5)).ExteriorAlgebra
  have hreg : IsWeaklyRegular E [g e, g c, g b, g a] :=
    ((TensorProduct.lid R E).isWeaklyRegular_congr _).mp h.isWeaklyRegular_rTensor
  have hstart : survives (CliffordAlgebra.contractLeft g) (⊥ : Ideal R) (ι R z) := by
    unfold survives
    rw [Submodule.bot_smul]
    constructor
    · change CliffordAlgebra.contractLeft g (CliffordAlgebra.ι _ z) = 0
      rw [CliffordAlgebra.contractLeft_ι, hz, map_zero]
    · exact fun B he => hb B (sub_eq_zero.mp he).symm
  let I := Ideal.ofList [g a, g b, g c, g e]
  let A : Fin 5 → Fin 5 → R := ![a, b, c, e, z]
  have hlast : survives (CliffordAlgebra.contractLeft g) I (ιMulti R 5 A) := by
    have v := iterate_wedge g [a, b, c, e] hreg _ hstart
    simpa only [A, I, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      one_mul, mul_one, mul_assoc, ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Function.comp_apply] using v
  intro he
  apply hlast.2 0
  rw [map_zero, sub_zero, det_formula]
  exact Submodule.smul_mem_smul he Submodule.mem_top

/-- Degree-one boundaries can only be combinations of the pairwise
relations. Extract a skew matrix by contracting twice and projecting
to the scalar term. -/
theorem boundary_matrix {n : ℕ} (g : Module.Dual R (Fin n → R))
    {z : Fin n → R} {B : ExteriorAlgebra R (Fin n → R)}
    (h : CliffordAlgebra.contractLeft g B = ι R z) :
    ∃ C : Matrix (Fin n) (Fin n) R,
      (∀ i, C i i = 0) ∧ (∀ i j, C i j = -C j i) ∧
      ∀ i, z i = ∑ j, g (Pi.basisFun R (Fin n) j) * C i j := by
  let b := Pi.basisFun R (Fin n)
  let p : Fin n → Module.Dual R (Fin n → R) := fun i => LinearMap.proj i
  let D := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R)))
  let ε := algebraMapInv (R := R) (M := Fin n → R)
  have decomp : g = ∑ j, g (b j) • p j := by
    apply b.ext
    intro i
    simp [p, b, LinearMap.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  refine ⟨Matrix.of fun i j => ε (D (p i) (D (p j) B)), ?_, ?_, ?_⟩
  · intro i
    simp only [Matrix.of_apply, D, CliffordAlgebra.contractLeft_contractLeft, map_zero]
  · intro i j
    exact (congrArg ε (CliffordAlgebra.contractLeft_comm (p i) (p j) B)).trans (map_neg ε _)
  · intro i
    have eq : ε (D (p i) (D g B)) = z i := by
      change ε (D (p i) (CliffordAlgebra.contractLeft g B)) = _
      rw [h]
      exact (congrArg ε (CliffordAlgebra.contractLeft_ι (p i) (Q := 0) z)).trans
        (algebraMap_leftInverse _ _)
    rw [← eq]
    conv_lhs => rw [decomp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.of_apply,
      smul_eq_mul, b]

end
end DoubleOctic.Koszul
