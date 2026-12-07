import Proposal.SeedChartRelationsAndRankTransfer

/-! Specialization of a class in the top cohomology of a two-term finite free
complex over the marked time base.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedCokernel

open Matrix Module
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Adjoin the section as one more column of the last differential. -/
private def augmented {R : Type*} (d : Matrix m n R) (x : m → R) : Matrix m (Option n) R :=
  fun i j => j.elim (x i) (d i)

omit [Fintype m] [Fintype n] in
private theorem map_augmented {R S : Type*} [CommRing R] [CommRing S]
    (d : Matrix m n R) (x : m → R) (f : R →+* S) :
    (augmented d x).map f = augmented (d.map f) (f ∘ x) := by
  ext i j
  cases j <;> rfl

omit [Fintype m] in
private theorem augmented_range {F : Type*} [Field F] (d : Matrix m n F) (x : m → F) :
    LinearMap.range (augmented d x).mulVecLin =
      Submodule.span F (insert x (Set.range d.col)) := by
  rw [Matrix.range_mulVecLin]
  congr 1
  ext a
  constructor
  · rintro ⟨(_|j), rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩

private theorem rank_augmented_le_iff {F : Type*} [Field F] (d : Matrix m n F) (x : m → F) :
    (augmented d x).rank ≤ d.rank ↔ x ∈ LinearMap.range d.mulVecLin := by
  change finrank F (LinearMap.range (augmented d x).mulVecLin) ≤ finrank F (LinearMap.range d.mulVecLin) ↔ _
  rw [augmented_range, Matrix.range_mulVecLin]
  have h := Submodule.span_mono (R := F) (Set.subset_insert x (Set.range d.col))
  constructor
  · intro hd
    rw [Submodule.eq_of_le_of_finrank_le h hd]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hx
    exact Submodule.finrank_mono (Submodule.span_le.mpr
      (Set.insert_subset hx Submodule.subset_span))

private theorem rank_dim {F : Type*} [Field F] (a : Matrix m n F) :
      finrank F ((m → F) ⧸ LinearMap.range a.mulVecLin) + a.rank = Fintype.card m := by
    simpa only [Matrix.rank, Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] using Submodule.finrank_quotient_add_finrank (LinearMap.range a.mulVecLin)

/-- On an integral time chart, if the marked and generic fibers of the two-term
presentation have the same cokernel dimension, a section with nonzero marked
class still has nonzero class in the generic fiber. -/
theorem generic_class_ne_zero
    {R k K : Type*} [CommRing R] [Field k] [Field K]
    (atMark : R →+* k) (surj : Function.Surjective atMark)
    (atGeneric : R →+* K) (inj : Function.Injective atGeneric)
    (d : Matrix m n R) (x : m → R)
    (hdim : finrank k ((m → k) ⧸ LinearMap.range (d.map atMark).mulVecLin) =
      finrank K ((m → K) ⧸ LinearMap.range (d.map atGeneric).mulVecLin))
    (hx : (LinearMap.range (d.map atMark).mulVecLin).mkQ (atMark ∘ x) ≠ 0) :
    (LinearMap.range (d.map atGeneric).mulVecLin).mkQ (atGeneric ∘ x) ≠ 0 := by
  classical
  have rm := rank_dim (d.map atMark)
  have rg := rank_dim (d.map atGeneric)
  have hr : (d.map atMark).rank = (d.map atGeneric).rank := by omega
  intro zero
  have hg := (rank_augmented_le_iff (d.map atGeneric) (atGeneric ∘ x)).mpr
    ((Submodule.Quotient.mk_eq_zero _).mp zero)
  have hrise := CycleQ2ArithmeticRankTransfer.rank_reduction_le_faithful atMark surj atGeneric inj
    (augmented d x)
  rw [map_augmented d x atMark, map_augmented d x atGeneric] at hrise
  exact hx ((Submodule.Quotient.mk_eq_zero _).mpr
    ((rank_augmented_le_iff _ _).mp ((hrise.trans hg).trans hr.ge)))

/-- A rational marked point supplies the surjective evaluation, and the generic
evaluation is the actual fraction-field inclusion of the integral chart. -/
theorem marked_point_class_survives {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] (b : B →ₐ[k] k) (d : Matrix m n B) (x : m → B)
    (hdim : finrank k ((m → k) ⧸ LinearMap.range (d.map b).mulVecLin) =
      finrank (FractionRing B) ((m → FractionRing B) ⧸
        LinearMap.range (d.map (algebraMap B (FractionRing B))).mulVecLin))
    (hx : (LinearMap.range (d.map b).mulVecLin).mkQ (b ∘ x) ≠ 0) :
    (LinearMap.range (d.map (algebraMap B (FractionRing B))).mulVecLin).mkQ
      (algebraMap B (FractionRing B) ∘ x) ≠ 0 :=
  generic_class_ne_zero b.toRingHom (fun c => ⟨algebraMap k B c, b.commutes c⟩)
    (algebraMap B (FractionRing B)) (IsFractionRing.injective B (FractionRing B)) d x hdim hx

end CycleQ2MarkedCokernel
#print axioms CycleQ2MarkedCokernel.generic_class_ne_zero

#print axioms CycleQ2MarkedCokernel.marked_point_class_survives
