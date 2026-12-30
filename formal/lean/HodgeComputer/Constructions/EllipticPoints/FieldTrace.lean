import HodgeComputer.Constructions.EllipticPoints.MarkingTrace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Field traces in the marking correspondence

This module converts the two sums over roots into field traces of the
coefficients of (13) using the degrees from §§3–4 as hypotheses.
-/

noncomputable section

namespace EllipticPoints.MarkingTrace

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [CharZero K] [FiniteDimensional K L] in
/-- Embeddings give distinct conjugates of a power basis generator. -/
private theorem distinct {n : ℕ} (pb : PowerBasis K L)
    (e : Fin n ≃ (L →ₐ[K] AlgebraicClosure K)) :
    Function.Injective (fun i => e i pb.gen) := by
  exact fun _ _ h => e.injective (pb.algHom_ext h)

/-- Ordinary trace of the coefficient of Ψ relative to ω ∧ ν, assuming the
fibre root z generates a cubic extension of the elliptic function field. -/
theorem forward_field_trace (pb : PowerBasis K L) (hdeg : pb.dim = 3)
    (r α s g x y u v : K) (hs : s ≠ 0)
    (hp : fibre (algebraMap K L α) (algebraMap K L s) (algebraMap K L g)
      (algebraMap K L x) (algebraMap K L y) pb.gen = 0) :
    let i := algebraMap K L
    let t := source (i r) (i α) (i x) pb.gen
    Algebra.trace K L ((i u + i v * t) / jac (i r) (i α) (i s) (i g) t) =
      -6 * (u + v*r) / (α*s) := by
  let j := algebraMap K (AlgebraicClosure K)
  let e : Fin 3 ≃ (L →ₐ[K] AlgebraicClosure K) :=
    (Fintype.equivFinOfCardEq (by rw [AlgHom.card, pb.finrank, hdeg])).symm
  have root (n : Fin 3) : fibre (j α) (j s) (j g) (j x) (j y) (e n pb.gen) = 0 := by
    simpa [fibre, j] using congrArg (e n) hp
  have hinj := distinct pb e
  dsimp only
  apply j.injective
  rw [trace_eq_sum_embeddings, ← e.sum_comp, Fin.sum_univ_three]
  simpa only [map_div₀, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat,
    AlgHom.commutes, source, jac, j] using
    forward_trace (j r) (j α) (j s) (j g) (j x) (j y) _ _ _ (j u) (j v)
      (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
      (hinj.ne (by decide : (1 : Fin 3) ≠ 2)) ((map_ne_zero j).mpr hs) (root 0) (root 1) (root 2)

/-- The trace over the quartic subfield is exactly the negative of
the original coefficient. -/
theorem quartic_field_trace (pb : PowerBasis K L) (hdeg : pb.dim = 4)
    (A B C D u v t : K) (hA : A ≠ 0)
    (hp : Q (algebraMap K L A) (algebraMap K L B) (algebraMap K L C)
      (algebraMap K L D) pb.gen = 0) :
    let i := algebraMap K L
    Algebra.trace K L (pull (i A) (i B) (i C) (i D) (i u) (i v) (i t) pb.gen) =
      -(u + v*t) := by
  let j := algebraMap K (AlgebraicClosure K)
  let e : Fin 4 ≃ (L →ₐ[K] AlgebraicClosure K) :=
    (Fintype.equivFinOfCardEq (by rw [AlgHom.card, pb.finrank, hdeg])).symm
  have root (n : Fin 4) : Q (j A) (j B) (j C) (j D) (e n pb.gen) = 0 := by
    simpa [Q, map_ofNat, j] using congrArg (e n) hp
  have hinj := distinct pb e
  dsimp only
  apply j.injective
  rw [trace_eq_sum_embeddings, ← e.sum_comp, Fin.sum_univ_four]
  simpa only [map_div₀, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat,
    AlgHom.commutes, pull, P, P', j] using
    quartic_sum (j A) (j B) (j C) (j D) (j u) (j v) (j t) _ _ _ _ ((map_ne_zero j).mpr hA)
      (root 0) (root 1) (root 2) (root 3)
      (hinj.ne (by decide : (0 : Fin 4) ≠ 1)) (hinj.ne (by decide : (0 : Fin 4) ≠ 2))
      (hinj.ne (by decide : (0 : Fin 4) ≠ 3)) (hinj.ne (by decide : (1 : Fin 4) ≠ 2))
      (hinj.ne (by decide : (1 : Fin 4) ≠ 3)) (hinj.ne (by decide : (2 : Fin 4) ≠ 3))

variable {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    [FiniteDimensional L F]

/-- The normalized trace of the pullback coefficient over an arbitrary
finite extension of the quartic field containing α and s. -/
theorem reverse_field_trace (pb : PowerBasis K L) (hdeg : pb.dim = 4)
    (A B C D u v t : K) (α s g : F)
    (h : Marking (algebraMap K F A) (algebraMap K F B) (algebraMap K F C)
      (algebraMap K F D) (algebraMap L F pb.gen) α s g) :
    let i := algebraMap K F
    let r := algebraMap L F pb.gen
    Algebra.trace K F (jac r α s g (i t) * ((i u + i v*r)/(α*s))) / Module.finrank K F =
      -(u+v*t) / 4 := by
  let j := algebraMap K L
  let k := algebraMap L F
  have hA : A ≠ 0 := (map_ne_zero (algebraMap K F)).mp h.top
  have hp : Q (j A) (j B) (j C) (j D) pb.gen = 0 := by
    apply k.injective
    simpa [Q, map_ofNat, j, k, IsScalarTower.algebraMap_apply K L F] using h.root
  have ht : jac (k pb.gen) α s g (algebraMap K F t) *
      ((algebraMap K F u + algebraMap K F v * k pb.gen)/(α*s)) =
        k (pull (j A) (j B) (j C) (j D) (j u) (j v) (j t) pb.gen) := by
    simpa [pull, P, P', map_ofNat, j, k, IsScalarTower.algebraMap_apply K L F] using
      h.pullback (algebraMap K F u) (algebraMap K F v) (algebraMap K F t)
  dsimp only
  rw [ht, ← Algebra.trace_trace (S := L), Algebra.trace_algebraMap, map_nsmul,
    quartic_field_trace pb hdeg A B C D u v t hA hp, ← Module.finrank_mul_finrank K L F,
    pb.finrank, hdeg, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hdim : (Module.finrank L F : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  field_simp

end EllipticPoints.MarkingTrace
