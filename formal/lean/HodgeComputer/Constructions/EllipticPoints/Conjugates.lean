import HodgeComputer.Constructions.EllipticPoints.Pencil
import HodgeComputer.Constructions.EllipticPoints.MarkingTrace
import HodgeComputer.Constructions.EllipticPoints.FiniteData
import Mathlib.FieldTheory.Normal.Basic

/-!
# Passing from a single marking to all four conjugates

The roots of the irreducible quartic are conjugate in an algebraic
closure. The same automorphisms transport the marking, the coefficient
of the form, and its moving-point decomposition.
-/

noncomputable section
namespace EllipticPoints
open Polynomial MarkingTrace

variable {k K : Type} [Field k] [Field K]

/-- Transport all four choices in a marking along a field homomorphism. -/
theorem MarkingTrace.Marking.mapHom {A B C D r α s g : k} (h : Marking A B C D r α s g)
    (φ : k →+* K) :
    Marking (φ A) (φ B) (φ C) (φ D) (φ r) (φ α) (φ s) (φ g) := by
  refine ⟨(map_ne_zero φ).mpr h.top, ?_, ?_, ?_, (map_ne_zero φ).mpr h.unit, ?_⟩
  · simpa only [Q, map_add, map_mul, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg φ h.root
  · simpa only [map_pow] using congrArg φ h.cube
  · simpa only [P, map_pow, map_mul, map_add] using congrArg φ h.sq
  · simpa only [P', map_pow, map_mul, map_add, map_ofNat, map_div₀] using congrArg φ h.slope

variable [Algebra k K]

/-- Conjugating a marking leaves the coefficients of the original pencil fixed. -/
theorem MarkingTrace.Marking.conjugate {A B C D : k} {r α s g : K}
    (h : Marking (algebraMap k K A) (algebraMap k K B)
      (algebraMap k K C) (algebraMap k K D) r α s g)
    (σ : K ≃ₐ[k] K) :
    Marking (algebraMap k K A) (algebraMap k K B)
      (algebraMap k K C) (algebraMap k K D) (σ r) (σ α) (σ s) (σ g) := by
  have hσ := h.mapHom σ.toAlgHom.toRingHom
  change Marking (σ (algebraMap k K A)) (σ (algebraMap k K B))
    (σ (algebraMap k K C)) (σ (algebraMap k K D)) (σ r) (σ α) (σ s) (σ g) at hσ
  simpa only [AlgEquiv.commutes] using hσ

variable [CharZero k] [IsAlgClosure k K]

/-- Four automorphisms taking a prescribed quartic root to distinct values. -/
theorem quartic_conjugates (p : Cubic k) (ha : p.a ≠ 0)
    (hi : Irreducible (Pencil.Q p)) (r : K) (hr : aeval r (Pencil.Q p) = 0) :
    ∃ σ : Fin 4 → (K ≃ₐ[k] K), Function.Injective (fun i => σ i r) := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have hcard : Fintype.card ((Pencil.Q p).rootSet K) = 4 :=
    (card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits _)).trans
      (Pencil.degree_Q ha)
  let e : Fin 4 ≃ (Pencil.Q p).rootSet K := (Fintype.equivFinOfCardEq hcard).symm
  have h (i : Fin 4) : ∃ σ : K ≃ₐ[k] K, σ r = (e i : K) := by
    apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic r)
    rw [← minpoly.eq_of_irreducible hi hr, map_mul,
      aeval_eq_zero_of_mem_rootSet (e i).property, zero_mul]
  choose σ hσ using h
  refine ⟨σ, fun i j hij => e.injective (Subtype.ext ?_)⟩
  exact (hσ i).symm.trans (hij.trans (hσ j))

variable [CharZero K] {I : Type} [Fintype I]

/-- Galois conjugation commutes with extensions of the parameter derivatives. -/
theorem conjugate_derivation (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (hd : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (σ : K ≃ₐ[k] K) (x : K) : D (σ x) = σ (D x) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let : DifferentialAlgebra k K := ⟨hd⟩
  exact (Differential.algEquiv_deriv' σ x).symm

/-- A single moving-point decomposition supplies its conjugates. -/
theorem Moving.conjugate {d : I → Derivation ℚ k k} {D : I → Derivation ℚ K K} {f : K}
    (h : Moving D f) (hd : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (σ : K ≃ₐ[k] K) : Moving D (σ f) :=
  h.map σ.toAlgHom.toRingHom D (fun i => conjugate_derivation (d i) (D i) (hd i) σ)

/-- The numerator is affine over the base. Thus its coefficients are
fixed under the same automorphisms as the pencil. -/
theorem Moving.conjugate_marking {d : I → Derivation ℚ k k} {D : I → Derivation ℚ K K}
    {u v : k} {r α s : K}
    (h : Moving D ((algebraMap k K u + algebraMap k K v * r) / (α * s)))
    (hd : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (σ : K ≃ₐ[k] K) :
    Moving D ((algebraMap k K u + algebraMap k K v * σ r) / (σ α * σ s)) := by
  simpa only [map_div₀, map_add, map_mul, AlgEquiv.commutes] using h.conjugate hd σ

end EllipticPoints
