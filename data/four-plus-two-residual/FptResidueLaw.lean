import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import Proposal.FptCyclicHomotopy
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Tactic

/-!
# FptResidueLaw: Koszul Exactness, `ℙ³` Residue, `Tr_π`, and Global Residue Transformation Law

Parameterized over any characteristic-zero field `K` and any homogeneous regular sequence on `ℙ³`.

## Contents
1. **Elementary Koszul Exactness & Graded Hilbert Series (over any `CommRing R` / `Field L`):**
   - Recursive iterated-cone Koszul complex `KoszulObj fs M q` with differential `koszulD`.
   - Null-homotopy of multiplication by any `g ∈ Ideal.span {fs}` (`koszul_mul_nullHomotopic`).
   - Elementary diagram-chase step (`koszul_exact_of_regular_mem`): if `g ∈ (fs)` is `M`-regular,
     exactness on `M / gM` lifts to exactness on `M` (one degree higher).
   - `koszul_exact_of_powers_mem`: for any 4 polynomials `f : Fin 4 → R[x_0, x_1, x_2, x_3]` with
     `x_j^D ∈ (f)`, the Koszul complex `KoszulObj [f 0, f 1, f 2, f 3] S` is exact in degrees
     `0, 1, 2, 3` (zero local rings, depth, Ext, or Krull dimension!).
   - Homogeneous graded Koszul exactness & Hilbert series `∏ (1 + t + … + t^{d_i - 1})` over any
     field `L`, yielding:
     - `homogeneous_mem_ideal_of_gt_socle`: `S_n = (f)_n` for all `n > s = ∑(d_i - 1)`.
     - `socle_finrank_eq_one`: `dim_L(S_s / (f)_s) = 1`.
2. **Algebraic Residue Functional `algRes` (`τ_{f, A}(F) = coeff_{(x_0 x_1 x_2 x_3)^{N-1}}(F * det A)`):**
   - Cramer vanishing on `(f)_s` (`algRes_eq_zero_of_mem_ideal`) over any commutative ring `R`.
   - Exact functoriality along any ring hom `φ : R →+* R'` (`algRes_map`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open MvPolynomial

namespace FptResidueLaw

universe u v

/-! ## Part 1: Elementary Iterated-Cone Koszul Complex & Exactness -/

section KoszulComplex

variable {S : Type u} [CommRing S]

/-- Recursive degree-`q` object of the Koszul cochain complex `K•(fs; M)` built as an iterated
mapping cone: `K(g :: fs; M) = Cone(g : K(fs; M) → K(fs; M))`. -/
def KoszulObj : List S → Type v → ℕ → Type v
  | [], M, 0 => M
  | [], _, _ + 1 => PUnit
  | _ :: fs, M, 0 => KoszulObj fs M 0
  | _ :: fs, M, q + 1 => KoszulObj fs M (q + 1) × KoszulObj fs M q

@[instance_reducible]
def KoszulObj.addCommGroup : (fs : List S) → (M : Type v) → [AddCommGroup M] →
    (q : ℕ) → AddCommGroup (KoszulObj fs M q)
  | [], _, inst, 0 => inst
  | [], _, _, _ + 1 => inferInstanceAs (AddCommGroup PUnit)
  | _ :: fs, M, inst, 0 => letI := inst; KoszulObj.addCommGroup fs M 0
  | _ :: fs, M, inst, q + 1 =>
    letI := inst
    letI := KoszulObj.addCommGroup fs M (q + 1)
    letI := KoszulObj.addCommGroup fs M q
    inferInstanceAs (AddCommGroup (KoszulObj fs M (q + 1) × KoszulObj fs M q))

attribute [instance] KoszulObj.addCommGroup

@[instance_reducible]
def KoszulObj.module : (fs : List S) → (M : Type v) → [AddCommGroup M] → [Module S M] →
    (q : ℕ) → Module S (KoszulObj fs M q)
  | [], _, _, instM, 0 => instM
  | [], _, _, _, _ + 1 => inferInstanceAs (Module S PUnit)
  | _ :: fs, M, instA, instM, 0 =>
    letI := instA; letI := instM; KoszulObj.module fs M 0
  | _ :: fs, M, instA, instM, q + 1 =>
    letI := instA; letI := instM
    letI := KoszulObj.addCommGroup fs M (q + 1)
    letI := KoszulObj.addCommGroup fs M q
    letI := KoszulObj.module fs M (q + 1)
    letI := KoszulObj.module fs M q
    inferInstanceAs (Module S (KoszulObj fs M (q + 1) × KoszulObj fs M q))

attribute [instance] KoszulObj.module

/-- Koszul differential `d^q : KoszulObj fs M q →ₗ[S] KoszulObj fs M (q + 1)`.
For `g :: fs`: `d^0(x) = (d^0 x, g • x)` and `d^{q+1}(x, y) = (d^{q+1} x, g • x - d^q y)`. -/
def koszulD : (fs : List S) → (M : Type v) → [AddCommGroup M] → [Module S M] →
    (q : ℕ) → KoszulObj fs M q →ₗ[S] KoszulObj fs M (q + 1)
  | [], _, _, _, _ => 0
  | g :: fs, M, _, _, 0 =>
    { toFun := fun x => (koszulD fs M 0 x, g • x)
      map_add' := fun x y => Prod.ext (map_add _ x y) (smul_add g x y)
      map_smul' := fun s x => Prod.ext (map_smul _ s x) (smul_comm g s x) }
  | g :: fs, M, _, _, q + 1 =>
    { toFun := fun xy => (koszulD fs M (q + 1) xy.1, g • xy.1 - koszulD fs M q xy.2)
      map_add' := fun (x₁, x₂) (y₁, y₂) => Prod.ext (map_add _ x₁ y₁) (by
        change g • (x₁ + y₁) - koszulD fs M q (x₂ + y₂) =
          (g • x₁ - koszulD fs M q x₂) + (g • y₁ - koszulD fs M q y₂)
        rw [smul_add, map_add]; abel)
      map_smul' := fun s (x₁, x₂) => Prod.ext (map_smul _ s x₁) (by
        change g • (s • x₁) - koszulD fs M q (s • x₂) = s • (g • x₁ - koszulD fs M q x₂)
        rw [smul_comm g s, map_smul, smul_sub]) }

lemma koszulD_comp (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] :
    ∀ (q : ℕ) (x : KoszulObj fs M q), koszulD fs M (q + 1) (koszulD fs M q x) = 0 := by
  induction fs with
  | nil => intro q x; rfl
  | cons g fs ih =>
    intro q x
    cases q with
    | zero =>
      refine Prod.ext (ih 0 x) ?_
      let x' : KoszulObj fs M 0 := x
      change g • koszulD fs M 0 x' - koszulD fs M 0 (g • x') = 0
      rw [map_smul, sub_self]
    | succ q' =>
      refine Prod.ext (ih (q' + 1) x.1) ?_
      change g • koszulD fs M (q' + 1) x.1 - koszulD fs M (q' + 1) (g • x.1 - koszulD fs M q' x.2) = 0
      rw [map_sub, map_smul, ih q' x.2, sub_zero, sub_self]

/-- Functorial action of an `S`-linear map `φ : M →ₗ[S] N` on `KoszulObj fs`. -/
def koszulMap : (fs : List S) → {M N : Type v} → [AddCommGroup M] → [Module S M] →
    [AddCommGroup N] → [Module S N] → (φ : M →ₗ[S] N) →
    (q : ℕ) → KoszulObj fs M q →ₗ[S] KoszulObj fs N q
  | [], _, _, _, _, _, _, φ, 0 => φ
  | [], _, _, _, _, _, _, _, _ + 1 => 0
  | _ :: fs, _, _, _, _, _, _, φ, 0 => koszulMap fs φ 0
  | _ :: fs, _, _, _, _, _, _, φ, q + 1 =>
    { toFun := fun xy => (koszulMap fs φ (q + 1) xy.1, koszulMap fs φ q xy.2)
      map_add' := fun x y => Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
      map_smul' := fun s x => Prod.ext (map_smul _ s x.1) (map_smul _ s x.2) }

lemma koszulMap_comm (fs : List S) {M N : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulD fs N q (koszulMap fs φ q x) = koszulMap fs φ (q + 1) (koszulD fs M q x) := by
  induction fs with
  | nil => intro q x; rfl
  | cons g fs ih =>
    intro q x
    cases q with
    | zero =>
      exact Prod.ext (ih 0 x) (map_smul (koszulMap fs φ 0) g x).symm
    | succ q' =>
      refine Prod.ext (ih (q' + 1) x.1) ?_
      change g • koszulMap fs φ (q' + 1) x.1 - koszulD fs N q' (koszulMap fs φ q' x.2) =
        koszulMap fs φ (q' + 1) (g • x.1 - koszulD fs M q' x.2)
      rw [ih q' x.2, map_sub, map_smul]

lemma koszulMap_comp (fs : List S) {M N P : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (ψ : N →ₗ[S] P) (φ : M →ₗ[S] N) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulMap fs ψ q (koszulMap fs φ q x) = koszulMap fs (ψ.comp φ) q x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a tl ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

lemma koszulMap_id (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] :
    ∀ (q : ℕ) (x : KoszulObj fs M q), koszulMap fs (LinearMap.id (R := S) (M := M)) q x = x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a tl ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

lemma koszulMap_smul_id (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] (g : S) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulMap fs (g • (LinearMap.id (R := S) (M := M))) q x = g • x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a fs ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

/-- If `g : S` is `M`-regular, then `g • ·` is injective on `KoszulObj fs M q` for all `q`. -/
lemma koszul_smul_injective (fs : List S) {M : Type v} [AddCommGroup M] [Module S M]
    {g : S} (hg : ∀ m : M, g • m = 0 → m = 0) :
    ∀ (q : ℕ) (x : KoszulObj fs M q), g • x = 0 → x = 0 := by
  induction fs with
  | nil =>
    intro q x hx; cases q with
    | zero => exact hg x hx
    | succ _ => rfl
  | cons a fs ih =>
    intro q x hx; cases q with
    | zero => exact ih 0 x hx
    | succ q' =>
      exact Prod.ext (ih (q' + 1) x.1 (congrArg Prod.fst hx)) (ih q' x.2 (congrArg Prod.snd hx))

/-- If `π : M →ₗ[S] Q` is surjective with kernel `g • M`, then `koszulMap fs π q` is surjective
with kernel `g • KoszulObj fs M q`! -/
lemma koszulMap_surj_and_ker (fs : List S) {M Q : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q) (g : S)
    (hsurj : Function.Surjective π) (hker : ∀ m : M, π m = 0 → ∃ m' : M, g • m' = m) :
    ∀ q : ℕ, Function.Surjective (koszulMap fs π q) ∧
      ∀ x : KoszulObj fs M q, koszulMap fs π q x = 0 → ∃ y : KoszulObj fs M q, g • y = x := by
  induction fs with
  | nil =>
    intro q; cases q with
    | zero => exact ⟨hsurj, hker⟩
    | succ _ => exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ _ => ⟨PUnit.unit, rfl⟩⟩
  | cons a fs ih =>
    intro q; cases q with
    | zero => exact ih 0
    | succ q' =>
      obtain ⟨hs1, hk1⟩ := ih (q' + 1)
      obtain ⟨hs2, hk2⟩ := ih q'
      refine ⟨fun ⟨u, v⟩ => ?_, fun ⟨x, y⟩ hxy => ?_⟩
      · obtain ⟨x, hx⟩ := hs1 u
        obtain ⟨y, hy⟩ := hs2 v
        exact ⟨(x, y), Prod.ext hx hy⟩
      · obtain ⟨x', hx'⟩ := hk1 x (congrArg Prod.fst hxy)
        obtain ⟨y', hy'⟩ := hk2 y (congrArg Prod.snd hxy)
        exact ⟨(x', y'), Prod.ext hx' hy'⟩

/-- **Null-Homotopy Lemma:** For every `g ∈ Ideal.span {a | a ∈ fs}`, multiplication by `g` on
`KoszulObj fs M` is null-homotopic! -/
theorem koszul_mul_nullHomotopic (fs : List S) (M : Type v) [AddCommGroup M] [Module S M]
    {g : S} (hg : g ∈ Ideal.span {a : S | a ∈ fs}) :
    ∃ h : ∀ q : ℕ, KoszulObj fs M (q + 1) →ₗ[S] KoszulObj fs M q,
      (∀ x : KoszulObj fs M 0, h 0 (koszulD fs M 0 x) = g • x) ∧
      (∀ (q : ℕ) (x : KoszulObj fs M (q + 1)),
        koszulD fs M q (h q x) + h (q + 1) (koszulD fs M (q + 1) x) = g • x) := by
  -- First prove for every generator `a ∈ fs` by induction on `fs`!
  have hgen : ∀ (l : List S) (a : S), a ∈ l →
      ∃ h : ∀ q : ℕ, KoszulObj l M (q + 1) →ₗ[S] KoszulObj l M q,
        (∀ x : KoszulObj l M 0, h 0 (koszulD l M 0 x) = a • x) ∧
        (∀ (q : ℕ) (x : KoszulObj l M (q + 1)),
          koszulD l M q (h q x) + h (q + 1) (koszulD l M (q + 1) x) = a • x) := by
    intro l
    induction l with
    | nil => intro a ha; cases ha
    | cons b tl ih =>
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · -- Head generator `b`: `h 0 (x, y) = y`, `h (q + 1) (x, y) = (y, 0)`!
        refine ⟨fun q => match q with
          | 0 =>
            { toFun := fun xy => xy.2
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          | q' + 1 =>
            { toFun := fun xy => (xy.2, 0)
              map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
              map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm },
          fun _ => rfl, fun q xy => ?_⟩
        cases q with
        | zero =>
          refine Prod.ext ?_ ?_
          · change koszulD tl M 0 xy.2 + (a • xy.1 - koszulD tl M 0 xy.2) = a • xy.1
            abel
          · change a • xy.2 + 0 = a • xy.2
            exact add_zero _
        | succ q' =>
          refine Prod.ext ?_ ?_
          · change koszulD tl M (q' + 1) xy.2 + (a • xy.1 - koszulD tl M (q' + 1) xy.2) = a • xy.1
            abel
          · change (a • xy.2 - koszulD tl M q' 0) + 0 = a • xy.2
            rw [map_zero, sub_zero, add_zero]
      · -- Tail generator `a ∈ tl`: lift homotopy `h'` via `(x, y) ↦ (h' x, -h' y)`!
        obtain ⟨h', h'0, h'succ⟩ := ih a hmem
        refine ⟨fun q => match q with
          | 0 =>
            { toFun := fun xy => h' 0 xy.1
              map_add' := fun _ _ => map_add _ _ _
              map_smul' := fun _ _ => map_smul _ _ _ }
          | q' + 1 =>
            { toFun := fun xy => (h' (q' + 1) xy.1, -(h' q' xy.2))
              map_add' := fun (x₁, x₂) (y₁, y₂) => Prod.ext (map_add _ x₁ y₁) (by
                change -(h' q' (x₂ + y₂)) = -(h' q' x₂) + -(h' q' y₂)
                rw [map_add, neg_add])
              map_smul' := fun s (x₁, x₂) => Prod.ext (map_smul _ s x₁) (by
                change -(h' q' (s • x₂)) = s • -(h' q' x₂)
                rw [map_smul, smul_neg]) },
          fun x => h'0 x, fun q xy => ?_⟩
        cases q with
        | zero =>
          refine Prod.ext (h'succ 0 xy.1) ?_
          change b • h' 0 xy.1 + -(h' 0 (b • xy.1 - koszulD tl M 0 xy.2)) = a • xy.2
          rw [map_sub, map_smul, h'0 xy.2]
          abel
        | succ q' =>
          refine Prod.ext (h'succ (q' + 1) xy.1) ?_
          change (b • h' (q' + 1) xy.1 - koszulD tl M q' (-(h' q' xy.2))) +
              -(h' (q' + 1) (b • xy.1 - koszulD tl M (q' + 1) xy.2)) = a • xy.2
          rw [map_neg, map_sub, map_smul, ← h'succ q' xy.2]
          abel
  -- Close under ideal operations (`0`, `+`, `s • ·`)!
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro a ha; exact hgen fs a ha
  · exact ⟨fun _ => 0, fun x => by simp, fun q x => by simp⟩
  · rintro g₁ g₂ _ _ ⟨h₁, h₁0, h₁s⟩ ⟨h₂, h₂0, h₂s⟩
    refine ⟨fun q => h₁ q + h₂ q, fun x => ?_, fun q x => ?_⟩
    · simp only [LinearMap.add_apply, h₁0, h₂0, add_smul]
    · simp only [LinearMap.add_apply, map_add, add_smul]
      rw [← h₁s q x, ← h₂s q x]; abel
  · rintro s g₁ _ ⟨h₁, h₁0, h₁s⟩
    refine ⟨fun q => s • h₁ q, fun x => ?_, fun q x => ?_⟩
    · simp only [LinearMap.smul_apply, h₁0, smul_eq_mul, mul_smul]
    · simp only [LinearMap.smul_apply, map_smul, ← smul_add, h₁s q x, smul_eq_mul, mul_smul]

/-- **Elementary Exactness Step (`Koszul` Regular-Element Lift):**
If `g ∈ Ideal.span {a | a ∈ fs}` is `M`-regular and `π : M →ₗ[S] Q` is surjective with kernel
`g • M`, then:
1. `ker (koszulD fs M 0) = 0`, and
2. exactness on `Q` in degree `q` implies exactness on `M` in degree `q + 1`! -/
theorem koszul_exact_of_regular_mem (fs : List S) {M : Type v} [AddCommGroup M] [Module S M]
    {g : S} (hg_mem : g ∈ Ideal.span {a : S | a ∈ fs}) (hg_reg : ∀ m : M, g • m = 0 → m = 0) :
    (∀ x : KoszulObj fs M 0, koszulD fs M 0 x = 0 → x = 0) ∧
    (∀ {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      Function.Surjective π → (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      (∀ z : KoszulObj fs Q 0, koszulD fs Q 0 z = 0 → z = 0) →
      ∀ x : KoszulObj fs M 1, koszulD fs M 1 x = 0 →
        ∃ y : KoszulObj fs M 0, koszulD fs M 0 y = x) ∧
    (∀ (k : ℕ) {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      Function.Surjective π → (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      (∀ z : KoszulObj fs Q (k + 1), koszulD fs Q (k + 1) z = 0 →
        ∃ w : KoszulObj fs Q k, koszulD fs Q k w = z) →
      ∀ x : KoszulObj fs M (k + 2), koszulD fs M (k + 2) x = 0 →
        ∃ y : KoszulObj fs M (k + 1), koszulD fs M (k + 1) y = x) := by
  obtain ⟨h, h0, hs⟩ := koszul_mul_nullHomotopic fs M hg_mem
  have hπg : ∀ {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      ∀ (q : ℕ) (t : KoszulObj fs M q), koszulMap fs π q (g • t) = 0 := by
    intro Q _ _ π hker
    have h0' : ∀ m : M, π (g • m) = 0 := fun m => (hker (g • m)).mpr ⟨m, rfl⟩
    clear hg_mem hg_reg h h0 hs hker
    induction fs with
    | nil =>
      intro q t; cases q with
      | zero => exact h0' t
      | succ _ => rfl
    | cons a tl ih =>
      intro q t; cases q with
      | zero => exact ih 0 t
      | succ q' => exact Prod.ext (ih (q' + 1) t.1) (ih q' t.2)
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0:
    intro x hx
    apply koszul_smul_injective fs hg_reg 0 x
    rw [← h0 x, hx, map_zero]
  · -- Degree 1 from Degree 0 on `Q`:
    intro Q _ _ π hsurj hker hexQ0 x hx
    have hgx : koszulD fs M 0 (h 0 x) = g • x := by
      have h1 := hs 0 x
      rw [hx, map_zero, add_zero] at h1
      exact h1
    have hπd : koszulD fs Q 0 (koszulMap fs π 0 (h 0 x)) = 0 := by
      rw [koszulMap_comm, hgx, hπg π hker 1 x]
    have hπ0 : koszulMap fs π 0 (h 0 x) = 0 := hexQ0 _ hπd
    obtain ⟨y, hy⟩ := (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) 0).2 (h 0 x) hπ0
    refine ⟨y, ?_⟩
    have hsub : g • (koszulD fs M 0 y - x) = 0 := by
      rw [smul_sub, ← map_smul, hy, hgx, sub_self]
    exact eq_of_sub_eq_zero (koszul_smul_injective fs hg_reg 1 _ hsub)
  · -- Degree `k + 2` from Degree `k + 1` on `Q`:
    intro k Q _ _ π hsurj hker hexQ x hx
    have hgx : koszulD fs M (k + 1) (h (k + 1) x) = g • x := by
      have h1 := hs (k + 1) x
      rw [hx, map_zero, add_zero] at h1
      exact h1
    have hπd : koszulD fs Q (k + 1) (koszulMap fs π (k + 1) (h (k + 1) x)) = 0 := by
      rw [koszulMap_comm, hgx, hπg π hker (k + 2) x]
    obtain ⟨wQ, hwQ⟩ := hexQ _ hπd
    obtain ⟨z, rfl⟩ := (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) k).1 wQ
    have hπdiff : koszulMap fs π (k + 1) (h (k + 1) x - koszulD fs M k z) = 0 := by
      rw [map_sub, ← koszulMap_comm, hwQ, sub_self]
    obtain ⟨y, hy⟩ :=
      (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) (k + 1)).2 _ hπdiff
    refine ⟨y, ?_⟩
    have hsub : g • (koszulD fs M (k + 1) y - x) = 0 := by
      rw [smul_sub, ← map_smul, hy, map_sub, koszulD_comp, sub_zero, hgx, sub_self]
    exact eq_of_sub_eq_zero (koszul_smul_injective fs hg_reg (k + 2) _ hsub)

end KoszulComplex

/-! ## Part 2: Four-Variable Polynomial Koszul Exactness & Graded Hilbert Series -/

section FourVarKoszul

variable {R : Type u} [CommRing R]

/-- Ideal `I_k(D) = (X_0^D, …, X_{k-1}^D)` in `R[X_0, X_1, X_2, X_3]`. -/
def powerPrefixIdeal (R : Type u) [CommRing R] (D k : ℕ) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span { p | ∃ i : Fin 4, i.1 < k ∧ p = (MvPolynomial.X i) ^ D }

/-- Exact coefficient characterization of `p ∈ powerPrefixIdeal R D k`:
`p` lies in `(X_0^D, …, X_{k-1}^D)` iff every monomial `e` in `p.support` has `e i ≥ D` for some
`i < k`! (Proved in 15 lines for ANY commutative ring `R`!) -/
lemma mem_powerPrefixIdeal_iff (D k : ℕ) (p : MvPolynomial (Fin 4) R) :
    p ∈ powerPrefixIdeal R D k ↔
      ∀ e : Fin 4 →₀ ℕ, (∀ i : Fin 4, i.1 < k → e i < D) → p.coeff e = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi, rfl⟩ e he
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        have hlt := he i hi
        have heq : e i = D := by rw [← h, Finsupp.single_eq_same]
        omega
      · rfl
    · intro e _; simp
    · intro a b _ _ ha hb e he
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha e he, hb e he, add_zero]
    · intro q a _ ha e he
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      have hle : ∀ i : Fin 4, i.1 < k → ab.2 i < D := fun i hi => by
        have hsum : ab.1 i + ab.2 i = e i := by rw [← Finsupp.add_apply, hab]
        have := he i hi
        omega
      rw [ha ab.2 hle, mul_zero]
  · intro hzero
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    have hne : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hex : ∃ i : Fin 4, i.1 < k ∧ D ≤ e i := by
      by_contra hall
      push Not at hall
      exact hne (hzero e hall)
    obtain ⟨i, hi, hle⟩ := hex
    have hmon : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.monomial (e - Finsupp.single i D) (p.coeff e) * (MvPolynomial.X i) ^ D := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun t => MvPolynomial.monomial t (p.coeff e)) ?_
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp [Nat.sub_add_cancel hle]
      · simp [hji]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- For `j : Fin 4`, `(X j)^D` is a non-zero-divisor on `S ⧸ powerPrefixIdeal R D j.1`! -/
lemma X_pow_regular_mod_powerPrefix (D : ℕ) (j : Fin 4) :
    ∀ m : MvPolynomial (Fin 4) R ⧸ powerPrefixIdeal R D j.1,
      ((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) • m = 0 → m = 0 := by
  intro m hm
  induction m using Quotient.inductionOn' with | _ p =>
  change Ideal.Quotient.mk (powerPrefixIdeal R D j.1) ((MvPolynomial.X j) ^ D * p) = 0 at hm
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_powerPrefixIdeal_iff] at hm
  change Ideal.Quotient.mk (powerPrefixIdeal R D j.1) p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_powerPrefixIdeal_iff]
  intro e he
  have hlt : ∀ i : Fin 4, i.1 < j.1 → (e + Finsupp.single j D) i < D := fun i hi => by
    have hij : j ≠ i := fun h => by subst h; omega
    simp only [Finsupp.add_apply, Finsupp.single_apply, hij, ↓reduceIte, add_zero]
    exact he i hi
  have h0 := hm (e + Finsupp.single j D) hlt
  have hmul : (((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) * p).coeff (e + Finsupp.single j D) =
      p.coeff e := by
    rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_mul_monomial, mul_one]
  rwa [hmul] at h0

/-- The canonical quotient map `S ⧸ I_j(D) → S ⧸ I_{j+1}(D)` is surjective with kernel `(X j)^D • ·`! -/
lemma powerPrefix_quotient_step (D : ℕ) (j : Fin 4) :
    let I0 := powerPrefixIdeal R D j.1
    let I1 := powerPrefixIdeal R D (j.1 + 1)
    let π : (MvPolynomial (Fin 4) R ⧸ I0) →ₗ[MvPolynomial (Fin 4) R]
        (MvPolynomial (Fin 4) R ⧸ I1) :=
      Submodule.factor (show I0 ≤ I1 from Ideal.span_mono fun _ ⟨i, hi, hp⟩ =>
        ⟨i, Nat.lt_succ_of_lt hi, hp⟩)
    Function.Surjective π ∧
    ∀ m, π m = 0 ↔ ∃ m', ((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) • m' = m := by
  intro I0 I1 π
  refine ⟨Submodule.factor_surjective _, fun m => ?_⟩
  induction m using Quotient.inductionOn' with | _ p =>
  constructor
  · intro hp
    change Ideal.Quotient.mk I1 p = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem] at hp
    -- Decompose `p = q0 + (X j)^D * q1` where `q0 ∈ I0`:
    let q0 : MvPolynomial (Fin 4) R :=
      ∑ e ∈ p.support.filter (fun e => e j < D), MvPolynomial.monomial e (p.coeff e)
    let q1 : MvPolynomial (Fin 4) R :=
      ∑ e ∈ p.support.filter (fun e => D ≤ e j),
        MvPolynomial.monomial (e - Finsupp.single j D) (p.coeff e)
    have hp_decomp : p = q0 + (MvPolynomial.X j) ^ D * q1 := by
      conv_lhs => rw [p.as_sum]
      rw [← Finset.sum_filter_add_sum_filter_not p.support (fun e => e j < D), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr (by ext e; simp [not_lt]) fun e he => ?_
      rw [Finset.mem_filter] at he
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun t => MvPolynomial.monomial t (p.coeff e)) ?_
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp [Nat.add_sub_of_le he.2]
      · simp [hij]
    have hq0_mem : q0 ∈ I0 := by
      rw [mem_powerPrefixIdeal_iff] at hp ⊢
      intro e he
      have hcoeff : q0.coeff e = if e ∈ p.support ∧ e j < D then p.coeff e else 0 := by
        dsimp only [q0]
        rw [MvPolynomial.coeff_sum]
        by_cases hm : e ∈ p.support.filter (fun t => t j < D)
        · rw [Finset.sum_eq_single e]
          · rw [Finset.mem_filter] at hm; simp [hm]
          · intro b _ hbe; simp [MvPolynomial.coeff_monomial, hbe]
          · intro h; exact absurd hm h
        · rw [Finset.sum_eq_zero]
          · rw [Finset.mem_filter] at hm; exact (ite_eq_right_iff.mpr fun h => absurd h hm).symm
          · intro b hb; have hbe : b ≠ e := fun h => hm (h ▸ hb)
            simp [MvPolynomial.coeff_monomial, hbe]
      rw [hcoeff]
      split_ifs with h
      · exact hp e (fun i hi => by
          by_cases hij : i.1 < j.1
          · exact he i hij
          · have heq : i = j := Fin.ext (by omega)
            subst heq; exact h.2)
      · rfl
    refine ⟨Ideal.Quotient.mk I0 q1, ?_⟩
    change Ideal.Quotient.mk I0 ((MvPolynomial.X j) ^ D * q1) = Ideal.Quotient.mk I0 p
    rw [hp_decomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq0_mem, zero_add]
  · rintro ⟨m', hm'⟩
    rw [← hm']
    induction m' using Quotient.inductionOn' with | _ q =>
    change Ideal.Quotient.mk I1 ((MvPolynomial.X j) ^ D * q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right q I1 (Ideal.subset_span ⟨j, Nat.lt_succ_self j.1, rfl⟩)

/-- **Four-Variable Koszul Exactness Theorem (over ANY commutative ring `R`!):**
Given `f : Fin 4 → R[X_0, X_1, X_2, X_3]` and `D : ℕ` with `∀ j, X_j^D ∈ Ideal.span (Set.range f)`,
the Koszul complex `KoszulObj [f 0, f 1, f 2, f 3] S` is **exact in degrees `0, 1, 2, 3`**! -/
theorem koszul_exact_of_powers_mem (f : Fin 4 → MvPolynomial (Fin 4) R) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)) :
    let fs := [f 0, f 1, f 2, f 3]
    let S := MvPolynomial (Fin 4) R
    (∀ x : KoszulObj fs S 0, koszulD fs S 0 x = 0 → x = 0) ∧
    (∀ x : KoszulObj fs S 1, koszulD fs S 1 x = 0 →
      ∃ y : KoszulObj fs S 0, koszulD fs S 0 y = x) ∧
    (∀ x : KoszulObj fs S 2, koszulD fs S 2 x = 0 →
      ∃ y : KoszulObj fs S 1, koszulD fs S 1 y = x) ∧
    (∀ x : KoszulObj fs S 3, koszulD fs S 3 x = 0 →
      ∃ y : KoszulObj fs S 2, koszulD fs S 2 y = x) := by
  intro fs S
  have hspan_eq : Ideal.span (Set.range f) = Ideal.span {a : S | a ∈ fs} := by
    congr 1; ext a
    simp only [Set.mem_range, fs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hmem : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span {a : S | a ∈ fs} := fun j =>
    hspan_eq ▸ hpow j
  -- Climb the 4-step regular sequence `M_3 → M_2 → M_1 → M_0 ≃ S`!
  let M0 := S ⧸ powerPrefixIdeal R D 0
  have h3_0 := (koszul_exact_of_regular_mem fs (hmem 3) (X_pow_regular_mod_powerPrefix D 3)).1
  have h2 := koszul_exact_of_regular_mem fs (hmem 2) (X_pow_regular_mod_powerPrefix D 2)
  have h2_0 := h2.1
  have h2_1 := h2.2.1 _ (powerPrefix_quotient_step D 2).1 (powerPrefix_quotient_step D 2).2 h3_0
  have h1 := koszul_exact_of_regular_mem fs (hmem 1) (X_pow_regular_mod_powerPrefix D 1)
  have h1_0 := h1.1
  have h1_1 := h1.2.1 _ (powerPrefix_quotient_step D 1).1 (powerPrefix_quotient_step D 1).2 h2_0
  have h1_2 := h1.2.2 0 _ (powerPrefix_quotient_step D 1).1 (powerPrefix_quotient_step D 1).2 h2_1
  have h0 := koszul_exact_of_regular_mem fs (hmem 0) (X_pow_regular_mod_powerPrefix D 0)
  have h0_0 := h0.1
  have h0_1 := h0.2.1 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_0
  have h0_2 := h0.2.2 0 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_1
  have h0_3 := h0.2.2 1 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_2
  -- Transport from `M0 = S ⧸ ⊥` to `S` via `S ≃ₗ[S] M0`!
  have hI0 : powerPrefixIdeal R D 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    rw [mem_powerPrefixIdeal_iff] at hp
    ext e; exact hp e (fun i hi => by omega)
  let e0 : S ≃ₗ[S] M0 :=
    LinearEquiv.ofBijective (Submodule.mkQ (powerPrefixIdeal R D 0))
      ⟨fun a b hab => by
          have : a - b ∈ powerPrefixIdeal R D 0 := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
            exact hab
          rw [hI0, Submodule.mem_bot] at this
          exact sub_eq_zero.mp this,
       Submodule.mkQ_surjective _⟩
  have htrans_inv : ∀ (q : ℕ) (x : KoszulObj fs S q),
      koszulMap fs e0.symm.toLinearMap q (koszulMap fs e0.toLinearMap q x) = x := fun q x => by
    rw [koszulMap_comp, LinearEquiv.symm_comp, koszulMap_id]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1' : koszulD fs M0 0 (koszulMap fs e0.toLinearMap 0 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    have h2' := h0_0 _ h1'
    have := congrArg (koszulMap fs e0.symm.toLinearMap 0) h2'
    rwa [htrans_inv 0 x, map_zero] at this
  · intro x hx
    have h1' : koszulD fs M0 1 (koszulMap fs e0.toLinearMap 1 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_1 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 0 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 0 y0 = koszulMap fs e0.toLinearMap 1 x := hy0
    rw [hy0', htrans_inv 1 x]
  · intro x hx
    have h1' : koszulD fs M0 2 (koszulMap fs e0.toLinearMap 2 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_2 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 1 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 1 y0 = koszulMap fs e0.toLinearMap 2 x := hy0
    rw [hy0', htrans_inv 2 x]
  · intro x hx
    have h1' : koszulD fs M0 3 (koszulMap fs e0.toLinearMap 3 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_3 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 2 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 2 y0 = koszulMap fs e0.toLinearMap 3 x := hy0
    rw [hy0', htrans_inv 3 x]

/-! ### Graded Koszul Complex, Telescoping Hilbert Series & Socle Degree -/

section GradedHilbert

variable {L : Type u} [Field L]

/-- Homogeneous submodule of `L[X_0, X_1, X_2, X_3]` indexed by `m : ℤ` (`⊥` for `m < 0`). -/
def homogSubZ (L : Type u) [CommRing L] (m : ℤ) : Submodule L (MvPolynomial (Fin 4) L) :=
  if 0 ≤ m then MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat else ⊥

/-- Homogeneous degree-`m` projection on `L[X_0, X_1, X_2, X_3]` (`0` for `m < 0`). -/
def homogProjZ (L : Type u) [CommRing L] (m : ℤ) :
    MvPolynomial (Fin 4) L →ₗ[L] MvPolynomial (Fin 4) L :=
  if 0 ≤ m then MvPolynomial.homogeneousComponent m.toNat else 0

lemma homogProjZ_mem (m : ℤ) (p : MvPolynomial (Fin 4) L) :
    homogProjZ L m p ∈ homogSubZ L m := by
  unfold homogProjZ homogSubZ
  split_ifs
  · exact MvPolynomial.homogeneousComponent_isHomogeneous _ p
  · exact Submodule.zero_mem _

lemma homogProjZ_of_mem {m : ℤ} {p : MvPolynomial (Fin 4) L} (hp : p ∈ homogSubZ L m) :
    homogProjZ L m p = p := by
  have hdeg_eq : ∀ e : Fin 4 →₀ ℕ, e.degree = Finsupp.weight 1 e := fun e => by
    change ∑ i ∈ e.support, e i = (Finsupp.weight 1) e
    simp [Finsupp.weight_apply, Finsupp.sum]
  unfold homogProjZ
  unfold homogSubZ at hp
  split_ifs at hp ⊢ with hm
  · ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · by_contra hne
      have hw : Finsupp.weight 1 e = m.toNat := hp (Ne.symm hne)
      exact h ((hdeg_eq e).trans hw)
  · rw [Submodule.mem_bot] at hp; rw [hp]; rfl

lemma homogProjZ_mul_homogeneous {g : MvPolynomial (Fin 4) L} {d : ℕ}
    (hg : g.IsHomogeneous d) (m : ℤ) (p : MvPolynomial (Fin 4) L) :
    homogProjZ L m (g * p) = g * homogProjZ L (m - d) p := by
  have hdeg_eq : ∀ e : Fin 4 →₀ ℕ, e.degree = Finsupp.weight 1 e := fun e => by
    change ∑ i ∈ e.support, e i = (Finsupp.weight 1) e
    simp [Finsupp.weight_apply, Finsupp.sum]
  unfold homogProjZ
  split_ifs with h1 h2
  · have hnat : m.toNat = d + (m - d).toNat := by omega
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · have hda : Finsupp.weight 1 ab.1 = d := hg hga
        have hdb : ab.2.degree = (m - d).toNat := by
          have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
              Finsupp.weight (1 : Fin 4 → ℕ) e := by
            rw [← map_add, hab]
          rw [hdeg_eq] at he ⊢
          omega
        simp [MvPolynomial.coeff_homogeneousComponent, hdb]
    · rw [MvPolynomial.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · have hda : Finsupp.weight 1 ab.1 = d := hg hga
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hdb
        · exfalso
          have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
              Finsupp.weight (1 : Fin 4 → ℕ) e := by
            rw [← map_add, hab]
          rw [hdeg_eq] at hdb he
          exact he (by omega)
        · simp
  · -- `0 ≤ m` and `m < d`: every monomial of `g * p` has degree `≥ d > m.toNat`!
    rw [LinearMap.zero_apply, mul_zero]
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · exfalso
        have hda : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 = d := hg hga
        have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
            Finsupp.weight (1 : Fin 4 → ℕ) e := by
          rw [← map_add, hab]
        rw [hdeg_eq] at he
        omega
    · rfl
  · omega
  · simp

/-- `L`-module structure on `KoszulObj fs (MvPolynomial (Fin 4) L) q` defined recursively to match
`Prod.instModule` definitionally. -/
@[instance_reducible]
def koszulLModule : (fs : List (MvPolynomial (Fin 4) L)) → (q : ℕ) →
    Module L (KoszulObj fs (MvPolynomial (Fin 4) L) q)
  | [], 0 => inferInstanceAs (Module L (MvPolynomial (Fin 4) L))
  | [], _ + 1 => inferInstanceAs (Module L PUnit)
  | _ :: fs, 0 => koszulLModule fs 0
  | _ :: fs, q + 1 =>
    letI := koszulLModule fs (q + 1)
    letI := koszulLModule fs q
    inferInstanceAs (Module L (KoszulObj fs (MvPolynomial (Fin 4) L) (q + 1) ×
      KoszulObj fs (MvPolynomial (Fin 4) L) q))

/-- Homogeneous degree-`m` `L`-submodule of `KoszulObj (ds.map Prod.fst) S q`. -/
def koszulGradeSub : (ds : List (MvPolynomial (Fin 4) L × ℕ)) → (m : ℤ) → (q : ℕ) →
    @Submodule L (KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) _ _
      (koszulLModule (ds.map Prod.fst) q)
  | [], m, 0 => homogSubZ L m
  | [], _, _ + 1 => ⊤
  | (_, d) :: ds, m, 0 => koszulGradeSub ds (m - d) 0
  | (_, d) :: ds, m, q + 1 =>
    letI := koszulLModule (ds.map Prod.fst) (q + 1)
    letI := koszulLModule (ds.map Prod.fst) q
    (koszulGradeSub ds (m - d) (q + 1)).prod (koszulGradeSub ds m q)

/-- Componentwise homogeneous degree-`m` projection on `KoszulObj (ds.map Prod.fst) S q`. -/
def koszulGradeProj : (ds : List (MvPolynomial (Fin 4) L × ℕ)) → (m : ℤ) → (q : ℕ) →
    KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q →
    KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q
  | [], m, 0 => homogProjZ L m
  | [], _, _ + 1 => id
  | (_, d) :: ds, m, 0 => koszulGradeProj ds (m - d) 0
  | (_, d) :: ds, m, q + 1 => fun xy =>
    (koszulGradeProj ds (m - d) (q + 1) xy.1, koszulGradeProj ds m q xy.2)

lemma koszulGradeProj_mem (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m q x ∈ koszulGradeSub ds m q := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_mem m x
    | succ _ => trivial
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0 x
    | succ q' => exact ⟨ih (m - d) (q' + 1) x.1, ih m q' x.2⟩

lemma koszulGradeProj_of_mem (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ)
    {x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q}
    (hx : x ∈ koszulGradeSub ds m q) :
    koszulGradeProj ds m q x = x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_of_mem hx
    | succ _ => rfl
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0 hx
    | succ q' => exact Prod.ext (ih (m - d) (q' + 1) hx.1) (ih m q' hx.2)

lemma koszulGradeProj_smul_homog (ds : List (MvPolynomial (Fin 4) L × ℕ))
    {g : MvPolynomial (Fin 4) L} {d : ℕ} (hg : g.IsHomogeneous d) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m q (g • x) = g • koszulGradeProj ds (m - d) q x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_mul_homogeneous hg m x
    | succ _ => rfl
  | cons gd' tl ih =>
    rcases gd' with ⟨g', d'⟩
    cases q with
    | zero =>
      let x' : KoszulObj (tl.map Prod.fst) (MvPolynomial (Fin 4) L) 0 := x
      change koszulGradeProj tl (m - d') 0 (g • x') = g • koszulGradeProj tl (m - d - d') 0 x'
      rw [ih (m - d') 0 x', sub_right_comm]
    | succ q' =>
      refine Prod.ext ?_ ?_
      · change koszulGradeProj tl (m - d') (q' + 1) (g • x.1) =
          g • koszulGradeProj tl (m - d - d') (q' + 1) x.1
        rw [ih (m - d') (q' + 1) x.1, sub_right_comm]
      · exact ih m q' x.2

lemma koszulGradeProj_comm (ds : List (MvPolynomial (Fin 4) L × ℕ))
    (hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m (q + 1) (koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x) =
      koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q (koszulGradeProj ds m q x) := by
  induction ds generalizing m q with
  | nil => rfl
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    have hg : g.IsHomogeneous d := hds (g, d) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1.IsHomogeneous p.2 := fun p hp => hds p (List.mem_cons_of_mem _ hp)
    cases q with
    | zero =>
      refine Prod.ext (ih htl (m - d) 0 x) ?_
      exact koszulGradeProj_smul_homog tl hg m 0 x
    | succ q' =>
      refine Prod.ext (ih htl (m - d) (q' + 1) x.1) ?_
      have hsub : ∀ (l : List (MvPolynomial (Fin 4) L × ℕ)) (k : ℤ) (r : ℕ)
          (u v : KoszulObj (l.map Prod.fst) (MvPolynomial (Fin 4) L) r),
          koszulGradeProj l k r (u - v) =
            koszulGradeProj l k r u - koszulGradeProj l k r v := by
        intro l
        induction l with
        | nil =>
          intro k r u v; cases r with
          | zero => exact map_sub (homogProjZ L k) u v
          | succ _ => rfl
        | cons p' l' ihl =>
          intro k r u v; cases r with
          | zero => exact ihl (k - p'.2) 0 u v
          | succ r' => exact Prod.ext (ihl (k - p'.2) (r' + 1) u.1 v.1) (ihl k r' u.2 v.2)
      change koszulGradeProj tl m (q' + 1) (g • x.1 - koszulD (tl.map Prod.fst) (MvPolynomial (Fin 4) L) q' x.2) =
        g • koszulGradeProj tl (m - d) (q' + 1) x.1 -
          koszulD (tl.map Prod.fst) (MvPolynomial (Fin 4) L) q' (koszulGradeProj tl m q' x.2)
      rw [hsub tl m (q' + 1), koszulGradeProj_smul_homog tl hg m (q' + 1) x.1, ih htl m q' x.2]

lemma koszulD_mem_gradeSub (ds : List (MvPolynomial (Fin 4) L × ℕ))
    (hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2) (m : ℤ) (q : ℕ)
    {x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q}
    (hx : x ∈ koszulGradeSub ds m q) :
    koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x ∈ koszulGradeSub ds m (q + 1) := by
  rw [← koszulGradeProj_of_mem ds m q hx, ← koszulGradeProj_comm ds hds m q x]
  exact koszulGradeProj_mem ds m (q + 1) _

/-- `binom4 m = (m + 3).choose 3` for `m ≥ 0`, `0` for `m < 0`. -/
def binom4 (m : ℤ) : ℤ :=
  if 0 ≤ m then ((m.toNat + 3).choose 3 : ℤ) else 0

/-- Finite set of 3-tuples `(a, b, c)` with `a + b + c ≤ n` (in bijection with degree-`n`
monomials in 4 variables via `(a, b, c) ↦ (a, b, c, n - a - b - c)`). -/
def deg4Idx (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1.1 + t.1.2 + t.2 ≤ n) |> Finset.map
    ⟨fun t => (t.1.1, t.1.2, t.2), fun a b h => by
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩

lemma card_deg4Idx (n : ℕ) : (deg4Idx n).card = (n + 3).choose 3 := by
  -- Helper: cardinality of pairs `(a, b)` with `a + b ≤ k` is `(k + 2).choose 2`!
  have hpair : ∀ k : ℕ,
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)).card =
        (k + 2).choose 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hsplit : (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 + p.2 ≤ k + 1) =
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)) ∪
          ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _⟩, hab⟩
          by_cases hle : a + b ≤ k
          · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
          · exact Or.inr ⟨a, by omega, rfl, by omega⟩
        · rintro (⟨⟨_, _⟩, hle⟩ | ⟨a', ha', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k))
          ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        obtain ⟨a', ha', rfl, rfl⟩ := h2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_range]
      have hch : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 :=
        Nat.choose_succ_succ (k + 2) 1
      rw [Nat.choose_one_right] at hch
      omega
  -- Now prove `card (deg4Idx n) = (n + 3).choose 3` by induction on `n`!
  have htrip : ∀ k : ℕ,
      (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun t => t.1.1 + t.1.2 + t.2 ≤ k)).card = (k + 3).choose 3 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      let S_le := ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun t => t.1.1 + t.1.2 + t.2 ≤ k)
      let S_eq := ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter
        (fun p => p.1 + p.2 ≤ k + 1)).image (fun p => (p, k + 1 - p.1 - p.2))
      have hsplit : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)) ×ˢ Finset.range (k + 2)).filter
          (fun t => t.1.1 + t.1.2 + t.2 ≤ k + 1) = S_le ∪ S_eq := by
        ext ⟨⟨a, b⟩, c⟩
        simp only [S_le, S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, habc⟩
          by_cases hle : a + b + c ≤ k
          · exact Or.inl ⟨⟨⟨by omega, by omega⟩, by omega⟩, hle⟩
          · exact Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, by omega⟩
        · rintro (⟨⟨⟨_, _⟩, _⟩, hle⟩ | ⟨⟨a', b'⟩, ⟨⟨_, _⟩, hle⟩, ⟨rfl, rfl⟩, rfl⟩)
          · exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      have hdisj : Disjoint S_le S_eq := by
        rw [Finset.disjoint_left]
        rintro ⟨⟨a, b⟩, c⟩ h1 h2
        simp only [S_le, S_eq, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq] at h1 h2
        obtain ⟨⟨a', b'⟩, ⟨_, hle⟩, ⟨rfl, rfl⟩, rfl⟩ := h2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun p q h => (Prod.mk.inj h).1), hpair (k + 1)]
      have hkeq : k + 1 + 2 = k + 3 := by omega
      have hch : (k + 1 + 3).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
        Nat.choose_succ_succ (k + 3) 2
      rw [hkeq]
      omega
  unfold deg4Idx
  rw [Finset.card_map]
  exact htrip n

/-- Map `t = (a, b, c) ∈ deg4Idx n` to exponent `(a, b, c, n - a - b - c) : Fin 4 →₀ ℕ`. -/
def deg4ToExp (n : ℕ) (t : deg4Idx n) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1.1, t.1.2.1, t.1.2.2, n - t.1.1 - t.1.2.1 - t.1.2.2]

lemma deg4ToExp_apply (n : ℕ) (t : deg4Idx n) (k : Fin 4) :
    deg4ToExp n t k = ![t.1.1, t.1.2.1, t.1.2.2, n - t.1.1 - t.1.2.1 - t.1.2.2] k :=
  rfl

lemma deg4ToExp_weight (n : ℕ) (t : deg4Idx n) : Finsupp.weight 1 (deg4ToExp n t) = n := by
  have hle : t.1.1 + t.1.2.1 + t.1.2.2 ≤ n := by
    have ht := t.2
    unfold deg4Idx at ht
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨⟨a, b⟩, c⟩, ⟨_, hle⟩, heq⟩ := ht
    rcases t with ⟨⟨x, y, z⟩, _⟩
    dsimp only at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact hle
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, deg4ToExp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma deg4ToExp_injective (n : ℕ) : Function.Injective (deg4ToExp n) := by
  intro t₁ t₂ h
  have h0 : deg4ToExp n t₁ 0 = deg4ToExp n t₂ 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : deg4ToExp n t₁ 1 = deg4ToExp n t₂ 1 := congrFun (congrArg DFunLike.coe h) 1
  have h2 : deg4ToExp n t₁ 2 = deg4ToExp n t₂ 2 := congrFun (congrArg DFunLike.coe h) 2
  simp only [deg4ToExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `finrank L (homogSubZ L m) = binom4 m` via explicit monomial basis indexed by `deg4Idx n`! -/
lemma finrank_homogSubZ (m : ℤ) :
    (Module.finrank L (homogSubZ L m) : ℤ) = binom4 m := by
  by_cases hm : 0 ≤ m
  · have hsub : homogSubZ L m = MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat := by
      simp [homogSubZ, hm]
    have hbin : binom4 m = ((m.toNat + 3).choose 3 : ℤ) := by simp [binom4, hm]
    rw [hsub, hbin]
    set n := m.toNat
    let b : Module.Basis (deg4Idx n) L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) := by
      refine Module.Basis.mk
        (v := fun t => ⟨MvPolynomial.monomial (deg4ToExp n t) (1 : L), by
          intro e he
          rw [MvPolynomial.coeff_monomial] at he
          split_ifs at he with h
          · subst h; exact deg4ToExp_weight n t
          · exact absurd rfl he⟩) ?_ ?_
      · rw [linearIndependent_iff']
        intro s g hsum i hi
        have h0 := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin 4) L n =>
          p.1.coeff (deg4ToExp n i)) hsum
        rw [Submodule.coe_sum, MvPolynomial.coeff_sum, ZeroMemClass.coe_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa [SetLike.val_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using h0
        · intro j _ hji
          have hne : deg4ToExp n j ≠ deg4ToExp n i := fun h => hji (deg4ToExp_injective n h)
          simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd hi h
      · intro ⟨p, hp⟩ _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun t => p.coeff (deg4ToExp n t), ?_⟩
        apply Subtype.ext
        rw [Submodule.coe_sum]
        ext e
        rw [MvPolynomial.coeff_sum]
        by_cases he : Finsupp.weight 1 e = n
        · have he_sum : e 0 + e 1 + e 2 + e 3 = n := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
                Fin.sum_univ_four] at he
            simpa using he
          have hmem : (e 0, e 1, e 2) ∈ deg4Idx n := by
            unfold deg4Idx
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            refine ⟨((e 0, e 1), e 2), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩ <;> dsimp only <;> omega
          let t0 : deg4Idx n := ⟨(e 0, e 1, e 2), hmem⟩
          have ht0 : deg4ToExp n t0 = e := by
            ext k; fin_cases k <;>
              simp [deg4ToExp, t0, show n - e 0 - e 1 - e 2 = e 3 by omega]
          rw [Finset.sum_eq_single t0]
          · simp [MvPolynomial.coeff_monomial, ht0]
          · intro j _ hjt
            have hne : deg4ToExp n j ≠ e := fun h => hjt (deg4ToExp_injective n (h.trans ht0.symm))
            simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
          · simp
        · rw [Finset.sum_eq_zero]
          · by_contra hne
            exact he (hp (Ne.symm hne))
          · intro j _
            have hne : deg4ToExp n j ≠ e := fun h => he (h ▸ deg4ToExp_weight n j)
            simp [SetLike.val_smul, MvPolynomial.coeff_monomial, hne]
    have : FiniteDimensional L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) :=
      Module.Finite.of_basis b
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe, card_deg4Idx]
  · have hsub : homogSubZ L m = ⊥ := by simp [homogSubZ, hm]
    have hbin : binom4 m = 0 := by simp [binom4, hm]
    rw [hsub, hbin]
    simp

/-- Explicit linear equivalence `(P.prod Q) ≃ₗ[L] (P × Q)` for submodules `P, Q`. -/
def submoduleProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module L M₁] [Module L M₂] (P : Submodule L M₁) (Q : Submodule L M₂) :
    (P.prod Q) ≃ₗ[L] (P × Q) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun pq := ⟨(pq.1.1, pq.2.1), ⟨pq.1.2, pq.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of every `koszulGradeSub ds m q` over a field `L`. -/
lemma finiteDimensional_koszulGradeSub (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ) :
    letI := koszulLModule (ds.map Prod.fst) q
    FiniteDimensional L (koszulGradeSub ds m q) := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero =>
      change FiniteDimensional L (homogSubZ L m)
      by_cases hm : 0 ≤ m
      · have hsub : homogSubZ L m = MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat := by
          simp [homogSubZ, hm]
        rw [hsub]
        have hfin : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat) =
            (m.toNat + 3).choose 3 := by
          have := finrank_homogSubZ (L := L) m
          rw [hsub] at this
          simp only [binom4, hm, ↓reduceIte] at this
          exact Int.ofNat.inj this
        have hne : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat) ≠ 0 := by
          rw [hfin]; exact Nat.choose_ne_zero (by omega)
        exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
      · have hsub : homogSubZ L m = ⊥ := by simp [homogSubZ, hm]
        rw [hsub]
        exact inferInstance
    | succ _ =>
      change FiniteDimensional L (⊤ : Submodule L PUnit)
      exact inferInstance
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0
    | succ q' =>
      let _ := koszulLModule (tl.map Prod.fst) (q' + 1)
      let _ := koszulLModule (tl.map Prod.fst) q'
      have := ih (m - d) (q' + 1)
      have := ih m q'
      exact (submoduleProdEquiv (koszulGradeSub tl (m - d) (q' + 1)) (koszulGradeSub tl m q')).symm.finiteDimensional

/-- Above the length of `ds`, `KoszulObj (ds.map Prod.fst) S q` is a `Subsingleton` (products of `PUnit`). -/
lemma koszulObj_subsingleton_of_gt (fs : List (MvPolynomial (Fin 4) L)) :
    ∀ q : ℕ, fs.length < q → Subsingleton (KoszulObj fs (MvPolynomial (Fin 4) L) q) := by
  induction fs with
  | nil =>
    intro q hq; cases q with
    | zero => omega
    | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  | cons g tl ih =>
    intro q hq; cases q with
    | zero => simp at hq
    | succ q' =>
      have h1 : tl.length < q' + 1 := by simp at hq; omega
      have h2 : tl.length < q' := by simp at hq; omega
      have := ih (q' + 1) h1
      have := ih q' h2
      exact inferInstanceAs (Subsingleton (KoszulObj tl _ (q' + 1) × KoszulObj tl _ q'))

/-- Alternating Euler characteristic `∑_{q=0}^L (-1)^{L-q} dim_L (koszulGradeSub ds m q)`. -/
def koszulEuler (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) : ℤ :=
  ∑ q ∈ Finset.range (ds.length + 1),
    (-1 : ℤ) ^ (ds.length - q) *
      (@Module.finrank L (koszulGradeSub ds m q) _ _ (by
        letI := koszulLModule (ds.map Prod.fst) q; exact inferInstance) : ℤ)

lemma koszulEuler_nil (m : ℤ) : koszulEuler (L := L) [] m = binom4 m := by
  simp only [koszulEuler, List.length_nil, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, one_mul]
  exact finrank_homogSubZ m

lemma koszulEuler_cons (g : MvPolynomial (Fin 4) L) (d : ℕ)
    (tl : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) :
    koszulEuler (L := L) ((g, d) :: tl) m =
      koszulEuler (L := L) tl m - koszulEuler (L := L) tl (m - d) := by
  unfold koszulEuler
  set k := tl.length
  have hlen : ((g, d) :: tl).length = k + 1 := rfl
  rw [hlen, Finset.sum_range_succ']
  -- Term `q = 0` gives `(-1)^{k+1} * dim(tl, m - d, 0)`.
  -- Terms `q = q' + 1` (`q' ∈ range (k + 1)`) split into `dim(tl, m - d, q' + 1) + dim(tl, m, q')`!
  have hsplit : ∀ q' ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k + 1 - (q' + 1)) *
        (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) _ _
          (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) (q' + 1); exact inferInstance) : ℤ) =
      (-1 : ℤ) ^ (k - q') *
        (@Module.finrank L (koszulGradeSub tl m q') _ _
          (by letI := koszulLModule (tl.map Prod.fst) q'; exact inferInstance) : ℤ) +
      (-1 : ℤ) ^ (k - q') *
        (@Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) _ _
          (by letI := koszulLModule (tl.map Prod.fst) (q' + 1); exact inferInstance) : ℤ) := by
    intro q' _
    let := koszulLModule (tl.map Prod.fst) (q' + 1)
    let := koszulLModule (tl.map Prod.fst) q'
    have := finiteDimensional_koszulGradeSub (L := L) tl (m - d) (q' + 1)
    have := finiteDimensional_koszulGradeSub (L := L) tl m q'
    have hfr : Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) =
        Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) +
        Module.finrank L (koszulGradeSub tl m q') := by
      have he := (submoduleProdEquiv (koszulGradeSub tl (m - d) (q' + 1)) (koszulGradeSub tl m q')).finrank_eq
      exact he.trans (Module.finrank_prod)
    rw [show k + 1 - (q' + 1) = k - q' by omega]
    change (-1 : ℤ) ^ (k - q') * (Module.finrank L (koszulGradeSub ((g, d) :: tl) m (q' + 1)) : ℤ) = _
    rw [hfr, Nat.cast_add, mul_add, add_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Simplify the second sum + `q = 0` term to `- ∑_{q ∈ range (k+1)} (-1)^{k - q} dim(tl, m - d, q)`:
  have htop0 : @Module.finrank L (koszulGradeSub tl (m - d) (k + 1)) _ _
      (by letI := koszulLModule (tl.map Prod.fst) (k + 1); exact inferInstance) = 0 := by
    let := koszulLModule (tl.map Prod.fst) (k + 1)
    have hsub := koszulObj_subsingleton_of_gt (tl.map Prod.fst) (k + 1) (by simp [k])
    have : Subsingleton (koszulGradeSub tl (m - d) (k + 1)) :=
      ⟨fun a b => Subtype.ext (hsub.elim a.1 b.1)⟩
    exact Module.finrank_zero_of_subsingleton
  have hsum2 :
      (∑ q' ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - q') *
          (@Module.finrank L (koszulGradeSub tl (m - d) (q' + 1)) _ _
            (by letI := koszulLModule (tl.map Prod.fst) (q' + 1); exact inferInstance) : ℤ)) +
      (-1 : ℤ) ^ (k + 1 - 0) *
        (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m 0) _ _
          (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) 0; exact inferInstance) : ℤ) =
      -(∑ q ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - q) *
          (@Module.finrank L (koszulGradeSub tl (m - d) q) _ _
            (by letI := koszulLModule (tl.map Prod.fst) q; exact inferInstance) : ℤ)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, htop0, Nat.cast_zero, add_zero]
    rw [Finset.sum_range_succ' (fun q => (-1 : ℤ) ^ (k - q) * _)]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun q' hq' => ?_
      have hlt : q' < k := Finset.mem_range.mp hq'
      have hpow : (-1 : ℤ) ^ (k - q') = -((-1 : ℤ) ^ (k - (q' + 1))) := by
        rw [show k - q' = (k - (q' + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow, neg_mul]
    · rw [Nat.sub_zero, Nat.sub_zero, pow_succ]
      have hfr0 :
          (@Module.finrank L (koszulGradeSub ((g, d) :: tl) m 0) _ _
            (by letI := koszulLModule (((g, d) :: tl).map Prod.fst) 0; exact inferInstance)) =
          (@Module.finrank L (koszulGradeSub tl (m - d) 0) _ _
            (by letI := koszulLModule (tl.map Prod.fst) 0; exact inferInstance)) := by
        let := koszulLModule (tl.map Prod.fst) 0
        exact LinearEquiv.finrank_eq
          { toFun := fun x => ⟨x.1, x.2⟩
            invFun := fun x => ⟨x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      rw [hfr0]
      ring
  rw [add_assoc, hsum2, ← sub_eq_add_neg]

/-- Backward difference operator `(Δ_d F)(m) = F(m) - F(m - d)`. -/
def diffOp (d : ℕ) (F : ℤ → ℤ) (m : ℤ) : ℤ := F m - F (m - d)

lemma diffOp_comm (a b : ℕ) (F : ℤ → ℤ) (m : ℤ) :
    diffOp a (diffOp b F) m = diffOp b (diffOp a F) m := by
  unfold diffOp
  have h : m - (a : ℤ) - b = m - b - a := by ring
  rw [h]; ring

lemma diffOp_eq_sum_diff1 (d : ℕ) (F : ℤ → ℤ) (m : ℤ) :
    diffOp d F m = ∑ k ∈ Finset.range d, diffOp 1 F (m - k) := by
  induction d with
  | zero => simp [diffOp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold diffOp
    push_cast
    have hsub : m - (k : ℤ) - 1 = m - ((k : ℤ) + 1) := by ring
    rw [hsub]; ring

/-- Four-fold backward difference `Δ_{d_0} Δ_{d_1} Δ_{d_2} Δ_{d_3} binom4 m` equals the exact
number of 4-tuples `(k_0, k_1, k_2, k_3)` with `0 ≤ k_i < d_i` and `k_0 + k_1 + k_2 + k_3 = m`! -/
lemma diffOp_four_binom4 (d : Fin 4 → ℕ) (m : ℤ) :
    diffOp (d 0) (diffOp (d 1) (diffOp (d 2) (diffOp (d 3) binom4))) m =
      ∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if m = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0 := by
  let b3 : ℤ → ℤ := fun t => if 0 ≤ t then ((t.toNat + 2).choose 2 : ℤ) else 0
  let b2 : ℤ → ℤ := fun t => if 0 ≤ t then ((t.toNat + 1).choose 1 : ℤ) else 0
  let b1 : ℤ → ℤ := fun t => if 0 ≤ t then 1 else 0
  let b0 : ℤ → ℤ := fun t => if t = 0 then 1 else 0
  have hd4 : ∀ t : ℤ, diffOp 1 binom4 t = b3 t := fun t => by
    unfold diffOp binom4 b3
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]
        have hch := Nat.choose_succ_succ ((t - 1).toNat + 3) 2
        have hch' : ((t - 1).toNat + 1 + 3).choose 3 =
            ((t - 1).toNat + 3).choose 2 + ((t - 1).toNat + 3).choose 3 := by
          simpa [Nat.add_assoc] using hch
        have h2 : (t - 1).toNat + 3 = (t - 1).toNat + 1 + 2 := by omega
        rw [hch', h2]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd3 : ∀ t : ℤ, diffOp 1 b3 t = b2 t := fun t => by
    unfold diffOp b3 b2
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]
        have hch := Nat.choose_succ_succ ((t - 1).toNat + 2) 1
        have hch' : ((t - 1).toNat + 1 + 2).choose 2 =
            ((t - 1).toNat + 2).choose 1 + ((t - 1).toNat + 2).choose 2 := by
          simpa [Nat.add_assoc] using hch
        have h2 : (t - 1).toNat + 2 = (t - 1).toNat + 1 + 1 := by omega
        rw [hch', h2]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd2 : ∀ t : ℤ, diffOp 1 b2 t = b1 t := fun t => by
    unfold diffOp b2 b1
    rw [Nat.cast_one]
    by_cases h0 : 0 ≤ t
    · by_cases h1 : 0 ≤ t - 1
      · simp only [h0, h1, ↓reduceIte, Nat.choose_one_right]
        have hnat : t.toNat = (t - 1).toNat + 1 := by omega
        rw [hnat]; push_cast; ring
      · have ht0 : t = 0 := by omega
        subst ht0; norm_num
    · have h1 : ¬ (0 ≤ t - 1) := by omega
      simp only [h0, h1, ↓reduceIte, sub_self]
  have hd1 : ∀ t : ℤ, diffOp 1 b1 t = b0 t := fun t => by
    unfold diffOp b1 b0
    rw [Nat.cast_one]
    by_cases ht : t = 0
    · subst ht; norm_num
    · by_cases h0 : 0 ≤ t
      · have h1 : 0 ≤ t - 1 := by omega
        simp only [ht, h0, h1, ↓reduceIte, sub_self]
      · have h1 : ¬ (0 ≤ t - 1) := by omega
        simp only [ht, h0, h1, ↓reduceIte, sub_self]
  -- Peel `diffOp (d 0)`, `diffOp (d 1)`, `diffOp (d 2)`, `diffOp (d 3)` from outside in!
  have hpeel : ∀ (k : ℕ) (G H : ℤ → ℤ), (∀ u, diffOp 1 G u = H u) →
      ∀ t, diffOp k G t = ∑ i ∈ Finset.range k, H (t - i) := fun k G H hGH t => by
    rw [diffOp_eq_sum_diff1]; exact Finset.sum_congr rfl fun i _ => hGH (t - i)
  have hcomm_eq : ∀ (k : ℕ) (G H : ℤ → ℤ), (∀ u, diffOp 1 G u = H u) →
      ∀ t, diffOp 1 (diffOp k G) t = diffOp k H t := fun k G H hGH t => by
    rw [diffOp_comm]
    change diffOp 1 G t - diffOp 1 G (t - k) = H t - H (t - k)
    rw [hGH, hGH]
  have hstep3 := hcomm_eq (d 3) binom4 b3 hd4
  have hstep2 := hcomm_eq (d 2) _ _ hstep3
  have hstep1 := hcomm_eq (d 1) _ _ hstep2
  have hstep2' := hcomm_eq (d 3) b3 b2 hd3
  have hstep1' := hcomm_eq (d 2) _ _ hstep2'
  have hstep1'' := hcomm_eq (d 3) b2 b1 hd2
  rw [hpeel (d 0) _ _ hstep1 m]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  rw [hpeel (d 1) _ _ hstep1' (m - k0)]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [hpeel (d 2) _ _ hstep1'' (m - k0 - k1)]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [hpeel (d 3) _ _ hd1 (m - k0 - k1 - k2)]
  refine Finset.sum_congr rfl fun k3 _ => ?_
  simp only [b0]
  have hcond : (m - (k0 : ℤ) - k1 - k2 - k3 = 0) ↔ (m = (k0 : ℤ) + k1 + k2 + k3) := by
    constructor <;> intro h <;> linarith
  simp only [hcond]

/-- Homogeneous degree-`n` quotient `S_n / (I ∩ S_n)` for an ideal `I ⊆ L[X_0, X_1, X_2, X_3]`. -/
abbrev GradedQuot (L : Type u) [Field L] (I : Ideal (MvPolynomial (Fin 4) L)) (n : ℕ) : Type u :=
  (MvPolynomial.homogeneousSubmodule (Fin 4) L n) ⧸
    (I.restrictScalars L |>.comap (MvPolynomial.homogeneousSubmodule (Fin 4) L n).subtype)

/-- **Exact Graded Dimension Formula for Complete-Intersection Homogeneous Ideals:**
For `f : Fin 4 → L[X_0, X_1, X_2, X_3]` homogeneous of positive degrees `d : Fin 4 → ℕ` with
`∀ j, X_j^D ∈ (f)`, the dimension of the degree-`n` quotient `(S / (f))_n` equals the number of
4-tuples `(k_0, k_1, k_2, k_3) ∈ ∏ [0, d_i)` summing to `n`! -/
theorem finrank_gradedQuot_eq_sum (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
    (n : ℕ) :
    (Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) : ℤ) =
      ∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if (n : ℤ) = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0 := by
  let ds : List (MvPolynomial (Fin 4) L × ℕ) := [(f 0, d 0), (f 1, d 1), (f 2, d 2), (f 3, d 3)]
  let fs : List (MvPolynomial (Fin 4) L) := [f 0, f 1, f 2, f 3]
  have hfs : ds.map Prod.fst = fs := rfl
  have hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2 := by
    rintro gd hgd
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hgd
    rcases hgd with rfl | rfl | rfl | rfl
    · exact hf 0
    · exact hf 1
    · exact hf 2
    · exact hf 3
  -- Define the 4 restricted differentials `d_q : V_q →ₗ[L] V_{q+1}` on `V_q := koszulGradeSub ds n q`!
  let m0 := koszulLModule fs 0; let m1 := koszulLModule fs 1
  let m2 := koszulLModule fs 2; let m3 := koszulLModule fs 3; let m4 := koszulLModule fs 4
  have := finiteDimensional_koszulGradeSub (L := L) ds n 0
  have := finiteDimensional_koszulGradeSub (L := L) ds n 1
  have := finiteDimensional_koszulGradeSub (L := L) ds n 2
  have := finiteDimensional_koszulGradeSub (L := L) ds n 3
  have := finiteDimensional_koszulGradeSub (L := L) ds n 4
  let dL : ∀ q : ℕ,
      letI := koszulLModule fs q
      letI := koszulLModule fs (q + 1)
      koszulGradeSub ds n q →ₗ[L] koszulGradeSub ds n (q + 1) := fun q =>
    letI := koszulLModule fs q
    letI := koszulLModule fs (q + 1)
    { toFun := fun x => ⟨koszulD fs (MvPolynomial (Fin 4) L) q x.1, koszulD_mem_gradeSub ds hds n q x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        let := koszulLModule (ds.map Prod.fst) q
        let := koszulLModule (ds.map Prod.fst) (q + 1)
        have hsmul : ∀ (ls : List (MvPolynomial (Fin 4) L)) (r : ℕ)
            (y : KoszulObj ls (MvPolynomial (Fin 4) L) r),
            letI := koszulLModule ls r
            c • y = (MvPolynomial.C c : MvPolynomial (Fin 4) L) • y := by
          intro ls; induction ls with
          | nil =>
            intro r y; cases r with
            | zero => exact MvPolynomial.smul_eq_C_mul y c
            | succ _ => rfl
          | cons _ _ ih =>
            intro r y; cases r with
            | zero => exact ih 0 y
            | succ r' => exact Prod.ext (ih (r' + 1) y.1) (ih r' y.2)
        have h1 := hsmul (ds.map Prod.fst) q x.1
        have h2 := hsmul (ds.map Prod.fst) (q + 1) (koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x.1)
        change koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q (c • x.1) =
          c • koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x.1
        rw [h1, h2, map_smul]) }
  -- Exactness of `dL 0, dL 1, dL 2, dL 3` via `koszul_exact_of_powers_mem` + `koszulGradeProj`!
  obtain ⟨hex0, hex1, hex2, hex3⟩ := koszul_exact_of_powers_mem f D hpow
  have hker0 : LinearMap.ker (dL 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    exact Subtype.ext (hex0 x.1 (congrArg Subtype.val hx))
  have hker1 : LinearMap.ker (dL 1) = LinearMap.range (dL 0) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex1 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 0 y, koszulGradeProj_mem ds n 0 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 0 (koszulGradeProj ds n 0 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 0 y]
      change koszulGradeProj ds n 1 (koszulD [f 0, f 1, f 2, f 3] _ 0 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 1 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 0 y.1)
  have hker2 : LinearMap.ker (dL 2) = LinearMap.range (dL 1) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex2 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 1 y, koszulGradeProj_mem ds n 1 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 1 (koszulGradeProj ds n 1 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 1 y]
      change koszulGradeProj ds n 2 (koszulD [f 0, f 1, f 2, f 3] _ 1 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 2 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 1 y.1)
  have hker3 : LinearMap.ker (dL 3) = LinearMap.range (dL 2) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hy⟩ := hex3 x.1 (congrArg Subtype.val hx)
      refine ⟨⟨koszulGradeProj ds n 2 y, koszulGradeProj_mem ds n 2 y⟩, Subtype.ext ?_⟩
      change koszulD (ds.map Prod.fst) _ 2 (koszulGradeProj ds n 2 y) = x.1
      rw [← koszulGradeProj_comm ds hds n 2 y]
      change koszulGradeProj ds n 3 (koszulD [f 0, f 1, f 2, f 3] _ 2 y) = x.1
      rw [hy, koszulGradeProj_of_mem ds n 3 x.2]
    · rintro _ ⟨y, rfl⟩
      exact Subtype.ext (koszulD_comp fs _ 2 y.1)
  -- Identify `koszulGradeSub ds n 4 ⧸ range (dL 3) ≃ₗ[L] GradedQuot L (Ideal.span (Set.range f)) n`!
  have hs3 : Subsingleton (KoszulObj [f 1, f 2, f 3] (MvPolynomial (Fin 4) L) 4) :=
    koszulObj_subsingleton_of_gt [f 1, f 2, f 3] 4 (by simp)
  have hs2 : Subsingleton (KoszulObj [f 2, f 3] (MvPolynomial (Fin 4) L) 3) :=
    koszulObj_subsingleton_of_gt [f 2, f 3] 3 (by simp)
  have hs1 : Subsingleton (KoszulObj [f 3] (MvPolynomial (Fin 4) L) 2) :=
    koszulObj_subsingleton_of_gt [f 3] 2 (by simp)
  have hs0 : Subsingleton (KoszulObj [] (MvPolynomial (Fin 4) L) 1) :=
    koszulObj_subsingleton_of_gt [] 1 (by simp)
  let topEquiv : koszulGradeSub ds n 4 ≃ₗ[L] MvPolynomial.homogeneousSubmodule (Fin 4) L n :=
    { toFun := fun x =>
        let p : MvPolynomial (Fin 4) L := x.1.2.2.2.2
        ⟨p, by
          have hx : p ∈ homogSubZ L (n : ℤ) := x.2.2.2.2.2
          simpa [homogSubZ] using hx⟩
      invFun := fun p =>
        ⟨(0, (0, (0, (0, p.1)))),
         ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _,
          by change p.1 ∈ homogSubZ L (n : ℤ); simp [homogSubZ]⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext (hs3.elim _ _)
        (Prod.ext (hs2.elim _ _) (Prod.ext (hs1.elim _ _) (Prod.ext (hs0.elim _ _) rfl))))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange_eq : Submodule.map topEquiv.toLinearMap (LinearMap.range (dL 3)) =
      ((Ideal.span (Set.range f)).restrictScalars L).comap
        (MvPolynomial.homogeneousSubmodule (Fin 4) L n).subtype := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      -- `topEquiv (dL 3 y) = f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) ∈ Ideal.span (Set.range f)`!
      let a0 : MvPolynomial (Fin 4) L := y.1.1.2.2.2
      let a1 : MvPolynomial (Fin 4) L := y.1.2.1.2.2
      let a2 : MvPolynomial (Fin 4) L := y.1.2.2.1.2
      let a3 : MvPolynomial (Fin 4) L := y.1.2.2.2
      change f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) ∈ Ideal.span (Set.range f)
      have hmem : ∀ i : Fin 4, f i ∈ Ideal.span (Set.range f) := fun i =>
        Ideal.subset_span ⟨i, rfl⟩
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 0))
        (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 1))
          (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (hmem 2)) (Ideal.mul_mem_right _ _ (hmem 3))))
    · intro hp
      -- Write `p.1 = ∑ i : Fin 4, c_i * f_i` and project each `c_i` to degree `n - d i`!
      rw [Ideal.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      have hsum_eq : f 0 * homogProjZ L (n - d 0) (c 0) +
          f 1 * homogProjZ L (n - d 1) (c 1) +
          f 2 * homogProjZ L (n - d 2) (c 2) +
          f 3 * homogProjZ L (n - d 3) (c 3) = p.1 := by
        have hproj := congrArg (homogProjZ L (n : ℤ)) hc
        rw [Fin.sum_univ_four, map_add, map_add, map_add,
            mul_comm (c 0), mul_comm (c 1), mul_comm (c 2), mul_comm (c 3),
            homogProjZ_mul_homogeneous (hf 0), homogProjZ_mul_homogeneous (hf 1),
            homogProjZ_mul_homogeneous (hf 2), homogProjZ_mul_homogeneous (hf 3)] at hproj
        rw [homogProjZ_of_mem (m := (n : ℤ)) (by simp [homogSubZ])] at hproj
        exact hproj
      let a0 : MvPolynomial (Fin 4) L := homogProjZ L (n - d 0) (c 0)
      let a1 : MvPolynomial (Fin 4) L := -(homogProjZ L (n - d 1) (c 1))
      let a2 : MvPolynomial (Fin 4) L := homogProjZ L (n - d 2) (c 2)
      let a3 : MvPolynomial (Fin 4) L := -(homogProjZ L (n - d 3) (c 3))
      let y : koszulGradeSub ds n 3 :=
        ⟨((0, (0, (0, a0))), ((0, (0, a1)), ((0, a2), a3))),
         ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, homogProjZ_mem _ _⟩,
          ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.neg_mem _ (homogProjZ_mem _ _)⟩,
           ⟨⟨Submodule.zero_mem _, homogProjZ_mem _ _⟩, Submodule.neg_mem _ (homogProjZ_mem _ _)⟩⟩⟩⟩
      refine ⟨dL 3 y, ⟨y, rfl⟩, Subtype.ext ?_⟩
      change f 0 * a0 - (f 1 * a1 - (f 2 * a2 - f 3 * a3)) = p.1
      dsimp only [a0, a1, a2, a3]
      rw [← hsum_eq]; ring
  have hquot_finrank :
      Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) =
        Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) := by
    let φ : (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) →ₗ[L]
        GradedQuot L (Ideal.span (Set.range f)) n :=
      Submodule.mapQ (LinearMap.range (dL 3)) _ topEquiv.toLinearMap
        (by rw [← Submodule.map_le_iff_le_comap, hrange_eq])
    let eQ : (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) ≃ₗ[L]
        GradedQuot L (Ideal.span (Set.range f)) n :=
      LinearEquiv.ofBijective φ ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        induction q using Submodule.Quotient.induction_on with | H x =>
        change Submodule.Quotient.mk (topEquiv x) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero, ← hrange_eq, Submodule.mem_map] at hq
        obtain ⟨y, hy, hyx⟩ := hq
        have hxy : x = y := topEquiv.injective hyx.symm
        rw [hxy, Submodule.Quotient.mk_eq_zero]; exact hy,
        fun q => by
          induction q using Submodule.Quotient.induction_on with | H p =>
          refine ⟨Submodule.Quotient.mk (topEquiv.symm p), ?_⟩
          change Submodule.Quotient.mk (topEquiv (topEquiv.symm p)) = Submodule.Quotient.mk p
          rw [topEquiv.apply_symm_apply]⟩
    exact eQ.finrank_eq.symm
  -- Apply Rank-Nullity across the 5-term exact sequence!
  have hr0 := LinearMap.finrank_range_add_finrank_ker (dL 0)
  have hr1 := LinearMap.finrank_range_add_finrank_ker (dL 1)
  have hr2 := LinearMap.finrank_range_add_finrank_ker (dL 2)
  have hr3 := LinearMap.finrank_range_add_finrank_ker (dL 3)
  have hq4 : Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) +
      Module.finrank L (LinearMap.range (dL 3)) = Module.finrank L (koszulGradeSub ds n 4) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (dL 3))
  rw [hker0, finrank_bot, add_zero] at hr0
  rw [hker1] at hr1
  rw [hker2] at hr2
  rw [hker3] at hr3
  have halt : (Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) : ℤ) =
      koszulEuler (L := L) ds n := by
    rw [hquot_finrank]
    have heul : koszulEuler (L := L) ds n =
        (Module.finrank L (koszulGradeSub ds n 4) : ℤ) -
        (Module.finrank L (koszulGradeSub ds n 3) : ℤ) +
        (Module.finrank L (koszulGradeSub ds n 2) : ℤ) -
        (Module.finrank L (koszulGradeSub ds n 1) : ℤ) +
        (Module.finrank L (koszulGradeSub ds n 0) : ℤ) := by
      unfold koszulEuler
      change ∑ q ∈ Finset.range 5, (-1 : ℤ) ^ (4 - q) * _ = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    have h0 : (Module.finrank L (LinearMap.range (dL 0)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 0) : ℤ) := by exact_mod_cast hr0
    have h1 : (Module.finrank L (LinearMap.range (dL 1)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 0)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 1) : ℤ) := by exact_mod_cast hr1
    have h2 : (Module.finrank L (LinearMap.range (dL 2)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 1)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 2) : ℤ) := by exact_mod_cast hr2
    have h3 : (Module.finrank L (LinearMap.range (dL 3)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 2)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 3) : ℤ) := by exact_mod_cast hr3
    have h4 : (Module.finrank L (koszulGradeSub ds n 4 ⧸ LinearMap.range (dL 3)) : ℤ) +
        (Module.finrank L (LinearMap.range (dL 3)) : ℤ) =
        (Module.finrank L (koszulGradeSub ds n 4) : ℤ) := by exact_mod_cast hq4
    rw [heul]
    linarith
  rw [halt]
  -- Evaluate `koszulEuler ds n` via 4 applications of `koszulEuler_cons` + `diffOp_four_binom4`!
  have hcons4 : koszulEuler (L := L) ds n =
      diffOp (d 0) (diffOp (d 1) (diffOp (d 2) (diffOp (d 3) binom4))) n := by
    change koszulEuler (L := L) ((f 0, d 0) :: (f 1, d 1) :: (f 2, d 2) :: (f 3, d 3) :: []) n = _
    simp only [koszulEuler_cons, koszulEuler_nil, diffOp]
  rw [hcons4, diffOp_four_binom4]

/-- **Vanishing Above Socle Degree (`n > ∑(d_i - 1)`):**
Over any field `L`, every homogeneous polynomial of degree `n > ∑ (d_i - 1)` belongs to `(f)`! -/
theorem homogeneous_mem_ideal_of_gt_socle (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hd : ∀ i : Fin 4, 0 < d i) (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
    {n : ℕ} (hn : (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1) < n)
    {P : MvPolynomial (Fin 4) L} (hP : P.IsHomogeneous n) :
    P ∈ Ideal.span (Set.range f) := by
  have hfr0 : Module.finrank L (GradedQuot L (Ideal.span (Set.range f)) n) = 0 := by
    have h := finrank_gradedQuot_eq_sum f d hf D hpow n
    have hsum0 : (∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
        ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
          if (n : ℤ) = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k0 hk0 => Finset.sum_eq_zero fun k1 hk1 =>
        Finset.sum_eq_zero fun k2 hk2 => Finset.sum_eq_zero fun k3 hk3 => ?_
      rw [Finset.mem_range] at hk0 hk1 hk2 hk3
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
      rw [ite_eq_right_iff.mpr (by omega)]
    rw [hsum0] at h
    exact Int.ofNat.inj h
  have : FiniteDimensional L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) := by
    have h := finrank_homogSubZ (L := L) n
    unfold homogSubZ binom4 at h
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h
    have hfr : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 4) L n) = (n + 3).choose 3 :=
      Int.ofNat.inj h
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.choose_pos (by omega))
  have hsub : Subsingleton (GradedQuot L (Ideal.span (Set.range f)) n) :=
    Module.finrank_zero_iff.mp hfr0
  have hq0 : (Submodule.Quotient.mk (⟨P, hP⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) L n) :
      GradedQuot L (Ideal.span (Set.range f)) n) = 0 := hsub.elim _ _
  rwa [Submodule.Quotient.mk_eq_zero] at hq0

/-- **Socle Dimension Theorem (`dim_L(S_s / (f)_s) = 1`):**
Over any field `L`, the degree-`s` quotient (`s = ∑(d_i - 1)`) is **1-dimensional**! -/
theorem socle_finrank_eq_one (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hd : ∀ i : Fin 4, 0 < d i) (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)) :
    Module.finrank L
      (GradedQuot L (Ideal.span (Set.range f))
        ((d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1))) = 1 := by
  set s := (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1)
  have h := finrank_gradedQuot_eq_sum f d hf D hpow s
  have hsum1 : (∑ k0 ∈ Finset.range (d 0), ∑ k1 ∈ Finset.range (d 1),
      ∑ k2 ∈ Finset.range (d 2), ∑ k3 ∈ Finset.range (d 3),
        if (s : ℤ) = (k0 : ℤ) + k1 + k2 + k3 then (1 : ℤ) else 0) = 1 := by
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    rw [Finset.sum_eq_single (d 0 - 1)]
    · rw [Finset.sum_eq_single (d 1 - 1)]
      · rw [Finset.sum_eq_single (d 2 - 1)]
        · rw [Finset.sum_eq_single (d 3 - 1)]
          · rw [ite_eq_left_iff.mpr (by intro hne; exfalso; apply hne; dsimp only [s]; omega)]
          · intro k3 hk3 hne; rw [Finset.mem_range] at hk3
            exact ite_eq_right_iff.mpr (by intro heq; dsimp only [s] at heq; omega)
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        · intro k2 hk2 hne; rw [Finset.mem_range] at hk2
          refine Finset.sum_eq_zero fun k3 hk3 => ?_
          rw [Finset.mem_range] at hk3
          exact ite_eq_right_iff.mpr (by intro heq; dsimp only [s] at heq; omega)
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      · intro k1 hk1 hne; rw [Finset.mem_range] at hk1
        refine Finset.sum_eq_zero fun k2 hk2 => Finset.sum_eq_zero fun k3 hk3 => ?_
        rw [Finset.mem_range] at hk2 hk3
        exact ite_eq_right_iff.mpr (by intro heq; dsimp only [s] at heq; omega)
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    · intro k0 hk0 hne; rw [Finset.mem_range] at hk0
      refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 hk2 =>
        Finset.sum_eq_zero fun k3 hk3 => ?_
      rw [Finset.mem_range] at hk1 hk2 hk3
      exact ite_eq_right_iff.mpr (by intro heq; dsimp only [s] at heq; omega)
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  rw [hsum1] at h
  exact Int.ofNat.inj h

end GradedHilbert

end FourVarKoszul

/-! ## Part 3: Algebraic Residue Functional `algRes` (`τ_{f, A}`) over Any Commutative Ring `R` -/

section AlgebraicResidue

variable {R : Type u} [CommRing R]

/-- Monomial exponent `(N - 1, N - 1, N - 1, N - 1)` for `(x_0 x_1 x_2 x_3)^{N - 1}`. -/
def diagExp (N : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => N - 1)

@[simp] lemma diagExp_apply (N : ℕ) (i : Fin 4) : diagExp N i = N - 1 := rfl

/-- **Algebraic Residue Functional `τ_{f, A}(F)`** over any commutative ring `R`:
given a `4 × 4` homogeneous transformation matrix `A` with `x_i^N = ∑_j A_{ij} f_j`,
`algRes N A F := (F * det A).coeff (N - 1, N - 1, N - 1, N - 1)`. -/
def algRes (N : ℕ) (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R))
    (F : MvPolynomial (Fin 4) R) : R :=
  (F * A.det).coeff (diagExp N)

lemma algRes_linear (N : ℕ) (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) :
    (∀ F G, algRes N A (F + G) = algRes N A F + algRes N A G) ∧
    (∀ (r : R) F, algRes N A (r • F) = r * algRes N A F) := by
  refine ⟨fun F G => by simp [algRes, add_mul], fun r F => by
    simp [algRes]⟩

/-- **Cramer Vanishing Theorem (over ANY commutative ring `R`!):**
If `x_i^N = ∑_j A_{ij} f_j` for all `i : Fin 4` (with `N ≥ 1`), then `algRes N A F = 0` for
EVERY `F ∈ Ideal.span (Set.range f)`! -/
theorem algRes_eq_zero_of_mem_ideal (f : Fin 4 → MvPolynomial (Fin 4) R) (N : ℕ) (hN : 1 ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    {F : MvPolynomial (Fin 4) R} (hF : F ∈ Ideal.span (Set.range f)) :
    algRes N A F = 0 := by
  -- First show `A.det * f j ∈ powerPrefixIdeal R N 4` (by Cramer's rule `A.adjugate * A = A.det • 1`)!
  have hdet_f : ∀ j : Fin 4, f j * A.det ∈ powerPrefixIdeal R N 4 := fun j => by
    have hcramer : A.adjugate * A = A.det • (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) :=
      Matrix.adjugate_mul A
    have hsum : ∑ i : Fin 4, A.adjugate j i * (MvPolynomial.X i) ^ N = A.det * f j := by
      calc
        ∑ i : Fin 4, A.adjugate j i * (MvPolynomial.X i) ^ N
          = ∑ i : Fin 4, A.adjugate j i * ∑ k : Fin 4, A i k * f k := by
            refine Finset.sum_congr rfl fun i _ => by rw [hA i]
        _ = ∑ k : Fin 4, (∑ i : Fin 4, A.adjugate j i * A i k) * f k := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        _ = ∑ k : Fin 4, (A.adjugate * A) j k * f k := rfl
        _ = ∑ k : Fin 4, (A.det • (1 : Matrix (Fin 4) (Fin 4) _)) j k * f k := by rw [hcramer]
        _ = A.det * f j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · simp
    rw [mul_comm, ← hsum]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩)
  -- Therefore `F * A.det ∈ powerPrefixIdeal R N 4`!
  have hFdet : F * A.det ∈ powerPrefixIdeal R N 4 := by
    rw [Ideal.mem_span_range_iff_exists_fun] at hF
    obtain ⟨c, rfl⟩ := hF
    rw [Finset.sum_mul]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hdet_f j)
  -- Every polynomial in `(X_0^N, X_1^N, X_2^N, X_3^N)` has coefficient `0` at `(N-1, N-1, N-1, N-1)`!
  rw [mem_powerPrefixIdeal_iff] at hFdet
  exact hFdet (diagExp N) (fun i _ => by rw [diagExp_apply]; omega)

/-- **Exact Ring-Hom Functoriality of `algRes`:**
For ANY ring hom `φ : R →+* R'`, `φ (algRes N A F) = algRes N (A.map (MvPolynomial.map φ)) (MvPolynomial.map φ F)`! -/
theorem algRes_map {R' : Type v} [CommRing R'] (φ : R →+* R')
    (N : ℕ) (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R))
    (F : MvPolynomial (Fin 4) R) :
    φ (algRes N A F) =
      algRes N (A.map (MvPolynomial.map φ)) (MvPolynomial.map φ F) := by
  unfold algRes
  rw [← MvPolynomial.coeff_map, map_mul, RingHom.map_det]
  rfl

end AlgebraicResidue

/-! ## Part 4: Algebraic Residue on `ℙ³`, Trace `Tr_T`, Euler Top Form & Global Residue Law -/

section GlobalResidueTheory

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham FptCyclicHomotopy

/-! ### Part 4a: Rank-3 Free Kähler Differentials & Laurent 3-Torus Residue `laurent3Residue` -/

section Laurent3Residue

/-- Degree-0 extraction `DeRhamAlg K A →ₐ[A] A` sending `ι ω ↦ 0`. -/
def deRhamAlgToBase {K : Type u} [CommRing K] (A : Type u) [CommRing A] [Algebra K A] :
    DeRhamAlg K A →ₐ[A] A :=
  ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAlgToBase_algebraMap {K : Type u} [CommRing K] (A : Type u) [CommRing A]
    [Algebra K A] (a : A) :
    deRhamAlgToBase (K := K) A (algebraMap A (DeRhamAlg K A) a) = a :=
  AlgHom.commutes (deRhamAlgToBase (K := K) A) a

@[simp] lemma deRhamAlgToBase_ι {K : Type u} [CommRing K] (A : Type u) [CommRing A]
    [Algebra K A] (ω : KaehlerDifferential K A) :
    deRhamAlgToBase (K := K) A (ExteriorAlgebra.ι A ω) = 0 :=
  ExteriorAlgebra.lift_ι_apply A (0 : KaehlerDifferential K A →ₗ[A] A) (fun _ => by simp) ω

/-- Standard volume 3-form `b 0 ∧ b 1 ∧ b 2 ∈ Ω³_{A/K}` attached to a `Fin 3`-basis `b` of `Ω¹_{A/K}`. -/
def vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) : deRhamModule K A 3 :=
  ⟨ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2), by
    have h : ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) =
        ExteriorAlgebra.ιMulti A 3 b := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc]
    rw [h]
    exact ExteriorAlgebra.ιMulti_range A 3 ⟨(b : Fin 3 → KaehlerDifferential K A), rfl⟩⟩

/-- Coordinate extraction `Ω³_{A/K} →ₗ[A] A` with respect to a `Fin 3`-basis `b` of `Ω¹_{A/K}`,
defined by iterated interior contraction `ι_{e₂} ∘ ι_{e₁} ∘ ι_{e₀}`! -/
def topCoord3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) : deRhamModule K A 3 →ₗ[A] A :=
  (deRhamAlgToBase (K := K) A).toLinearMap ∘ₗ
    interiorContraction (b.coord 2) ∘ₗ
    interiorContraction (b.coord 1) ∘ₗ
    interiorContraction (b.coord 0) ∘ₗ
    Submodule.subtype _

/-- Determinant formula for `topCoord3` on any triple wedge `ω₀ ∧ ω₁ ∧ ω₂`! -/
lemma topCoord3_triple {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (ω₀ ω₁ ω₂ : KaehlerDifferential K A)
    (hmem : ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂ ∈
      ⋀[A]^3 (KaehlerDifferential K A)) :
    topCoord3 b ⟨ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂, hmem⟩ =
      Matrix.det (Matrix.of fun i j : Fin 3 => b.coord j (![ω₀, ω₁, ω₂] i)) := by
  change deRhamAlgToBase (K := K) A
    (interiorContraction (b.coord 2)
      (interiorContraction (b.coord 1)
        (interiorContraction (b.coord 0)
          (ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂)))) = _
  simp only [interiorContraction_mul, interiorContraction_ι, interiorContraction_algebraMap,
    deRhamParity_ι, AlgHom.commutes, map_add, map_neg, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply, mul_zero, zero_mul, add_zero, zero_add,
    neg_zero, neg_neg, neg_mul, mul_neg]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma topCoord3_vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) :
    topCoord3 b (vol3 b) = 1 := by
  rw [vol3, topCoord3_triple, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp

private lemma exterior_ι_anticomm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y = -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma exterior_triple_eq_det_vol {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (j₀ j₁ j₂ : Fin 3) :
    ∃ c : A, ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) * ExteriorAlgebra.ι A (b j₂) =
      c • (vol3 b).1 := by
  have hsq : ∀ j : Fin 3, ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b j) = 0 := fun j =>
    ExteriorAlgebra.ι_sq_zero (b j)
  have hswap : ∀ i j : Fin 3,
      ExteriorAlgebra.ι A (b i) * ExteriorAlgebra.ι A (b j) =
        -(ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b i)) := fun i j =>
    exterior_ι_anticomm (b i) (b j)
  have h0 : b ⟨0, by decide⟩ = b 0 := rfl
  have h1 : b ⟨1, by decide⟩ = b 1 := rfl
  have h2 : b ⟨2, by decide⟩ = b 2 := rfl
  fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> dsimp only <;> simp only [h0, h1, h2]
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 1 0, mul_neg, ← mul_assoc, hsq 0, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 1, mul_zero, zero_smul]⟩
  · exact ⟨1, by rw [one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 2 0, mul_neg, ← mul_assoc, hsq 0, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [mul_assoc, hswap 2 1, mul_neg, ← mul_assoc, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hsq 2, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 0, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 0 1, mul_neg, ← mul_assoc, hsq 1, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [hswap 1 0, neg_mul, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨1, by rw [mul_assoc, hswap 2 0, mul_neg, ← mul_assoc, hswap 1 0, neg_mul, neg_neg, one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 2 1, mul_neg, ← mul_assoc, hsq 1, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 2, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 0, mul_zero, zero_smul]⟩
  · exact ⟨1, by rw [hswap 2 0, neg_mul, mul_assoc, hswap 2 1, mul_neg, neg_neg, ← mul_assoc, one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 0 2, mul_neg, ← mul_assoc, hsq 2, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [hswap 2 1, neg_mul, mul_assoc, hswap 2 0, mul_neg, neg_neg, ← mul_assoc,
        hswap 1 0, neg_mul, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hsq 1, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 1 2, mul_neg, ← mul_assoc, hsq 2, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩

/-- Every 3-form over a ring with a rank-3 free Kähler module is a scalar multiple of `vol3 b`! -/
lemma deRhamModule_three_eq_smul_vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (ω : deRhamModule K A 3) :
    ω = topCoord3 b ω • vol3 b := by
  have hex : ∃ c : A, ω = c • vol3 b := by
    have hmem : ω.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 3)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.2
    suffices h : ∀ x : DeRhamAlg K A, x ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 3)) →
        ∃ c : A, x = c • (vol3 b).1 by
      obtain ⟨c, hc⟩ := h ω.1 hmem
      exact ⟨c, Subtype.ext hc⟩
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      have hv : ∀ r : Fin 3, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simpa [Module.Basis.coord_apply] using (b.sum_repr (v r)).symm
      have hι : ExteriorAlgebra.ιMulti A 3 v =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
            (b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2)) •
              (ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) * ExteriorAlgebra.ι A (b j₂)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc]
        conv_lhs => rw [hv 0, hv 1, hv 2]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      rw [hι]
      choose c hc using fun j₀ j₁ j₂ : Fin 3 => exterior_triple_eq_det_vol b j₀ j₁ j₂
      refine ⟨∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
          b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2) * c j₀ j₁ j₂, ?_⟩
      simp_rw [Finset.sum_smul, mul_smul, ← hc]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
    · rintro a x _ ⟨c, rfl⟩
      exact ⟨a * c, (mul_smul a c _).symm⟩
  obtain ⟨c, rfl⟩ := hex
  rw [map_smul, topCoord3_vol3, smul_eq_mul, mul_one]

/-- Every 4-form over a ring with a rank-3 free Kähler module vanishes identically! -/
lemma deRhamModule_four_subsingleton_of_basis3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) :
    Subsingleton (deRhamModule K A 4) := by
  have hzero : ∀ ω : deRhamModule K A 4, ω = 0 := by
    intro ω
    apply Subtype.ext
    have hmem : ω.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 4)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      have hv : ∀ r : Fin 4, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simpa [Module.Basis.coord_apply] using (b.sum_repr (v r)).symm
      have hι : ExteriorAlgebra.ιMulti A 4 v =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
            (b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2) * b.coord j₃ (v 3)) •
              (ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) *
                ExteriorAlgebra.ι A (b j₂) * ExteriorAlgebra.ι A (b j₃)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, ← mul_assoc]
        conv_lhs => rw [hv 0, hv 1, hv 2, hv 3]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₃ _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      rw [hι]
      refine Finset.sum_eq_zero fun j₀ _ => Finset.sum_eq_zero fun j₁ _ =>
        Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun j₃ _ => ?_
      have h4 : ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) *
          ExteriorAlgebra.ι A (b j₂) * ExteriorAlgebra.ι A (b j₃) = 0 := by
        obtain ⟨c, hc⟩ := exterior_triple_eq_det_vol b j₀ j₁ j₂
        rw [hc, smul_mul_assoc]
        have hvol_mul : (vol3 b).1 * ExteriorAlgebra.ι A (b j₃) = 0 := by
          dsimp only [vol3]
          have hsq : ∀ j : Fin 3, ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b j) = 0 := fun j =>
            ExteriorAlgebra.ι_sq_zero (b j)
          have hswap : ∀ i j : Fin 3,
              ExteriorAlgebra.ι A (b i) * ExteriorAlgebra.ι A (b j) =
                -(ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b i)) := fun i j =>
            exterior_ι_anticomm (b i) (b j)
          have h0 : b ⟨0, by decide⟩ = b 0 := rfl
          have h1 : b ⟨1, by decide⟩ = b 1 := rfl
          have h2 : b ⟨2, by decide⟩ = b 2 := rfl
          fin_cases j₃ <;> dsimp only <;> simp only [h0, h1, h2]
          · calc ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 0)
                = ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * (-(ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 2))) := by
                  rw [mul_assoc, hswap 2 0]
              _ = -(ExteriorAlgebra.ι A (b 0) * (ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 0)) * ExteriorAlgebra.ι A (b 2)) := by
                  simp only [mul_neg, mul_assoc]
              _ = -(ExteriorAlgebra.ι A (b 0) * (-(ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1))) * ExteriorAlgebra.ι A (b 2)) := by
                  rw [hswap 1 0]
              _ = 0 := by simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc, hsq 0, zero_mul]
          · calc ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 1)
                = ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * (-(ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2))) := by
                  rw [mul_assoc, hswap 2 1]
              _ = -(ExteriorAlgebra.ι A (b 0) * (ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 1)) * ExteriorAlgebra.ι A (b 2)) := by
                  simp only [mul_neg, mul_assoc]
              _ = 0 := by rw [hsq 1, mul_zero, zero_mul, neg_zero]
          · rw [mul_assoc, hsq 2, mul_zero]
        rw [hvol_mul, smul_zero]
      rw [h4, smul_zero]
    · rfl
    · intro x y _ _ hx hy; rw [hx, hy]; exact add_zero _
    · intro a x _ hx; rw [hx]; exact smul_zero a
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- Free `Fin 3`-basis of `Ω¹_{A/K}` on ANY principal localization `f : K[t₀,t₁,t₂] →ₐ[K] A`! -/
def kaehlerBasisOfLoc3 {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A) (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A) :
    Module.Basis (Fin 3) A (KaehlerDifferential K A) := by
  let R := MvPolynomial (Fin 3) K
  letI : Algebra R A := f.toRingHom.toAlgebra
  haveI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  haveI : IsLocalization.Away g A := hloc
  haveI : Algebra.FormallyEtale R A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  exact ((poly3KaehlerBasis K).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A)

lemma kaehlerBasisOfLoc3_apply {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A) (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A) (k : Fin 3) :
    kaehlerBasisOfLoc3 f g hloc k = KaehlerDifferential.D K A (f (MvPolynomial.X k)) := by
  let R := MvPolynomial (Fin 3) K
  letI : Algebra R A := f.toRingHom.toAlgebra
  haveI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  haveI : IsLocalization.Away g A := hloc
  haveI : Algebra.FormallyEtale R A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A)
    (((poly3KaehlerBasis K).baseChange A) k) = _
  rw [Module.Basis.baseChange_apply, poly3KaehlerBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

/-- Laurent polynomial ring in 3 variables `K[t₀^{±1}, t₁^{±1}, t₂^{±1}]`. -/
abbrev Laurent3 (K : Type u) [Semiring K] := AddMonoidAlgebra K (Fin 3 → ℤ)

private lemma laurent3_as_sum {K : Type u} [Semiring K] (f : Laurent3 K) :
    f = ∑ e ∈ f.coeff.support, AddMonoidAlgebra.single e (f.coeff e) := by
  ext e
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases h : e ∈ f.coeff.support
  · rw [Finset.sum_eq_single e]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro e' _ hne; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd h hnot
  · rw [Finsupp.notMem_support_iff.mp h]
    exact (Finset.sum_eq_zero fun e' he' => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact h he')]).symm

/-- Coordinate generators `t_k` and `t_k⁻¹` in `Laurent3 K`. -/
def laurent3T (K : Type u) [CommRing K] (k : Fin 3) : Laurent3 K :=
  AddMonoidAlgebra.single (Pi.single k 1) 1

def laurent3TInv (K : Type u) [CommRing K] (k : Fin 3) : Laurent3 K :=
  AddMonoidAlgebra.single (-Pi.single k 1) 1

lemma laurent3T_mul_inv (K : Type u) [CommRing K] (k : Fin 3) :
    laurent3T K k * laurent3TInv K k = 1 := by
  rw [laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  exact AddMonoidAlgebra.one_def.symm

lemma laurent3T_isUnit (K : Type u) [CommRing K] (k : Fin 3) :
    IsUnit (laurent3T K k) :=
  isUnit_iff_exists_inv.mpr ⟨laurent3TInv K k, laurent3T_mul_inv K k⟩

/-- Canonical `K`-algebra inclusion `K[t₀, t₁, t₂] →ₐ[K] Laurent3 K`. -/
def polyToLaurent3 (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] Laurent3 K :=
  MvPolynomial.aeval (laurent3T K)

lemma polyToLaurent3_X (K : Type u) [CommRing K] (k : Fin 3) :
    polyToLaurent3 K (MvPolynomial.X k) = laurent3T K k :=
  MvPolynomial.aeval_X _ k

lemma polyToLaurent3_monomial (K : Type u) [CommRing K] (m : Fin 3 →₀ ℕ) (c : K) :
    polyToLaurent3 K (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) c := by
  rw [polyToLaurent3, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hpow : ∀ (k : Fin 3) (n : ℕ),
      (laurent3T K k) ^ n = AddMonoidAlgebra.single (Pi.single k (n : ℤ)) 1 := fun k n => by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, Pi.single_zero]
      exact AddMonoidAlgebra.one_def
    | succ n ih =>
      rw [pow_succ, ih, laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; funext j; by_cases hj : j = k
      · subst hj; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hj]
  have hprod : ∏ k : Fin 3, (laurent3T K k) ^ m k =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) 1 := by
    rw [Fin.prod_univ_three, hpow, hpow, hpow,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    congr 1; funext j; fin_cases j <;> simp [Pi.single_apply]
  rw [hprod]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma polyToLaurent3_injective (K : Type u) [CommRing K] :
    Function.Injective (polyToLaurent3 K) := by
  intro p q hpq
  ext m
  have h := congrArg (fun f : Laurent3 K => f.coeff (fun k : Fin 3 => (m k : ℤ))) hpq
  have heval : ∀ r : MvPolynomial (Fin 3) K,
      (polyToLaurent3 K r).coeff (fun k : Fin 3 => (m k : ℤ)) = r.coeff m := fun r => by
    conv_lhs => rw [r.as_sum]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single m]
    · rw [polyToLaurent3_monomial, AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_same
    · intro m' _ hne
      rw [polyToLaurent3_monomial, AddMonoidAlgebra.coeff_single]
      refine Finsupp.single_eq_of_ne (fun heq => hne ?_)
      ext k; exact Int.ofNat.inj (congrFun heq k).symm
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]; rfl
  rw [heval p, heval q] at h
  exact h

/-- `Laurent3 K` is `IsLocalization.Away (X 0 * X 1 * X 2)` over `K[t₀, t₁, t₂]`! -/
lemma isLocalization_laurent3 (K : Type u) [CommRing K] :
    letI := (polyToLaurent3 K).toRingHom.toAlgebra
    IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K)
      (Laurent3 K) := by
  letI : Algebra (MvPolynomial (Fin 3) K) (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n))
    rw [map_pow, map_mul, map_mul, polyToLaurent3_X, polyToLaurent3_X, polyToLaurent3_X]
    exact ((laurent3T_isUnit K 0).mul (laurent3T_isUnit K 1)).mul (laurent3T_isUnit K 2) |>.pow n
  · intro f
    let M : ℕ := f.coeff.support.sup fun e => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs
    have hM : ∀ e ∈ f.coeff.support, ∀ k : Fin 3, 0 ≤ e k + (M : ℤ) := fun e he k => by
      have hle : (e 0).natAbs + (e 1).natAbs + (e 2).natAbs ≤ M :=
        Finset.le_sup (f := fun e : Fin 3 → ℤ => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs) he
      have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      have hk : (e k).natAbs ≤ M := by fin_cases k <;> dsimp only <;> simp only [h0, h1, h2] <;> omega
      omega
    let g : MvPolynomial (Fin 3) K :=
      ∑ e ∈ f.coeff.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun k : Fin 3 => (e k + (M : ℤ)).toNat) (f.coeff e)
    refine ⟨⟨g, ⟨(MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M, ⟨M, rfl⟩⟩⟩, ?_⟩
    change f * polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M) =
      polyToLaurent3 K g
    have hpowM : polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M) =
        AddMonoidAlgebra.single (fun _ : Fin 3 => (M : ℤ)) 1 := by
      have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ M =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => M) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three, map_one, one_mul]
        change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M =
          MvPolynomial.X 0 ^ M * MvPolynomial.X 1 ^ M * MvPolynomial.X 2 ^ M
        ring
      rw [hm, polyToLaurent3_monomial]; rfl
    rw [hpowM]
    conv_lhs => rw [laurent3_as_sum f]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [polyToLaurent3_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext k
    change e k + (M : ℤ) = ((e k + (M : ℤ)).toNat : ℤ)
    exact (Int.toNat_of_nonneg (hM e he k)).symm
  · intro a b hab
    exact ⟨1, by simp [polyToLaurent3_injective K hab]⟩

/-- Free `Fin 3`-basis `{dt₀, dt₁, dt₂}` of `Ω¹_{Laurent3 K / K}`! -/
def laurent3Basis (K : Type u) [Field K] :
    Module.Basis (Fin 3) (Laurent3 K) (KaehlerDifferential K (Laurent3 K)) :=
  kaehlerBasisOfLoc3 (polyToLaurent3 K) (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)
    (isLocalization_laurent3 K)

lemma laurent3Basis_apply (K : Type u) [Field K] (k : Fin 3) :
    laurent3Basis K k = KaehlerDifferential.D K (Laurent3 K) (laurent3T K k) :=
  (kaehlerBasisOfLoc3_apply (polyToLaurent3 K) _ (isLocalization_laurent3 K) k).trans
    (by rw [polyToLaurent3_X])

/-- Coordinate partial derivative `∂_k : Laurent3 K →ₗ[K] Laurent3 K`. -/
def laurent3Pderiv (K : Type u) [Field K] (k : Fin 3) : Laurent3 K →ₗ[K] Laurent3 K where
  toFun f := (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
  map_add' f g := by simp [map_add]
  map_smul' c f := by
    change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (c • f)) =
      c • (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
    rw [show KaehlerDifferential.D K (Laurent3 K) (c • f) =
        c • KaehlerDifferential.D K (Laurent3 K) f from
      LinearMap.map_smul (KaehlerDifferential.D K (Laurent3 K)).toLinearMap c f]
    exact ((laurent3Basis K).coord k).map_smul_of_tower c _

lemma laurent3Pderiv_mul (K : Type u) [Field K] (k : Fin 3) (f g : Laurent3 K) :
    laurent3Pderiv K k (f * g) = f * laurent3Pderiv K k g + g * laurent3Pderiv K k f := by
  simp only [laurent3Pderiv, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, map_add,
    map_smul, smul_eq_mul]

lemma laurent3Pderiv_one (K : Type u) [Field K] (k : Fin 3) :
    laurent3Pderiv K k 1 = 0 := by
  simp [laurent3Pderiv]

lemma laurent3Pderiv_T (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3T K j) = if j = k then 1 else 0 := by
  change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (laurent3T K j)) = _
  rw [← laurent3Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma laurent3Pderiv_TInv (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3TInv K j) =
      if j = k then -(laurent3TInv K k ^ 2) else 0 := by
  have h0 : laurent3Pderiv K k (laurent3T K j * laurent3TInv K j) = 0 := by
    rw [laurent3T_mul_inv, laurent3Pderiv_one]
  rw [laurent3Pderiv_mul, laurent3Pderiv_T] at h0
  have h1 := congrArg (laurent3TInv K j * ·) h0
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm (laurent3TInv K j) (laurent3T K j),
      laurent3T_mul_inv, one_mul] at h1
  split_ifs at h1 ⊢ with hjk
  · subst hjk
    rw [mul_one] at h1
    rw [sq]; exact eq_neg_of_add_eq_zero_left h1
  · rw [mul_zero, mul_zero, add_zero] at h1; exact h1

lemma laurent3Pderiv_single (K : Type u) [Field K] (k : Fin 3) (e : Fin 3 → ℤ) (c : K) :
    laurent3Pderiv K k (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (e - Pi.single k 1) ((e k : K) * c) := by
  have hzpow : ∀ (j : Fin 3) (n : ℤ),
      laurent3Pderiv K k (AddMonoidAlgebra.single (Pi.single j n) 1) =
        if j = k then AddMonoidAlgebra.single (Pi.single k (n - 1)) (n : K) else 0 := fun j n => by
    have hnat : ∀ m : ℕ,
        laurent3Pderiv K k (AddMonoidAlgebra.single (Pi.single j (m : ℤ)) 1) =
          if j = k then AddMonoidAlgebra.single (Pi.single k ((m : ℤ) - 1)) (m : K) else 0 := fun m => by
      induction m with
      | zero =>
        simp only [Nat.cast_zero, Pi.single_zero, AddMonoidAlgebra.single_zero, ite_self]
        rw [show AddMonoidAlgebra.single (0 : Fin 3 → ℤ) (1 : K) = 1 from AddMonoidAlgebra.one_def.symm,
            laurent3Pderiv_one]
      | succ m ih =>
        have hstep : AddMonoidAlgebra.single (Pi.single j ((m + 1 : ℕ) : ℤ)) (1 : K) =
            AddMonoidAlgebra.single (Pi.single j (m : ℤ)) 1 * laurent3T K j := by
          rw [laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 1; funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hr]
        rw [hstep, laurent3Pderiv_mul, ih, laurent3Pderiv_T]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, laurent3T, AddMonoidAlgebra.single_mul_single, one_mul]
          have hadd : (Pi.single j (1 : ℤ) : Fin 3 → ℤ) + Pi.single j ((m : ℤ) - 1) = Pi.single j (m : ℤ) := by
            funext r; by_cases hr : r = j <;> simp [Pi.single_apply, hr]
          have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
          rw [hadd, hsub, ← AddMonoidAlgebra.single_add, Nat.cast_add, Nat.cast_one, add_comm]
        · simp
    cases n with
    | ofNat m => simpa [Int.ofNat_eq_natCast] using hnat m
    | negSucc m =>
      have hneg : AddMonoidAlgebra.single (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) (1 : K) *
          AddMonoidAlgebra.single (Pi.single j ((m + 1 : ℕ) : ℤ) : Fin 3 → ℤ) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        have h0 : (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) + Pi.single j ((m + 1 : ℕ) : ℤ) = 0 := by
          funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same, Int.negSucc_eq]
          · simp [Pi.single_eq_of_ne hr]
        rw [h0]; exact AddMonoidAlgebra.one_def.symm
      have h0 := congrArg (laurent3Pderiv K k) hneg
      rw [laurent3Pderiv_one, laurent3Pderiv_mul, hnat (m + 1)] at h0
      have h1 := congrArg (AddMonoidAlgebra.single (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) (1 : K) * ·) h0
      rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, hneg, one_mul] at h1
      split_ifs at h1 ⊢ with hjk
      · subst hjk
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, one_mul] at h1
        have hsum : ((Pi.single j (Int.negSucc m) : Fin 3 → ℤ) +
            (Pi.single j (Int.negSucc m) : Fin 3 → ℤ)) + Pi.single j (((m + 1 : ℕ) : ℤ) - 1) =
            Pi.single j (Int.negSucc m - 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same, Int.negSucc_eq]; ring
          · simp [Pi.single_eq_of_ne hr]
        rw [hsum] at h1
        have heq := eq_neg_of_add_eq_zero_right h1
        rw [heq, ← AddMonoidAlgebra.single_neg]
        congr 1; simp [Int.negSucc_eq]
      · simp only [mul_zero, zero_add] at h1; exact h1
  have hdecomp : AddMonoidAlgebra.single e c =
      c • (AddMonoidAlgebra.single (Pi.single 0 (e 0)) 1 *
        AddMonoidAlgebra.single (Pi.single 1 (e 1)) 1 *
        AddMonoidAlgebra.single (Pi.single 2 (e 2)) 1) := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    congr 1; funext j; fin_cases j <;> simp [Pi.single_apply]
  rw [hdecomp, map_smul, laurent3Pderiv_mul, laurent3Pderiv_mul, hzpow, hzpow, hzpow]
  have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases k <;> dsimp only <;> simp only [hk0, hk1, hk2]
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add, add_zero,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp [Pi.single_apply]
    · ring
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add, add_zero,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp [Pi.single_apply]
    · ring
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add, add_zero,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp [Pi.single_apply]
    · ring

/-- Every coordinate partial derivative on `Laurent3 K` has `(-1, -1, -1)`-coefficient equal to `0`! -/
lemma laurent3Pderiv_coeff_neg_one (K : Type u) [Field K] (k : Fin 3) (f : Laurent3 K) :
    (laurent3Pderiv K k f).coeff (fun _ => -1) = 0 := by
  conv_lhs => rw [laurent3_as_sum f]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [laurent3Pderiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with heq
  · have hk : e k = 0 := by
      have h := congrFun heq k
      simp only [Pi.sub_apply, Pi.single_eq_same] at h
      omega
    simp [hk]
  · rfl

/-- **Laurent 3-Torus Residue `laurent3Residue : Ω³(Laurent3 K) →ₗ[K] K`**, extracting the
`t₀⁻¹ t₁⁻¹ t₂⁻¹` coefficient of `topCoord3 (laurent3Basis K) ω`! -/
def laurent3Residue (K : Type u) [Field K] : deRhamModule K (Laurent3 K) 3 →ₗ[K] K where
  toFun ω := (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1)
  map_add' ω₁ ω₂ := by simp [map_add]
  map_smul' c ω := by
    change (topCoord3 (laurent3Basis K) (c • ω)).coeff (fun _ => -1) =
      c * (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1)
    rw [show c • ω = algebraMap K (Laurent3 K) c • ω from (algebraMap_smul (Laurent3 K) c ω).symm,
        map_smul]
    change (algebraMap K (Laurent3 K) c * topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1) = _
    rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma laurent3Residue_apply (K : Type u) [Field K] (ω : deRhamModule K (Laurent3 K) 3) :
    laurent3Residue K ω = (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1) := rfl

lemma laurent3Residue_smul_vol3 (K : Type u) [Field K] (f : Laurent3 K) :
    laurent3Residue K (f • vol3 (laurent3Basis K)) = f.coeff (fun _ => -1) := by
  rw [laurent3Residue_apply, map_smul, topCoord3_vol3, smul_eq_mul, mul_one]

/-- Exactness of `laurent3Residue`: it vanishes identically on all exact 3-forms `d(Ω²)`! -/
theorem laurent3Residue_diff_eq_zero (K : Type u) [Field K] (η : deRhamModule K (Laurent3 K) 2) :
    laurent3Residue K (deRhamDiff K (Laurent3 K) 2 η) = 0 := by
  let L := Laurent3 K
  let b := laurent3Basis K
  have hbase_mem : ∀ i j : Fin 3,
      ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) ∈ ⋀[L]^2 (KaehlerDifferential K L) := by
    intro i j
    have h := SetLike.mem_coe.mp (ExteriorAlgebra.ιMulti_range L 2 ⟨![b i, b j], rfl⟩)
    simpa only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h
  have hterm : ∀ (f : L) (i j : Fin 3),
      laurent3Residue K (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
        hbase_mem i j⟩)) = 0 := fun f i j => by
    have hdiff_coe : (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩)).1 =
        ExteriorAlgebra.ι L (KaehlerDifferential.D K L f) * ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) := by
      rw [deRhamDiff_coe]
      change deRhamTotalDiff K L (algebraMap L (DeRhamAlg K L) f *
          (ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j))) = _
      rw [deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, deRhamTotalDiff_mul,
          laurent3Basis_apply, laurent3Basis_apply, deRhamTotalDiff_ι_D, deRhamTotalDiff_ι_D,
          zero_mul, mul_zero, add_zero, mul_zero, add_zero, mul_assoc]
    have hres_eq : topCoord3 b (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩)) =
        Matrix.det (Matrix.of fun r c : Fin 3 =>
          b.coord c (![KaehlerDifferential.D K L f, b i, b j] r)) := by
      have hmem3 : ExteriorAlgebra.ι L (KaehlerDifferential.D K L f) *
          ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) ∈ ⋀[L]^3 (KaehlerDifferential K L) := by
        rw [← hdiff_coe]; exact (deRhamDiff K L 2 _).2
      have hsub : deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩) = ⟨_, hmem3⟩ := Subtype.ext hdiff_coe
      rw [hsub, topCoord3_triple]
    rw [laurent3Residue_apply, hres_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    have hp : ∀ r : Fin 3, (b.repr (KaehlerDifferential.D K L f) r).coeff (fun _ => -1) = 0 :=
      fun r => laurent3Pderiv_coeff_neg_one K r f
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [h0, h1, h2, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_sub, zero_add,
        AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_neg, Finsupp.zero_apply,
        Finsupp.neg_apply, hp, neg_zero]
  have hstep : ∀ (x : DeRhamAlg K L) (hx : x ∈ Submodule.span L (Set.range (ExteriorAlgebra.ιMulti L 2))),
      ∀ (a : L) (hax : a • x ∈ ⋀[L]^2 (KaehlerDifferential K L)),
        laurent3Residue K (deRhamDiff K L 2 ⟨a • x, hax⟩) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩ a hax
      have hv : ∀ r : Fin 2, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simpa [Module.Basis.coord_apply] using (b.sum_repr (v r)).symm
      have hι : a • ExteriorAlgebra.ιMulti L 2 v =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (a * b.coord i (v 0) * b.coord j (v 1)) • (ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one]
        conv_lhs => rw [hv 0, hv 1]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      have hsum_eq : (⟨a • ExteriorAlgebra.ιMulti L 2 v, hax⟩ : deRhamModule K L 2) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (a * b.coord i (v 0) * b.coord j (v 1)) •
              (⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j), hbase_mem i j⟩ : deRhamModule K L 2) := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hι
      rw [hsum_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ => hterm _ i j
    · intro a hax
      have h0 : (⟨a • (0 : DeRhamAlg K L), hax⟩ : deRhamModule K L 2) = 0 := Subtype.ext (smul_zero a)
      rw [h0, map_zero, map_zero]
    · intro u w hu hw h1 h2 a hax
      have hu2 : a • u ∈ ⋀[L]^2 (KaehlerDifferential K L) :=
        Submodule.smul_mem _ a (by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree])
      have hw2 : a • w ∈ ⋀[L]^2 (KaehlerDifferential K L) :=
        Submodule.smul_mem _ a (by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree])
      have hadd : (⟨a • (u + w), hax⟩ : deRhamModule K L 2) = ⟨a • u, hu2⟩ + ⟨a • w, hw2⟩ :=
        Subtype.ext (smul_add a u w)
      rw [hadd, map_add, map_add, h1 a hu2, h2 a hw2, add_zero]
    · intro r u hu h1 a hax
      have hmul : (⟨a • (r • u), hax⟩ : deRhamModule K L 2) =
          ⟨(a * r) • u, by rw [mul_smul]; exact hax⟩ := Subtype.ext (smul_smul a r u)
      rw [hmul]
      exact h1 (a * r) _
  have hmem : η.1 ∈ Submodule.span L (Set.range (ExteriorAlgebra.ιMulti L 2)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact η.2
  have h1 : (⟨(1 : L) • η.1, by simpa using η.2⟩ : deRhamModule K L 2) = η := Subtype.ext (one_smul L η.1)
  rw [← h1]
  exact hstep η.1 hmem 1 _

end Laurent3Residue

/-! ### Part 4b: Algebraic Residue `resP3` on `H^6_{dR}(ℙ³/K)`, `σ`-Invariance, and Trace `Tr_T` -/

section P3ResidueAndTrace

variable (K : Type u) [Field K] [CharZero K]

lemma p3AwayEquivPoly_symm_dehomog (i : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) K)
    (hP : P ∈ P3Grad K d) :
    (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
      ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP) := by
  have hrhs : p3AwayEquivPoly K i
      (ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP)) = dehomogPoly K i P := by
    change IsLocalization.Away.lift (MvPolynomial.X i)
        (by rw [show (dehomogPoly K i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K i]; exact isUnit_one)
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P _).val = dehomogPoly K i P
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
        IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
  rw [← hrhs]
  exact (p3AwayEquivPoly K i).symm_apply_apply _

/-- `ProjSecAway (p3ZeroEquiv K) (X_i · G)` is `IsLocalization.Away (dehomogPoly K i G)` over `K[t₀,t₁,t₂]`! -/
lemma isLocalization_away_p3XiG (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
    letI := f.toRingHom.toAlgebra
    IsLocalization.Away (dehomogPoly K i G) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
  intro f
  let : Algebra (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
    (HomogeneousLocalization.awayMap (P3Grad K) hG rfl).toAlgebra
  have hloc1 : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
    HomogeneousLocalization.Away.isLocalization_mul (mem_P3Grad_X K i) hG rfl one_ne_zero
  have hg_eq : (p3AwayEquivPoly K i).symm (dehomogPoly K i G) =
      HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG := by
    rw [p3AwayEquivPoly_symm_dehomog K i G hG]
    apply HomogeneousLocalization.val_injective
    simp [ProjSecAway.mk, HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
  let := f.toRingHom.toAlgebra
  have h_alg : ∀ r : MvPolynomial (Fin 3) K,
      algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) r =
        projAwayMapAlg (p3ZeroEquiv K) hG rfl ((p3AwayEquivPoly K i).symm r) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, h_alg]
    change IsUnit (HomogeneousLocalization.awayMap (P3Grad K) hG rfl
      ((p3AwayEquivPoly K i).symm (dehomogPoly K i G)) ^ n)
    rw [hg_eq]
    exact (IsLocalization.Away.algebraMap_isUnit
      (S := HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G))
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)).pow n
  · intro z
    let z' : HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G) := z
    have hz_surj := @IsLocalization.surj _ _
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 z'
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := hz_surj
    let a' : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i) := a
    refine ⟨⟨p3AwayEquivPoly K i a', ⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) ((dehomogPoly K i G) ^ n) =
      algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (p3AwayEquivPoly K i a')
    rw [map_pow, h_alg, h_alg, AlgEquiv.symm_apply_apply]
    change z' * HomogeneousLocalization.awayMap (P3Grad K) hG rfl
        ((p3AwayEquivPoly K i).symm (dehomogPoly K i G)) ^ n =
      HomogeneousLocalization.awayMap (P3Grad K) hG rfl a
    rw [hg_eq]
    rw [map_pow] at ha
    exact ha
  · intro x y hxy
    have hxy' : HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm x) =
        HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm y) := hxy
    have hex := @IsLocalization.exists_of_eq _ _
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 _ _ hxy'
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hex
    refine ⟨⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩, ?_⟩
    apply (p3AwayEquivPoly K i).symm.injective
    rw [map_mul, map_mul, map_pow, hg_eq]
    exact hn

/-- Free `Fin 3`-basis of `Ω¹_{ProjSecAway (X_i · G) / K}` induced by `{d(x_{i.succAbove k} / x_i)}`! -/
def p3AwayXiGBasis (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    Module.Basis (Fin 3) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
      (KaehlerDifferential K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))) :=
  kaehlerBasisOfLoc3
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom)
    (dehomogPoly K i G) (isLocalization_away_p3XiG K i G hG)

lemma p3AwayXiGBasis_apply (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (k : Fin 3) :
    p3AwayXiGBasis K i G hG k =
      KaehlerDifferential.D K _
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
          (MvPolynomial.X (i.succAbove k) * G)
          (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove k)) hG)) := by
  rw [p3AwayXiGBasis, kaehlerBasisOfLoc3_apply]
  congr 1
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, show (MvPolynomial.X k : MvPolynomial (Fin 3) K) =
      dehomogPoly K i (MvPolynomial.X (i.succAbove k)) from (dehomogPoly_X_succAbove K i k).symm,
      p3AwayEquivPoly_symm_dehomog K i _ (mem_P3Grad_X K (i.succAbove k))]
  apply HomogeneousLocalization.val_injective
  change (projAwayMapAlg (p3ZeroEquiv K) hG rfl
      (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) 1 (MvPolynomial.X (i.succAbove k)) _)).val =
    (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
      (MvPolynomial.X (i.succAbove k) * G) _).val
  rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  simp only [pow_one]

def awayEquivOfEq {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst h; exact RingEquiv.refl _

lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

lemma away_cast_map_mk {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] (φ : 𝒜 →+*ᵍ 𝒜)
    {d : ℕ} {f y : A} (hf : f ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (hfy : φ f = y)
    {n : ℕ} (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := 𝒜) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk 𝒜 hy n (φ a) (φ.map_mem ha) := by
  subst hfy
  apply HomogeneousLocalization.val_injective
  simp [awayEquivOfEq, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (U : Fin (n + 1 + 1) → α) :
    (⨅ k : Fin (n + 1 + 1), U k) = U 0 ⊓ ⨅ k : Fin (n + 1), U k.succ := by
  refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun k => iInf_le U k.succ)) ?_
  refine le_iInf fun k => Fin.cases inf_le_left (fun k' => inf_le_right.trans (iInf_le (fun j => U j.succ) k')) k

lemma iInf_fin_one {α : Type*} [CompleteLattice α] (U : Fin 1 → α) :
    (⨅ k : Fin 1, U k) = U 0 :=
  le_antisymm (iInf_le U 0) (le_iInf fun k => by rw [Fin.eq_zero k])

private lemma deRhamMap_algEquiv_injective {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    Function.Injective (deRhamMap e.toAlgHom p) := by
  intro x y hxy
  have h := congrArg (deRhamMap e.symm.toAlgHom p) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp] at h
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext a; exact e.symm_apply_apply a
  simpa [hid, deRhamMap_id] using h

private lemma deRhamSecRes_of_eq_injective {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) (p : ℕ) :
    Function.Injective (deRhamSecRes sX (le_of_eq h) p) := by
  intro x y hxy
  have h' := congrArg (deRhamSecRes sX (le_of_eq h.symm) p) hxy
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h'

/-- Standard 4-tuple `(0, 1, 2, 3)` typed as `Fin 4 → Fin (p3StdCover K).m` so `(p3StdCover K).inter`
stays type-correct under `implicit` transparency. -/
def p3Id4 (K : Type u) [CommRing K] : Fin 4 → Fin (p3StdCover K).m := fun k => ⟨k.1, k.2⟩

/-- Degree-3 polynomial `x₁ x₂ x₃`. -/
private abbrev x123Poly : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

private lemma x123Poly_mem : x123Poly K ∈ P3Grad K 3 := by
  have h1 := SetLike.mul_mem_graded (mem_P3Grad_X K 1) (mem_P3Grad_X K 2)
  exact SetLike.mul_mem_graded h1 (mem_P3Grad_X K 3)

private lemma x0123Poly_mem : MvPolynomial.X 0 * x123Poly K ∈ P3Grad K 4 :=
  SetLike.mul_mem_graded (mem_P3Grad_X K 0) (x123Poly_mem K)

private lemma p3StdCover_inter_id_eq :
    (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K) := by
  change (⨅ k : Fin 4, Proj.basicOpen (P3Grad K) (MvPolynomial.X k)) = _
  rw [fin_iInf_succ, fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    ← Proj.basicOpen_mul, x123Poly, mul_assoc]

/-- Canonical `K`-algebra isomorphism `ProjSecAway (p3ZeroEquiv K) (x₀ · (x₁ x₂ x₃)) ≃ₐ[K] Laurent3 K`! -/
def p3Away0123EquivLaurent3 :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) ≃ₐ[K] Laurent3 K := by
  let R := MvPolynomial (Fin 3) K
  let f0 : R →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) :=
    (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl).comp (p3AwayEquivPoly K 0).symm.toAlgHom
  letI : Algebra R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := f0.toRingHom.toAlgebra
  letI : Algebra R (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
  have hdehom : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [x123Poly, map_mul,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      dehomogPoly_X_succAbove]
  haveI hloc1 : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := by
    rw [← hdehom]
    exact isLocalization_away_p3XiG K 0 (x123Poly K) (x123Poly_mem K)
  haveI hloc2 : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
      (Laurent3 K) := isLocalization_laurent3 K
  haveI : IsScalarTower K R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) :=
    IsScalarTower.of_algebraMap_eq fun c => (f0.commutes c).symm
  haveI : IsScalarTower K R (Laurent3 K) :=
    IsScalarTower.of_algebraMap_eq fun c => ((polyToLaurent3 K).commutes c).symm
  exact (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R))
    (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) (Laurent3 K)).restrictScalars K

lemma p3Away0123EquivLaurent3_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Away0123EquivLaurent3 K (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := by
  let R := MvPolynomial (Fin 3) K
  let f0 : R →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) :=
    (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl).comp (p3AwayEquivPoly K 0).symm.toAlgHom
  have hf0_eval : ∀ r : R, p3Away0123EquivLaurent3 K (f0 r) = polyToLaurent3 K r := fun r => by
    let : Algebra R (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := f0.toRingHom.toAlgebra
    let : Algebra R (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
    have hdehom_loc : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      simp only [x123Poly, map_mul,
        show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
        dehomogPoly_X_succAbove]
    haveI : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) := by
      rw [← hdehom_loc]
      exact isLocalization_away_p3XiG K 0 (x123Poly K) (x123Poly_mem K)
    haveI : IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R)
        (Laurent3 K) := isLocalization_laurent3 K
    exact (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R))
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)) (Laurent3 K)).commutes r
  have hdehom_x123 : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [x123Poly, map_mul,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      dehomogPoly_X_succAbove]
  have hmul : ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha *
      f0 ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n) =
      f0 (dehomogPoly K 0 a) := by
    rw [map_pow, ← hdehom_x123]
    have hf0_dehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d),
        f0 (dehomogPoly K 0 P) =
          ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) d (P * x123Poly K ^ d) (by
            have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded d (x123Poly_mem K))
            rwa [show d + d • 3 = d • 4 by simp only [smul_eq_mul]; ring] at h1) := fun P hP => by
      dsimp only [f0]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, p3AwayEquivPoly_symm_dehomog K 0 P hP]
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) rfl
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K 0) _ P _)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) _ (P * x123Poly K ^ _) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [hf0_dehom (x123Poly K) (x123Poly_mem K), hf0_dehom a ha]
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_pow, ProjSecAway.mk, ProjSecAway.mk, ProjSecAway.mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      mul_pow, smul_eq_mul, ← pow_mul]
    ring
  have hmap := congrArg (p3Away0123EquivLaurent3 K) hmul
  rw [map_mul, hf0_eval, hf0_eval] at hmap
  have hpowL : polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n) =
      AddMonoidAlgebra.single (fun _ : Fin 3 => (n : ℤ)) 1 := by
    have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : R) ^ n =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => n) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, map_one, one_mul]
      change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n =
        MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ n * MvPolynomial.X 2 ^ n
      ring
    rw [hm, polyToLaurent3_monomial]; rfl
  have hcancel : AddMonoidAlgebra.single (fun _ : Fin 3 => (n : ℤ)) (1 : K) *
      AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) (1 : K) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin 3 => (n : ℤ)) + (fun _ : Fin 3 => -(n : ℤ)) = 0 := by
      funext _; simp
    rw [h0]; exact AddMonoidAlgebra.one_def.symm
  have hres := congrArg (· * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) (1 : K)) hmap
  rw [hpowL, mul_assoc, hcancel, mul_one] at hres
  exact hres

/-- Wrapper for `projBasicOpenSecEquiv` typed with `Sec (sP3 K)` so `.trans (secEquivOfEq (sP3 K) _)`
stays type-correct under `implicit` transparency. -/
private def p3BasicEquiv {m : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f ∈ P3Grad K m) (hm : 0 < m) :
    ProjSecAway (p3ZeroEquiv K) f ≃ₐ[K] Sec (sP3 K) (Proj.basicOpen (P3Grad K) f) :=
  projBasicOpenSecEquiv (p3ZeroEquiv K) hf hm

private lemma p3BasicEquiv_res {m n : ℕ} {f g x : MvPolynomial (Fin 4) K}
    (hf : f ∈ P3Grad K m) (hm : 0 < m) (hg : g ∈ P3Grad K n) (hx : x = f * g)
    (hle : Proj.basicOpen (P3Grad K) x ≤ Proj.basicOpen (P3Grad K) f)
    (z : ProjSecAway (p3ZeroEquiv K) f) :
    secRes (sP3 K) hle (p3BasicEquiv K hf hm z) =
      p3BasicEquiv K (hx ▸ SetLike.mul_mem_graded hf hg) (by omega)
        (projAwayMapAlg (p3ZeroEquiv K) hg hx z) :=
  projBasicOpenSecEquiv_res (p3ZeroEquiv K) hf hm hg hx hle z

/-- Canonical `K`-algebra isomorphism `Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) ≃ₐ[K] Laurent3 K`! -/
def p3Open0123EquivLaurent3 :
    Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) ≃ₐ[K] Laurent3 K :=
  ((secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)).trans
    (p3BasicEquiv K (x0123Poly_mem K) (by omega)).symm).trans
    (p3Away0123EquivLaurent3 K)

lemma p3Open0123EquivLaurent3_apply_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (projBasicOpenSecEquiv (p3ZeroEquiv K) (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := by
  have h1 : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      p3BasicEquiv K (x0123Poly_mem K) (by omega)
        (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) := by
    change (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K).symm)).comp
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) _ = _
    rw [secRes_comp, secRes_id]; rfl
  change p3Open0123EquivLaurent3 K
      (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) = _
  dsimp only [p3Open0123EquivLaurent3]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_apply]
  exact p3Away0123EquivLaurent3_mk K n a ha

private lemma p3Open0123EquivLaurent3_apply_basic_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 :=
  p3Open0123EquivLaurent3_apply_mk K n a ha

/-- Raw residue functional on Čech–de Rham 6-cochains of `ℙ³` over `p3StdCover K`. -/
def resP3Raw : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 6 →ₗ[K] K where
  toFun c := laurent3Residue K
    (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c 3 3 ⟨rfl⟩ (p3Id4 K)))
  map_add' c₁ c₂ := by
    change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c₁ 3 3 ⟨rfl⟩ (p3Id4 K) + c₂ 3 3 ⟨rfl⟩ (p3Id4 K))) = _
    rw [map_add, map_add]
  map_smul' r c := by
    change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (r • c 3 3 ⟨rfl⟩ (p3Id4 K))) = _
    rw [map_smul, map_smul]; rfl

/-- Helper: `p3Away0123EquivLaurent3` sends every homogeneous fraction `a / (x₀ x₁ x₂ x₃)^n`
to a linear combination of monomials `t₀^{m₁ - n} t₁^{m₂ - n} t₂^{m₃ - n}` with `m₀ + m₁ + m₂ + m₃ = 4n`. -/
private lemma polyToLaurent3_dehomog_monomial (m : Fin 4 →₀ ℕ) (c : K) (n : ℕ) :
    polyToLaurent3 K (dehomogPoly K 0 (MvPolynomial.monomial m c)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m ((0 : Fin 4).succAbove k) : ℤ) - (n : ℤ)) c := by
  have hdm : dehomogPoly K 0 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin 3 => m ((0 : Fin 4).succAbove k)) c := by
    rw [dehomogPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succAbove _ (0 : Fin 4),
        chartVar_self, one_pow, one_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [chartVar_succAbove]; rfl
  rw [hdm, polyToLaurent3_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  exact congrArg (fun e => AddMonoidAlgebra.single e c) (funext fun k => by
    change (m ((0 : Fin 4).succAbove k) : ℤ) + -(n : ℤ) = _; ring)

/-- Helper: vanishing criterion for `laurent3Residue` on a Čech face `k : Fin 4` of `D_+(x₀x₁x₂x₃)`. -/
private lemma resP3Raw_face_vanish (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3)
    (i : Fin 4) (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K 2)
    (q : MvPolynomial (Fin 4) K) (hq : q ∈ P3Grad K 1)
    (hmul_eq : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X i * G * q)
    (hopen : (p3StdCover K).inter (p3Id4 K ∘ k.succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G))
    (hvan : ∀ (g : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)),
      laurent3Residue K (deRhamMap ((p3Away0123EquivLaurent3 K).toAlgHom.comp
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq)) 3 (g • vol3 (p3AwayXiGBasis K i G hG))) = 0) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0 := by
  let eFace : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) ≃ₐ[K]
      Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) :=
    (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)).trans
      (secEquivOfEq (sP3 K) hopen.symm)
  let ω0 : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) 3 :=
    deRhamMap eFace.symm.toAlgHom 3 ω
  have hω : deRhamMap eFace.toAlgHom 3 ω0 = ω := by
    have hid : eFace.toAlgHom.comp eFace.symm.toAlgHom = AlgHom.id K _ := by ext a; exact eFace.apply_symm_apply a
    have h1 := LinearMap.congr_fun (deRhamMap_comp eFace.toAlgHom eFace.symm.toAlgHom 3) ω
    exact h1.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hid) ω).trans
      (by rw [deRhamMap_id, LinearMap.id_apply]))
  have hcomp : ((p3Open0123EquivLaurent3 K).toAlgHom.comp
        (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k))).comp
        eFace.toAlgHom =
      (p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq) := by
    refine AlgHom.ext fun z => ?_
    have hres := p3BasicEquiv_res K
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega) hq hmul_eq
      (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul_eq⟩) z
    have h1 : (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k))
        (eFace z) =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z)) := by
      let y : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G)) :=
        p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega) z
      have hcomp1 : (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp
            (secRes (sP3 K) (le_of_eq hopen)) =
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))).comp
            (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul_eq⟩)) := by
        rw [secRes_comp, secRes_comp]
      exact (congrArg (fun φ => φ y) hcomp1).trans
        (congrArg (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) hres)
    change p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) (eFace z)) = _
    rw [h1]
    dsimp only [p3Open0123EquivLaurent3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have hsec_cancel : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z))) =
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z) := by
      let y0 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z)
      have hcomp0 : (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K).symm)).comp
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) = AlgHom.id K _ := by
        rw [secRes_comp, secRes_id]
      exact congrArg (fun φ => φ y0) hcomp0
    rw [hsec_cancel, AlgEquiv.symm_apply_apply]; rfl
  rw [← hω]
  have ha := LinearMap.congr_fun (deRhamMap_comp
    (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)) eFace.toAlgHom 3) ω0
  have hb := LinearMap.congr_fun (deRhamMap_comp (p3Open0123EquivLaurent3 K).toAlgHom
    ((secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp eFace.toAlgHom) 3) ω0
  have hstep : deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
          (deRhamMap eFace.toAlgHom 3 ω0)) =
      deRhamMap ((p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq)) 3 ω0 := by
    have hc : (p3Open0123EquivLaurent3 K).toAlgHom.comp
        ((secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp eFace.toAlgHom) =
        (p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq) :=
      (AlgHom.comp_assoc _ _ _).symm.trans hcomp
    exact (congrArg (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3) ha.symm).trans
      (hb.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hc) ω0))
  rw [hstep, deRhamModule_three_eq_smul_vol3 (p3AwayXiGBasis K i G hG) ω0]
  exact hvan (topCoord3 (p3AwayXiGBasis K i G hG) ω0)

/-- Helper: computing `laurent3Residue (deRhamMap φ 3 (g • vol3 b))` via Jacobian determinant. -/
private lemma resP3Raw_vol_map (i : Fin 4) (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K 2)
    (φ : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) →ₐ[K] Laurent3 K)
    (g : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :
    laurent3Residue K (deRhamMap φ 3 (g • vol3 (p3AwayXiGBasis K i G hG))) =
      (φ g * Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
          (MvPolynomial.X (i.succAbove r) * G)
          (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG))))).coeff
        (fun _ => -1) := by
  rw [deRhamMap_smul, laurent3Residue_apply, map_smul, smul_eq_mul]
  refine congrArg (fun x : Laurent3 K => (φ g * x).coeff (fun _ => -1)) ?_
  let gen : Fin 3 → ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) := fun r =>
    ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
      (MvPolynomial.X (i.succAbove r) * G)
      (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG)
  have hcoe : (deRhamMap φ 3 (vol3 (p3AwayXiGBasis K i G hG))).1 =
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 0))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 1))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 2))) := by
    rw [deRhamMap_coe]
    dsimp only [vol3]
    rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
        p3AwayXiGBasis_apply, p3AwayXiGBasis_apply, p3AwayXiGBasis_apply,
        kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
  have hmem3 : ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 0))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 1))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 2))) ∈
      ⋀[Laurent3 K]^3 (KaehlerDifferential K (Laurent3 K)) := by
    rw [← hcoe]; exact (deRhamMap φ 3 _).2
  have hsub : deRhamMap φ 3 (vol3 (p3AwayXiGBasis K i G hG)) = ⟨_, hmem3⟩ := Subtype.ext hcoe
  rw [hsub, topCoord3_triple]
  congr 1; ext r c
  fin_cases r <;> rfl

private lemma resP3Raw_face0
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ (0 : Fin 4).succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) 0) 3 ω)) = 0 := by
  let G0 : MvPolynomial (Fin 4) K := MvPolynomial.X 2 * MvPolynomial.X 3
  have hG0 : G0 ∈ P3Grad K 2 := SetLike.mul_mem_graded (mem_P3Grad_X K 2) (mem_P3Grad_X K 3)
  have hmul0 : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 1 * G0 * MvPolynomial.X 0 := by
    dsimp only [x123Poly, G0]; ring
  have hopen0 : (p3StdCover K).inter (p3Id4 K ∘ (0 : Fin 4).succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 1 * G0) := by
    change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((0 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (0 : Fin 4).succAbove 0 = 1 from rfl,
      show (0 : Fin 4).succAbove 1 = 2 from rfl,
      show (0 : Fin 4).succAbove 2 = 3 from rfl,
      ← Proj.basicOpen_mul, G0]
  refine resP3Raw_face_vanish K 0 ω 1 G0 hG0 (MvPolynomial.X 0) (mem_P3Grad_X K 0) hmul0 hopen0 fun g => ?_
  let φ0 := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0)
  rw [resP3Raw_vol_map K 1 G0 hG0 φ0 g]
  have hφ0_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 0 ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X 0 ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K 0))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X 0 ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0 _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem0 : ∀ r : Fin 3, MvPolynomial.X ((1 : Fin 4).succAbove r) * G0 ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((1 : Fin 4).succAbove r)) hG0
  have hs0 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 0) * G0) (hmem0 0)) = laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 0) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![2, 0, 1, 1]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 1
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial]
    congr 1; funext j; fin_cases j <;> rfl
  have hs1 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 1) * G0) (hmem0 1)) = laurent3T K 1 * laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 1) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 2, 1]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> rfl
  have hs2 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 2) * G0) (hmem0 2)) = laurent3T K 2 * laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 2) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 1, 2]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 3 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 2
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> rfl
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
          (MvPolynomial.X ((1 : Fin 4).succAbove r) * G0) (hmem0 r)))) =
      AddMonoidAlgebra.single (Pi.single 0 (-4)) (-1) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hs0, hs1, hs2, laurent3Pderiv_mul, laurent3Pderiv_T,
      laurent3Pderiv_TInv, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      zero_add, mul_one]
    have hp4 : -(laurent3TInv K 0 ^ 2) * laurent3TInv K 0 * laurent3TInv K 0 =
        AddMonoidAlgebra.single (Pi.single 0 (-4)) (-1) := by
      rw [sq, neg_mul, neg_mul, laurent3TInv,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_neg]
      congr 1
      · funext j; fin_cases j <;> decide
      · ring
    simpa only [sub_zero, add_zero, zero_mul, mul_zero] using hp4
  rw [hdet]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0)
  have hg_eq : φ0 (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 0 ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := hφ0_mk n a ha
  rw [hg_eq, map_mul, map_pow, dehomogPoly_X_self, one_pow, mul_one]
  conv_lhs => rw [a.as_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg := ha (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
  simp only [Pi.add_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero] at h0 h1 h2
  have hm1 : (m 1 : ℤ) - (n : ℤ) + (-4) = -1 := h0
  have hm2 : (m 2 : ℤ) - (n : ℤ) = -1 := h1
  have hm3 : (m 3 : ℤ) - (n : ℤ) = -1 := h2
  omega

private lemma resP3Raw_face1
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ (1 : Fin 4).succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) 1) 3 ω)) = 0 := by
  let G1 : MvPolynomial (Fin 4) K := MvPolynomial.X 2 * MvPolynomial.X 3
  have hG1 : G1 ∈ P3Grad K 2 := SetLike.mul_mem_graded (mem_P3Grad_X K 2) (mem_P3Grad_X K 3)
  have hmul1 : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 0 * G1 * MvPolynomial.X 1 := by
    dsimp only [x123Poly, G1]; ring
  have hopen1 : (p3StdCover K).inter (p3Id4 K ∘ (1 : Fin 4).succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * G1) := by
    change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((1 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 4).succAbove 0 = 0 from rfl,
      show (1 : Fin 4).succAbove 1 = 2 from rfl,
      show (1 : Fin 4).succAbove 2 = 3 from rfl,
      ← Proj.basicOpen_mul, G1]
  refine resP3Raw_face_vanish K 1 ω 0 G1 hG1 (MvPolynomial.X 1) (mem_P3Grad_X K 1) hmul1 hopen1 fun g => ?_
  let φ1 := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 1) hmul1)
  rw [resP3Raw_vol_map K 0 G1 hG1 φ1 g]
  have hφ1_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ1 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 1 ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 1) hmul1
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X 1 ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K 1))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 1) hmul1
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X 1 ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 1) hmul1 _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem1 : ∀ r : Fin 3, MvPolynomial.X ((0 : Fin 4).succAbove r) * G1 ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((0 : Fin 4).succAbove r)) hG1
  have hgen : ∀ r : Fin 3, φ1 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1) 1
      (MvPolynomial.X ((0 : Fin 4).succAbove r) * G1) (hmem1 r)) = laurent3T K r := fun r => by
    fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hφ1_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 0) * G1 * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 1, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 1 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hφ1_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 1) * G1 * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 2, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hφ1_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 2) * G1 * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 1, 2]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 3 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 1 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 2
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ1 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1) 1
          (MvPolynomial.X ((0 : Fin 4).succAbove r) * G1) (hmem1 r)))) = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hgen, laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  rw [hdet, mul_one]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG1)
  rw [show φ1 (HomogeneousLocalization.Away.mk _ _ n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 1 ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 from hφ1_mk n a ha]
  rw [show a * MvPolynomial.X 1 ^ n = ∑ m ∈ a.support,
      MvPolynomial.monomial (m + Finsupp.single 1 n) (a.coeff m) by
    conv_lhs => rw [a.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]]
  rw [map_sum, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have h0 := congrFun heq 0
  simp only [show ((0 : Fin 4).succAbove 0) = (1 : Fin 4) from rfl,
    Finsupp.add_apply, Finsupp.single_eq_same] at h0
  omega

private lemma resP3Raw_face2
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ (2 : Fin 4).succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) 2) 3 ω)) = 0 := by
  let G2 : MvPolynomial (Fin 4) K := MvPolynomial.X 1 * MvPolynomial.X 3
  have hG2 : G2 ∈ P3Grad K 2 := SetLike.mul_mem_graded (mem_P3Grad_X K 1) (mem_P3Grad_X K 3)
  have hmul2 : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 0 * G2 * MvPolynomial.X 2 := by
    dsimp only [x123Poly, G2]; ring
  have hopen2 : (p3StdCover K).inter (p3Id4 K ∘ (2 : Fin 4).succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * G2) := by
    change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((2 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).succAbove 0 = 0 from rfl,
      show (2 : Fin 4).succAbove 1 = 1 from rfl,
      show (2 : Fin 4).succAbove 2 = 3 from rfl,
      ← Proj.basicOpen_mul, G2]
  refine resP3Raw_face_vanish K 2 ω 0 G2 hG2 (MvPolynomial.X 2) (mem_P3Grad_X K 2) hmul2 hopen2 fun g => ?_
  let φ2 := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 2) hmul2)
  rw [resP3Raw_vol_map K 0 G2 hG2 φ2 g]
  have hφ2_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ2 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 2 ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 2) hmul2
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X 2 ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K 2))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 2) hmul2
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X 2 ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 2) hmul2 _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem2 : ∀ r : Fin 3, MvPolynomial.X ((0 : Fin 4).succAbove r) * G2 ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((0 : Fin 4).succAbove r)) hG2
  have hgen : ∀ r : Fin 3, φ2 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2) 1
      (MvPolynomial.X ((0 : Fin 4).succAbove r) * G2) (hmem2 r)) = laurent3T K r := fun r => by
    fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hφ2_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 0) * G2 * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 1, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 3) * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hφ2_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 1) * G2 * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 2, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 2 * (MvPolynomial.X 1 * MvPolynomial.X 3) * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hφ2_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 2) * G2 * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 1, 2]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 3 * (MvPolynomial.X 1 * MvPolynomial.X 3) * MvPolynomial.X 2 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 2
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ2 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2) 1
          (MvPolynomial.X ((0 : Fin 4).succAbove r) * G2) (hmem2 r)))) = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hgen, laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  rw [hdet, mul_one]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG2)
  rw [show φ2 (HomogeneousLocalization.Away.mk _ _ n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 2 ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 from hφ2_mk n a ha]
  rw [show a * MvPolynomial.X 2 ^ n = ∑ m ∈ a.support,
      MvPolynomial.monomial (m + Finsupp.single 2 n) (a.coeff m) by
    conv_lhs => rw [a.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]]
  rw [map_sum, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have h1 := congrFun heq 1
  simp only [show ((0 : Fin 4).succAbove 1) = (2 : Fin 4) from rfl,
    Finsupp.add_apply, Finsupp.single_eq_same] at h1
  omega

private lemma resP3Raw_face3
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ (3 : Fin 4).succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) 3) 3 ω)) = 0 := by
  let G3 : MvPolynomial (Fin 4) K := MvPolynomial.X 1 * MvPolynomial.X 2
  have hG3 : G3 ∈ P3Grad K 2 := SetLike.mul_mem_graded (mem_P3Grad_X K 1) (mem_P3Grad_X K 2)
  have hmul3 : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 0 * G3 * MvPolynomial.X 3 := by
    dsimp only [x123Poly, G3]; ring
  have hopen3 : (p3StdCover K).inter (p3Id4 K ∘ (3 : Fin 4).succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * G3) := by
    change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((3 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (3 : Fin 4).succAbove 0 = 0 from rfl,
      show (3 : Fin 4).succAbove 1 = 1 from rfl,
      show (3 : Fin 4).succAbove 2 = 2 from rfl,
      ← Proj.basicOpen_mul, G3]
  refine resP3Raw_face_vanish K 3 ω 0 G3 hG3 (MvPolynomial.X 3) (mem_P3Grad_X K 3) hmul3 hopen3 fun g => ?_
  let φ3 := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 3) hmul3)
  rw [resP3Raw_vol_map K 0 G3 hG3 φ3 g]
  have hφ3_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ3 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 3 ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 3) hmul3
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X 3 ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K 3))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 3) hmul3
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X 3 ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 3) hmul3 _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem3 : ∀ r : Fin 3, MvPolynomial.X ((0 : Fin 4).succAbove r) * G3 ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((0 : Fin 4).succAbove r)) hG3
  have hgen : ∀ r : Fin 3, φ3 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3) 1
      (MvPolynomial.X ((0 : Fin 4).succAbove r) * G3) (hmem3 r)) = laurent3T K r := fun r => by
    fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hφ3_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 0) * G3 * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 1, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2) * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hφ3_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 1) * G3 * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 2, 1]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 2 * (MvPolynomial.X 1 * MvPolynomial.X 2) * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hφ3_mk]
      have hmon : MvPolynomial.X ((0 : Fin 4).succAbove 2) * G3 * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 1, 2]) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four, map_one, one_mul]
        change MvPolynomial.X 3 * (MvPolynomial.X 1 * MvPolynomial.X 2) * MvPolynomial.X 3 ^ 1 =
          MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 2
        ring
      rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T]; congr 1; funext j; fin_cases j <;> rfl
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ3 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3) 1
          (MvPolynomial.X ((0 : Fin 4).succAbove r) * G3) (hmem3 r)))) = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hgen, laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  rw [hdet, mul_one]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG3)
  rw [show φ3 (HomogeneousLocalization.Away.mk _ _ n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 3 ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 from hφ3_mk n a ha]
  rw [show a * MvPolynomial.X 3 ^ n = ∑ m ∈ a.support,
      MvPolynomial.monomial (m + Finsupp.single 3 n) (a.coeff m) by
    conv_lhs => rw [a.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]]
  rw [map_sum, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have h2 := congrFun heq 2
  simp only [show ((0 : Fin 4).succAbove 2) = (3 : Fin 4) from rfl,
    Finsupp.add_apply, Finsupp.single_eq_same] at h2
  omega

/-- Helper: vanishing of `laurent3Residue` on all 4 Čech faces `k : Fin 4` of `(p3StdCover K).inter (p3Id4 K)`! -/
private lemma resP3Raw_face_zero (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0 := by
  fin_cases k
  · exact resP3Raw_face0 K ω
  · exact resP3Raw_face1 K ω
  · exact resP3Raw_face2 K ω
  · exact resP3Raw_face3 K ω

/-- `resP3Raw` vanishes identically on all Čech–de Rham 6-coboundaries `totD 5 b`! -/
lemma resP3Raw_totD_eq_zero (b : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 5) :
    resP3Raw K ((cechDeRhamComplex (sP3 K) (p3StdCover K)).d 5 b) = 0 := by
  change laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        ((cechDeRhamBicomplex (sP3 K) (p3StdCover K)).totD 5 b 3 3 ⟨rfl⟩
          (p3Id4 K))) = 0
  rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex (sP3 K) (p3StdCover K)) 5 2 2 ⟨rfl⟩ b]
  let η : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K)) 2 := b 2 3 ⟨rfl⟩ (p3Id4 K)
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamDiff K _ 2 η +
        (-1 : ℤ) ^ 3 • ∑ k : Fin 4, (-1 : ℤ) ^ k.1 •
          deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
            (b 3 2 ⟨rfl⟩ (p3Id4 K ∘ k.succAbove)))) = 0
  rw [map_add, map_add, map_zsmul, map_zsmul, map_sum, map_sum]
  have h1 : laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamDiff K _ 2 η)) = 0 := by
    rw [deRhamMap_diff]
    exact laurent3Residue_diff_eq_zero K _
  have h2 : ∑ k : Fin 4, laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K)
        (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
        (b 3 2 ⟨rfl⟩ (p3Id4 K ∘ k.succAbove)))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_zsmul, map_zsmul, resP3Raw_face_zero K k, smul_zero]
  rw [h1, h2, smul_zero, add_zero]

/-- **Algebraic Top-Degree Residue `resP3 : H^6_{dR}(ℙ³/K) →ₗ[K] K`**! -/
def resP3 : H_dR (sP3 K) ⟨p3StdCover K⟩ 6 →ₗ[K] K :=
  (Submodule.liftQ ((cechDeRhamComplex (sP3 K) (p3StdCover K)).boundariesInCycles 6)
    ((resP3Raw K).comp ((cechDeRhamComplex (sP3 K) (p3StdCover K)).cycles 6).subtype) (by
      rintro ⟨c, hc⟩ hb
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      let c' : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj ((5 : ℤ) + 1) := c
      have hb' : c' ∈ (cechDeRhamComplex (sP3 K) (p3StdCover K)).boundaries ((5 : ℤ) + 1) := hb
      rw [KComplex.mem_boundaries_succ_iff (cechDeRhamComplex (sP3 K) (p3StdCover K)) 5 c'] at hb'
      obtain ⟨b, hb_eq⟩ := hb'
      change resP3Raw K c' = 0
      rw [← hb_eq]
      exact resP3Raw_totD_eq_zero K b)).comp
    (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6).symm.toLinearMap

lemma resP3_mkH (c : (cechDeRhamComplex (sP3 K) (p3StdCover K)).obj 6)
    (hc : (cechDeRhamComplex (sP3 K) (p3StdCover K)).d 6 c = 0) :
    resP3 K (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
      ((cechDeRhamComplex (sP3 K) (p3StdCover K)).mkH 6 c hc)) =
      resP3Raw K c := by
  simp only [resP3, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- **`σ`-Invariance of `resP3`:** `σ(x₀,x₁,x₂,x₃) = (x₀,x₁,-x₂,-x₃)` preserves `t₀⁻¹ t₁⁻¹ t₂⁻¹ dt₀∧dt₁∧dt₂`
with sign `(+1)`, hence `resP3 (σ^* x) = resP3 x`! -/
theorem resP3_sigma (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6) :
    resP3 K (H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x := by
  have hle_open : ∀ i : Fin (p3StdCover K).m,
      (p3StdCover K).open_ i ≤ sigmaP3 K ⁻¹ᵁ (p3StdCover K).open_ (id i) := fun i => by
    let j : Fin 4 := ⟨i.1, i.2⟩
    change Proj.basicOpen (P3Grad K) (MvPolynomial.X j) ≤
      sigmaP3 K ⁻¹ᵁ Proj.basicOpen (P3Grad K) (MvPolynomial.X j)
    rw [sigmaP3, Proj.map_preimage_basicOpen]
    have hX : sigmaP3Graded K (MvPolynomial.X j) = if j.1 < 2 then MvPolynomial.X j else -MvPolynomial.X j := by
      change MvPolynomial.aeval _ (MvPolynomial.X j) = _; simp
    rw [hX]; split_ifs
    · exact le_refl _
    · intro pt hpt
      change (-MvPolynomial.X j) ∉ pt.asHomogeneousIdeal
      exact fun hneg => hpt (pt.asHomogeneousIdeal.toIdeal.neg_mem_iff.mp hneg)
  rw [H_dR_pullback_eq_pullbackChainMap (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩
      (p3StdCover K) (p3StdCover K) id hle_open 6]
  set e := H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
  obtain ⟨⟨c, hc⟩, hc_eq⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
  have hc' : (cechDeRhamComplex (sP3 K) (p3StdCover K)).d 6 c = 0 := LinearMap.mem_ker.mp hc
  have hx : x = e ((cechDeRhamComplex (sP3 K) (p3StdCover K)).mkH 6 c hc') := by
    rw [← e.apply_symm_apply x, ← hc_eq]; rfl
  rw [hx]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [KChainMap.mapH_mkH, resP3_mkH, resP3_mkH]
  -- Pull `σ` across `p3Open0123EquivLaurent3` to `σ_L : (t₀, t₁, t₂) ↦ (t₀, -t₁, -t₂)` on `Laurent3 K`!
  let σL_add : Laurent3 K →+ Laurent3 K :=
    { toFun := fun f =>
        f.coeff.sum fun e c => AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * c)
      map_zero' := by simp
      map_add' := fun f g => by
        change (f + g).coeff.sum _ = f.coeff.sum _ + g.coeff.sum _
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, AddMonoidAlgebra.single_add]) }
  have hσL_single_add : ∀ (e : Fin 3 → ℤ) (r : K),
      σL_add (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * r) := fun e r => by
    change (AddMonoidAlgebra.single e r).coeff.sum
      (fun e' c => AddMonoidAlgebra.single e' (((-1 : K) ^ (e' 1 + e' 2)) * c)) = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  let σL : Laurent3 K →ₐ[K] Laurent3 K :=
    { toFun := σL_add
      map_one' := by
        rw [AddMonoidAlgebra.one_def, hσL_single_add]; simp [AddMonoidAlgebra.one_def]
      map_mul' := fun f g => by
        conv_lhs => rw [laurent3_as_sum f, laurent3_as_sum g, Finset.sum_mul]
        simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, map_sum, hσL_single_add]
        conv_rhs =>
          rw [laurent3_as_sum f, laurent3_as_sum g, map_sum, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, hσL_single_add, AddMonoidAlgebra.single_mul_single]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        congr 1
        have hz : (-1 : K) ^ ((e₁ + e₂) 1 + (e₁ + e₂) 2) =
            (-1 : K) ^ (e₁ 1 + e₁ 2) * (-1 : K) ^ (e₂ 1 + e₂ 2) := by
          rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
          congr 1; simp only [Pi.add_apply]; ring
        rw [hz]; ring
      map_zero' := σL_add.map_zero
      map_add' := σL_add.map_add
      commutes' := fun r => by
        change σL_add (AddMonoidAlgebra.single (0 : Fin 3 → ℤ) r) = AddMonoidAlgebra.single 0 r
        rw [hσL_single_add]; simp }
  have hσL_single : ∀ (e : Fin 3 → ℤ) (r : K),
      σL (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * r) :=
    hσL_single_add
  have hfix : sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K) = MvPolynomial.X 0 * x123Poly K := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3)) = _
    simp only [map_mul, MvPolynomial.aeval_X,
      show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
      show ¬((2 : Fin 4).1 < 2) by decide, show ¬((3 : Fin 4).1 < 2) by decide, ↓reduceIte]
    ring
  have hle_inter : (p3StdCover K).inter (p3Id4 K) ≤
      sigmaP3 K ⁻¹ᵁ (p3StdCover K).inter (p3Id4 K) := by
    rw [p3StdCover_inter_id_eq, sigmaP3, Proj.map_preimage_basicOpen, hfix]
  have hσL_comm : (p3Open0123EquivLaurent3 K).toAlgHom.comp
      (secPullback (sigmaP3_comp_sP3 K) hle_inter) =
      σL.comp (p3Open0123EquivLaurent3 K).toAlgHom := by
    refine AlgHom.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (p3Open0123EquivLaurent3 K).symm.surjective y
    -- Write `z` via `p3BasicEquiv` and `ProjSecAway.mk`:
    let w := (p3BasicEquiv K (x0123Poly_mem K) (by omega)).symm
      (secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K) ((p3Open0123EquivLaurent3 K).symm z))
    obtain ⟨n, a, ha, hw⟩ := w.mk_surjective (P3Grad K) (x0123Poly_mem K)
    have hz_eq : (p3Open0123EquivLaurent3 K).symm z =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)) := by
      have hw' : ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha = w := hw
      have h1 : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K) ((p3Open0123EquivLaurent3 K).symm z) =
          p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) := by
        rw [hw']; exact ((p3BasicEquiv K (x0123Poly_mem K) (by omega)).apply_symm_apply _).symm
      have h2 := congrArg (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) h1
      simpa [secEquivOfEq, ← AlgHom.comp_apply, secRes_comp, secRes_id] using h2
    rw [hz_eq]
    have hφe : ∀ c : K, sigmaP3Graded K (p3ZeroEquiv K c).1 = (p3ZeroEquiv K c).1 := fun c => by
      change MvPolynomial.aeval _ (MvPolynomial.C c) = MvPolynomial.C c
      simp [MvPolynomial.algebraMap_eq]
    have hmap := projBasicOpenSecEquiv_map (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      hφe
      (sigmaP3_comp_sP3 K) (x0123Poly_mem K) (by omega)
      (Proj.map_preimage_basicOpen _ _ _).ge
      (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)
    have hcast := projBasicOpenSecEquiv_awayEquivOfEq (p3ZeroEquiv K)
      ((sigmaP3Graded K).map_mem (x0123Poly_mem K)) (x0123Poly_mem K) (by omega) hfix
      (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
        (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))
    have hσa : sigmaP3Poly K a ∈ P3Grad K (n • 4) := (sigmaP3Graded K).map_mem ha
    have hcast_mk : awayEquivOfEq (𝒜 := P3Grad K) hfix
        (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa := by
      exact away_cast_map_mk (P3Grad K) (sigmaP3Graded K) (x0123Poly_mem K) (x0123Poly_mem K) hfix a ha
    rw [hcast_mk] at hcast
    have hpull_eq : secPullback (sigmaP3_comp_sP3 K) hle_inter
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa)) := by
      let y1 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)
      let y2 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa)
      have hle_σ : Proj.basicOpen (P3Grad K) (sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K)) ≤
          sigmaP3 K ⁻¹ᵁ Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K) :=
        (Proj.map_preimage_basicOpen _ _ _).ge
      have hmap' : secPullback (sigmaP3_comp_sP3 K) hle_σ y1 =
          secRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix)) y2 :=
        hmap.trans (by
          let z0 : Sec (sProj (p3ZeroEquiv K)) (Proj.basicOpen (P3Grad K) (sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K))) :=
            projBasicOpenSecEquiv (p3ZeroEquiv K) ((sigmaP3Graded K).map_mem (x0123Poly_mem K)) (by omega)
              (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
                (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))
          have h1 := congrArg (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))) hcast
          have hcomp : (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))).comp
              (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm))) =
              AlgHom.id K _ := by rw [secRes_comp, secRes_id]
          exact (congrArg (fun φ => φ z0) hcomp).symm.trans h1.symm)
      have h2 := congrArg (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
        (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))) hmap'
      have hcomp_R : (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
          (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))).comp
          (secRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))) =
          secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K)) :=
        secRes_comp _ _ _
      have hcomp_L : (secPullback (sigmaP3_comp_sP3 K) hle_inter).comp
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) =
          (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
            (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))).comp
          (secPullback (sigmaP3_comp_sP3 K) hle_σ) := by
        ext u
        change ((P3 K).presheaf.map _ ≫ (sigmaP3 K).appLE _ _ _).hom u =
          ((sigmaP3 K).appLE _ _ _ ≫ (P3 K).presheaf.map _).hom u
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ((congrArg (fun φ => φ y1) hcomp_L).trans h2).trans (congrArg (fun φ => φ y2) hcomp_R)
    change p3Open0123EquivLaurent3 K (secPullback (sigmaP3_comp_sP3 K) hle_inter _) =
      σL (p3Open0123EquivLaurent3 K _)
    rw [hpull_eq, p3Open0123EquivLaurent3_apply_basic_mk, p3Open0123EquivLaurent3_apply_basic_mk]
    conv_lhs => rw [a.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    conv_rhs => rw [a.as_sum, map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sigmaP3Poly_monomial, polyToLaurent3_dehomog_monomial, polyToLaurent3_dehomog_monomial,
        hσL_single]
    congr 1
    have hpow : (-1 : K) ^ (((m 2 : ℤ) - (n : ℤ)) + ((m 3 : ℤ) - (n : ℤ))) =
        (-1 : K) ^ (m 2 + m 3) := by
      have heven : ((m 2 : ℤ) - (n : ℤ)) + ((m 3 : ℤ) - (n : ℤ)) =
          ((m 2 + m 3 : ℕ) : ℤ) + (-2 * (n : ℤ)) := by push_cast; ring
      rw [heven, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast,
          zpow_mul, show (-1 : K) ^ (-2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    exact congrArg (· * a.coeff m) hpow.symm
  -- Apply `hσL_comm` on 3-forms: `σL` fixes `dt₀ ∧ dt₁ ∧ dt₂` (det = `1 * (-1) * (-1) = 1`) and `(-1,-1,-1)`!
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamMap (secPullback (sigmaP3_comp_sP3 K) hle_inter) 3
        (c 3 3 ⟨rfl⟩ (p3Id4 K)))) =
    laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c 3 3 ⟨rfl⟩ (p3Id4 K)))
  rw [← LinearMap.comp_apply (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3),
      ← deRhamMap_comp, hσL_comm, deRhamMap_comp, LinearMap.comp_apply]
  set ω := deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
    (c 3 3 ⟨rfl⟩ (p3Id4 K))
  rw [deRhamModule_three_eq_smul_vol3 (laurent3Basis K) ω, deRhamMap_smul,
      laurent3Residue_smul_vol3]
  have hσL_vol : deRhamMap σL 3 (vol3 (laurent3Basis K)) = vol3 (laurent3Basis K) := by
    rw [deRhamModule_three_eq_smul_vol3 (laurent3Basis K) (deRhamMap σL 3 (vol3 (laurent3Basis K)))]
    have hcoe : (deRhamMap σL 3 (vol3 (laurent3Basis K))).1 =
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 0))) *
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 1))) *
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 2))) := by
      rw [deRhamMap_coe]; dsimp only [vol3]
      rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
          laurent3Basis_apply, laurent3Basis_apply, laurent3Basis_apply,
          kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
    have htop : topCoord3 (laurent3Basis K) (deRhamMap σL 3 (vol3 (laurent3Basis K))) = 1 := by
      have hmem3 : ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 0))) *
          ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 1))) *
          ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 2))) ∈
          ⋀[Laurent3 K]^3 (KaehlerDifferential K (Laurent3 K)) := by
        rw [← hcoe]; exact (deRhamMap σL 3 _).2
      have hsub : deRhamMap σL 3 (vol3 (laurent3Basis K)) = ⟨_, hmem3⟩ := Subtype.ext hcoe
      rw [hsub, topCoord3_triple, Matrix.det_fin_three]
      have ht0 : σL (laurent3T K 0) = laurent3T K 0 := by rw [laurent3T, hσL_single]; simp
      have ht1 : σL (laurent3T K 1) = -laurent3T K 1 := by
        rw [laurent3T, hσL_single]; simp [AddMonoidAlgebra.single_neg]
      have ht2 : σL (laurent3T K 2) = -laurent3T K 2 := by
        rw [laurent3T, hσL_single]; simp [AddMonoidAlgebra.single_neg]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ht0, ht1, ht2, map_neg]
      change laurent3Pderiv K 0 (laurent3T K 0) * (-laurent3Pderiv K 1 (laurent3T K 1)) * (-laurent3Pderiv K 2 (laurent3T K 2)) -
        laurent3Pderiv K 0 (laurent3T K 0) * (-laurent3Pderiv K 2 (laurent3T K 1)) * (-laurent3Pderiv K 1 (laurent3T K 2)) -
        laurent3Pderiv K 1 (laurent3T K 0) * (-laurent3Pderiv K 0 (laurent3T K 1)) * (-laurent3Pderiv K 2 (laurent3T K 2)) +
        laurent3Pderiv K 1 (laurent3T K 0) * (-laurent3Pderiv K 2 (laurent3T K 1)) * (-laurent3Pderiv K 0 (laurent3T K 2)) +
        laurent3Pderiv K 2 (laurent3T K 0) * (-laurent3Pderiv K 0 (laurent3T K 1)) * (-laurent3Pderiv K 1 (laurent3T K 2)) -
        laurent3Pderiv K 2 (laurent3T K 0) * (-laurent3Pderiv K 1 (laurent3T K 1)) * (-laurent3Pderiv K 0 (laurent3T K 2)) = 1
      simp only [laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    rw [htop, one_smul]
  rw [hσL_vol, laurent3Residue_smul_vol3]
  set f := topCoord3 (laurent3Basis K) ω
  conv_lhs => rw [laurent3_as_sum f, map_sum]
  simp_rw [hσL_single]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hmem : (fun _ : Fin 3 => (-1 : ℤ)) ∈ f.coeff.support
  · rw [Finset.sum_eq_single (fun _ : Fin 3 => (-1 : ℤ))]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      have h2 : (-1 : K) ^ ((-1 : ℤ) + (-1 : ℤ)) = 1 := by norm_num
      rw [h2, one_mul]
    · intro e _ hne; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun e he => by
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by rintro rfl; exact hmem he)

/-- **Global Algebraic Trace `trT : H^6_{dR}(T/K) →ₗ[K] K`** defined as `resP3 ∘ trPi`! -/
def trT {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6 →ₗ[K] K :=
  (resP3 K).comp (trPi hS ζ hζ 6)

theorem trT_comp_pullback {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x := by
  change resP3 K (((trPi hS ζ hζ 6).comp
    (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ 6)) x) = _
  rw [trPi_comp_pullback, LinearMap.id_apply]

theorem trT_comp_omega {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ 6 x) = trT hS ζ hζ x := by
  change resP3 K (trPi hS ζ hζ 6 _) = resP3 K (trPi hS ζ hζ 6 x)
  rw [trPi_comp_omega]

theorem trT_comp_sigma {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ 6 x) = trT hS ζ hζ x := by
  change resP3 K (trPi hS ζ hζ 6 _) = resP3 K (trPi hS ζ hζ 6 x)
  rw [trPi_comp_sigma, resP3_sigma]

end P3ResidueAndTrace

/-! ### Part 4c: Vanishing of `Ω⁴(D_+(G))` and Universal Euler Top 3-Form `eulerTopForm` -/

section EulerTopForm

variable (K : Type u) [Field K] [CharZero K]

/-- On EVERY nonempty principal basic open `D_+(G) ⊆ ℙ³_K` (`G ∈ P3Grad K d`, `d > 0`),
the module of algebraic 4-forms `Ω⁴(D_+(G))` is zero (`Subsingleton`)! -/
theorem p3BasicOpen_deRham4_subsingleton {d : ℕ} (hd : 0 < d) (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K d) :
    Subsingleton (deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) G) 4) := by
  let W := Proj.basicOpen (P3Grad K) G
  have hW : IsAffineOpen W := Proj.isAffineOpen_basicOpen (P3Grad K) G hG hd
  let V : Fin 4 → (P3 K).Opens := fun i => Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G)
  have hVaff : ∀ i : Fin 4, IsAffineOpen (V i) := fun i =>
    Proj.isAffineOpen_basicOpen (P3Grad K) (MvPolynomial.X i * G)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)
  have hcov : ⨆ i : Fin 4, V i = W := by
    apply le_antisymm
    · refine iSup_le fun i => Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G)
        ⟨MvPolynomial.X i, mul_comm _ _⟩
    · intro x hx
      have hx_top : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_top
      exact Opens.mem_iSup.mpr ⟨i, by rw [show V i = p3Open K i ⊓ W from Proj.basicOpen_mul _ _ _]; exact ⟨hi, hx⟩⟩
  have hVsub : ∀ i : Fin 4, Subsingleton (deRhamSec (sP3 K) (V i) 4) := fun i => by
    have : Subsingleton (deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) 4) :=
      deRhamModule_four_subsingleton_of_basis3 (p3AwayXiGBasis K i G hG)
    let e := p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)
    exact ⟨fun x y => deRhamMap_algEquiv_injective e.symm 4 (Subsingleton.elim _ _)⟩
  have hinj := (cechAugExact_of_affine (sP3 K) hW V hVaff hcov 4).inj
  refine ⟨fun x y => hinj ?_⟩
  funext α
  have hle : opensInter V α = V (α 0) := by
    apply le_antisymm (opensInter_le V α 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  haveI : Subsingleton (deRhamSec (sP3 K) (opensInter V α) 4) := by rw [hle]; exact hVsub (α 0)
  exact Subsingleton.elim _ _

/-- Standard free `Fin 4`-basis `{dx₀, dx₁, dx₂, dx₃}` of `Ω¹_{K[x₀,x₁,x₂,x₃]/K}`. -/
def poly4KaehlerBasis :
    Module.Basis (Fin 4) (MvPolynomial (Fin 4) K) (KaehlerDifferential K (MvPolynomial (Fin 4) K)) :=
  KaehlerDifferential.mvPolynomialBasis K (Fin 4)

lemma poly4KaehlerBasis_apply (i : Fin 4) :
    poly4KaehlerBasis K i = KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X i) :=
  KaehlerDifferential.mvPolynomialBasis_apply K (Fin 4) i

lemma poly4KaehlerBasis_D (P : MvPolynomial (Fin 4) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin 4) K) P =
      ∑ i : Fin 4, MvPolynomial.pderiv i P •
        KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X i) := by
  conv_lhs => rw [← (poly4KaehlerBasis K).sum_repr (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) P)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poly4KaehlerBasis_apply]
  exact congrArg (· • _) (KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin 4) P i)

/-- Euler vector field `E = ∑ x_i ∂/∂x_i` on `Ω¹_{K[x₀,x₁,x₂,x₃]/K}`! -/
def eulerFieldPoly :
    KaehlerDifferential K (MvPolynomial (Fin 4) K) →ₗ[MvPolynomial (Fin 4) K] MvPolynomial (Fin 4) K :=
  (poly4KaehlerBasis K).constr (MvPolynomial (Fin 4) K) MvPolynomial.X

lemma eulerFieldPoly_D_X (i : Fin 4) :
    eulerFieldPoly K (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X i)) =
      MvPolynomial.X i := by
  rw [← poly4KaehlerBasis_apply K i, eulerFieldPoly, Module.Basis.constr_basis]

lemma eulerFieldPoly_D_homog {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d) :
    eulerFieldPoly K (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) P) = (d : K) • P := by
  rw [poly4KaehlerBasis_D, map_sum]
  simp_rw [map_smul, eulerFieldPoly_D_X, smul_eq_mul]
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : K), Finsupp.weight (1 : Fin 4 → ℕ) m = d →
      ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.monomial m c) * MvPolynomial.X i =
        (d : K) • MvPolynomial.monomial m c := fun m c hm => by
    have hterm : ∀ i : Fin 4,
        MvPolynomial.pderiv i (MvPolynomial.monomial m c) * MvPolynomial.X i =
          (m i : K) • MvPolynomial.monomial m c := fun i => by
      rw [MvPolynomial.pderiv_monomial]
      by_cases h0 : m i = 0
      · simp [h0]
      · have hsub_add : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
          · simp [hj]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hsub_add,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hm
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm
    rw [← Nat.cast_sum, hm]
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => hmon m (P.coeff m) (hP (MvPolynomial.mem_support_iff.mp hm))

/-- Universal polynomial Euler 3-form `Ω_E = ∑_{i=0}^3 (-1)^i x_i dx_{i₀} ∧ dx_{i₁} ∧ dx_{i₂}` in `Ω³(K[x₀,x₁,x₂,x₃])`! -/
def eulerFormPoly : deRhamModule K (MvPolynomial (Fin 4) K) 3 :=
  ∑ i : Fin 4, (-1 : K) ^ i.1 • ((MvPolynomial.X i : MvPolynomial (Fin 4) K) •
    (⟨ExteriorAlgebra.ι (MvPolynomial (Fin 4) K) (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X (i.succAbove 0))) *
      ExteriorAlgebra.ι (MvPolynomial (Fin 4) K) (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X (i.succAbove 1))) *
      ExteriorAlgebra.ι (MvPolynomial (Fin 4) K) (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X (i.succAbove 2))), by
      have h := SetLike.mem_coe.mp (ExteriorAlgebra.ιMulti_range (MvPolynomial (Fin 4) K) 3
        ⟨fun r : Fin 3 =>
          KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X (i.succAbove r)), rfl⟩)
      simpa only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc] using h⟩ :
      deRhamModule K (MvPolynomial (Fin 4) K) 3))

lemma interiorContraction_eulerFieldPoly_vol4 :
    interiorContraction (eulerFieldPoly K)
      (ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 0)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 1)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 2)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 3))) =
      (eulerFormPoly K).1 := by
  have hX3 : ∀ z : DeRhamAlg K (MvPolynomial (Fin 4) K),
      z * algebraMap (MvPolynomial (Fin 4) K) (DeRhamAlg K (MvPolynomial (Fin 4) K)) (MvPolynomial.X 3) =
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) • z := fun z => by
    rw [← Algebra.commutes, ← Algebra.smul_def]
  simp only [interiorContraction_mul, interiorContraction_ι, deRhamParity_ι,
    eulerFieldPoly_D_X, neg_mul, mul_neg, neg_neg, mul_add, hX3, ← Algebra.smul_def,
    mul_smul_comm, smul_neg, neg_one_smul, mul_assoc]
  rw [eulerFormPoly, Submodule.coe_sum, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 4).1 = 3 by rfl,
    show (-1 : K) ^ (3 : ℕ) = -1 by norm_num, neg_one_smul, Submodule.coe_smul_of_tower,
    SetLike.val_smul, show (0 : Fin 4).succAbove 0 = 1 by rfl,
    show (0 : Fin 4).succAbove 1 = 2 by rfl, show (0 : Fin 4).succAbove 2 = 3 by rfl,
    show (1 : Fin 4).succAbove 0 = 0 by rfl, show (1 : Fin 4).succAbove 1 = 2 by rfl,
    show (1 : Fin 4).succAbove 2 = 3 by rfl, show (2 : Fin 4).succAbove 0 = 0 by rfl,
    show (2 : Fin 4).succAbove 1 = 1 by rfl, show (2 : Fin 4).succAbove 2 = 3 by rfl,
    show (3 : Fin 4).succAbove 0 = 0 by rfl, show (3 : Fin 4).succAbove 1 = 1 by rfl,
    show (3 : Fin 4).succAbove 2 = 2 by rfl, mul_assoc]
  abel

/-- Canonical `K`-algebra inclusion `ProjSecAway (p3ZeroEquiv K) G →ₐ[K] Localization.Away G`. -/
def projSecToLocAway (G : MvPolynomial (Fin 4) K) :
    ProjSecAway (p3ZeroEquiv K) G →ₐ[K] Localization.Away G where
  toRingHom := ProjSecAway.valHom (p3ZeroEquiv K) G
  commutes' _ := rfl

/-- Left inverse `Localization.Away (X_i * G) →ₐ[K] ProjSecAway (p3ZeroEquiv K) (X_i * G)`
evaluating `x_i ↦ 1`, `x_{i.succAbove k} ↦ x_{i.succAbove k} / x_i`! -/
def locAwayXiGToProjSec (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    Localization.Away (MvPolynomial.X i * G) →ₐ[K]
      ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) := by
  let gAlg : MvPolynomial (Fin 4) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hu : IsUnit (gAlg (MvPolynomial.X i * G)) := by
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by
      simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg G) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      let := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i G hG
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (dehomogPoly K i G)
    rw [hXi, one_mul]; exact hGu
  exact
    { toRingHom := IsLocalization.Away.lift (MvPolynomial.X i * G) hu
      commutes' := fun c => by
        change IsLocalization.Away.lift (MvPolynomial.X i * G) hu
          (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact gAlg.commutes c }

lemma locAwayXiGToProjSec_comp_projSecToLocAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K e) :
    (locAwayXiGToProjSec K i G hG).comp (projSecToLocAway K (MvPolynomial.X i * G)) =
      AlgHom.id K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
  ext z
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) := SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) hXG
  let gAlg : MvPolynomial (Fin 4) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hgAlg_homog : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d),
      gAlg P = ProjSecAway.mk (p3ZeroEquiv K) hXG d (P * G ^ d) (by
        have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded d hG)
        rwa [show d + d • e = d • (1 + e) by simp only [smul_eq_mul]; ring] at h1) := fun P hP => by
    dsimp only [gAlg]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, p3AwayEquivPoly_symm_dehomog K i P hP]
    apply HomogeneousLocalization.val_injective
    change (projAwayMapAlg (p3ZeroEquiv K) hG rfl
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) _ P _)).val =
      (HomogeneousLocalization.Away.mk (P3Grad K) hXG _ (P * G ^ _) _).val
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  have hu : IsUnit (gAlg (MvPolynomial.X i * G)) := by
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg G) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      let := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i G hG
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (dehomogPoly K i G)
    rw [hXi, one_mul]; exact hGu
  apply (hu.pow n).mul_right_cancel
  change locAwayXiGToProjSec K i G hG
      (HomogeneousLocalization.Away.mk (P3Grad K) hXG n a ha).val * gAlg (MvPolynomial.X i * G) ^ n =
    ProjSecAway.mk (p3ZeroEquiv K) hXG n a ha * gAlg (MvPolynomial.X i * G) ^ n
  have hlift_eq : ∀ p : MvPolynomial (Fin 4) K,
      locAwayXiGToProjSec K i G hG (algebraMap (MvPolynomial (Fin 4) K) _ p) = gAlg p := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X i * G) hu p
  have hcancel : (HomogeneousLocalization.Away.mk (P3Grad K) hXG n a ha).val *
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) ((MvPolynomial.X i * G) ^ n) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) a := by
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  conv_lhs => rw [← map_pow gAlg, ← hlift_eq ((MvPolynomial.X i * G) ^ n), ← map_mul, hcancel, hlift_eq]
  rw [hgAlg_homog a ha, hgAlg_homog (MvPolynomial.X i * G) hXG]
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_pow]
  dsimp only [ProjSecAway.mk]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    smul_eq_mul, mul_pow, ← pow_mul]
  ring

/-- `deRhamMap (projSecToLocAway K (X_i * G)) p` is split injective for every `p`! -/
lemma deRhamMap_projSecToLocAway_XiG_injective (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K e) (p : ℕ) :
    Function.Injective (deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) p) := by
  intro x y hxy
  have h := congrArg (deRhamMap (locAwayXiGToProjSec K i G hG) p) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp,
      locAwayXiGToProjSec_comp_projSecToLocAway, deRhamMap_id, LinearMap.id_apply,
      LinearMap.id_apply] at h
  exact h

private lemma deRhamMap_projAway_eq_of_locAway_eq {d : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K d) (i : Fin 4) (p : ℕ)
    {x y : deRhamModule K (ProjSecAway (p3ZeroEquiv K) G) p}
    (hxy : deRhamMap (projSecToLocAway K G) p x = deRhamMap (projSecToLocAway K G) p y) :
    deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p x =
      deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p y := by
  have huG : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) G) := by
    have hXG : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) (MvPolynomial.X i * G)) :=
      IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i * G)
    rw [map_mul] at hXG; exact isUnit_of_mul_isUnit_right hXG
  let hloc_map : Localization.Away G →ₐ[K] Localization.Away (MvPolynomial.X i * G) :=
    { toRingHom := IsLocalization.Away.lift G huG
      commutes' := fun c => by
        change IsLocalization.Away.lift G huG (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  have hloc_map_eq : ∀ q : MvPolynomial (Fin 4) K,
      hloc_map (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) q) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) q := fun q =>
    IsLocalization.Away.lift_eq G huG q
  have hsq : (projSecToLocAway K (MvPolynomial.X i * G)).comp
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) =
      hloc_map.comp (projSecToLocAway K G) := by
    ext z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) hG
    change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)
      (HomogeneousLocalization.Away.mk (P3Grad K) hG n a ha)).val =
      hloc_map (HomogeneousLocalization.Away.mk (P3Grad K) hG n a ha).val
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    apply (huG.pow n).mul_right_cancel
    have hlift_G : hloc_map (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) (G ^ n)) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) G ^ n := by
      rw [hloc_map_eq, map_pow]
    rw [← hlift_G, ← map_mul]
    have hcan : (Localization.mk a (⟨G ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers G) : Localization.Away G) *
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) (G ^ n) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) a := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
    rw [hcan, hloc_map_eq, hloc_map_eq, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, mul_pow]; ring⟩
  apply deRhamMap_projSecToLocAway_XiG_injective K i G hG p
  have hL : ∀ u, deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) p
        (deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p u) =
      deRhamMap hloc_map p (deRhamMap (projSecToLocAway K G) p u) := fun u => by
    have h1 := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K (MvPolynomial.X i * G))
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p) u
    have h2 := LinearMap.congr_fun (deRhamMap_comp hloc_map (projSecToLocAway K G) p) u
    exact h1.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ p) hsq) u).trans h2)
  exact (hL x).trans ((congrArg (deRhamMap hloc_map p) hxy).trans (hL y).symm)

private lemma deRhamMap_projSec_res_eq {d : ℕ} (hd : 0 < d) (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K d) (i : Fin 4) (p : ℕ)
    {x y : deRhamModule K (ProjSecAway (p3ZeroEquiv K) G) p}
    (haway_eq : deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p x =
      deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p y) :
    deRhamSecRes (sProj (p3ZeroEquiv K))
        (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) p
        (deRhamMap (projBasicOpenSecEquiv (p3ZeroEquiv K) hG hd).toAlgHom p x) =
      deRhamSecRes (sProj (p3ZeroEquiv K))
        (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) p
        (deRhamMap (projBasicOpenSecEquiv (p3ZeroEquiv K) hG hd).toAlgHom p y) := by
  let eW := projBasicOpenSecEquiv (p3ZeroEquiv K) hG hd
  let eVi := projBasicOpenSecEquiv (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)
  have hcomp_eq : (secRes (sProj (p3ZeroEquiv K)) (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G)
      ⟨MvPolynomial.X i, mul_comm _ _⟩)).comp eW.toAlgHom =
      eVi.toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) := by
    ext z
    exact projBasicOpenSecEquiv_res (p3ZeroEquiv K) hG hd (mem_P3Grad_X K i) (mul_comm _ _)
      (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) z
  have hstep : ∀ u : deRhamModule K (ProjSecAway (p3ZeroEquiv K) G) p,
      deRhamSecRes (sProj (p3ZeroEquiv K))
          (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) p
          (deRhamMap eW.toAlgHom p u) =
        deRhamMap eVi.toAlgHom p
          (deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p u) := fun u => by
    have h1 := LinearMap.congr_fun (deRhamMap_comp
      (secRes (sProj (p3ZeroEquiv K)) (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩))
      eW.toAlgHom p) u
    have h2 := LinearMap.congr_fun (deRhamMap_comp eVi.toAlgHom
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K i) (mul_comm _ _)) p) u
    exact h1.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ p) hcomp_eq) u).trans h2)
  exact (hstep x).trans ((congrArg (deRhamMap eVi.toAlgHom p) haway_eq).trans (hstep y).symm)

/-- `deRhamMap (projSecToLocAway K G) p` is injective for EVERY positive-degree `G ∈ P3Grad K d`! -/
lemma deRhamMap_projSecToLocAway_injective {d : ℕ} (hd : 0 < d) (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K d) (p : ℕ) :
    Function.Injective (deRhamMap (projSecToLocAway K G) p) := by
  intro x y hxy
  let W := Proj.basicOpen (P3Grad K) G
  have hW : IsAffineOpen W := Proj.isAffineOpen_basicOpen (P3Grad K) G hG hd
  let V : Fin 4 → (Proj (P3Grad K)).Opens := fun i => Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G)
  have hVaff : ∀ i : Fin 4, IsAffineOpen (V i) := fun i =>
    Proj.isAffineOpen_basicOpen (P3Grad K) (MvPolynomial.X i * G)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)
  have hcov : ⨆ i : Fin 4, V i = W := by
    apply le_antisymm
    · refine iSup_le fun i => Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G)
        ⟨MvPolynomial.X i, mul_comm _ _⟩
    · intro pt hpt
      have htop : pt ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
      exact Opens.mem_iSup.mpr ⟨i, by rw [show V i = p3Open K i ⊓ W from Proj.basicOpen_mul _ _ _]; exact ⟨hi, hpt⟩⟩
  let eW := projBasicOpenSecEquiv (p3ZeroEquiv K) hG hd
  apply deRhamMap_algEquiv_injective eW p
  apply (cechAugExact_of_affine (sProj (p3ZeroEquiv K)) hW V hVaff hcov p).inj
  funext α
  let i := α 0
  have hα_eq : opensInter V α = V i := by
    apply le_antisymm (opensInter_le V α 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  have hres_eq := deRhamMap_projSec_res_eq K hd G hG i p (deRhamMap_projAway_eq_of_locAway_eq K G hG i p hxy)
  have hVW : ∀ j : Fin 4, V j ≤ W := fun j => by rw [← hcov]; exact le_iSup V j
  change deRhamSecRes (sProj (p3ZeroEquiv K)) (opensInter_le_of_le hVW α) p (deRhamMap eW.toAlgHom p x) =
    deRhamSecRes (sProj (p3ZeroEquiv K)) (opensInter_le_of_le hVW α) p (deRhamMap eW.toAlgHom p y)
  have hfactor : ∀ ω : deRhamSec (sProj (p3ZeroEquiv K)) W p,
      deRhamSecRes (sProj (p3ZeroEquiv K)) (opensInter_le_of_le hVW α) p ω =
      deRhamSecRes (sProj (p3ZeroEquiv K)) (le_of_eq hα_eq) p
        (deRhamSecRes (sProj (p3ZeroEquiv K))
          (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) p ω) :=
    fun ω => (deRhamSecRes_comp_apply (sProj (p3ZeroEquiv K)) _ _ p ω).symm
  rw [hfactor, hfactor, hres_eq]

/-- Local Euler top 3-form `(-1)^i • (F x_i^5 / (x_i G)) • dt^{(i)}_0 ∧ dt^{(i)}_1 ∧ dt^{(i)}_2`
on `ProjSecAway (p3ZeroEquiv K) (X_i * G)`. -/
def localEulerForm (i : Fin 4) {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) 3 :=
  ((-1 : K) ^ i.1 •
    ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
      (F * MvPolynomial.X i ^ 5) (by
        have h1 := SetLike.mul_mem_graded hF (SetLike.pow_mem_graded 5 (mem_P3Grad_X K i))
        rwa [show dF + 5 • 1 = 1 • (1 + (dF + 4)) by simp only [smul_eq_mul]; ring] at h1)) •
    vol3 (p3AwayXiGBasis K i G hG)

private lemma localEulerForm_wedge_expand {L : Type u} [CommRing L] [Algebra K L] (i : Fin 4)
    (ξ : L) (x : Fin 4 → L) (hξX : ξ * x i = 1) (dx : Fin 4 → DeRhamAlg K L)
    (hdx_sq : ∀ j : Fin 4, dx j * dx j = 0)
    (hdx_ac : ∀ a b : Fin 4, dx a * dx b = -(dx b * dx a)) :
    (ξ • dx (i.succAbove 0) - (x (i.succAbove 0) * ξ ^ 2) • dx i) *
      (ξ • dx (i.succAbove 1) - (x (i.succAbove 1) * ξ ^ 2) • dx i) *
      (ξ • dx (i.succAbove 2) - (x (i.succAbove 2) * ξ ^ 2) • dx i) =
      ξ ^ 4 • (x i • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        x (i.succAbove 0) • (dx i * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        x (i.succAbove 1) • (dx (i.succAbove 0) * dx i * dx (i.succAbove 2)) -
        x (i.succAbove 2) • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx i)) := by
  have hkill1 : dx i * dx (i.succAbove 1) * dx i = 0 := by
    rw [mul_assoc, hdx_ac (i.succAbove 1) i, mul_neg, ← mul_assoc, hdx_sq i, zero_mul, neg_zero]
  have hkill2 : dx (i.succAbove 0) * dx i * dx i = 0 := by rw [mul_assoc, hdx_sq i, mul_zero]
  have hkill3 : dx i * dx i * dx (i.succAbove 2) = 0 := by rw [hdx_sq i, zero_mul]
  have hkill4 : dx i * dx i * dx i = 0 := by rw [hdx_sq i, zero_mul]
  have hξ3 : ξ ^ 3 = ξ ^ 4 * x i := by
    calc ξ ^ 3 = ξ ^ 3 * (ξ * x i) := by rw [hξX, mul_one]
      _ = ξ ^ 4 * x i := by ring
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    hkill1, hkill2, hkill3, hkill4, smul_zero, sub_zero]
  simp only [smul_sub, smul_smul,
    show ξ * (ξ * ξ) = ξ ^ 3 by ring, hξ3,
    show ξ * (ξ * (x (i.succAbove 0) * ξ ^ 2)) = ξ ^ 4 * x (i.succAbove 0) by ring,
    show ξ * (x (i.succAbove 1) * ξ ^ 2 * ξ) = ξ ^ 4 * x (i.succAbove 1) by ring,
    show x (i.succAbove 2) * ξ ^ 2 * (ξ * ξ) = ξ ^ 4 * x (i.succAbove 2) by ring]

private lemma localEulerForm_sign_match {L : Type u} [CommRing L] [Algebra K L] (i : Fin 4)
    (x : Fin 4 → L) (dx : Fin 4 → DeRhamAlg K L)
    (hdx_ac : ∀ a b : Fin 4, dx a * dx b = -(dx b * dx a)) :
    (-1 : K) ^ i.1 • (x i • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        x (i.succAbove 0) • (dx i * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        x (i.succAbove 1) • (dx (i.succAbove 0) * dx i * dx (i.succAbove 2)) -
        x (i.succAbove 2) • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx i)) =
      x 0 • (dx 1 * dx 2 * dx 3) - x 1 • (dx 0 * dx 2 * dx 3) +
      x 2 • (dx 0 * dx 1 * dx 3) - x 3 • (dx 0 * dx 1 * dx 2) := by
  have hswap12 : ∀ a b c : Fin 4, dx a * dx b * dx c = -(dx b * dx a * dx c) := fun a b c => by
    rw [hdx_ac a b, neg_mul]
  have hswap23 : ∀ a b c : Fin 4, dx a * dx b * dx c = -(dx a * dx c * dx b) := fun a b c => by
    rw [mul_assoc, hdx_ac b c, mul_neg, ← mul_assoc]
  have hrot : ∀ a b c : Fin 4, dx a * dx b * dx c = dx c * dx a * dx b := fun a b c => by
    rw [mul_assoc, hdx_ac b c, mul_neg, ← mul_assoc, hdx_ac a c, neg_mul, neg_neg]
  have hi0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have hi1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  have hi3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
  fin_cases i
  · simp only [hi0, Fin.isValue, pow_zero, one_smul,
      show (0 : Fin 4).succAbove 0 = 1 by rfl, show (0 : Fin 4).succAbove 1 = 2 by rfl,
      show (0 : Fin 4).succAbove 2 = 3 by rfl]
    rw [hswap12 1 0 3, hrot 1 2 0]; simp only [smul_neg, sub_neg_eq_add]
  · simp only [hi1, Fin.isValue, pow_one, neg_one_smul,
      show (1 : Fin 4).succAbove 0 = 0 by rfl, show (1 : Fin 4).succAbove 1 = 2 by rfl,
      show (1 : Fin 4).succAbove 2 = 3 by rfl]
    rw [hswap23 0 2 1]; simp only [smul_neg, sub_neg_eq_add]; abel
  · simp only [hi2, Fin.isValue, even_two, Even.neg_pow, one_pow, one_smul,
      show (2 : Fin 4).succAbove 0 = 0 by rfl, show (2 : Fin 4).succAbove 1 = 1 by rfl,
      show (2 : Fin 4).succAbove 2 = 3 by rfl]
    rw [hswap12 2 1 3]; simp only [smul_neg, sub_neg_eq_add]; abel
  · simp only [hi3, Fin.isValue, show (-1 : K) ^ (3 : ℕ) = -1 by norm_num,
      neg_one_smul, show (3 : Fin 4).succAbove 0 = 0 by rfl, show (3 : Fin 4).succAbove 1 = 1 by rfl,
      show (3 : Fin 4).succAbove 2 = 2 by rfl]
    rw [← hrot 1 2 3, hswap23 0 3 2]; simp only [smul_neg, sub_neg_eq_add]; abel

private lemma deRhamAlgMap_eulerFormPoly_coe {L : Type u} [CommRing L] [Algebra K L]
    (toL : MvPolynomial (Fin 4) K →ₐ[K] L) :
    let dx : Fin 4 → DeRhamAlg K L := fun j => ExteriorAlgebra.ι L (KaehlerDifferential.D K L (toL (MvPolynomial.X j)))
    deRhamAlgMap toL (eulerFormPoly K).1 =
      toL (MvPolynomial.X 0) • (dx 1 * dx 2 * dx 3) -
      toL (MvPolynomial.X 1) • (dx 0 * dx 2 * dx 3) +
      toL (MvPolynomial.X 2) • (dx 0 * dx 1 * dx 3) -
      toL (MvPolynomial.X 3) • (dx 0 * dx 1 * dx 2) := by
  intro dx
  rw [eulerFormPoly, Submodule.coe_sum, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 4).1 = 3 by rfl,
    show (-1 : K) ^ (3 : ℕ) = -1 by norm_num, Submodule.coe_smul_of_tower,
    SetLike.val_smul, show (0 : Fin 4).succAbove 0 = 1 by rfl,
    show (0 : Fin 4).succAbove 1 = 2 by rfl, show (0 : Fin 4).succAbove 2 = 3 by rfl,
    show (1 : Fin 4).succAbove 0 = 0 by rfl, show (1 : Fin 4).succAbove 1 = 2 by rfl,
    show (1 : Fin 4).succAbove 2 = 3 by rfl, show (2 : Fin 4).succAbove 0 = 0 by rfl,
    show (2 : Fin 4).succAbove 1 = 1 by rfl, show (2 : Fin 4).succAbove 2 = 3 by rfl,
    show (3 : Fin 4).succAbove 0 = 0 by rfl, show (3 : Fin 4).succAbove 1 = 1 by rfl,
    show (3 : Fin 4).succAbove 2 = 2 by rfl]
  have hsm : ∀ (a : MvPolynomial (Fin 4) K) (x : DeRhamAlg K (MvPolynomial (Fin 4) K)),
      deRhamAlgMap toL (a • x) = toL a • deRhamAlgMap toL x := fun a x => by
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]
  simp only [map_add, map_neg, map_mul, hsm, deRhamAlgMap_ι, kaehlerMap_D]
  change toL (MvPolynomial.X 0) • (dx 1 * dx 2 * dx 3) +
    -(toL (MvPolynomial.X 1) • (dx 0 * dx 2 * dx 3)) +
    toL (MvPolynomial.X 2) • (dx 0 * dx 1 * dx 3) +
    -(toL (MvPolynomial.X 3) • (dx 0 * dx 1 * dx 2)) = _
  abel

private lemma localEulerForm_vol_coe (i : Fin 4) {dF : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K (dF + 4)) :
    let L := Localization.Away (MvPolynomial.X i * G)
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let ξ : L := Localization.mk G (⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * G))
    let dx : Fin 4 → DeRhamAlg K L := fun j => ExteriorAlgebra.ι L (KaehlerDifferential.D K L (toL (MvPolynomial.X j)))
    (deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) 3 (vol3 (p3AwayXiGBasis K i G hG))).1 =
      ξ ^ 4 • (toL (MvPolynomial.X i) • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        toL (MvPolynomial.X (i.succAbove 0)) • (dx i * dx (i.succAbove 1) * dx (i.succAbove 2)) -
        toL (MvPolynomial.X (i.succAbove 1)) • (dx (i.succAbove 0) * dx i * dx (i.succAbove 2)) -
        toL (MvPolynomial.X (i.succAbove 2)) • (dx (i.succAbove 0) * dx (i.succAbove 1) * dx i)) := by
  intro L toL ξ dx
  have hξX : ξ * toL (MvPolynomial.X i) = 1 := by
    rw [show toL (MvPolynomial.X i) = algebraMap (MvPolynomial (Fin 4) K) L (MvPolynomial.X i) from rfl,
        ← Localization.mk_one_eq_algebraMap]
    dsimp only [ξ]
    rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  have hD_ξ : KaehlerDifferential.D K L ξ = -(ξ ^ 2) • KaehlerDifferential.D K L (toL (MvPolynomial.X i)) := by
    have h0 := congrArg (KaehlerDifferential.D K L) hξX
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (ξ • ·) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, hξX, one_smul, ← sq] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  have hXiG : MvPolynomial.X i * G ∈ P3Grad K (1 + (dF + 4)) := SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  have hgen : ∀ r : Fin 3,
      projSecToLocAway K (MvPolynomial.X i * G)
        (ProjSecAway.mk (p3ZeroEquiv K) hXiG 1
          (MvPolynomial.X (i.succAbove r) * G)
          (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG)) =
        toL (MvPolynomial.X (i.succAbove r)) * ξ := fun r => by
    have hnum : MvPolynomial.X (i.succAbove r) * G ∈ P3Grad K (1 • (1 + (dF + 4))) := by
      simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG
    change (HomogeneousLocalization.Away.mk (P3Grad K) hXiG 1 (MvPolynomial.X (i.succAbove r) * G) hnum).val = _
    rw [HomogeneousLocalization.Away.val_mk,
        show toL (MvPolynomial.X (i.succAbove r)) = algebraMap (MvPolynomial (Fin 4) K) L (MvPolynomial.X (i.succAbove r)) from rfl,
        ← Localization.mk_one_eq_algebraMap]
    dsimp only [ξ]
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_one]⟩
  have hD_gen : ∀ r : Fin 3,
      KaehlerDifferential.D K L (toL (MvPolynomial.X (i.succAbove r)) * ξ) =
        ξ • KaehlerDifferential.D K L (toL (MvPolynomial.X (i.succAbove r))) -
          (toL (MvPolynomial.X (i.succAbove r)) * ξ ^ 2) • KaehlerDifferential.D K L (toL (MvPolynomial.X i)) := fun r => by
    rw [Derivation.leibniz, hD_ξ, smul_smul, mul_neg, neg_smul, sub_eq_add_neg, add_comm]
  rw [deRhamMap_coe]; dsimp only [vol3]
  rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
      p3AwayXiGBasis_apply, p3AwayXiGBasis_apply, p3AwayXiGBasis_apply,
      kaehlerMap_D, kaehlerMap_D, kaehlerMap_D, hgen 0, hgen 1, hgen 2,
      hD_gen 0, hD_gen 1, hD_gen 2]
  simp only [map_sub, map_smul]
  exact localEulerForm_wedge_expand K i ξ (fun j => toL (MvPolynomial.X j)) hξX dx
    (fun j => ExteriorAlgebra.ι_sq_zero _) (fun a b => exterior_ι_anticomm _ _)

private lemma localEulerForm_combine {L : Type u} [CommRing L] [Algebra K L]
    (c : K) (a b m : L) (v1 v2 : DeRhamAlg K L)
    (h1 : a * b = c • m) (h2 : c • v1 = v2) :
    a • (b • v1) = m • v2 := by
  rw [smul_smul, h1, smul_assoc, smul_comm c m v1, h2]

private lemma localEulerForm_scalar (i : Fin 4) {dF : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K (dF + 4)) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    let L := Localization.Away (MvPolynomial.X i * G)
    let ξ : L := Localization.mk G (⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * G))
    have hXiG : MvPolynomial.X i * G ∈ P3Grad K (1 + (dF + 4)) := SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    have hFX5 : F * MvPolynomial.X i ^ 5 ∈ P3Grad K (1 • (1 + (dF + 4))) := by
      have h1 := SetLike.mul_mem_graded hF (SetLike.pow_mem_graded 5 (mem_P3Grad_X K i))
      rwa [show dF + 5 • 1 = 1 • (1 + (dF + 4)) by simp only [smul_eq_mul]; ring] at h1
    projSecToLocAway K (MvPolynomial.X i * G)
      ((-1 : K) ^ i.1 • ProjSecAway.mk (p3ZeroEquiv K) hXiG 1 (F * MvPolynomial.X i ^ 5) hFX5) * ξ ^ 4 =
      (-1 : K) ^ i.1 •
        (Localization.mk (F * MvPolynomial.X i)
          (⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * G)) : L) := by
  intro L ξ hXiG hFX5
  rw [map_smul, smul_mul_assoc]
  congr 1
  change (HomogeneousLocalization.Away.mk (P3Grad K) hXiG 1 (F * MvPolynomial.X i ^ 5) hFX5).val * ξ ^ 4 = _
  rw [HomogeneousLocalization.Away.val_mk]
  dsimp only [ξ]
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, mul_pow]
  ring

/-- **Universal Pullback Identity for `localEulerForm`:**
On EVERY chart `i : Fin 4`, `localEulerForm` pulls back along `projSecToLocAway (X_i * G)` to the
EXACT SAME universal form `(F / G) • Ω_E` in `Ω³(Localization.Away (X_i * G))`! -/
lemma localEulerForm_toLocAway (i : Fin 4) {dF : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K (dF + 4)) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) 3 (localEulerForm K i G hG F hF) =
      (Localization.mk (F * MvPolynomial.X i)
          (⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * G)) :
          Localization.Away (MvPolynomial.X i * G)) •
        deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G))) 3
          (eulerFormPoly K) := by
  let L := Localization.Away (MvPolynomial.X i * G)
  let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
  let ξ : L := Localization.mk G (⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * G))
  let dx : Fin 4 → DeRhamAlg K L := fun j => ExteriorAlgebra.ι L (KaehlerDifferential.D K L (toL (MvPolynomial.X j)))
  apply Subtype.ext
  rw [localEulerForm, deRhamMap_smul, SetLike.val_smul, localEulerForm_vol_coe K i G hG,
      SetLike.val_smul, deRhamMap_coe, deRhamAlgMap_eulerFormPoly_coe K toL]
  exact localEulerForm_combine K ((-1 : K) ^ i.1) _ (ξ ^ 4) _ _ _
    (localEulerForm_scalar K i G hG F hF)
    (localEulerForm_sign_match K i (fun j => toL (MvPolynomial.X j)) dx
      (fun a b => exterior_ι_anticomm _ _))

private lemma projSecToLocAway_comp_projAwayMapAlg {d₁ d₂ : ℕ}
    {f q g : MvPolynomial (Fin 4) K} (hf : f ∈ P3Grad K d₁) (hq : q ∈ P3Grad K d₂)
    (hmul : g = f * q)
    (hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away g) f)) :
    let locMap : Localization.Away f →ₐ[K] Localization.Away g :=
      { toRingHom := IsLocalization.Away.lift f hu
        commutes' := fun c => by
          change IsLocalization.Away.lift f hu (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
          rw [IsLocalization.Away.lift_eq]; rfl }
    (projSecToLocAway K g).comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul) =
      locMap.comp (projSecToLocAway K f) := by
  intro locMap
  have hloc_eq : ∀ p : MvPolynomial (Fin 4) K,
      locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away f) p) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away g) p :=
    fun p => IsLocalization.Away.lift_eq f hu p
  ext z
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) hf
  change (projAwayMapAlg (p3ZeroEquiv K) hq hmul (HomogeneousLocalization.Away.mk (P3Grad K) hf n a ha)).val =
    locMap (HomogeneousLocalization.Away.mk (P3Grad K) hf n a ha).val
  rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  apply (hu.pow n).mul_right_cancel
  have hlift : locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away f) (f ^ n)) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away g) f ^ n := by
    rw [hloc_eq, map_pow]
  rw [← hlift, ← map_mul]
  have hcan : (Localization.mk a (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) : Localization.Away f) *
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away f) (f ^ n) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  rw [hcan, hloc_eq, hloc_eq, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one]
  rw [hmul, mul_pow]; ring

private lemma eulerTopForm_glue_side {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) (i j r : Fin 4)
    (q : MvPolynomial (Fin 4) K) (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * G) = (MvPolynomial.X r * G) * q)
    {U : (P3 K).Opens} (hij_open : U = Proj.basicOpen (P3Grad K) (MvPolynomial.X i * (MvPolynomial.X j * G)))
    (hle : U ≤ Proj.basicOpen (P3Grad K) (MvPolynomial.X r * G)) :
    let eIJ := (p3BasicEquiv K
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded (mem_P3Grad_X K j) hG)) (by omega)).trans
      (secEquivOfEq (sP3 K) hij_open.symm)
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * G))) 3
      (deRhamMap eIJ.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) hle 3
          (deRhamMap (p3BasicEquiv K
            (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom 3
            (localEulerForm K r G hG F hF)))) =
    (Localization.mk (F * MvPolynomial.X i * MvPolynomial.X j)
        (⟨MvPolynomial.X i * (MvPolynomial.X j * G), ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (MvPolynomial.X i * (MvPolynomial.X j * G))) :
        Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G))) •
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
        (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G)))) 3 (eulerFormPoly K) := by
  intro eIJ
  have hcomp_away : (eIJ.symm.toAlgHom.comp (secRes (sP3 K) hle)).comp
      (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom =
      projAwayMapAlg (p3ZeroEquiv K) hq hmul := by
    ext z
    have hres := p3BasicEquiv_res K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG)
      (by omega) hq hmul (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul⟩) z
    have h1 : secRes (sP3 K) hle (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega) z) =
        eIJ (projAwayMapAlg (p3ZeroEquiv K) hq hmul z) := by
      let y : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X r * G)) :=
        p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega) z
      have hcomp1 : (secRes (sP3 K) (le_of_eq hij_open)).comp
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul⟩)) =
          secRes (sP3 K) hle :=
        secRes_comp (sP3 K) (le_of_eq hij_open) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul⟩)
      exact ((congrArg (fun φ => φ y) hcomp1).symm.trans
        (congrArg (secRes (sP3 K) (le_of_eq hij_open)) hres))
    change eIJ.symm (secRes (sP3 K) hle (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega) z)) = _
    rw [h1, eIJ.symm_apply_apply]
  have hstep1 : deRhamMap eIJ.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) hle 3
          (deRhamMap (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom 3
            (localEulerForm K r G hG F hF))) =
      deRhamMap (projAwayMapAlg (p3ZeroEquiv K) hq hmul) 3 (localEulerForm K r G hG F hF) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp (secRes (sP3 K) hle)
      (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom 3)
      (localEulerForm K r G hG F hF)
    have hb := LinearMap.congr_fun (deRhamMap_comp eIJ.symm.toAlgHom
      ((secRes (sP3 K) hle).comp (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom) 3)
      (localEulerForm K r G hG F hF)
    have hc : eIJ.symm.toAlgHom.comp ((secRes (sP3 K) hle).comp
        (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) (by omega)).toAlgHom) =
        projAwayMapAlg (p3ZeroEquiv K) hq hmul := (AlgHom.comp_assoc _ _ _).symm.trans hcomp_away
    exact (congrArg (deRhamMap eIJ.symm.toAlgHom 3) ha.symm).trans
      (hb.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hc) _))
  rw [hstep1]
  have hur : IsUnit (algebraMap (MvPolynomial (Fin 4) K)
      (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G))) (MvPolynomial.X r * G)) := by
    have hu := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G)))
      (MvPolynomial.X i * (MvPolynomial.X j * G))
    rw [show algebraMap (MvPolynomial (Fin 4) K)
          (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G)))
          (MvPolynomial.X i * (MvPolynomial.X j * G)) =
        algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.X r * G) *
          algebraMap (MvPolynomial (Fin 4) K) _ q by rw [hmul, map_mul]] at hu
    exact isUnit_of_mul_isUnit_left hu
  let locMap : Localization.Away (MvPolynomial.X r * G) →ₐ[K]
      Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G)) :=
    { toRingHom := IsLocalization.Away.lift (MvPolynomial.X r * G) hur
      commutes' := fun c => by
        change IsLocalization.Away.lift (MvPolynomial.X r * G) hur
          (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  have hloc_eq : ∀ p : MvPolynomial (Fin 4) K,
      locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X r * G)) p) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G))) p :=
    fun p => IsLocalization.Away.lift_eq (MvPolynomial.X r * G) hur p
  have hsq : (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * G))).comp
      (projAwayMapAlg (p3ZeroEquiv K) hq hmul) =
      locMap.comp (projSecToLocAway K (MvPolynomial.X r * G)) :=
    projSecToLocAway_comp_projAwayMapAlg K (SetLike.mul_mem_graded (mem_P3Grad_X K r) hG) hq hmul hur
  have hstep2 : deRhamMap (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * G))) 3
        (deRhamMap (projAwayMapAlg (p3ZeroEquiv K) hq hmul) 3 (localEulerForm K r G hG F hF)) =
      deRhamMap locMap 3
        (deRhamMap (projSecToLocAway K (MvPolynomial.X r * G)) 3 (localEulerForm K r G hG F hF)) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * G)))
      (projAwayMapAlg (p3ZeroEquiv K) hq hmul) 3) (localEulerForm K r G hG F hF)
    have hb := LinearMap.congr_fun (deRhamMap_comp locMap (projSecToLocAway K (MvPolynomial.X r * G)) 3)
      (localEulerForm K r G hG F hF)
    exact ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hsq) _).trans hb)
  rw [hstep2, localEulerForm_toLocAway, deRhamMap_smul]
  have hloc_comp : locMap.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
      (Localization.Away (MvPolynomial.X r * G))) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
        (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G))) := by
    ext p; exact hloc_eq (MvPolynomial.X p)
  have hstep3 : deRhamMap locMap 3
        (deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
          (Localization.Away (MvPolynomial.X r * G))) 3 (eulerFormPoly K)) =
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
        (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * G)))) 3 (eulerFormPoly K) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp locMap
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X r * G))) 3)
      (eulerFormPoly K)
    exact ha.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hloc_comp) _)
  rw [hstep3]
  congr 1
  apply hur.mul_right_cancel
  rw [← hloc_eq (MvPolynomial.X r * G), ← map_mul]
  have hcan : (Localization.mk (F * MvPolynomial.X r)
        (⟨MvPolynomial.X r * G, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X r * G)) :
        Localization.Away (MvPolynomial.X r * G)) *
      algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.X r * G) =
      algebraMap (MvPolynomial (Fin 4) K) _ (F * MvPolynomial.X r) := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  rw [hcan, hloc_eq, hloc_eq, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one]
  ring

private lemma eulerTopForm_exists {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    ∃ ω : deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) G) 3,
      ∀ i : Fin 4,
        deRhamSecRes (sP3 K)
            (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) 3 ω =
          deRhamMap (p3BasicEquiv K
            (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)).toAlgHom 3
            (localEulerForm K i G hG F hF) := by
  let W := Proj.basicOpen (P3Grad K) G
  have hW : IsAffineOpen W := Proj.isAffineOpen_basicOpen (P3Grad K) G hG (by omega)
  let V : Fin 4 → (P3 K).Opens := fun i => Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G)
  have hVaff : ∀ i : Fin 4, IsAffineOpen (V i) := fun i =>
    Proj.isAffineOpen_basicOpen (P3Grad K) (MvPolynomial.X i * G)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)
  have hcov : ⨆ i : Fin 4, V i = W := by
    apply le_antisymm
    · refine iSup_le fun i => Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G)
        ⟨MvPolynomial.X i, mul_comm _ _⟩
    · intro x hx
      have htop : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
      exact Opens.mem_iSup.mpr ⟨i, by rw [show V i = p3Open K i ⊓ W from Proj.basicOpen_mul _ _ _]; exact ⟨hi, hx⟩⟩
  let c0 : cechObj (sP3 K) V 3 0 := fun α =>
    deRhamSecRes (sP3 K) (opensInter_le V α 0) 3
      (deRhamMap (p3BasicEquiv K
        (SetLike.mul_mem_graded (mem_P3Grad_X K (α 0)) hG) (by omega)).toAlgHom 3
        (localEulerForm K (α 0) G hG F hF))
  have hc0_cocycle : cechDiff (sP3 K) V 3 0 c0 = 0 := by
    funext α
    change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face V α k) 3 (c0 (α ∘ k.succAbove)) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
      add_neg_eq_zero, c0, deRhamSecRes_comp_apply, Function.comp_apply]
    let i := α 0; let j := α 1
    have hij_open : opensInter V α = Proj.basicOpen (P3Grad K) (MvPolynomial.X i * (MvPolynomial.X j * G)) := by
      change (⨅ r : Fin 2, Proj.basicOpen (P3Grad K) (MvPolynomial.X (α r) * G)) = _
      rw [fin_iInf_succ, iInf_fin_one, ← Proj.basicOpen_mul]
      change Proj.basicOpen (P3Grad K) ((MvPolynomial.X i * G) * (MvPolynomial.X j * G)) = _
      simp only [Proj.basicOpen_mul, inf_assoc, inf_left_comm]
      exact inf_eq_right.mpr (inf_le_right.trans inf_le_right)
    let eIJ := (p3BasicEquiv K
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded (mem_P3Grad_X K j) hG)) (by omega)).trans
      (secEquivOfEq (sP3 K) hij_open.symm)
    have hmul_j : MvPolynomial.X i * (MvPolynomial.X j * G) = (MvPolynomial.X j * G) * MvPolynomial.X i := by ring
    have hmul_i : MvPolynomial.X i * (MvPolynomial.X j * G) = (MvPolynomial.X i * G) * MvPolynomial.X j := by ring
    apply deRhamMap_algEquiv_injective eIJ.symm 3
    apply deRhamMap_projSecToLocAway_XiG_injective K i (MvPolynomial.X j * G)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) hG) 3
    exact (eulerTopForm_glue_side K G hG F hF i j j (MvPolynomial.X i) (mem_P3Grad_X K i) hmul_j hij_open _).trans
      (eulerTopForm_glue_side K G hG F hF i j i (MvPolynomial.X j) (mem_P3Grad_X K j) hmul_i hij_open _).symm
  obtain ⟨ω, hω⟩ := (cechAugExact_of_affine (sP3 K) hW V hVaff hcov 3).exact0 c0 hc0_cocycle
  refine ⟨ω, fun i => ?_⟩
  have h0 := congrFun hω (fun _ : Fin 1 => i)
  have hopen : opensInter V (fun _ : Fin 1 => i) = V i := by
    apply le_antisymm (opensInter_le V _ 0); exact le_iInf fun _ => le_refl _
  have h1 := congrArg (deRhamSecRes (sP3 K) (le_of_eq hopen.symm) 3) h0
  change deRhamSecRes (sP3 K) (le_of_eq hopen.symm) 3 (deRhamSecRes (sP3 K) _ 3 ω) =
    deRhamSecRes (sP3 K) (le_of_eq hopen.symm) 3 (c0 (fun _ : Fin 1 => i)) at h1
  simpa only [c0, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply] using h1

/-- **Global Glued Euler Top 3-Form `eulerTopForm G hG F hF ∈ Ω³(D_+(G))`**, uniquely characterized
by pulling back to `(F / G) • Ω_E` in `Ω³(Localization.Away G)`! -/
def eulerTopForm {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) G) 3 :=
  Classical.choose (eulerTopForm_exists K G hG F hF)

lemma eulerTopForm_res_Xi {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) (i : Fin 4) :
    deRhamSecRes (sP3 K)
        (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X i * G) ⟨MvPolynomial.X i, mul_comm _ _⟩) 3
        (eulerTopForm K G hG F hF) =
      deRhamMap (p3BasicEquiv K
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)).toAlgHom 3
        (localEulerForm K i G hG F hF) :=
  Classical.choose_spec (eulerTopForm_exists K G hG F hF) i

/-- Fast algebraic expansion of `e a ∧ e b ∧ e c` in `⋀³` of a rank-4 module (only 4 ordered cases!). -/
private lemma exterior4_triple_expand {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]
    (e : Fin 4 → M) (a b c : Fin 4) :
    ExteriorAlgebra.ι A (e a) * ExteriorAlgebra.ι A (e b) * ExteriorAlgebra.ι A (e c) =
      ∑ j : Fin 4,
        ((if a = j.succAbove 0 then (1 : A) else 0) * ((if b = j.succAbove 1 then 1 else 0) * (if c = j.succAbove 2 then 1 else 0) -
          (if c = j.succAbove 1 then 1 else 0) * (if b = j.succAbove 2 then 1 else 0)) -
        (if b = j.succAbove 0 then 1 else 0) * ((if a = j.succAbove 1 then 1 else 0) * (if c = j.succAbove 2 then 1 else 0) -
          (if c = j.succAbove 1 then 1 else 0) * (if a = j.succAbove 2 then 1 else 0)) +
        (if c = j.succAbove 0 then 1 else 0) * ((if a = j.succAbove 1 then 1 else 0) * (if b = j.succAbove 2 then 1 else 0) -
          (if b = j.succAbove 1 then 1 else 0) * (if a = j.succAbove 2 then 1 else 0))) •
        (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) * ExteriorAlgebra.ι A (e (j.succAbove 2))) := by
  let coeff (x y z j : Fin 4) : A :=
    (if x = j.succAbove 0 then 1 else 0) * ((if y = j.succAbove 1 then 1 else 0) * (if z = j.succAbove 2 then 1 else 0) -
      (if z = j.succAbove 1 then 1 else 0) * (if y = j.succAbove 2 then 1 else 0)) -
    (if y = j.succAbove 0 then 1 else 0) * ((if x = j.succAbove 1 then 1 else 0) * (if z = j.succAbove 2 then 1 else 0) -
      (if z = j.succAbove 1 then 1 else 0) * (if x = j.succAbove 2 then 1 else 0)) +
    (if z = j.succAbove 0 then 1 else 0) * ((if x = j.succAbove 1 then 1 else 0) * (if y = j.succAbove 2 then 1 else 0) -
      (if y = j.succAbove 1 then 1 else 0) * (if x = j.succAbove 2 then 1 else 0))
  have hord : ∀ x y z : Fin 4, x < y → y < z →
      ExteriorAlgebra.ι A (e x) * ExteriorAlgebra.ι A (e y) * ExteriorAlgebra.ι A (e z) =
        ∑ j : Fin 4, coeff x y z j •
          (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) *
            ExteriorAlgebra.ι A (e (j.succAbove 2))) := by
    intro x y z hxy hyz
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases x <;> fin_cases y <;> fin_cases z <;> dsimp only at hxy hyz ⊢ <;>
      simp only [Fin.lt_def] at hxy hyz <;> try (exfalso; omega)
    all_goals
      rw [Fin.sum_univ_four]
      simp only [coeff, h0, h1, h2, h3,
        show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
        show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
        show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
        show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, sub_zero, zero_sub, mul_one,
        one_mul, add_zero, zero_add, neg_zero, sub_self, zero_smul, one_smul]
  have hswap12 : ∀ x y z : Fin 4,
      (ExteriorAlgebra.ι A (e x) * ExteriorAlgebra.ι A (e y) * ExteriorAlgebra.ι A (e z) =
        ∑ j : Fin 4, coeff x y z j •
          (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) *
            ExteriorAlgebra.ι A (e (j.succAbove 2)))) →
      ExteriorAlgebra.ι A (e y) * ExteriorAlgebra.ι A (e x) * ExteriorAlgebra.ι A (e z) =
        ∑ j : Fin 4, coeff y x z j •
          (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) *
            ExteriorAlgebra.ι A (e (j.succAbove 2))) := by
    intro x y z h
    rw [exterior_ι_anticomm (e y) (e x), neg_mul, h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul]; congr 1; dsimp only [coeff]; ring
  have hswap23 : ∀ x y z : Fin 4,
      (ExteriorAlgebra.ι A (e x) * ExteriorAlgebra.ι A (e y) * ExteriorAlgebra.ι A (e z) =
        ∑ j : Fin 4, coeff x y z j •
          (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) *
            ExteriorAlgebra.ι A (e (j.succAbove 2)))) →
      ExteriorAlgebra.ι A (e x) * ExteriorAlgebra.ι A (e z) * ExteriorAlgebra.ι A (e y) =
        ∑ j : Fin 4, coeff x z y j •
          (ExteriorAlgebra.ι A (e (j.succAbove 0)) * ExteriorAlgebra.ι A (e (j.succAbove 1)) *
            ExteriorAlgebra.ι A (e (j.succAbove 2))) := by
    intro x y z h
    rw [mul_assoc, exterior_ι_anticomm (e z) (e y), mul_neg, ← mul_assoc, h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul]; congr 1; dsimp only [coeff]; ring
  change ExteriorAlgebra.ι A (e a) * ExteriorAlgebra.ι A (e b) * ExteriorAlgebra.ι A (e c) =
    ∑ j : Fin 4, coeff a b c j • _
  by_cases hab : a = b
  · subst hab; rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    have : coeff a a c j = 0 := by dsimp only [coeff]; ring
    rw [this, zero_smul]
  by_cases hbc : b = c
  · subst hbc; rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    have : coeff a b b j = 0 := by dsimp only [coeff]; ring
    rw [this, zero_smul]
  by_cases hac : a = c
  · subst hac
    rw [mul_assoc, exterior_ι_anticomm (e b) (e a), mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    have : coeff a b a j = 0 := by dsimp only [coeff]; ring
    rw [this, zero_smul]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
  · exact hord a b c h1 h2
  · rcases lt_or_gt_of_ne hac with h3 | h3
    · exact hswap23 a c b (hord a c b h3 h2)
    · exact hswap23 a c b (hswap12 c a b (hord c a b h3 h1))
  · rcases lt_or_gt_of_ne hac with h3 | h3
    · exact hswap12 b a c (hord b a c h1 h3)
    · exact hswap12 b a c (hswap23 b c a (hord b c a h2 h3))
  · exact hswap12 b a c (hswap23 b c a (hswap12 c b a (hord c b a h2 h1)))

private lemma deRhamMap_coord_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    (bA : Module.Basis (Fin 4) A (KaehlerDifferential K A))
    (bB : Module.Basis (Fin 4) B (KaehlerDifferential K B))
    (hb : ∀ s : Fin 4, kaehlerMap φ (bA s) = bB s)
    (j : Fin 4) (ω : deRhamModule K A 3) :
    deRhamAlgToBase (K := K) B (interiorContraction (bB.coord (j.succAbove 2))
      (interiorContraction (bB.coord (j.succAbove 1))
        (interiorContraction (bB.coord (j.succAbove 0)) (deRhamMap φ 3 ω).1))) =
    φ (deRhamAlgToBase (K := K) A (interiorContraction (bA.coord (j.succAbove 2))
      (interiorContraction (bA.coord (j.succAbove 1))
        (interiorContraction (bA.coord (j.succAbove 0)) ω.1)))) := by
  have hint : ∀ (r : Fin 4) (x : DeRhamAlg K A),
      interiorContraction (bB.coord r) (deRhamAlgMap φ x) =
        deRhamAlgMap φ (interiorContraction (bA.coord r) x) := by
    intro r x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap, map_zero]
    | ι η =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap]
      congr 1
      conv_lhs => rw [← bA.sum_repr η]
      conv_rhs => rw [← bA.sum_repr η]
      simp only [map_sum, map_smul, kaehlerMap_smul, smul_eq_mul, Module.Basis.coord_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hb s, Module.Basis.repr_self, Module.Basis.repr_self]
      simp only [Finsupp.single_apply]; split_ifs <;> simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul u v hu hv =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          deRhamAlgMap_parity, hu, hv]
  have hbase : ∀ x : DeRhamAlg K A,
      deRhamAlgToBase (K := K) B (deRhamAlgMap φ x) = φ (deRhamAlgToBase (K := K) A x) := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a => rw [deRhamAlgMap_algebraMap, deRhamAlgToBase_algebraMap, deRhamAlgToBase_algebraMap]
    | ι η => rw [deRhamAlgMap_ι, deRhamAlgToBase_ι, deRhamAlgToBase_ι, map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul u v hu hv => simp only [map_mul, hu, hv]
  rw [deRhamMap_coe, hint, hint, hint, hbase]

private lemma deRham3_expand_basis4 {A : Type u} [CommRing A] [Algebra K A]
    (bA : Module.Basis (Fin 4) A (KaehlerDifferential K A)) (ω : deRhamModule K A 3) :
    ω.1 = ∑ j : Fin 4,
      (deRhamAlgToBase (K := K) A (interiorContraction (bA.coord (j.succAbove 2))
        (interiorContraction (bA.coord (j.succAbove 1))
          (interiorContraction (bA.coord (j.succAbove 0)) ω.1)))) •
        (ExteriorAlgebra.ι A (bA (j.succAbove 0)) *
          ExteriorAlgebra.ι A (bA (j.succAbove 1)) *
          ExteriorAlgebra.ι A (bA (j.succAbove 2))) := by
  have htri : ∀ a b c : Fin 4,
      ExteriorAlgebra.ι A (bA a) * ExteriorAlgebra.ι A (bA b) * ExteriorAlgebra.ι A (bA c) =
        ∑ j : Fin 4,
          (deRhamAlgToBase (K := K) A (interiorContraction (bA.coord (j.succAbove 2))
            (interiorContraction (bA.coord (j.succAbove 1))
              (interiorContraction (bA.coord (j.succAbove 0))
                (ExteriorAlgebra.ι A (bA a) * ExteriorAlgebra.ι A (bA b) * ExteriorAlgebra.ι A (bA c)))))) •
            (ExteriorAlgebra.ι A (bA (j.succAbove 0)) *
              ExteriorAlgebra.ι A (bA (j.succAbove 1)) *
              ExteriorAlgebra.ι A (bA (j.succAbove 2))) := by
    intro a b c
    have hct : ∀ j : Fin 4,
        deRhamAlgToBase (K := K) A (interiorContraction (bA.coord (j.succAbove 2))
          (interiorContraction (bA.coord (j.succAbove 1))
            (interiorContraction (bA.coord (j.succAbove 0))
              (ExteriorAlgebra.ι A (bA a) * ExteriorAlgebra.ι A (bA b) * ExteriorAlgebra.ι A (bA c))))) =
        (if a = j.succAbove 0 then 1 else 0) * ((if b = j.succAbove 1 then 1 else 0) * (if c = j.succAbove 2 then 1 else 0) -
          (if c = j.succAbove 1 then 1 else 0) * (if b = j.succAbove 2 then 1 else 0)) -
        (if b = j.succAbove 0 then 1 else 0) * ((if a = j.succAbove 1 then 1 else 0) * (if c = j.succAbove 2 then 1 else 0) -
          (if c = j.succAbove 1 then 1 else 0) * (if a = j.succAbove 2 then 1 else 0)) +
        (if c = j.succAbove 0 then 1 else 0) * ((if a = j.succAbove 1 then 1 else 0) * (if b = j.succAbove 2 then 1 else 0) -
          (if b = j.succAbove 1 then 1 else 0) * (if a = j.succAbove 2 then 1 else 0)) := fun j => by
      simp only [interiorContraction_mul, interiorContraction_ι, interiorContraction_algebraMap,
        deRhamParity_ι, AlgHom.commutes, map_add, map_neg, map_mul,
        Algebra.algebraMap_self, RingHom.id_apply, mul_zero, zero_mul, add_zero, zero_add,
        neg_zero, neg_neg, neg_mul, mul_neg, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      ring
    simp_rw [hct]
    exact exterior4_triple_expand bA a b c
  have hmem : ω.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 3)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    have hv : ∀ r : Fin 3, v r = ∑ s : Fin 4, bA.coord s (v r) • bA s := fun r => by
      simpa [Module.Basis.coord_apply] using (bA.sum_repr (v r)).symm
    have hι : ExteriorAlgebra.ιMulti A 3 v =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (bA.coord a (v 0) * bA.coord b (v 1) * bA.coord c (v 2)) •
            (ExteriorAlgebra.ι A (bA a) * ExteriorAlgebra.ι A (bA b) * ExteriorAlgebra.ι A (bA c)) := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc]
      conv_lhs => rw [hv 0, hv 1, hv 2]
      simp only [map_sum, map_smul]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hι]
    simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext c
      rw [htri a b c]
      simp only [Finset.smul_sum]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · simp
  · intro u w _ _ hu hw
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hu, ← hw]
  · intro r u _ hu
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← hu]

private lemma deRhamMap_locAway_X0_inj (G : MvPolynomial (Fin 4) K) (hG0 : G ≠ 0)
    (huG_X0 : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X (0 : Fin 4) * G)) G)) :
    let locMap : Localization.Away G →ₐ[K] Localization.Away (MvPolynomial.X (0 : Fin 4) * G) :=
      { toRingHom := IsLocalization.Away.lift G huG_X0
        commutes' := fun c => by
          change IsLocalization.Away.lift G huG_X0 (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
          rw [IsLocalization.Away.lift_eq]; rfl }
    Function.Injective (deRhamMap locMap 3) := by
  intro locMap
  let LG := Localization.Away G
  let LXG := Localization.Away (MvPolynomial.X (0 : Fin 4) * G)
  have hlift : ∀ p : MvPolynomial (Fin 4) K, locMap (algebraMap (MvPolynomial (Fin 4) K) LG p) =
      algebraMap (MvPolynomial (Fin 4) K) LXG p := fun p => IsLocalization.Away.lift_eq G huG_X0 p
  have hloc_inj : Function.Injective locMap := by
    intro x y hxy
    obtain ⟨⟨a, _, m, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers G) x
    obtain ⟨⟨b, _, n, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers G) y
    have hmul : locMap (x * algebraMap (MvPolynomial (Fin 4) K) LG (G ^ (m + n))) =
        locMap (y * algebraMap (MvPolynomial (Fin 4) K) LG (G ^ (m + n))) := by
      rw [map_mul, map_mul, hxy]
    have h1 : x * algebraMap (MvPolynomial (Fin 4) K) LG (G ^ (m + n)) =
        algebraMap (MvPolynomial (Fin 4) K) LG (a * G ^ n) := by
      rw [pow_add, map_mul, ← mul_assoc, hx, map_mul]
    have h2 : y * algebraMap (MvPolynomial (Fin 4) K) LG (G ^ (m + n)) =
        algebraMap (MvPolynomial (Fin 4) K) LG (b * G ^ m) := by
      rw [pow_add, mul_comm (G ^ m), map_mul, ← mul_assoc, hy, map_mul]
    rw [h1, h2, hlift, hlift] at hmul
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (MvPolynomial.X (0 : Fin 4) * G)) hmul
    have hne : (MvPolynomial.X (0 : Fin 4) * G) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero (MvPolynomial.X_ne_zero 0) hG0)
    have hab : a * G ^ n = b * G ^ m := mul_left_cancel₀ hne hk
    have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) LG (G ^ (m + n))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit G).pow (m + n)
    exact hu.mul_right_cancel (h1.trans ((congrArg (algebraMap (MvPolynomial (Fin 4) K) LG) hab).trans h2.symm))
  let bLG : Module.Basis (Fin 4) LG (KaehlerDifferential K LG) :=
    ((poly4KaehlerBasis K).baseChange LG).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) LG)
  let bLXG : Module.Basis (Fin 4) LXG (KaehlerDifferential K LXG) :=
    ((poly4KaehlerBasis K).baseChange LXG).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) LXG)
  have hbLG_apply : ∀ j : Fin 4, bLG j = KaehlerDifferential.D K LG (algebraMap (MvPolynomial (Fin 4) K) LG (MvPolynomial.X j)) := by
    intro j
    change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) LG)
      (((poly4KaehlerBasis K).baseChange LG) j) = _
    rw [Module.Basis.baseChange_apply, poly4KaehlerBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  have hbLXG_apply : ∀ j : Fin 4, bLXG j = KaehlerDifferential.D K LXG (algebraMap (MvPolynomial (Fin 4) K) LXG (MvPolynomial.X j)) := by
    intro j
    change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) LXG)
      (((poly4KaehlerBasis K).baseChange LXG) j) = _
    rw [Module.Basis.baseChange_apply, poly4KaehlerBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  have hkm : ∀ s : Fin 4, kaehlerMap locMap (bLG s) = bLXG s := fun s => by
    rw [hbLG_apply, hbLXG_apply, kaehlerMap_D]
    congr 1; exact hlift (MvPolynomial.X s)
  intro ω₁ ω₂ hω
  apply Subtype.ext
  rw [deRham3_expand_basis4 K bLG ω₁, deRham3_expand_basis4 K bLG ω₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply hloc_inj
  have hEq : deRhamAlgToBase (K := K) LXG (interiorContraction (bLXG.coord (j.succAbove 2))
        (interiorContraction (bLXG.coord (j.succAbove 1))
          (interiorContraction (bLXG.coord (j.succAbove 0)) (deRhamMap locMap 3 ω₁).1))) =
      deRhamAlgToBase (K := K) LXG (interiorContraction (bLXG.coord (j.succAbove 2))
        (interiorContraction (bLXG.coord (j.succAbove 1))
          (interiorContraction (bLXG.coord (j.succAbove 0)) (deRhamMap locMap 3 ω₂).1))) :=
    congrArg (fun (ω : deRhamModule K LXG 3) => deRhamAlgToBase (K := K) LXG
      (interiorContraction (bLXG.coord (j.succAbove 2))
        (interiorContraction (bLXG.coord (j.succAbove 1))
          (interiorContraction (bLXG.coord (j.succAbove 0)) ω.1)))) hω
  exact (deRhamMap_coord_comm K locMap bLG bLXG hkm j ω₁).symm.trans
    (hEq.trans (deRhamMap_coord_comm K locMap bLG bLXG hkm j ω₂))

/-- **Universal Characterization of `eulerTopForm` in `Ω³(Localization.Away G)`:**
`eulerTopForm K G hG F hF` pulls back along `projSecToLocAway K G` to `(F / G) • Ω_E`! -/
theorem eulerTopForm_toLocAway {dF : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF) :
    deRhamMap (projSecToLocAway K G) 3
        (deRhamMap (projBasicOpenSecEquiv (p3ZeroEquiv K) hG (by omega)).symm.toAlgHom 3
          (eulerTopForm K G hG F hF)) =
      (Localization.mk F (⟨G, ⟨1, pow_one _⟩⟩ : Submonoid.powers G) : Localization.Away G) •
        deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G)) 3
          (eulerFormPoly K) := by
  by_cases hG0 : G = 0
  · subst hG0
    have : Subsingleton (Localization.Away (0 : MvPolynomial (Fin 4) K)) :=
      IsLocalization.subsingleton (R := MvPolynomial (Fin 4) K)
        (M := Submonoid.powers (0 : MvPolynomial (Fin 4) K))
        (S := Localization.Away (0 : MvPolynomial (Fin 4) K)) ⟨1, pow_one 0⟩
    have : Subsingleton (KaehlerDifferential K (Localization.Away (0 : MvPolynomial (Fin 4) K))) :=
      Module.subsingleton (Localization.Away (0 : MvPolynomial (Fin 4) K)) _
    have : Subsingleton (DeRhamAlg K (Localization.Away (0 : MvPolynomial (Fin 4) K))) :=
      Module.subsingleton (Localization.Away (0 : MvPolynomial (Fin 4) K)) _
    exact Subsingleton.elim _ _
  · let LG := Localization.Away G
    let LXG := Localization.Away (MvPolynomial.X (0 : Fin 4) * G)
    have huG_X0 : IsUnit (algebraMap (MvPolynomial (Fin 4) K) LXG G) := by
      have hu := IsLocalization.Away.algebraMap_isUnit (S := LXG) (MvPolynomial.X (0 : Fin 4) * G)
      rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu
    let locMap : LG →ₐ[K] LXG :=
      { toRingHom := IsLocalization.Away.lift G huG_X0
        commutes' := fun c => by
          change IsLocalization.Away.lift G huG_X0 (algebraMap (MvPolynomial (Fin 4) K) LG (MvPolynomial.C c)) = _
          rw [IsLocalization.Away.lift_eq]; rfl }
    have hlift_X0 : ∀ p : MvPolynomial (Fin 4) K, locMap (algebraMap (MvPolynomial (Fin 4) K) LG p) =
        algebraMap (MvPolynomial (Fin 4) K) LXG p := fun p => IsLocalization.Away.lift_eq G huG_X0 p
    apply deRhamMap_locAway_X0_inj K G hG0 huG_X0
    have hsq : (projSecToLocAway K (MvPolynomial.X 0 * G)).comp
        (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)) =
        locMap.comp (projSecToLocAway K G) :=
      projSecToLocAway_comp_projAwayMapAlg K hG (mem_P3Grad_X K 0) (mul_comm _ _) huG_X0
    have hstep1 : deRhamMap locMap 3 (deRhamMap (projSecToLocAway K G) 3
          (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF))) =
        deRhamMap (projSecToLocAway K (MvPolynomial.X 0 * G)) 3
          (deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)) 3
            (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF))) := by
      have ha := LinearMap.congr_fun (deRhamMap_comp locMap (projSecToLocAway K G) 3)
        (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF))
      have hb := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K (MvPolynomial.X 0 * G))
        (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)) 3)
        (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF))
      exact ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hsq.symm) _).trans hb)
    have haway_eq : deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)) 3
        (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3
          (eulerTopForm K G hG F hF)) =
        localEulerForm K 0 G hG F hF := by
      let e0 := p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)
      have hcomm : (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)).comp
          (p3BasicEquiv K hG (by omega)).symm.toAlgHom =
          e0.symm.toAlgHom.comp (secRes (sP3 K)
            (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X 0 * G) ⟨MvPolynomial.X 0, mul_comm _ _⟩)) := by
        ext s
        obtain ⟨z, rfl⟩ := (p3BasicEquiv K hG (by omega)).surjective s
        have hres : secRes (sP3 K)
            (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X 0 * G) ⟨MvPolynomial.X 0, mul_comm _ _⟩)
            (p3BasicEquiv K hG (by omega) z) =
            e0 (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _) z) :=
          p3BasicEquiv_res K hG (by omega) (mem_P3Grad_X K 0) (mul_comm _ _)
            (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X 0 * G) ⟨MvPolynomial.X 0, mul_comm _ _⟩) z
        change projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)
            ((p3BasicEquiv K hG (by omega)).symm (p3BasicEquiv K hG (by omega) z)) =
          e0.symm (secRes (sP3 K) _ (p3BasicEquiv K hG (by omega) z))
        rw [AlgEquiv.symm_apply_apply, hres, e0.symm_apply_apply]
      have ha := LinearMap.congr_fun (deRhamMap_comp
        (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _))
        (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3) (eulerTopForm K G hG F hF)
      have hb := LinearMap.congr_fun (deRhamMap_comp e0.symm.toAlgHom
        (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X 0 * G) ⟨MvPolynomial.X 0, mul_comm _ _⟩)) 3)
        (eulerTopForm K G hG F hF)
      have hstep : deRhamMap (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) (mul_comm _ _)) 3
            (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF)) =
          deRhamMap e0.symm.toAlgHom 3
            (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (MvPolynomial.X 0 * G) ⟨MvPolynomial.X 0, mul_comm _ _⟩) 3
              (eulerTopForm K G hG F hF)) :=
        ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hcomm) _).trans hb)
      rw [hstep, eulerTopForm_res_Xi K G hG F hF 0]
      have hid : e0.symm.toAlgHom.comp e0.toAlgHom = AlgHom.id K _ := by ext a; exact e0.symm_apply_apply a
      have hc := LinearMap.congr_fun (deRhamMap_comp e0.symm.toAlgHom e0.toAlgHom 3) (localEulerForm K 0 G hG F hF)
      exact hc.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hid) _).trans
        (by rw [deRhamMap_id, LinearMap.id_apply]))
    change deRhamMap locMap 3 (deRhamMap (projSecToLocAway K G) 3
        (deRhamMap (p3BasicEquiv K hG (by omega)).symm.toAlgHom 3 (eulerTopForm K G hG F hF))) = _
    rw [hstep1, haway_eq, localEulerForm_toLocAway K 0 G hG F hF, deRhamMap_smul]
    have hloc_comp : locMap.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) LG) =
        IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) LXG := by
      ext p; exact hlift_X0 (MvPolynomial.X p)
    have hstep2 : deRhamMap locMap 3 (deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) LG) 3 (eulerFormPoly K)) =
        deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) LXG) 3 (eulerFormPoly K) := by
      have ha := LinearMap.congr_fun (deRhamMap_comp locMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) LG) 3)
        (eulerFormPoly K)
      exact ha.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hloc_comp) _)
    rw [hstep2]
    congr 1
    apply huG_X0.mul_right_cancel
    rw [← hlift_X0 G, ← map_mul]
    have hcan : (Localization.mk F (⟨G, ⟨1, pow_one _⟩⟩ : Submonoid.powers G) : LG) *
        algebraMap (MvPolynomial (Fin 4) K) LG G = algebraMap (MvPolynomial (Fin 4) K) LG F := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
    rw [hcan, hlift_X0, hlift_X0, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

/-- Restriction compatibility of `eulerTopForm`: restricting `F / G • Ω_E` to `D_+(G * H)` gives `(F * H) / (G * H) • Ω_E`! -/
lemma eulerTopForm_res_mul {dF dH : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K (dF + 4))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K dF)
    (H : MvPolynomial (Fin 4) K) (hH : H ∈ P3Grad K dH) :
    deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩) 3
        (eulerTopForm K G hG F hF) =
      eulerTopForm K (G * H)
        (by have := SetLike.mul_mem_graded hG hH; rwa [show dF + 4 + dH = (dF + dH) + 4 by omega] at this)
        (F * H) (SetLike.mul_mem_graded hF hH) := by
  let hGH : G * H ∈ P3Grad K ((dF + dH) + 4) := by
    have := SetLike.mul_mem_graded hG hH; rwa [show dF + 4 + dH = (dF + dH) + 4 by omega] at this
  let eG := p3BasicEquiv K hG (by omega)
  let eGH := p3BasicEquiv K hGH (by omega)
  apply deRhamMap_algEquiv_injective eGH.symm 3
  apply deRhamMap_projSecToLocAway_injective K (by omega) (G * H) hGH 3
  have hR := eulerTopForm_toLocAway K (G * H) hGH (F * H) (SetLike.mul_mem_graded hF hH)
  have hL := eulerTopForm_toLocAway K G hG F hF
  have hcomm : eGH.symm.toAlgHom.comp (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩)) =
      (projAwayMapAlg (p3ZeroEquiv K) hH rfl).comp eG.symm.toAlgHom := by
    ext s; obtain ⟨z, rfl⟩ := eG.surjective s
    have hres : secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩) (eG z) =
        eGH (projAwayMapAlg (p3ZeroEquiv K) hH rfl z) :=
      p3BasicEquiv_res K hG (by omega) hH rfl
        (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩) z
    change eGH.symm (secRes (sP3 K) _ (eG z)) = projAwayMapAlg (p3ZeroEquiv K) hH rfl (eG.symm (eG z))
    rw [eG.symm_apply_apply, hres, eGH.symm_apply_apply]
  have huG : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (G * H)) G) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (G * H)) (G * H)
    rw [map_mul] at hu; exact isUnit_of_mul_isUnit_left hu
  let locMap : Localization.Away G →ₐ[K] Localization.Away (G * H) :=
    { toRingHom := IsLocalization.Away.lift G huG
      commutes' := fun c => by
        change IsLocalization.Away.lift G huG (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  have hloc_eq : ∀ p : MvPolynomial (Fin 4) K,
      locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) p) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (G * H)) p :=
    fun p => IsLocalization.Away.lift_eq G huG p
  have hsq : (projSecToLocAway K (G * H)).comp (projAwayMapAlg (p3ZeroEquiv K) hH rfl) =
      locMap.comp (projSecToLocAway K G) :=
    projSecToLocAway_comp_projAwayMapAlg K hG hH rfl huG
  have hstep1 : deRhamMap eGH.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩) 3
          (eulerTopForm K G hG F hF)) =
      deRhamMap (projAwayMapAlg (p3ZeroEquiv K) hH rfl) 3
        (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF)) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp eGH.symm.toAlgHom
      (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩)) 3) (eulerTopForm K G hG F hF)
    have hb := LinearMap.congr_fun (deRhamMap_comp (projAwayMapAlg (p3ZeroEquiv K) hH rfl)
      eG.symm.toAlgHom 3) (eulerTopForm K G hG F hF)
    exact ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hcomm) _).trans hb)
  have hstep2 : deRhamMap (projSecToLocAway K (G * H)) 3
        (deRhamMap (projAwayMapAlg (p3ZeroEquiv K) hH rfl) 3
          (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF))) =
      deRhamMap locMap 3 (deRhamMap (projSecToLocAway K G) 3
        (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF))) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K (G * H))
      (projAwayMapAlg (p3ZeroEquiv K) hH rfl) 3) (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF))
    have hb := LinearMap.congr_fun (deRhamMap_comp locMap (projSecToLocAway K G) 3)
      (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF))
    exact ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hsq) _).trans hb)
  have hloc_comp : locMap.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G)) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away (G * H)) := by
    ext p; exact hloc_eq (MvPolynomial.X p)
  have hstep3 : deRhamMap locMap 3
        (deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G)) 3 (eulerFormPoly K)) =
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away (G * H))) 3 (eulerFormPoly K) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp locMap
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G)) 3) (eulerFormPoly K)
    exact ha.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hloc_comp) _)
  have hLHS : deRhamMap (projSecToLocAway K (G * H)) 3
        (deRhamMap eGH.symm.toAlgHom 3
          (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) G (G * H) ⟨H, rfl⟩) 3
            (eulerTopForm K G hG F hF))) =
      locMap (Localization.mk F (⟨G, ⟨1, pow_one _⟩⟩ : Submonoid.powers G) : Localization.Away G) •
        deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away (G * H))) 3 (eulerFormPoly K) := by
    have h1 := (congrArg (deRhamMap (projSecToLocAway K (G * H)) 3) hstep1).trans hstep2
    have h2 : deRhamMap locMap 3 (deRhamMap (projSecToLocAway K G) 3
          (deRhamMap eG.symm.toAlgHom 3 (eulerTopForm K G hG F hF))) =
        deRhamMap locMap 3 ((Localization.mk F (⟨G, ⟨1, pow_one _⟩⟩ : Submonoid.powers G) : Localization.Away G) •
          deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G)) 3 (eulerFormPoly K)) :=
      congrArg (deRhamMap locMap 3) hL
    exact h1.trans (h2.trans ((deRhamMap_smul locMap 3 _ _).trans (congrArg (_ • ·) hstep3)))
  refine hLHS.trans (Eq.trans ?_ hR.symm)
  congr 1
  apply huG.mul_right_cancel
  rw [← hloc_eq G, ← map_mul]
  have hcan : (Localization.mk F (⟨G, ⟨1, pow_one _⟩⟩ : Submonoid.powers G) : Localization.Away G) *
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) G =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) F := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  rw [hcan, hloc_eq, hloc_eq, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

private lemma eulerTopForm_laurent3_phi_mk {N : ℕ} (hN : 1 ≤ N)
    (hG : (MvPolynomial.X 0 * x123Poly K) ^ N ∈ P3Grad K ((4 * N - 4) + 4))
    (hopen_X0 : (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * (MvPolynomial.X 0 * x123Poly K) ^ N))
    (k : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (k • (1 + ((4 * N - 4) + 4)))) :
    (((p3Open0123EquivLaurent3 K).toAlgHom.comp (secRes (sP3 K) (le_of_eq hopen_X0))).comp
      (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom)
      (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -((k * N : ℕ) : ℤ)) 1 := by
  have hmul_Q : (MvPolynomial.X 0 * x123Poly K) ^ (N + 1) =
      (MvPolynomial.X 0 * (MvPolynomial.X 0 * x123Poly K) ^ N) * x123Poly K := by
    rw [pow_succ]; ring
  have hmul_pow : (MvPolynomial.X 0 * x123Poly K) ^ (N + 1) =
      (MvPolynomial.X 0 * x123Poly K) * (MvPolynomial.X 0 * x123Poly K) ^ N := by
    rw [pow_succ']
  have hopen_pow : (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) ((MvPolynomial.X 0 * x123Poly K) ^ (N + 1)) := by
    rw [p3StdCover_inter_id_eq K, Proj.basicOpen_pow _ _ (N + 1) (by omega)]
  let z0 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K) :=
    ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) (k * (N + 1)) (a * x123Poly K ^ k) (by
      have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded k (x123Poly_mem K))
      have h4N : 4 * N - 4 + 4 = 4 * N := by omega
      have hdeg : k • (1 + ((4 * N - 4) + 4)) + k • 3 = (k * (N + 1)) • 4 := by
        simp only [smul_eq_mul, h4N]; ring
      rwa [hdeg] at h1)
  have haway_eq : projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) hmul_Q
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha) =
      projAwayMapAlg (p3ZeroEquiv K) (SetLike.pow_mem_graded N (x0123Poly_mem K)) hmul_pow z0 := by
    apply HomogeneousLocalization.val_injective
    dsimp only [z0, ProjSecAway.mk]
    rw [val_projAwayMapAlg, val_projAwayMapAlg, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, ← pow_mul]
    have hexp1 : (N + 1) * (k * (N + 1)) = (N + 1) * k + N * (k * (N + 1)) := by ring
    rw [hexp1, pow_add]
    ring
  have hsec_eq : secRes (sP3 K) (le_of_eq hopen_X0)
        (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha)) =
      secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega) z0) := by
    have hposN1 : 0 < (N + 1) • 4 := by simp only [smul_eq_mul]; omega
    have h1 := p3BasicEquiv_res K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG)
      (by omega) (x123Poly_mem K) hmul_Q
      (Proj.basicOpen_mono (P3Grad K) _ _ ⟨x123Poly K, hmul_Q⟩)
      (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha)
    have h2 := p3BasicEquiv_res K (x0123Poly_mem K) (by omega)
      (SetLike.pow_mem_graded N (x0123Poly_mem K)) hmul_pow
      (Proj.basicOpen_mono (P3Grad K) _ _ ⟨(MvPolynomial.X 0 * x123Poly K) ^ N, hmul_pow⟩) z0
    have h3 := congrArg (fun u => secRes (sP3 K) (le_of_eq hopen_pow)
      (p3BasicEquiv K (SetLike.pow_mem_graded (N + 1) (x0123Poly_mem K)) hposN1 u))
      haway_eq
    let yL : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * (MvPolynomial.X 0 * x123Poly K) ^ N)) :=
      p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha)
    let yR : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
      p3BasicEquiv K (x0123Poly_mem K) (by omega) z0
    have hcongr : ∀ {d₁ d₂ : ℕ} (hd12 : d₁ = d₂)
        (ha1 : (MvPolynomial.X 0 * x123Poly K) ^ (N + 1) ∈ P3Grad K d₁)
        (ha2 : (MvPolynomial.X 0 * x123Poly K) ^ (N + 1) ∈ P3Grad K d₂)
        (hp1 : 0 < d₁) (hp2 : 0 < d₂) (u : ProjSecAway (p3ZeroEquiv K) ((MvPolynomial.X 0 * x123Poly K) ^ (N + 1))),
        p3BasicEquiv K ha1 hp1 u = p3BasicEquiv K ha2 hp2 u := by
      intro d₁ d₂ hd12; subst hd12; intro _ _ _ _ _; rfl
    have h1' : secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨x123Poly K, hmul_Q⟩) yL =
        p3BasicEquiv K (SetLike.pow_mem_graded (N + 1) (x0123Poly_mem K)) hposN1
          (projAwayMapAlg (p3ZeroEquiv K) (x123Poly_mem K) hmul_Q
            (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha)) := by
      have h4N : 4 * N - 4 + 4 = 4 * N := by omega
      have hd_eq : (1 + ((4 * N - 4) + 4)) + 3 = (N + 1) • 4 := by simp only [smul_eq_mul, h4N]; ring
      exact h1.trans (hcongr hd_eq _ _ _ _ _)
    have h2' : secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨(MvPolynomial.X 0 * x123Poly K) ^ N, hmul_pow⟩) yR =
        p3BasicEquiv K (SetLike.pow_mem_graded (N + 1) (x0123Poly_mem K)) hposN1
          (projAwayMapAlg (p3ZeroEquiv K) (SetLike.pow_mem_graded N (x0123Poly_mem K)) hmul_pow z0) := by
      have hd_eq : 4 + N • 4 = (N + 1) • 4 := by simp only [smul_eq_mul]; ring
      exact h2.trans (hcongr hd_eq _ _ _ _ _)
    have h3' : secRes (sP3 K) (le_of_eq hopen_pow)
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨x123Poly K, hmul_Q⟩) yL) =
        secRes (sP3 K) (le_of_eq hopen_pow)
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨(MvPolynomial.X 0 * x123Poly K) ^ N, hmul_pow⟩) yR) := by
      rw [h1', h2']; exact h3
    have hcompL : (secRes (sP3 K) (le_of_eq hopen_pow)).comp
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨x123Poly K, hmul_Q⟩)) =
        secRes (sP3 K) (le_of_eq hopen_X0) := secRes_comp (sP3 K) _ _
    have hcompR : (secRes (sP3 K) (le_of_eq hopen_pow)).comp
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨(MvPolynomial.X 0 * x123Poly K) ^ N, hmul_pow⟩)) =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K)) := secRes_comp (sP3 K) _ _
    exact ((congrArg (fun φ => φ yL) hcompL).symm.trans h3').trans (congrArg (fun φ => φ yR) hcompR)
  change p3Open0123EquivLaurent3 K (secRes (sP3 K) (le_of_eq hopen_X0)
    (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)
      (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha))) = _
  rw [hsec_eq]
  dsimp only [z0]
  rw [p3Open0123EquivLaurent3_apply_basic_mk, map_mul, map_pow, map_mul, map_pow]
  have hx123_L : polyToLaurent3 K (dehomogPoly K 0 (x123Poly K)) ^ k =
      AddMonoidAlgebra.single (fun _ : Fin 3 => (k : ℤ)) 1 := by
    have hdehom : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      simp only [x123Poly, map_mul, show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl, dehomogPoly_X_succAbove]
    rw [hdehom, ← map_pow]
    have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ k =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => k) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, map_one, one_mul]
      change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ k =
        MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ k; ring
    rw [hm, polyToLaurent3_monomial]; rfl
  rw [hx123_L, mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 2; funext _; dsimp only [Pi.add_apply]; push_cast; ring

/-- **Exact Sign-`+1` Residue Evaluation of `eulerTopForm` on `D_+((x₀ x₁ x₂ x₃)^N)`:**
For any `N ≥ 1` and `P ∈ P3Grad K (4 * N - 4)`, the Laurent residue of `eulerTopForm ((x₀ x₁ x₂ x₃)^N) P`
equals `P.coeff (diagExp N)`! -/
theorem eulerTopForm_laurent3Residue {N : ℕ} (hN : 1 ≤ N)
    (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K (4 * N - 4)) :
    let hG : (MvPolynomial.X 0 * x123Poly K) ^ N ∈ P3Grad K ((4 * N - 4) + 4) := by
      have h1 := SetLike.pow_mem_graded N (x0123Poly_mem K)
      rwa [show N • 4 = (4 * N - 4) + 4 by simp only [smul_eq_mul]; omega] at h1
    let hopen : (p3StdCover K).inter (p3Id4 K) =
        Proj.basicOpen (P3Grad K) ((MvPolynomial.X 0 * x123Poly K) ^ N) := by
      rw [p3StdCover_inter_id_eq K, Proj.basicOpen_pow _ _ N (by omega)]
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq hopen) 3 (eulerTopForm K ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP))) =
      P.coeff (diagExp N) := by
  intro hG hopen
  have hopen_X0 : (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * (MvPolynomial.X 0 * x123Poly K) ^ N) := by
    rw [p3StdCover_inter_id_eq K]
    conv_rhs => rw [Proj.basicOpen_mul, Proj.basicOpen_pow _ _ N (by omega)]
    apply le_antisymm
    · exact le_inf (Proj.basicOpen_mono (P3Grad K) (MvPolynomial.X 0) _ ⟨x123Poly K, rfl⟩) (le_refl _)
    · exact inf_le_right
  have hres0 := congrArg (deRhamSecRes (sP3 K) (le_of_eq hopen_X0) 3)
    (eulerTopForm_res_Xi K ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP 0)
  rw [deRhamSecRes_comp_apply] at hres0
  rw [show deRhamSecRes (sP3 K) (le_of_eq hopen) 3 (eulerTopForm K _ hG P hP) =
      deRhamSecRes (sP3 K) (le_of_eq hopen_X0) 3
        (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨MvPolynomial.X 0, mul_comm _ _⟩) 3
          (eulerTopForm K _ hG P hP)) from (deRhamSecRes_comp_apply (sP3 K) _ _ 3 _).symm,
      deRhamSecRes_comp_apply, hres0]
  let φ : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * (MvPolynomial.X 0 * x123Poly K) ^ N) →ₐ[K] Laurent3 K :=
    ((p3Open0123EquivLaurent3 K).toAlgHom.comp (secRes (sP3 K) (le_of_eq hopen_X0))).comp
      (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom
  have hφ_mk : ∀ (k : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (k • (1 + ((4 * N - 4) + 4)))),
      φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) k a ha) =
        polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -((k * N : ℕ) : ℤ)) 1 :=
    eulerTopForm_laurent3_phi_mk K hN hG hopen_X0
  have hfold : deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq hopen_X0) 3
          (deRhamMap (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom 3
            (localEulerForm K 0 ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP))) =
      deRhamMap φ 3 (localEulerForm K 0 ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP) := by
    have ha := LinearMap.congr_fun (deRhamMap_comp (secRes (sP3 K) (le_of_eq hopen_X0))
      (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom 3)
      (localEulerForm K 0 ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP)
    have hb := LinearMap.congr_fun (deRhamMap_comp (p3Open0123EquivLaurent3 K).toAlgHom
      ((secRes (sP3 K) (le_of_eq hopen_X0)).comp
        (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom) 3)
      (localEulerForm K 0 ((MvPolynomial.X 0 * x123Poly K) ^ N) hG P hP)
    have hc : (p3Open0123EquivLaurent3 K).toAlgHom.comp
        ((secRes (sP3 K) (le_of_eq hopen_X0)).comp
          (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) (by omega)).toAlgHom) = φ :=
      (AlgHom.comp_assoc _ _ _).symm
    exact (congrArg (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3) ha.symm).trans
      (hb.symm.trans (LinearMap.congr_fun (congrArg (fun ψ => deRhamMap ψ 3) hc) _))
  rw [hfold, localEulerForm, deRhamMap_smul]
  have hgen : ∀ r : Fin 3,
      φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) 1
        (MvPolynomial.X ((0 : Fin 4).succAbove r) * (MvPolynomial.X 0 * x123Poly K) ^ N)
        (by rw [one_smul]; exact SetLike.mul_mem_graded (mem_P3Grad_X K _) hG)) =
      laurent3T K r := fun r => by
    rw [hφ_mk]
    have hx123_L : polyToLaurent3 K (dehomogPoly K 0 (MvPolynomial.X 0 * x123Poly K)) ^ N =
        AddMonoidAlgebra.single (fun _ : Fin 3 => (N : ℤ)) 1 := by
      have hdehom : dehomogPoly K 0 (MvPolynomial.X 0 * x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
        simp only [x123Poly, map_mul, dehomogPoly_X_self, one_mul,
          show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
          show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
          show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl, dehomogPoly_X_succAbove]
      rw [hdehom, ← map_pow]
      have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ N =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => N) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three, map_one, one_mul]
        change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ N =
          MvPolynomial.X 0 ^ N * MvPolynomial.X 1 ^ N * MvPolynomial.X 2 ^ N; ring
      rw [hm, polyToLaurent3_monomial]; rfl
    rw [one_mul, map_mul, map_mul, map_pow, map_pow, dehomogPoly_X_succAbove, hx123_L,
        mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one,
        show (fun _ : Fin 3 => (N : ℤ)) + (fun _ : Fin 3 => -(N : ℤ)) = 0 by funext _; simp,
        ← AddMonoidAlgebra.one_def, mul_one, polyToLaurent3_X]
  have hvol : deRhamMap φ 3 (vol3 (p3AwayXiGBasis K 0 ((MvPolynomial.X 0 * x123Poly K) ^ N) hG)) =
      vol3 (laurent3Basis K) := by
    apply Subtype.ext
    rw [deRhamMap_coe]; dsimp only [vol3]
    rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
        p3AwayXiGBasis_apply, p3AwayXiGBasis_apply, p3AwayXiGBasis_apply,
        kaehlerMap_D, kaehlerMap_D, kaehlerMap_D, hgen 0, hgen 1, hgen 2,
        laurent3Basis_apply, laurent3Basis_apply, laurent3Basis_apply]
  rw [hvol, laurent3Residue_smul_vol3]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [hφ_mk, one_mul, map_mul, map_pow, dehomogPoly_X_self, one_pow, mul_one]
  conv_lhs => rw [P.as_sum, map_sum, map_sum, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hmem : diagExp N ∈ P.support
  · rw [Finset.sum_eq_single (diagExp N)]
    · rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine if_pos ?_
      funext r; rw [diagExp_apply]; omega
    · intro m hm hne
      rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine if_neg fun heq => hne ?_
      have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have h1 := congrFun heq 0; have h2 := congrFun heq 1; have h3 := congrFun heq 2
      simp only [show (0 : Fin 4).succAbove 0 = 1 by rfl,
        show (0 : Fin 4).succAbove 1 = 2 by rfl, show (0 : Fin 4).succAbove 2 = 3 by rfl] at h1 h2 h3
      ext j; rw [diagExp_apply]
      have hj0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hj1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have hj2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have hj3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      fin_cases j <;> simp only [hj0, hj1, hj2, hj3] <;> omega
    · intro hnot; exact absurd hmem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine if_neg fun heq => hmem ?_
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have h1 := congrFun heq 0; have h2 := congrFun heq 1; have h3 := congrFun heq 2
    simp only [show (0 : Fin 4).succAbove 0 = 1 by rfl,
      show (0 : Fin 4).succAbove 1 = 2 by rfl, show (0 : Fin 4).succAbove 2 = 3 by rfl] at h1 h2 h3
    have hmeq : m = diagExp N := by
      ext j; rw [diagExp_apply]
      have hj0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hj1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have hj2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have hj3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      fin_cases j <;> simp only [hj0, hj1, hj2, hj3] <;> omega
    rwa [← hmeq]

end EulerTopForm

/-! ### Part 4d: Global Residue Transformation Law, Jacobian Normalization & Nondegeneracy -/

section GlobalResidueLaw

variable {K : Type u} [Field K] [CharZero K]

/-- Principal 4-open affine cover `{D_+(f₀), D_+(f₁), D_+(f₂), D_+(f₃)}` of `ℙ³_K` attached to
any homogeneous system of parameters `f : Fin 4 → K[x₀,x₁,x₂,x₃]` with `x_i^D ∈ (f)`. -/
def p3BasicCover (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f)) :
    FinAffineCover (P3 K) where
  m := 4
  open_ j := Proj.basicOpen (P3Grad K) (f j)
  isAffine j := Proj.isAffineOpen_basicOpen (P3Grad K) (f j) (hf j) (hd j)
  covers := by
    rw [eq_top_iff]
    intro x _
    have hx_top : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_top
    have hXi : MvPolynomial.X i ∉ x.asHomogeneousIdeal.toIdeal := hi
    have hXiD : (MvPolynomial.X i) ^ D ∉ x.asHomogeneousIdeal.toIdeal :=
      fun hmem => hXi (x.isPrime.mem_of_pow_mem D hmem)
    by_contra hnot
    have hall : ∀ j : Fin 4, f j ∈ x.asHomogeneousIdeal.toIdeal := by
      intro j
      by_contra hj
      exact hnot (Opens.mem_iSup.mpr ⟨j, hj⟩)
    have hle : Ideal.span (Set.range f) ≤ x.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hall j
    exact hXiD (hle (hpow i))

/-- General finite intersection of `Proj.basicOpen`s equals `Proj.basicOpen` of the product. -/
private lemma proj_iInf_basicOpen_eq_prod {n : ℕ} (g : Fin (n + 1) → MvPolynomial (Fin 4) K) :
    (⨅ k : Fin (n + 1), Proj.basicOpen (P3Grad K) (g k)) =
      Proj.basicOpen (P3Grad K) (∏ k : Fin (n + 1), g k) := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [fin_iInf_succ, ih (fun k => g k.succ), ← Proj.basicOpen_mul, ← Fin.prod_univ_succ]

/-- Product of homogeneous polynomials is homogeneous of the sum of their degrees. -/
private lemma prod_mem_P3Grad {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin 4) K)
    (deg : ι → ℕ) (hg : ∀ i ∈ s, g i ∈ P3Grad K (deg i)) :
    ∏ i ∈ s, g i ∈ P3Grad K (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact MvPolynomial.isHomogeneous_one (Fin 4) K
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact SetLike.mul_mem_graded (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma p3Grad_units_smul_mem {d : ℕ} (u : ℤˣ) {P : MvPolynomial (Fin 4) K}
    (hP : P ∈ P3Grad K d) : u • P ∈ P3Grad K d := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ hP

/-- Permutation indicator determinant `det (δ_{α(r), k}) ∈ K[x₀,x₁,x₂,x₃]`. -/
def permDet (K : Type u) [CommRing K] (α : Fin 4 → Fin 4) : MvPolynomial (Fin 4) K :=
  Matrix.det (Matrix.of fun r k : Fin 4 => if α r = k then (1 : MvPolynomial (Fin 4) K) else 0)

lemma permDet_mem_zero (α : Fin 4 → Fin 4) : permDet K α ∈ P3Grad K 0 := by
  rw [permDet, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => p3Grad_units_smul_mem _ ?_
  have hprod : ∏ r : Fin 4, (if α (σ r) = r then (1 : MvPolynomial (Fin 4) K) else 0) ∈
      P3Grad K (∑ _r : Fin 4, 0) :=
    prod_mem_P3Grad Finset.univ _ (fun _ => 0) fun r _ => by
      split_ifs
      · exact MvPolynomial.isHomogeneous_one (Fin 4) K
      · exact zero_mem _
  simpa using hprod

lemma permDet_id : permDet K (id : Fin 4 → Fin 4) = 1 := by
  rw [permDet]
  have h1 : Matrix.of (fun r k : Fin 4 => if (id : Fin 4 → Fin 4) r = k then (1 : MvPolynomial (Fin 4) K) else 0) =
      (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) := by
    ext r k; simp [Matrix.one_apply]
  rw [h1, Matrix.det_one]

lemma permDet_eq_zero_of_not_injective {α : Fin 4 → Fin 4} (hα : ¬ Function.Injective α) :
    permDet K α = 0 := by
  rw [Function.Injective] at hα
  push_neg at hα
  obtain ⟨r₁, r₂, heq, hne⟩ := hα
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [Matrix.of_apply, heq])

/-- Key 5×5 Laplace-expansion vanishing identity: if column 0 is a linear combination of columns `1..4`,
then `∑_{m : Fin 5} (-1)^m * g m * det (Q ∘ m.succAbove) = 0`! -/
private lemma laplace_col0_comb_eq_zero {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m * Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of fun r j => Fin.cases (g r) (fun k => Q r k) j
  have hlap : M.det = ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) := by
    rw [Matrix.det_succ_column_zero M]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : M.submatrix m.succAbove Fin.succ = Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k := by
      ext r k; rfl
    rw [hsub]
    simp only [M, Matrix.of_apply, Fin.cases_zero, mul_assoc]
  rw [← hlap]
  let c' : Fin 5 → R := Fin.cases 0 c
  have hcol0 : M = M.updateCol 0 (fun r => ∑ j : Fin 5, c' j • M r j) := by
    ext r j
    refine Fin.cases ?_ ?_ j
    · rw [Matrix.updateCol_self, Fin.sum_univ_succ]
      simp only [c', Fin.cases_zero, Fin.cases_succ, smul_eq_mul, zero_mul, zero_add, M, Matrix.of_apply, hcomb r]
      refine Finset.sum_congr rfl fun k _ => mul_comm (Q r k) (c k)
    · intro k; simp [Matrix.updateCol_ne (Fin.succ_ne_zero k)]
  conv_lhs => rw [hcol0]
  rw [Matrix.det_updateCol_sum]
  simp [c']

/-- Helper: universal `Localization.Away` evaluation of `∑_m (-1)^m • res (eulerTopForm ...)`! -/
private lemma localization_map_of_dvd {G X : MvPolynomial (Fin 4) K} (q : MvPolynomial (Fin 4) K)
    (hX : X = G * q) :
    ∃ locMap : Localization.Away G →ₐ[K] Localization.Away X,
      (∀ p : MvPolynomial (Fin 4) K, locMap (algebraMap (MvPolynomial (Fin 4) K) _ p) =
        algebraMap (MvPolynomial (Fin 4) K) _ p) ∧
      (∀ (a : MvPolynomial (Fin 4) K) (n : ℕ),
        locMap (Localization.mk a (⟨G ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers G)) =
          Localization.mk (a * q ^ n) (⟨X ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers X)) := by
  have huG : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) G) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away X) X
    rw [show algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) X =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) G *
          algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) q by rw [hX, map_mul]] at hu
    exact isUnit_of_mul_isUnit_left hu
  let locMap : Localization.Away G →ₐ[K] Localization.Away X :=
    { toRingHom := IsLocalization.Away.lift G huG
      commutes' := fun c => by
        change IsLocalization.Away.lift G huG (algebraMap (MvPolynomial (Fin 4) K) _ (MvPolynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  have hloc_eq : ∀ p : MvPolynomial (Fin 4) K,
      locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) p) =
        algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) p :=
    fun p => IsLocalization.Away.lift_eq G huG p
  refine ⟨locMap, hloc_eq, fun a n => ?_⟩
  apply (huG.pow n).mul_right_cancel
  have hlift : locMap (algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) (G ^ n)) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away X) G ^ n := by
    rw [hloc_eq, map_pow]
  rw [← hlift, ← map_mul]
  have hcan : (Localization.mk a (⟨G ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers G) : Localization.Away G) *
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) (G ^ n) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away G) a := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  rw [hcan, hloc_eq, hloc_eq, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one]
  rw [hX, mul_pow]; ring

private lemma matrixEulerCocycle_num_mem {m : ℕ} (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j)
    (degG : Fin m → ℕ) (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1)))
    (α' : Fin 4 → Fin m) (hsum : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, degG (α' r)) :
    F * Matrix.det (Matrix.of fun r k : Fin 4 => Q (α' r) k) ∈
      P3Grad K ((∑ r : Fin 4, degG (α' r)) - 4) := by
  let s := ∑ j : Fin 4, (d j - 1)
  have hs4 : s + 4 = ∑ j : Fin 4, d j := by
    dsimp only [s]
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; omega
  have hdet_mem : Matrix.det (Matrix.of fun r k : Fin 4 => Q (α' r) k) ∈
      P3Grad K ((∑ r : Fin 4, degG (α' r)) - (s + 4)) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ => p3Grad_units_smul_mem _ ?_
    by_cases hall : ∀ r : Fin 4, d r ≤ degG (α' (σ r))
    · have hprod := prod_mem_P3Grad Finset.univ (fun r : Fin 4 => Q (α' (σ r)) r)
        (fun r : Fin 4 => degG (α' (σ r)) - d r) (fun r _ => by
          have hq := hQ_homog (α' (σ r)) r; rw [if_pos (hall r)] at hq; exact hq)
      have hsum_deg : ∑ r : Fin 4, (degG (α' (σ r)) - d r) =
          (∑ r : Fin 4, degG (α' r)) - (s + 4) := by
        have hperm : ∑ r : Fin 4, degG (α' (σ r)) = ∑ r : Fin 4, degG (α' r) :=
          Equiv.sum_comp σ fun r => degG (α' r)
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        rw [hs4, ← hperm, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
        omega
      simpa only [Matrix.of_apply, hsum_deg] using hprod
    · push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      have hq0 : Q (α' (σ r₀)) r₀ = 0 := by
        have hq := hQ_homog (α' (σ r₀)) r₀
        rw [if_neg (not_le.mpr hr₀)] at hq; exact hq
      have hprod0 : ∏ r : Fin 4, Matrix.of (fun a k => Q (α' a) k) (σ r) r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [Matrix.of_apply, hq0])
      rw [hprod0]; exact zero_mem _
  have h1 := SetLike.mul_mem_graded hF hdet_mem
  rwa [show s + ((∑ r : Fin 4, degG (α' r)) - (s + 4)) = (∑ r : Fin 4, degG (α' r)) - 4 by omega] at h1

/-- **Master Cocycle Builder on any `m`-open basic cover `{D_+(g_a)}` of `ℙ³`:**
Given homogeneous `g : Fin m → K[x₀,x₁,x₂,x₃]` of positive degrees `degG a`, an `m × 4` matrix `Q`
with `∑_k Q a k * f k = g a` and `Q a k ∈ P3Grad K (degG a - d k)` (vanishing whenever `degG a < d k`),
and `F ∈ P3Grad K s` (`s = ∑ (d k - 1)`), the `(3, 3)` cochain `eulerTopForm (∏ g(α r)) (F * det Q_α)`
is a Čech–de Rham 6-cocycle! -/
private def matrixEulerCocycle {m : ℕ} (_f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (_hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) U).obj 6 := by
  let s := ∑ j : Fin 4, (d j - 1)
  intro p q h α
  by_cases hpq : p = 3 ∧ q = 3
  · rcases hpq with ⟨rfl, rfl⟩
    let α' : Fin 4 → Fin m := fun r => Fin.cast hm (α r)
    have hopen_eq : U.inter α = Proj.basicOpen (P3Grad K) (∏ r : Fin 4, g (α' r)) := by
      change (⨅ r : Fin 4, U.open_ (α r)) = _
      simp_rw [hU_open]
      exact proj_iInf_basicOpen_eq_prod fun r => g (α' r)
    by_cases hsum : s + 4 ≤ ∑ r : Fin 4, degG (α' r)
    · have hG_mem : ∏ r : Fin 4, g (α' r) ∈ P3Grad K (((∑ r : Fin 4, degG (α' r)) - 4) + 4) := by
        have h1 := prod_mem_P3Grad Finset.univ (fun r => g (α' r)) (fun r => degG (α' r)) (fun r _ => hg (α' r))
        rwa [show ∑ r : Fin 4, degG (α' r) = ((∑ r : Fin 4, degG (α' r)) - 4) + 4 by omega] at h1
      have hFdet_mem := matrixEulerCocycle_num_mem d hd degG Q hQ_homog F hF α' hsum
      exact deRhamSecRes (sP3 K) (le_of_eq hopen_eq) 3
        (eulerTopForm K (∏ r : Fin 4, g (α' r)) hG_mem (F * Matrix.det (Matrix.of fun r k : Fin 4 => Q (α' r) k)) hFdet_mem)
    · exact 0
  · exact 0

private lemma matrixEulerCocycle_dV_subst {A₁ A₂ : MvPolynomial (Fin 4) K} (hA : A₁ = A₂)
    {d₀ d₁ : ℕ} (hd01 : d₀ = d₁ + 4) (hd0 : 0 < d₀)
    (hA0 : A₁ ∈ P3Grad K d₀) (hA2 : A₂ ∈ P3Grad K (d₁ + 4))
    (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d₁) :
    deRhamMap (projSecToLocAway K A₁) 3
      (deRhamMap (p3BasicEquiv K hA0 hd0).symm.toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hA)) 3
          (eulerTopForm K A₂ hA2 P hP))) =
    (Localization.mk P (⟨A₁, ⟨1, pow_one _⟩⟩ : Submonoid.powers A₁) : Localization.Away A₁) •
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away A₁)) 3
        (eulerFormPoly K) := by
  subst hA; subst hd01
  rw [deRhamSecRes_id, LinearMap.id_apply]
  exact eulerTopForm_toLocAway K A₁ hA2 P hP

private lemma matrixEulerCocycle_dV_scalar (G5 P g0 : MvPolynomial (Fin 4) K) (k : ℕ) :
    (-1 : ℤ) ^ k • (Localization.mk (P * g0) (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) =
      Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k * g0 * P)
        (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : Localization.Away G5) ^ k =
        Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k) (1 : Submonoid.powers G5) by
        rw [Localization.mk_one_eq_algebraMap, map_pow, map_neg, map_one],
      Localization.mk_mul, one_mul]
  congr 1; ring

private lemma matrixEulerCocycle_dV_term_pos {m : ℕ} (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1)))
    (α : Fin 5 → Fin U.m) (k : Fin 5)
    (hsum : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, degG (Fin.cast hm (α (k.succAbove r)))) :
    let C : (cechDeRhamBicomplex (sP3 K) U).totObj 6 :=
      matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF
    let α' : Fin 5 → Fin m := fun r => Fin.cast hm (α r)
    let G5 : MvPolynomial (Fin 4) K := ∏ r : Fin 5, g (α' r)
    have hG5_mem : G5 ∈ P3Grad K (∑ r : Fin 5, degG (α' r)) :=
      prod_mem_P3Grad Finset.univ (fun r => g (α' r)) (fun r => degG (α' r)) (fun r _ => hg _)
    have hG5_pos : 0 < ∑ r : Fin 5, degG (α' r) := by
      have := hdegG (α' 0)
      have hle : degG (α' 0) ≤ ∑ r : Fin 5, degG (α' r) :=
        Finset.single_le_sum (f := fun r : Fin 5 => degG (α' r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
      omega
    have hopen5 : U.inter α = Proj.basicOpen (P3Grad K) G5 := by
      change (⨅ r : Fin 5, U.open_ (α r)) = _; simp_rw [hU_open]
      exact proj_iInf_basicOpen_eq_prod fun r => g (α' r)
    let e5 : ProjSecAway (p3ZeroEquiv K) G5 ≃ₐ[K] Sec (sP3 K) (U.inter α) :=
      (p3BasicEquiv K hG5_mem hG5_pos).trans (secEquivOfEq (sP3 K) hopen5.symm)
    deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
      ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) 3
        (C 3 3 ⟨rfl⟩ (α ∘ k.succAbove)))) =
    (Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
        (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) •
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G5)) 3
        (eulerFormPoly K) := by
  intro C α' G5 hG5_mem hG5_pos hopen5 e5
  have hsum' : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, degG (α' (k.succAbove r)) := hsum
  let Gk : MvPolynomial (Fin 4) K := ∏ r : Fin 4, g (α' (k.succAbove r))
  have hG5_fac : G5 = Gk * g (α' k) := by
    dsimp only [G5, Gk]; rw [Fin.prod_univ_succAbove _ k, mul_comm]
  have hGk_mem : Gk ∈ P3Grad K (∑ r : Fin 4, degG (α' (k.succAbove r))) :=
    prod_mem_P3Grad Finset.univ _ _ (fun r _ => hg _)
  have hGk_mem4 : Gk ∈ P3Grad K (((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + 4) := by
    rwa [show ∑ r : Fin 4, degG (α' (k.succAbove r)) =
      ((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + 4 by omega] at hGk_mem
  have hFk_mem : F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j) ∈
      P3Grad K ((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) :=
    matrixEulerCocycle_num_mem d hd degG Q hQ_homog F hF (fun r => α' (k.succAbove r)) hsum
  have hC_val : C 3 3 ⟨rfl⟩ (α ∘ k.succAbove) =
      deRhamSecRes (sP3 K) (le_of_eq (by
        change (⨅ r : Fin 4, U.open_ (α (k.succAbove r))) = _
        simp_rw [hU_open]; exact proj_iInf_basicOpen_eq_prod _)) 3
        (eulerTopForm K Gk hGk_mem4
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)) hFk_mem) := by
    dsimp only [C, matrixEulerCocycle, Function.comp_apply]
    rw [dif_pos ⟨rfl, rfl⟩, dif_pos hsum]
  rw [hC_val, map_zsmul, map_zsmul, deRhamSecRes_comp_apply]
  have hGk_g_mem : Gk * g (α' k) ∈
      P3Grad K ((((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + degG (α' k)) + 4) := by
    have h1 := SetLike.mul_mem_graded hGk_mem4 (hg (α' k))
    rwa [show ((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + 4 + degG (α' k) =
      (((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + degG (α' k)) + 4 by omega] at h1
  have hFk_g_mem : F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j) * g (α' k) ∈
      P3Grad K (((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + degG (α' k)) :=
    SetLike.mul_mem_graded hFk_mem (hg (α' k))
  have hres_eq := eulerTopForm_res_mul K Gk hGk_mem4
    (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)) hFk_mem
    (g (α' k)) (hg (α' k))
  have h_le : U.inter α ≤ Proj.basicOpen (P3Grad K) Gk :=
    (le_of_eq hopen5).trans (Proj.basicOpen_mono (P3Grad K) Gk G5 ⟨g (α' k), hG5_fac⟩)
  have he5_res : deRhamMap e5.symm.toAlgHom 3
      (deRhamSecRes (sP3 K) h_le 3 (eulerTopForm K Gk hGk_mem4
        (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)) hFk_mem)) =
      deRhamMap (p3BasicEquiv K hG5_mem hG5_pos).symm.toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hG5_fac)) 3
          (eulerTopForm K (Gk * g (α' k)) hGk_g_mem
            (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j) * g (α' k)) hFk_g_mem)) := by
    rw [← hres_eq, deRhamSecRes_comp_apply]
    have hcomp : e5.symm.toAlgHom.comp (secRes (sP3 K) h_le) =
        (p3BasicEquiv K hG5_mem hG5_pos).symm.toAlgHom.comp
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) Gk G5 ⟨g (α' k), hG5_fac⟩)) := by
      ext z
      dsimp only [e5, secEquivOfEq]
      change (p3BasicEquiv K hG5_mem hG5_pos).symm (secRes (sP3 K) _ (secRes (sP3 K) _ z)) = _
      rw [← AlgHom.comp_apply, secRes_comp]; rfl
    have ha := LinearMap.congr_fun (deRhamMap_comp e5.symm.toAlgHom (secRes (sP3 K) h_le) 3)
      (eulerTopForm K Gk hGk_mem4 _ hFk_mem)
    have hb := LinearMap.congr_fun (deRhamMap_comp (p3BasicEquiv K hG5_mem hG5_pos).symm.toAlgHom
      (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) Gk G5 ⟨g (α' k), hG5_fac⟩)) 3)
      (eulerTopForm K Gk hGk_mem4 _ hFk_mem)
    exact ha.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hcomp) _).trans hb)
  rw [he5_res]
  have hdeg_eq : (∑ r : Fin 5, degG (α' r)) =
      (((∑ r : Fin 4, degG (α' (k.succAbove r))) - 4) + degG (α' k)) + 4 := by
    rw [Fin.sum_univ_succAbove (fun r => degG (α' r)) k]; omega
  rw [matrixEulerCocycle_dV_subst hG5_fac hdeg_eq hG5_pos hG5_mem hGk_g_mem _ hFk_g_mem,
      ← smul_assoc, matrixEulerCocycle_dV_scalar]

private lemma matrixEulerCocycle_dV_term_neg {m : ℕ} (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1)))
    (α : Fin 5 → Fin U.m) (k : Fin 5)
    (hsum : ¬ (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, degG (Fin.cast hm (α (k.succAbove r)))) :
    let C : (cechDeRhamBicomplex (sP3 K) U).totObj 6 :=
      matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF
    let α' : Fin 5 → Fin m := fun r => Fin.cast hm (α r)
    let G5 : MvPolynomial (Fin 4) K := ∏ r : Fin 5, g (α' r)
    have hG5_mem : G5 ∈ P3Grad K (∑ r : Fin 5, degG (α' r)) :=
      prod_mem_P3Grad Finset.univ (fun r => g (α' r)) (fun r => degG (α' r)) (fun r _ => hg _)
    have hG5_pos : 0 < ∑ r : Fin 5, degG (α' r) := by
      have := hdegG (α' 0)
      have hle : degG (α' 0) ≤ ∑ r : Fin 5, degG (α' r) :=
        Finset.single_le_sum (f := fun r : Fin 5 => degG (α' r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
      omega
    have hopen5 : U.inter α = Proj.basicOpen (P3Grad K) G5 := by
      change (⨅ r : Fin 5, U.open_ (α r)) = _; simp_rw [hU_open]
      exact proj_iInf_basicOpen_eq_prod fun r => g (α' r)
    let e5 : ProjSecAway (p3ZeroEquiv K) G5 ≃ₐ[K] Sec (sP3 K) (U.inter α) :=
      (p3BasicEquiv K hG5_mem hG5_pos).trans (secEquivOfEq (sP3 K) hopen5.symm)
    deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
      ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) 3
        (C 3 3 ⟨rfl⟩ (α ∘ k.succAbove)))) =
    (Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
        (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) •
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G5)) 3
        (eulerFormPoly K) := by
  intro C α' G5 hG5_mem hG5_pos hopen5 e5
  have hs4 : (∑ j : Fin 4, (d j - 1)) + 4 = ∑ j : Fin 4, d j := by
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; omega
  have hC0 : C 3 3 ⟨rfl⟩ (α ∘ k.succAbove) = 0 := by
    dsimp only [C, matrixEulerCocycle, Function.comp_apply]
    rw [dif_pos ⟨rfl, rfl⟩]
    exact dif_neg hsum
  have hdet0 : Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j) = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hnotall : ¬ ∀ r : Fin 4, d r ≤ degG (α' (k.succAbove (σ r))) := by
      intro hall
      have hsum_le : ∑ r : Fin 4, d r ≤ ∑ r : Fin 4, degG (α' (k.succAbove (σ r))) :=
        Finset.sum_le_sum fun r _ => hall r
      rw [Equiv.sum_comp σ (fun r => degG (α' (k.succAbove r))), ← hs4] at hsum_le
      exact hsum hsum_le
    push Not at hnotall
    obtain ⟨r₀, hr₀⟩ := hnotall
    have hq0 : Q (α' (k.succAbove (σ r₀))) r₀ = 0 := by
      have hq := hQ_homog (α' (k.succAbove (σ r₀))) r₀
      rw [if_neg (not_le.mpr hr₀)] at hq; exact hq
    have hprod0 : ∏ r : Fin 4, Matrix.of (fun a j => Q (α' (k.succAbove a)) j) (σ r) r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [Matrix.of_apply, hq0])
    rw [hprod0, smul_zero]
  rw [hC0, LinearMap.map_zero, smul_zero, LinearMap.map_zero, LinearMap.map_zero, hdet0,
      mul_zero, mul_zero, Localization.mk_zero, zero_smul]

private lemma matrixEulerCocycle_dV_term {m : ℕ} (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1)))
    (α : Fin 5 → Fin U.m) (k : Fin 5) :
    let C : (cechDeRhamBicomplex (sP3 K) U).totObj 6 :=
      matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF
    let α' : Fin 5 → Fin m := fun r => Fin.cast hm (α r)
    let G5 : MvPolynomial (Fin 4) K := ∏ r : Fin 5, g (α' r)
    have hG5_mem : G5 ∈ P3Grad K (∑ r : Fin 5, degG (α' r)) :=
      prod_mem_P3Grad Finset.univ (fun r => g (α' r)) (fun r => degG (α' r)) (fun r _ => hg _)
    have hG5_pos : 0 < ∑ r : Fin 5, degG (α' r) := by
      have := hdegG (α' 0)
      have hle : degG (α' 0) ≤ ∑ r : Fin 5, degG (α' r) :=
        Finset.single_le_sum (f := fun r : Fin 5 => degG (α' r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
      omega
    have hopen5 : U.inter α = Proj.basicOpen (P3Grad K) G5 := by
      change (⨅ r : Fin 5, U.open_ (α r)) = _; simp_rw [hU_open]
      exact proj_iInf_basicOpen_eq_prod fun r => g (α' r)
    let e5 : ProjSecAway (p3ZeroEquiv K) G5 ≃ₐ[K] Sec (sP3 K) (U.inter α) :=
      (p3BasicEquiv K hG5_mem hG5_pos).trans (secEquivOfEq (sP3 K) hopen5.symm)
    deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
      ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) 3
        (C 3 3 ⟨rfl⟩ (α ∘ k.succAbove)))) =
    (Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
        (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) •
      deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G5)) 3
        (eulerFormPoly K) := by
  by_cases hsum : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, degG (Fin.cast hm (α (k.succAbove r)))
  · exact matrixEulerCocycle_dV_term_pos f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF α k hsum
  · exact matrixEulerCocycle_dV_term_neg f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF α k hsum

private lemma matrixEulerCocycle_dV_33_eq_zero {m : ℕ} (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (hQ_comb : ∀ a : Fin m, g a = ∑ k : Fin 4, Q a k * f k)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1)))
    (α : Fin 5 → Fin U.m) :
    let C : (cechDeRhamBicomplex (sP3 K) U).totObj 6 :=
      matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF
    (cechDeRhamBicomplex (sP3 K) U).dV 3 3 (C 3 3 ⟨rfl⟩) α = 0 := by
  intro C
  let α' : Fin 5 → Fin m := fun r => Fin.cast hm (α r)
  let G5 : MvPolynomial (Fin 4) K := ∏ r : Fin 5, g (α' r)
  have hG5_mem : G5 ∈ P3Grad K (∑ r : Fin 5, degG (α' r)) :=
    prod_mem_P3Grad Finset.univ (fun r => g (α' r)) (fun r => degG (α' r)) (fun r _ => hg _)
  have hG5_pos : 0 < ∑ r : Fin 5, degG (α' r) := by
    have := hdegG (α' 0)
    have hle : degG (α' 0) ≤ ∑ r : Fin 5, degG (α' r) :=
      Finset.single_le_sum (f := fun r : Fin 5 => degG (α' r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
    omega
  have hopen5 : U.inter α = Proj.basicOpen (P3Grad K) G5 := by
    change (⨅ r : Fin 5, U.open_ (α r)) = _; simp_rw [hU_open]
    exact proj_iInf_basicOpen_eq_prod fun r => g (α' r)
  let e5 : ProjSecAway (p3ZeroEquiv K) G5 ≃ₐ[K] Sec (sP3 K) (U.inter α) :=
    (p3BasicEquiv K hG5_mem hG5_pos).trans (secEquivOfEq (sP3 K) hopen5.symm)
  apply deRhamMap_algEquiv_injective e5.symm 3
  apply deRhamMap_projSecToLocAway_injective K hG5_pos G5 hG5_mem 3
  rw [map_zero, map_zero]
  change deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
    (∑ k : Fin 5, (-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) 3
      (C 3 3 ⟨rfl⟩ (α ∘ k.succAbove)))) = 0
  rw [map_sum, map_sum]
  have hsum_eq :
      (∑ k : Fin 5, deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
        ((-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) 3
          (C 3 3 ⟨rfl⟩ (α ∘ k.succAbove))))) =
      ∑ k : Fin 5,
        (Localization.mk ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
            (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
          (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) •
        deRhamMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G5)) 3
          (eulerFormPoly K) :=
    Finset.sum_congr rfl fun k _ =>
      matrixEulerCocycle_dV_term f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF α k
  rw [hsum_eq, ← Finset.sum_smul]
  have hsum_mk : (∑ k : Fin 5, (Localization.mk
        ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
        (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5)) = 0 := by
    have hadd : ∀ s : Finset (Fin 5),
        ∑ k ∈ s, (Localization.mk
          ((-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
            (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
          (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) : Localization.Away G5) =
        Localization.mk
          (∑ k ∈ s, (-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
            (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)))
          (⟨G5, ⟨1, pow_one _⟩⟩ : Submonoid.powers G5) := by
      intro s'; induction s' using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
    rw [hadd]
    have hnum0 : ∑ k : Fin 5, (-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
        (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)) = 0 := by
      have hfac : ∑ k : Fin 5, (-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
          (F * Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j)) =
          F * ∑ k : Fin 5, (-1 : MvPolynomial (Fin 4) K) ^ k.1 * g (α' k) *
            Matrix.det (Matrix.of fun r j : Fin 4 => Q (α' (k.succAbove r)) j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, laplace_col0_comb_eq_zero (fun r => g (α' r)) (fun r j => Q (α' r) j) f
        (fun r => hQ_comb (α' r)), mul_zero]
    rw [hnum0, Localization.mk_zero]
  rw [hsum_mk, zero_smul]

private lemma matrixEulerCocycle_d_eq_zero {m : ℕ} (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (U : FinAffineCover (P3 K)) (hm : U.m = m)
    (g : Fin m → MvPolynomial (Fin 4) K) (degG : Fin m → ℕ)
    (hdegG : ∀ a, 1 ≤ degG a) (hg : ∀ a, g a ∈ P3Grad K (degG a))
    (hU_open : ∀ a : Fin U.m, U.open_ a = Proj.basicOpen (P3Grad K) (g (Fin.cast hm a)))
    (Q : Fin m → Fin 4 → MvPolynomial (Fin 4) K)
    (hQ_homog : ∀ (a : Fin m) (k : Fin 4),
      if d k ≤ degG a then Q a k ∈ P3Grad K (degG a - d k) else Q a k = 0)
    (hQ_comb : ∀ a : Fin m, g a = ∑ k : Fin 4, Q a k * f k)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) U).d 6
      (matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF) = 0 := by
  let C : (cechDeRhamBicomplex (sP3 K) U).totObj 6 :=
    matrixEulerCocycle f d hd U hm g degG hdegG hg hU_open Q hQ_homog F hF
  funext p q h α
  have hpq_sum : p + q = 7 := h.down
  change (cechDeRhamBicomplex (sP3 K) U).totD 6 C p q h α = 0
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex (sP3 K) U) 6 q' h C]
      change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) _ 0 (C 0 q' _ _) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : C 0 q' ⟨by omega⟩ (α ∘ k.succAbove) = 0 := by
        dsimp only [C, matrixEulerCocycle]; simp
      rw [h0, map_zero, smul_zero]
  | succ p' =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (sP3 K) U) 6 p' h C]
      change deRhamDiff K _ p' (C p' 0 ⟨by omega⟩ α) = 0
      have h0 : C p' 0 ⟨by omega⟩ α = 0 := by dsimp only [C, matrixEulerCocycle]; simp
      rw [h0, map_zero]
    | succ q' =>
      rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex (sP3 K) U) 6 p' q' h C]
      by_cases h43 : p' = 3 ∧ q' = 2
      · rcases h43 with ⟨rfl, rfl⟩
        have hopen : U.inter α = Proj.basicOpen (P3Grad K) (∏ r : Fin 4, g (Fin.cast hm (α r))) := by
          change (⨅ r : Fin 4, U.open_ (α r)) = _; simp_rw [hU_open]
          exact proj_iInf_basicOpen_eq_prod fun r => g (Fin.cast hm (α r))
        have hGmem := prod_mem_P3Grad Finset.univ (fun r : Fin 4 => g (Fin.cast hm (α r)))
          (fun r => degG (Fin.cast hm (α r))) (fun r _ => hg _)
        have hdeg_pos : 0 < ∑ r : Fin 4, degG (Fin.cast hm (α r)) := by
          have := hdegG (Fin.cast hm (α 0))
          have hle : degG (Fin.cast hm (α 0)) ≤ ∑ r : Fin 4, degG (Fin.cast hm (α r)) :=
            Finset.single_le_sum (f := fun r : Fin 4 => degG (Fin.cast hm (α r)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
          omega
        have : Subsingleton (deRhamSec (sP3 K) (U.inter α) 4) := by
          rw [hopen]; exact p3BasicOpen_deRham4_subsingleton K hdeg_pos _ hGmem
        exact Subsingleton.elim _ _
      · by_cases h34 : p' = 2 ∧ q' = 3
        · rcases h34 with ⟨rfl, rfl⟩
          have hdH0 : (cechDeRhamBicomplex (sP3 K) U).dH 2 4 (C 2 4 ⟨by omega⟩) α = 0 := by
            change deRhamDiff K _ 2 (C 2 4 ⟨by omega⟩ α) = 0
            have h0 : C 2 4 ⟨by omega⟩ α = 0 := by dsimp only [C, matrixEulerCocycle]; simp
            rw [h0, map_zero]
          change (cechDeRhamBicomplex (sP3 K) U).dH 2 4 (C 2 4 ⟨by omega⟩) α +
            (-1 : ℤ) ^ 3 • (cechDeRhamBicomplex (sP3 K) U).dV 3 3 (C 3 3 ⟨by omega⟩) α = 0
          rw [hdH0, zero_add,
              matrixEulerCocycle_dV_33_eq_zero f d hd U hm g degG hdegG hg hU_open Q hQ_homog hQ_comb F hF α,
              smul_zero]
        · have h1 : C p' (q' + 1) ⟨by omega⟩ α = 0 := by
            dsimp only [C, matrixEulerCocycle]; rw [dif_neg (by intro ⟨hp, hq⟩; exact h43 ⟨hp, by omega⟩)]
          have h2 : ∀ k : Fin (q' + 2), C (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove) = 0 := fun k => by
            dsimp only [C, matrixEulerCocycle]; rw [dif_neg (by intro ⟨hp, hq⟩; exact h34 ⟨by omega, hq⟩)]
          change deRhamDiff K _ p' (C p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
              deRhamSecRes (sP3 K) _ (p' + 1) (C (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove)) = 0
          rw [h1, map_zero, zero_add]
          have hsum0 : ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
              deRhamSecRes (sP3 K) (opensInter_le_face U.open_ α k) (p' + 1)
                (C (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove)) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [h2 k, map_zero, smul_zero]
          rw [hsum0, smul_zero]

private lemma p3BasicCover_m (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f)) :
    (p3BasicCover f d hd hf D hpow).m = 4 := rfl

/-- **Čech Top-Degree Class `[F · Ω_E / (f₀ f₁ f₂ f₃)] ∈ H^6_{dR}(ℙ³/K)`**! -/
def cechTopCocycle (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) (p3BasicCover f d hd hf D hpow)).obj 6 :=
  matrixEulerCocycle (m := 4) f d hd (p3BasicCover f d hd hf D hpow) (p3BasicCover_m f d hd hf D hpow)
    f d hd hf (fun _ => rfl)
    (fun (a k : Fin 4) => if a = k then (1 : MvPolynomial (Fin 4) K) else 0)
    (fun a k => by
      by_cases hak : a = k
      · subst hak; simp only [le_refl, ↓reduceIte, Nat.sub_self]
        exact MvPolynomial.isHomogeneous_one (Fin 4) K
      · simp only [hak, ↓reduceIte]; split_ifs
        exact zero_mem _)
    F hF

lemma cechTopCocycle_d_eq_zero (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) (p3BasicCover f d hd hf D hpow)).d 6
      (cechTopCocycle f d hd hf D hpow F hF) = 0 :=
  matrixEulerCocycle_d_eq_zero (m := 4) f d hd (p3BasicCover f d hd hf D hpow) (p3BasicCover_m f d hd hf D hpow)
    f d hd hf (fun _ => rfl)
    (fun (a k : Fin 4) => if a = k then (1 : MvPolynomial (Fin 4) K) else 0)
    (fun a k => by
      by_cases hak : a = k
      · subst hak; simp only [le_refl, ↓reduceIte, Nat.sub_self]
        exact MvPolynomial.isHomogeneous_one (Fin 4) K
      · simp only [hak, ↓reduceIte]; split_ifs
        exact zero_mem _)
    (fun a => by simp) F hF

private lemma opensInter_le_of_refinement {X : Scheme.{u}} {m₁ m₂ q : ℕ}
    (U : Fin m₁ → X.Opens) (V : Fin m₂ → X.Opens) (ρ : Fin m₂ → Fin m₁)
    (hρ : ∀ j, V j ≤ U (ρ j)) (β : Fin (q + 1) → Fin m₂) :
    opensInter V β ≤ opensInter U (ρ ∘ β) :=
  le_iInf fun k => (opensInter_le V β k).trans (hρ (β k))

def cechTopClass (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    H_dR (sP3 K) ⟨p3StdCover K⟩ 6 :=
  H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3BasicCover f d hd hf D hpow) 6
    ((cechDeRhamComplex (sP3 K) (p3BasicCover f d hd hf D hpow)).mkH 6
      (cechTopCocycle f d hd hf D hpow F hF)
      (cechTopCocycle_d_eq_zero f d hd hf D hpow F hF))

private abbrev resLawG8 (f : Fin 4 → MvPolynomial (Fin 4) K) (N : ℕ) (a : Fin 8) :
    MvPolynomial (Fin 4) K :=
  if h : a.1 < 4 then (MvPolynomial.X ⟨a.1, h⟩) ^ N else f ⟨a.1 - 4, by omega⟩

private abbrev resLawDeg8 (d : Fin 4 → ℕ) (N : ℕ) (a : Fin 8) : ℕ :=
  if h : a.1 < 4 then N else d ⟨a.1 - 4, by omega⟩

private lemma resLawDeg8_pos (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j) (N : ℕ) (hN : 1 ≤ N) (a : Fin 8) :
    1 ≤ resLawDeg8 d N a := by
  dsimp only [resLawDeg8]; split_ifs with h
  · exact hN
  · exact hd ⟨a.1 - 4, by omega⟩

private lemma resLawG8_mem (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (a : Fin 8) :
    resLawG8 f N a ∈ P3Grad K (resLawDeg8 d N a) := by
  dsimp only [resLawG8, resLawDeg8]; split_ifs with h
  · simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded N (mem_P3Grad_X K ⟨a.1, h⟩)
  · exact hf ⟨a.1 - 4, by omega⟩

private def resLawW8 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (hN : 1 ≤ N) :
    FinAffineCover (P3 K) :=
  { m := 8
    open_ := fun a => Proj.basicOpen (P3Grad K) (resLawG8 f N a)
    isAffine := fun a => Proj.isAffineOpen_basicOpen (P3Grad K) (resLawG8 f N a)
      (resLawG8_mem f d hf N a) (resLawDeg8_pos d hd N hN a)
    covers := by
      rw [eq_top_iff]; intro x _
      have hx_top : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_top
      refine Opens.mem_iSup.mpr ⟨⟨i.1, by omega⟩, ?_⟩
      dsimp only [resLawG8]; rw [dif_pos i.2, Proj.basicOpen_pow _ _ N (by omega)]; exact hi }

private lemma resLawW8_m (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (hN : 1 ≤ N) :
    (resLawW8 f d hd hf N hN).m = 8 := rfl

private abbrev resLawQ8 (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) (a : Fin 8) (k : Fin 4) :
    MvPolynomial (Fin 4) K :=
  if h : a.1 < 4 then A ⟨a.1, h⟩ k else if (⟨a.1 - 4, by omega⟩ : Fin 4) = k then 1 else 0

private lemma resLawQ8_homog (d : Fin 4 → ℕ) (N : ℕ) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j)) (a : Fin 8) (k : Fin 4) :
    if d k ≤ resLawDeg8 d N a then resLawQ8 A a k ∈ P3Grad K (resLawDeg8 d N a - d k) else resLawQ8 A a k = 0 := by
  dsimp only [resLawQ8, resLawDeg8]
  by_cases ha : a.1 < 4
  · simp only [ha, ↓reduceDIte, hdN k, ↓reduceIte]
    exact hA_homog ⟨a.1, ha⟩ k
  · simp only [ha, ↓reduceDIte]
    by_cases hjk : (⟨a.1 - 4, by omega⟩ : Fin 4) = k
    · rw [hjk]; simp only [le_refl, ↓reduceIte, Nat.sub_self]
      exact MvPolynomial.isHomogeneous_one (Fin 4) K
    · simp only [hjk, ↓reduceIte]; split_ifs
      exact zero_mem _

private lemma resLawQ8_comb (f : Fin 4 → MvPolynomial (Fin 4) K) (N : ℕ)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j) (a : Fin 8) :
    resLawG8 f N a = ∑ k : Fin 4, resLawQ8 A a k * f k := by
  dsimp only [resLawG8, resLawQ8]; split_ifs with ha
  · exact hA ⟨a.1, ha⟩
  · simp

private def resLawC8 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) (resLawW8 f d hd hf N hN)).obj 6 :=
  matrixEulerCocycle (m := 8) f d hd (resLawW8 f d hd hf N hN) (resLawW8_m f d hd hf N hN)
    (resLawG8 f N) (resLawDeg8 d N) (resLawDeg8_pos d hd N hN) (resLawG8_mem f d hf N)
    (fun _ => rfl) (resLawQ8 A) (resLawQ8_homog d N hdN A hA_homog) F hF

private lemma resLawC8_d_eq_zero (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (cechDeRhamComplex (sP3 K) (resLawW8 f d hd hf N hN)).d 6
      (resLawC8 f d hd hf N hN hdN A hA_homog F hF) = 0 :=
  matrixEulerCocycle_d_eq_zero (m := 8) f d hd (resLawW8 f d hd hf N hN) (resLawW8_m f d hd hf N hN)
    (resLawG8 f N) (resLawDeg8 d N) (resLawDeg8_pos d hd N hN) (resLawG8_mem f d hf N)
    (fun _ => rfl) (resLawQ8 A) (resLawQ8_homog d N hdN A hA_homog) (resLawQ8_comb f N A hA) F hF

private def resLawIotaU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (hN : 1 ≤ N) :
    Fin (p3StdCover K).m → Fin (resLawW8 f d hd hf N hN).m := fun i =>
  ⟨i.1, by have h1 : (p3StdCover K).m = 4 := rfl; have h2 := resLawW8_m f d hd hf N hN; have := i.2; omega⟩

private lemma resLawIotaU_le (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (p3StdCover K).m) :
    (p3StdCover K).open_ i ≤ (resLawW8 f d hd hf N hN).open_ (resLawIotaU f d hd hf N hN i) := by
  have hi : i.1 < 4 := by have h1 : (p3StdCover K).m = 4 := rfl; have := i.2; omega
  change Proj.basicOpen (P3Grad K) (MvPolynomial.X ⟨i.1, hi⟩) ≤
    Proj.basicOpen (P3Grad K) (resLawG8 f N ⟨i.1, by omega⟩)
  dsimp only [resLawG8]; rw [dif_pos hi, Proj.basicOpen_pow _ _ N (by omega)]

private def resLawIotaV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f)) (N : ℕ) (hN : 1 ≤ N) :
    Fin (p3BasicCover f d hd hf D hpow).m → Fin (resLawW8 f d hd hf N hN).m := fun j =>
  ⟨j.1 + 4, by have h1 := p3BasicCover_m f d hd hf D hpow; have h2 := resLawW8_m f d hd hf N hN; have := j.2; omega⟩

private lemma resLawIotaV_le (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f)) (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (p3BasicCover f d hd hf D hpow).m) :
    (p3BasicCover f d hd hf D hpow).open_ j ≤ (resLawW8 f d hd hf N hN).open_ (resLawIotaV f d hd hf D hpow N hN j) := by
  have hj : j.1 < 4 := by have h1 := p3BasicCover_m f d hd hf D hpow; have := j.2; omega
  change Proj.basicOpen (P3Grad K) (f ⟨j.1, hj⟩) ≤
    Proj.basicOpen (P3Grad K) (resLawG8 f N ⟨j.1 + 4, by omega⟩)
  dsimp only [resLawG8]; rw [dif_neg (by omega)]
  exact le_of_eq (congrArg (fun k => Proj.basicOpen (P3Grad K) (f k)) (by ext; simp))

private lemma resLaw_refV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    (refinementMap (sP3 K) (resLawW8 f d hd hf N hN) (p3BasicCover f d hd hf D hpow)
        (resLawIotaV f d hd hf D hpow N hN) (resLawIotaV_le f d hd hf D hpow N hN)).f 6
      (resLawC8 f d hd hf N hN hdN A hA_homog F hF) =
    cechTopCocycle f d hd hf D hpow F hF := by
  let V := p3BasicCover f d hd hf D hpow; let W8 := resLawW8 f d hd hf N hN
  let ιV := resLawIotaV f d hd hf D hpow N hN; have hιV := resLawIotaV_le f d hd hf D hpow N hN
  let C8 : (cechDeRhamBicomplex (sP3 K) W8).totObj 6 := resLawC8 f d hd hf N hN hdN A hA_homog F hF
  have hVm := p3BasicCover_m f d hd hf D hpow
  have hW8m := resLawW8_m f d hd hf N hN
  funext p q h α
  change ((refinementMap (sP3 K) W8 V ιV hιV).f (Int.ofNat 6)) C8 p q h α = _
  rw [refinementMap_apply (sP3 K) W8 V ιV hιV 6 p q h C8 α]
  by_cases hpq : p = 3 ∧ q = 3
  · rcases hpq with ⟨rfl, rfl⟩
    dsimp only [C8, resLawC8, cechTopCocycle, matrixEulerCocycle, Function.comp_apply]
    conv_lhs => rw [dif_pos ⟨rfl, rfl⟩]
    conv_rhs => rw [dif_pos ⟨rfl, rfl⟩]
    let α4 : Fin 4 → Fin 4 := fun r => Fin.cast hVm (α r)
    have hvalV : ∀ r : Fin 4, (ιV (α r)).1 = (α r).1 + 4 := fun _ => rfl
    have hdeg_eq : (∑ r : Fin 4, resLawDeg8 d N (Fin.cast hW8m (ιV (α r)))) = ∑ r : Fin 4, d (α4 r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [resLawDeg8, α4]
      refine (dif_neg (by simp only [Fin.val_cast, hvalV r]; omega)).trans ?_
      exact congrArg d (Fin.ext (by simp [hvalV r]))
    have hg_eq : (∏ r : Fin 4, resLawG8 f N (Fin.cast hW8m (ιV (α r)))) = ∏ r : Fin 4, f (α4 r) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [resLawG8, α4]
      refine (dif_neg (by simp only [Fin.val_cast, hvalV r]; omega)).trans ?_
      exact congrArg f (Fin.ext (by simp [hvalV r]))
    have hQ_eq : Matrix.of (fun r k : Fin 4 => resLawQ8 A (Fin.cast hW8m (ιV (α r))) k) =
        Matrix.of (fun r k : Fin 4 => if α4 r = k then (1 : MvPolynomial (Fin 4) K) else 0) := by
      refine Matrix.ext fun r k => ?_
      dsimp only [Matrix.of_apply, resLawQ8, α4]
      rw [dif_neg (by simp only [Fin.val_cast, hvalV r]; omega)]
      have hidx : (⟨(Fin.cast hW8m (ιV (α r))).1 - 4, by omega⟩ : Fin 4) = Fin.cast hVm (α r) := by
        ext; simp [hvalV r]
      simp only [hidx]
    split_ifs with h1 h2 h2
    · change deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α) 3
          (deRhamSecRes (sP3 K) _ 3 (eulerTopForm K _ _ _ _)) = _
      rw [deRhamSecRes_comp_apply]
      have hcongr : ∀ {G₁ G₂ : MvPolynomial (Fin 4) K} (hGeq : G₁ = G₂)
          {d₁ d₂ : ℕ} (hd12 : d₁ = d₂) (hG1 : G₁ ∈ P3Grad K (d₁ + 4)) (hG2 : G₂ ∈ P3Grad K (d₂ + 4))
          {P₁ P₂ : MvPolynomial (Fin 4) K} (hPeq : P₁ = P₂) (hP1 : P₁ ∈ P3Grad K d₁) (hP2 : P₂ ∈ P3Grad K d₂)
          (hle1 : V.inter α ≤ Proj.basicOpen (P3Grad K) G₁) (hle2 : V.inter α ≤ Proj.basicOpen (P3Grad K) G₂),
          deRhamSecRes (sP3 K) hle1 3 (eulerTopForm K G₁ hG1 P₁ hP1) =
            deRhamSecRes (sP3 K) hle2 3 (eulerTopForm K G₂ hG2 P₂ hP2) := by
        intro G₁ G₂ hGeq; subst hGeq; intro d₁ d₂ hd12; subst hd12; intro _ _ P₁ P₂ hPeq; subst hPeq; intro _ _ _ _; rfl
      exact hcongr hg_eq (by rw [hdeg_eq]) _ _ (by rw [hQ_eq]) _ _ _ _
    · exfalso; exact h2 (hdeg_eq ▸ h1)
    · exfalso; exact h1 (hdeg_eq.symm ▸ h2)
    · exact LinearMap.map_zero (deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α) 3)
  · dsimp only [C8, resLawC8, cechTopCocycle, matrixEulerCocycle]
    rw [dif_neg hpq, dif_neg hpq]
    exact LinearMap.map_zero (deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α) p)

private lemma resLaw_resU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    resP3 K (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
      ((refinementMap (sP3 K) (resLawW8 f d hd hf N hN) (p3StdCover K)
          (resLawIotaU f d hd hf N hN) (resLawIotaU_le f d hd hf N hN)).mapH 6
        ((cechDeRhamComplex (sP3 K) (resLawW8 f d hd hf N hN)).mkH 6
          (resLawC8 f d hd hf N hN hdN A hA_homog F hF)
          (resLawC8_d_eq_zero f d hd hf N hN hdN A hA_homog hA F hF)))) =
    algRes N A F := by
  let U := p3StdCover K; let W8 := resLawW8 f d hd hf N hN
  let ιU := resLawIotaU f d hd hf N hN; have hιU := resLawIotaU_le f d hd hf N hN
  let C8 : (cechDeRhamBicomplex (sP3 K) W8).totObj 6 := resLawC8 f d hd hf N hN hdN A hA_homog F hF
  have hW8m := resLawW8_m f d hd hf N hN
  rw [KChainMap.mapH_mkH, resP3_mkH]
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
    (((refinementMap (sP3 K) W8 U ιU hιU).f (Int.ofNat 6)) C8 3 3 ⟨rfl⟩ (p3Id4 K))) = _
  rw [refinementMap_apply (sP3 K) W8 U ιU hιU 6 3 3 ⟨rfl⟩ C8 (p3Id4 K)]
  dsimp only [C8, resLawC8, matrixEulerCocycle, Function.comp_apply]
  have hvalU : ∀ r : Fin 4, (Fin.cast hW8m (ιU (p3Id4 K r))).1 = r.1 := fun _ => rfl
  have hdegU_pt : ∀ r : Fin 4, resLawDeg8 d N (Fin.cast hW8m (ιU (p3Id4 K r))) = N := fun r => by
    dsimp only [resLawDeg8]; exact dif_pos (by rw [hvalU r]; exact r.2)
  have hsum_N : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, resLawDeg8 d N (Fin.cast hW8m (ιU (p3Id4 K r))) := by
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have hn0 := hdN 0; have hn1 := hdN 1; have hn2 := hdN 2; have hn3 := hdN 3
    simp_rw [hdegU_pt]; rw [Fin.sum_univ_four, Fin.sum_univ_four]; omega
  rw [dif_pos ⟨rfl, rfl⟩, dif_pos hsum_N]
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
    (deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ U.open_ ιU hιU (p3Id4 K)) 3
      (deRhamSecRes (sP3 K) _ 3 (eulerTopForm K _ _ _ _)))) = _
  rw [deRhamSecRes_comp_apply]
  have hgU_pt : ∀ r : Fin 4, resLawG8 f N (Fin.cast hW8m (ιU (p3Id4 K r))) = MvPolynomial.X r ^ N := fun r => by
    dsimp only [resLawG8]
    exact (dif_pos (by rw [hvalU r]; exact r.2)).trans (congrArg (fun j => MvPolynomial.X j ^ N) (Fin.ext (hvalU r)))
  have hgU : (∏ r : Fin 4, resLawG8 f N (Fin.cast hW8m (ιU (p3Id4 K r)))) = (MvPolynomial.X 0 * x123Poly K) ^ N := by
    simp_rw [hgU_pt]; rw [Fin.prod_univ_four, x123Poly]; ring
  have hQU : Matrix.of (fun r k : Fin 4 => resLawQ8 A (Fin.cast hW8m (ιU (p3Id4 K r))) k) = A := by
    refine Matrix.ext fun r k => ?_
    dsimp only [Matrix.of_apply, resLawQ8]
    exact (dif_pos (by rw [hvalU r]; exact r.2)).trans (congrArg (fun j => A j k) (Fin.ext (hvalU r)))
  have hdegU : (∑ r : Fin 4, resLawDeg8 d N (Fin.cast hW8m (ιU (p3Id4 K r)))) - 4 = 4 * N - 4 := by
    simp_rw [hdegU_pt]; rw [Fin.sum_univ_four]; omega
  have hcongr : ∀ {G₁ G₂ : MvPolynomial (Fin 4) K} (hGeq : G₁ = G₂)
      {d₁ d₂ : ℕ} (hd12 : d₁ = d₂) (hG1 : G₁ ∈ P3Grad K (d₁ + 4)) (hG2 : G₂ ∈ P3Grad K (d₂ + 4))
      {P₁ P₂ : MvPolynomial (Fin 4) K} (hPeq : P₁ = P₂) (hP1 : P₁ ∈ P3Grad K d₁) (hP2 : P₂ ∈ P3Grad K d₂)
      (hle1 : U.inter (p3Id4 K) ≤ Proj.basicOpen (P3Grad K) G₁)
      (hle2 : U.inter (p3Id4 K) ≤ Proj.basicOpen (P3Grad K) G₂),
      deRhamSecRes (sP3 K) hle1 3 (eulerTopForm K G₁ hG1 P₁ hP1) =
        deRhamSecRes (sP3 K) hle2 3 (eulerTopForm K G₂ hG2 P₂ hP2) := by
    intro G₁ G₂ hGeq; subst hGeq; intro d₁ d₂ hd12; subst hd12; intro _ _ P₁ P₂ hPeq; subst hPeq; intro _ _ _ _; rfl
  have hFdet_mem : F * A.det ∈ P3Grad K (4 * N - 4) := by
    have hdet_mem : A.det ∈ P3Grad K (4 * N - ((∑ j : Fin 4, (d j - 1)) + 4)) := by
      rw [Matrix.det_apply]
      refine Submodule.sum_mem _ fun σ _ => p3Grad_units_smul_mem _ ?_
      have hprod := prod_mem_P3Grad Finset.univ (fun r : Fin 4 => A (σ r) r)
        (fun r => N - d r) (fun r _ => hA_homog (σ r) r)
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
      have hn0 := hdN 0; have hn1 := hdN 1; have hn2 := hdN 2; have hn3 := hdN 3
      have heq : ∑ r : Fin 4, (N - d r) = 4 * N - ((∑ j : Fin 4, (d j - 1)) + 4) := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; omega
      rwa [heq] at hprod
    have hmul := SetLike.mul_mem_graded hF hdet_mem
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    have hn0 := hdN 0; have hn1 := hdN 1; have hn2 := hdN 2; have hn3 := hdN 3
    have heq : (∑ j : Fin 4, (d j - 1)) + (4 * N - ((∑ j : Fin 4, (d j - 1)) + 4)) = 4 * N - 4 := by
      rw [Fin.sum_univ_four]; omega
    rwa [heq] at hmul
  dsimp only [Function.comp_apply]
  rw [hcongr hgU hdegU _ _ (by rw [hQU]) _ hFdet_mem _ _]
  exact eulerTopForm_laurent3Residue K hN (F * A.det) hFdet_mem

private lemma refinementMap_H_dR_equiv_eq {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hcov : Nonempty (FinAffineCover X))
    (W U V : FinAffineCover X) (ιU : Fin U.m → Fin W.m) (hιU : ∀ i, U.open_ i ≤ W.open_ (ιU i))
    (ιV : Fin V.m → Fin W.m) (hιV : ∀ j, V.open_ j ≤ W.open_ (ιV j))
    (n : ℤ) (c : (cechDeRhamComplex sX W).H n) :
    H_dR_equiv sX hcov U n ((refinementMap sX W U ιU hιU).mapH n c) =
      H_dR_equiv sX hcov V n ((refinementMap sX W V ιV hιV).mapH n c) := by
  rw [refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso]
  exact (LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hcov W U n) c).trans
    (LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hcov W V n) c).symm

private lemma mkH_eq_smul (C : KComplex.{u, v} K) (n : ℤ) (r : K) {x y : C.obj n}
    (hxy : x = r • y) (hx : C.d n x = 0) (hy : C.d n y = 0) :
    C.mkH n x hx = r • C.mkH n y hy := by
  subst hxy
  rw [KComplex.mkH, KComplex.mkH, ← Submodule.Quotient.mk_smul]; rfl

private lemma res_refinement_eq {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hcov : Nonempty (FinAffineCover X))
    (W U V : FinAffineCover X)
    (ιU : Fin U.m → Fin W.m) (hιU : ∀ i, U.open_ i ≤ W.open_ (ιU i))
    (ιV : Fin V.m → Fin W.m) (hιV : ∀ j, V.open_ j ≤ W.open_ (ιV j))
    (n : ℤ) (res : H_dR sX hcov n →ₗ[K] K)
    (cW : (cechDeRhamComplex sX W).obj n) (hcW : (cechDeRhamComplex sX W).d n cW = 0)
    (cV : (cechDeRhamComplex sX V).obj n) (hcV : (cechDeRhamComplex sX V).d n cV = 0)
    (r : K) (hrefV : (refinementMap sX W V ιV hιV).f n cW = r • cV) :
    r * res (H_dR_equiv sX hcov V n ((cechDeRhamComplex sX V).mkH n cV hcV)) =
      res (H_dR_equiv sX hcov U n
        ((refinementMap sX W U ιU hιU).mapH n ((cechDeRhamComplex sX W).mkH n cW hcW))) := by
  have hsame := refinementMap_H_dR_equiv_eq sX hcov W U V ιU hιU ιV hιV n
    ((cechDeRhamComplex sX W).mkH n cW hcW)
  have hcls : (refinementMap sX W V ιV hιV).mapH n ((cechDeRhamComplex sX W).mkH n cW hcW) =
      r • (cechDeRhamComplex sX V).mkH n cV hcV := by
    rw [KChainMap.mapH_mkH]
    exact mkH_eq_smul (cechDeRhamComplex sX V) n r hrefV _ hcV
  rw [hsame, hcls, map_smul, map_smul, smul_eq_mul]

/-- **Global Residue Transformation Law (`resP3 (cechTopClass f F) = algRes N A F`):**
For ANY homogeneous transformation matrix `A` (`x_i^N = ∑_j A_{ij} f_j`, `A_{ij}` homogeneous of
degree `N - d_j`), the Čech–de Rham residue on `ℙ³` equals the explicit algebraic residue `algRes N A F`! -/
theorem resP3_cechTopClass_eq_algRes (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (D : ℕ)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ D ∈ Ideal.span (Set.range f))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    resP3 K (cechTopClass f d hd hf D hpow F hF) = algRes N A F := by
  have h := res_refinement_eq (sP3 K) ⟨p3StdCover K⟩
    (resLawW8 f d hd hf N hN) (p3StdCover K) (p3BasicCover f d hd hf D hpow)
    (resLawIotaU f d hd hf N hN) (resLawIotaU_le f d hd hf N hN)
    (resLawIotaV f d hd hf D hpow N hN) (resLawIotaV_le f d hd hf D hpow N hN)
    6 (resP3 K)
    (resLawC8 f d hd hf N hN hdN A hA_homog F hF)
    (resLawC8_d_eq_zero f d hd hf N hN hdN A hA_homog hA F hF)
    (cechTopCocycle f d hd hf D hpow F hF)
    (cechTopCocycle_d_eq_zero f d hd hf D hpow F hF)
    1 ((resLaw_refV f d hd hf D hpow N hN hdN A hA_homog F hF).trans (one_smul K _).symm)
  rw [one_mul, resLaw_resU f d hd hf N hN hdN A hA_homog hA F hF] at h
  exact h

/-- **Independence of `algRes` from the transformation matrix `(N, A)`** (2-line corollary of `resP3_cechTopClass_eq_algRes`!). -/
theorem algRes_indep (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N₁ : ℕ) (hN₁ : 1 ≤ N₁) (hdN₁ : ∀ j, d j ≤ N₁)
    (A₁ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA₁_homog : ∀ i j, (A₁ i j).IsHomogeneous (N₁ - d j))
    (hA₁ : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₁ = ∑ j : Fin 4, A₁ i j * f j)
    (N₂ : ℕ) (hN₂ : 1 ≤ N₂) (hdN₂ : ∀ j, d j ≤ N₂)
    (A₂ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA₂_homog : ∀ i j, (A₂ i j).IsHomogeneous (N₂ - d j))
    (hA₂ : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₂ = ∑ j : Fin 4, A₂ i j * f j)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    algRes N₁ A₁ F = algRes N₂ A₂ F := by
  have hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N₁ ∈ Ideal.span (Set.range f) := fun i => by
    rw [hA₁ i]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [← resP3_cechTopClass_eq_algRes f d hd hf N₁ hpow N₁ hN₁ hdN₁ A₁ hA₁_homog hA₁ F hF,
      resP3_cechTopClass_eq_algRes f d hd hf N₁ hpow N₂ hN₂ hdN₂ A₂ hA₂_homog hA₂ F hF]

/-- Jacobian determinant `det (∂f_i / ∂x_j)` of a 4-tuple of polynomials in `R[x₀,x₁,x₂,x₃]`. -/
def jacobianDet {R : Type u} [CommRing R] (f : Fin 4 → MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  Matrix.det (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (f i))

lemma pderiv_mem_P3Grad {d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial (Fin 4) K} (hP : P ∈ P3Grad K d)
    (j : Fin 4) : MvPolynomial.pderiv j P ∈ P3Grad K (d - 1) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single j 1) ≠ 0 := by intro h0; simp [h0] at hm
  have hd' := hP hne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd' ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finset.sum_add_distrib,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hd' ⊢
  omega

lemma jacobianDet_mem_P3Grad (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    jacobianDet f ∈ P3Grad K (∑ j : Fin 4, (d j - 1)) := by
  rw [jacobianDet, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => p3Grad_units_smul_mem _ ?_
  have hprod := prod_mem_P3Grad Finset.univ (fun r : Fin 4 => MvPolynomial.pderiv r (f (σ r)))
    (fun r => d (σ r) - 1) (fun r _ => pderiv_mem_P3Grad (hd (σ r)) (hf (σ r)) r)
  rwa [Equiv.sum_comp σ fun j => d j - 1] at hprod

/-- Exterior-algebra triple-difference identity: for ANY 1-forms `a, b, c, d` in `DeRhamAlg K A`,
`(b - a) ∧ (c - b) ∧ (d - c) = b∧c∧d - a∧c∧d + a∧b∧d - a∧b∧c`! -/
private lemma triple_diff_wedge {A : Type u} [CommRing A] [Algebra K A]
    (a b c d : KaehlerDifferential K A) :
    (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) *
      (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A b) *
      (ExteriorAlgebra.ι A d - ExteriorAlgebra.ι A c) =
    ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A d -
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A d +
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A d -
    ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c := by
  have hsq : ∀ x : KaehlerDifferential K A, ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
    ExteriorAlgebra.ι_sq_zero
  have hac : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    exterior_ι_anticomm
  have h1 : (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A b) =
      (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) := by
    have hsub : ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A b =
        (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) - (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) := by abel
    have hsq_ba : (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) = 0 := by
      rw [← map_sub]; exact hsq (b - a)
    rw [hsub, mul_sub, hsq_ba, sub_zero]
  have h2 : (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) *
        (ExteriorAlgebra.ι A d - ExteriorAlgebra.ι A c) =
      (ExteriorAlgebra.ι A b - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) *
        (ExteriorAlgebra.ι A d - ExteriorAlgebra.ι A a) := by
    have hsub : ExteriorAlgebra.ι A d - ExteriorAlgebra.ι A c =
        (ExteriorAlgebra.ι A d - ExteriorAlgebra.ι A a) - (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) := by abel
    have hsq_ca : (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) * (ExteriorAlgebra.ι A c - ExteriorAlgebra.ι A a) = 0 := by
      rw [← map_sub]; exact hsq (c - a)
    rw [hsub, mul_sub]
    conv_lhs => arg 2; rw [mul_assoc, hsq_ca, mul_zero]
    rw [sub_zero]
  rw [h1, h2]
  have hba : ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A d =
      -(ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A d) := by rw [hac b a, neg_mul]
  have hca : ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A a =
      ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A c := by
    rw [mul_assoc, hac c a, mul_neg, ← mul_assoc, hac b a, neg_mul, neg_neg, mul_assoc]
  have haa1 : ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A d = 0 := by rw [hsq a, zero_mul]
  have haa2 : ExteriorAlgebra.ι A b * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A a = 0 := by rw [mul_assoc, hsq a, mul_zero]
  have haa3 : ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A c * ExteriorAlgebra.ι A a = 0 := by
    rw [mul_assoc, hac c a, mul_neg, ← mul_assoc, hsq a, zero_mul, neg_zero]
  have haa4 : ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A a * ExteriorAlgebra.ι A a = 0 := by rw [hsq a, zero_mul]
  simp only [sub_mul, mul_sub, hba, hca, haa1, haa2, haa3, haa4, sub_zero, zero_sub, neg_neg]
  abel

/-- 4-form expansion into `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` via `Matrix.det`! -/
private lemma four_wedge_eq_det_vol4 {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 4) A (KaehlerDifferential K A)) (w : Fin 4 → KaehlerDifferential K A) :
    ExteriorAlgebra.ι A (w 0) * ExteriorAlgebra.ι A (w 1) *
      ExteriorAlgebra.ι A (w 2) * ExteriorAlgebra.ι A (w 3) =
    Matrix.det (Matrix.of fun r c : Fin 4 => b.coord c (w r)) •
      (ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) *
        ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 3)) := by
  have hι : ExteriorAlgebra.ι A (w 0) * ExteriorAlgebra.ι A (w 1) *
      ExteriorAlgebra.ι A (w 2) * ExteriorAlgebra.ι A (w 3) =
      ExteriorAlgebra.ιMulti A 4 w := by
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, ← mul_assoc]
  have hvol : ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) *
      ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 3) =
      ExteriorAlgebra.ιMulti A 4 b := by
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, ← mul_assoc]
  rw [hι, hvol]
  have heq : ExteriorAlgebra.ιMulti A 4 =
      b.det.smulRight (ExteriorAlgebra.ιMulti A 4 b) := by
    apply b.ext_alternating
    intro i hi
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    have hσ : (fun k => b (i k)) = b ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, AlternatingMap.map_perm, AlternatingMap.map_perm,
      b.det_self, Units.smul_def, Units.smul_def, smul_assoc, one_smul]
  rw [heq, AlternatingMap.smulRight_apply, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 2

private abbrev jacM (d : Fin 4 → ℕ) : ℕ := d 0 * d 1 * d 2 * d 3

private lemma jacM_pos (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j) : 0 < jacM d := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
  dsimp only [jacM]; positivity

private abbrev jacG8 (f : Fin 4 → MvPolynomial (Fin 4) K) (a : Fin 8) : MvPolynomial (Fin 4) K :=
  if h : a.1 < 4 then MvPolynomial.X ⟨a.1, h⟩ else f ⟨a.1 - 4, by omega⟩

private abbrev jacE8 (d : Fin 4 → ℕ) (a : Fin 8) : ℕ :=
  if h : a.1 < 4 then 1 else d ⟨a.1 - 4, by omega⟩

private lemma jacE8_pos (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j) (a : Fin 8) : 1 ≤ jacE8 d a := by
  dsimp only [jacE8]; split_ifs with h; exact le_refl 1; exact hd ⟨a.1 - 4, by omega⟩

private lemma jacG8_mem (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (a : Fin 8) : jacG8 f a ∈ P3Grad K (jacE8 d a) := by
  dsimp only [jacG8, jacE8]; split_ifs with h
  · exact mem_P3Grad_X K ⟨a.1, h⟩
  · exact hf ⟨a.1 - 4, by omega⟩

private lemma jacE8_dvd (d : Fin 4 → ℕ) (a : Fin 8) : jacE8 d a ∣ jacM d := by
  dsimp only [jacE8, jacM]; split_ifs with h
  · exact one_dvd _
  · have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    generalize (⟨a.1 - 4, by omega⟩ : Fin 4) = j
    fin_cases j
    · rw [h0]; exact ⟨d 1 * d 2 * d 3, by ring⟩
    · rw [h1]; exact ⟨d 0 * d 2 * d 3, by ring⟩
    · rw [h2]; exact ⟨d 0 * d 1 * d 3, by ring⟩
    · rw [h3]; exact ⟨d 0 * d 1 * d 2, by ring⟩

private abbrev jacK8 (d : Fin 4 → ℕ) (a : Fin 8) : ℕ := jacM d / jacE8 d a

private lemma jacK8_mul (d : Fin 4 → ℕ) (a : Fin 8) : jacK8 d a * jacE8 d a = jacM d :=
  Nat.div_mul_cancel (jacE8_dvd d a)

private lemma jacK8_pos (d : Fin 4 → ℕ) (hd : ∀ j, 1 ≤ d j) (c : Fin 8) : 1 ≤ jacK8 d c := by
  have hM := jacM_pos d hd
  by_contra hlt; push Not at hlt
  have hk0 : jacK8 d c = 0 := by omega
  have hmul := jacK8_mul d c
  rw [hk0, zero_mul] at hmul; omega

private def jacW8 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) : FinAffineCover (P3 K) :=
  { m := 8
    open_ := fun a => Proj.basicOpen (P3Grad K) (jacG8 f a)
    isAffine := fun a => Proj.isAffineOpen_basicOpen (P3Grad K) (jacG8 f a)
      (jacG8_mem f d hf a) (jacE8_pos d hd a)
    covers := by
      rw [eq_top_iff]; intro x _
      have hx_top : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_top
      refine Opens.mem_iSup.mpr ⟨⟨i.1, by omega⟩, ?_⟩
      dsimp only [jacG8]; rw [dif_pos i.2]; exact hi }

private def jacHSec (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (a b : Fin 8) :
    Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b)) :=
  p3BasicEquiv K (SetLike.mul_mem_graded (jacG8_mem f d hf a) (jacG8_mem f d hf b))
    (by have := jacE8_pos d hd a; omega)
    (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (jacG8_mem f d hf a) (jacG8_mem f d hf b))
      (jacK8 d a) (jacG8 f b ^ (jacK8 d b + jacK8 d a)) (by
        have h1 := SetLike.pow_mem_graded (jacK8 d b + jacK8 d a) (jacG8_mem f d hf b)
        have hdeg : (jacK8 d b + jacK8 d a) • jacE8 d b = jacK8 d a • (jacE8 d a + jacE8 d b) := by
          simp only [smul_eq_mul, add_mul, mul_add, jacK8_mul d a, jacK8_mul d b]
        rwa [hdeg] at h1))

private def jacHSecInv (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (a b : Fin 8) :
    Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b)) :=
  p3BasicEquiv K (SetLike.mul_mem_graded (jacG8_mem f d hf a) (jacG8_mem f d hf b))
    (by have := jacE8_pos d hd a; omega)
    (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (jacG8_mem f d hf a) (jacG8_mem f d hf b))
      (jacK8 d b) (jacG8 f a ^ (jacK8 d a + jacK8 d b)) (by
        have h1 := SetLike.pow_mem_graded (jacK8 d a + jacK8 d b) (jacG8_mem f d hf a)
        have hdeg : (jacK8 d a + jacK8 d b) • jacE8 d a = jacK8 d b • (jacE8 d a + jacE8 d b) := by
          simp only [smul_eq_mul, add_mul, mul_add, jacK8_mul d a, jacK8_mul d b]; ring
        rwa [hdeg] at h1))

private def jacHSec0 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (a b : Fin 8) :
    deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b)) 0 :=
  let R := Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b))
  ⟨algebraMap R (DeRhamAlg K R) (jacHSec f d hd hf a b), by
    have h1 : (1 : DeRhamAlg K R) ∈ ⋀[R]^0 (KaehlerDifferential K R) := by
      have : (1 : DeRhamAlg K R) = ExteriorAlgebra.ιMulti R 0 Fin.elim0 := by simp [ExteriorAlgebra.ιMulti_apply]
      rw [this]; exact ExteriorAlgebra.ιMulti_range R 0 ⟨Fin.elim0, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1⟩

private def jacΓ1 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (a b : Fin 8) :
    deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b)) 1 :=
  let R := Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f a * jacG8 f b))
  jacHSecInv f d hd hf a b • deRhamDiff K R 0 (jacHSec0 f d hd hf a b)

private lemma jacD_pow {A : Type u} [CommRing A] [Algebra K A] (x : A) (n : ℕ) :
    KaehlerDifferential.D K A (x ^ n) = (n : K) • x ^ (n - 1) • KaehlerDifferential.D K A x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      rw [smul_comm x ((m' + 1 : ℕ) : K), smul_smul, ← pow_succ', add_comm,
          show ((m' + 1 + 1 : ℕ) : K) = ((m' + 1 : ℕ) : K) + 1 by push_cast; ring,
          add_smul, one_smul]

private lemma jacD_log_diff {L : Type u} [CommRing L] [Algebra K L]
    (a b ai bi : L) (ka kb : ℕ) (hka : 1 ≤ ka) (hkb : 1 ≤ kb)
    (hA1 : ai * a = 1) (hB1 : bi * b = 1) :
    (a ^ ka * bi ^ kb) • KaehlerDifferential.D K L (b ^ kb * ai ^ ka) =
      ((kb : K) • bi) • KaehlerDifferential.D K L b -
      ((ka : K) • ai) • KaehlerDifferential.D K L a := by
  have hD_ai : KaehlerDifferential.D K L ai = -(ai ^ 2) • KaehlerDifferential.D K L a := by
    have h0 := congrArg (KaehlerDifferential.D K L) hA1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    have h1 := congrArg (ai • ·) h0
    rw [smul_zero, smul_add, smul_smul, smul_smul, hA1, one_smul, ← sq] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  rw [Derivation.leibniz, jacD_pow b kb, jacD_pow ai ka, hD_ai, smul_add]
  have hterm1 : (a ^ ka * bi ^ kb) •
        (ai ^ ka • (kb : K) • b ^ (kb - 1) • KaehlerDifferential.D K L b) =
      ((kb : K) • bi) • KaehlerDifferential.D K L b := by
    rw [smul_smul, smul_comm _ (kb : K), smul_smul, smul_assoc]
    congr 1; congr 1
    have hsub : bi ^ kb * b ^ (kb - 1) = bi := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hkb, pow_succ]
      rw [mul_comm _ bi, mul_assoc, ← mul_pow, hB1, one_pow, mul_one]
    calc a ^ ka * bi ^ kb * ai ^ ka * b ^ (kb - 1)
        = (ai * a) ^ ka * (bi ^ kb * b ^ (kb - 1)) := by rw [mul_pow]; ring
      _ = bi := by rw [hA1, one_pow, one_mul, hsub]
  have hterm2 : (a ^ ka * bi ^ kb) •
        (b ^ kb • (ka : K) • ai ^ (ka - 1) • (-(ai ^ 2) • KaehlerDifferential.D K L a)) =
      -(((ka : K) • ai) • KaehlerDifferential.D K L a) := by
    rw [neg_smul, smul_neg, smul_neg, smul_neg, smul_neg, smul_smul, smul_comm _ (ka : K),
        smul_smul, smul_smul, smul_assoc]
    congr 1; congr 1; congr 1
    have hsub : ai ^ (ka - 1) * ai ^ 2 = ai ^ ka * ai := by
      rw [sq, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hka]
    calc a ^ ka * bi ^ kb * b ^ kb * ai ^ (ka - 1) * ai ^ 2
        = (bi * b) ^ kb * a ^ ka * (ai ^ (ka - 1) * ai ^ 2) := by rw [mul_pow]; ring
      _ = (ai * a) ^ ka * ai := by rw [hB1, one_pow, one_mul, hsub, mul_pow]; ring
      _ = ai := by rw [hA1, one_pow, one_mul]
  rw [hterm1, hterm2, add_comm, sub_eq_add_neg]

private lemma jacΓ1_loc (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (a b : Fin 8) (X : MvPolynomial (Fin 4) K) (dX : ℕ) (hdX : 0 < dX)
    (hX : X ∈ P3Grad K dX) (q : MvPolynomial (Fin 4) K) (dq : ℕ) (hq_mem : q ∈ P3Grad K dq)
    (hq : X = jacG8 f a * jacG8 f b * q) (hdeg : dX = (jacE8 d a + jacE8 d b) + dq) :
    let eX := p3BasicEquiv K hX hdX
    let L := Localization.Away X
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let invOf : MvPolynomial (Fin 4) K → L := fun r =>
      Localization.mk r (⟨X, Submonoid.mem_powers X⟩ : Submonoid.powers X)
    (deRhamMap (projSecToLocAway K X) 1 (deRhamMap eX.symm.toAlgHom 1
      (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (jacG8 f a * jacG8 f b) X ⟨q, hq⟩) 1
        (jacΓ1 f d hd hf a b)))).1 =
    ExteriorAlgebra.ι L
      (((jacK8 d b : K) • invOf (jacG8 f a * q)) • KaehlerDifferential.D K L (toL (jacG8 f b)) -
       ((jacK8 d a : K) • invOf (jacG8 f b * q)) • KaehlerDifferential.D K L (toL (jacG8 f a))) := by
    subst hdeg
    intro eX L toL invOf
    let g8 := jacG8 f; let e8 := jacE8 d; let k8 := jacK8 d
    have he8_pos := jacE8_pos d hd
    have hg8 := jacG8_mem f d hf
    have hk8_pos := jacK8_pos d hd
    let hSec := jacHSec f d hd hf
    let hSecInv := jacHSecInv f d hd hf
    let Γ1 := jacΓ1 f d hd hf
    have hinv_mul : ∀ (p r : MvPolynomial (Fin 4) K), X = p * r → invOf r * toL p = 1 := fun p r hpr => by
      rw [show toL p = algebraMap (MvPolynomial (Fin 4) K) L p from rfl, ← Localization.mk_one_eq_algebraMap]
      dsimp only [invOf]
      rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, hpr]; ring⟩
    let φ : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (g8 a * g8 b)) →ₐ[K] L :=
      (projSecToLocAway K X).comp (eX.symm.toAlgHom.comp
        (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (g8 a * g8 b) X ⟨q, hq⟩)))
    have hφ_mk : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) K) (hp : p ∈ P3Grad K (n • (e8 a + e8 b))),
        φ (p3BasicEquiv K (SetLike.mul_mem_graded (hg8 a) (hg8 b))
            (by have := he8_pos a; omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (hg8 a) (hg8 b)) n p hp)) =
          Localization.mk (p * q ^ n) (⟨X ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers X) := fun n p hp => by
      have hres := p3BasicEquiv_res K (SetLike.mul_mem_graded (hg8 a) (hg8 b))
        (by have := he8_pos a; omega) hq_mem hq
        (Proj.basicOpen_mono (P3Grad K) (g8 a * g8 b) X ⟨q, hq⟩)
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (hg8 a) (hg8 b)) n p hp)
      change projSecToLocAway K X (eX.symm (secRes (sP3 K) _ _)) = _
      rw [hres, eX.symm_apply_apply]
      change (projAwayMapAlg (p3ZeroEquiv K) hq_mem hq (HomogeneousLocalization.Away.mk (P3Grad K) _ n p hp)).val = _
      rw [val_projAwayMapAlg]
    have hφ_h : φ (hSec a b) = toL (g8 b) ^ (k8 b) * invOf (g8 b * q) ^ (k8 a) := by
      dsimp only [hSec, jacHSec]; rw [hφ_mk]
      rw [show toL (g8 b) = algebraMap (MvPolynomial (Fin 4) K) L (g8 b) from rfl,
          ← map_pow, ← Localization.mk_one_eq_algebraMap]
      dsimp only [invOf]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, mul_pow, pow_add]
      ring
    have hφ_hInv : φ (hSecInv a b) = toL (g8 a) ^ (k8 a) * invOf (g8 a * q) ^ (k8 b) := by
      dsimp only [hSecInv, jacHSecInv]; rw [hφ_mk]
      rw [show toL (g8 a) = algebraMap (MvPolynomial (Fin 4) K) L (g8 a) from rfl,
          ← map_pow, ← Localization.mk_one_eq_algebraMap]
      dsimp only [invOf]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, mul_pow, pow_add]
      ring
    have hfold : deRhamMap (projSecToLocAway K X) 1 (deRhamMap eX.symm.toAlgHom 1
        (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (g8 a * g8 b) X ⟨q, hq⟩) 1 (Γ1 a b))) =
        deRhamMap φ 1 (Γ1 a b) := by
      have ha := LinearMap.congr_fun (deRhamMap_comp eX.symm.toAlgHom
        (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (g8 a * g8 b) X ⟨q, hq⟩)) 1) (Γ1 a b)
      have hb := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K X)
        (eX.symm.toAlgHom.comp (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (g8 a * g8 b) X ⟨q, hq⟩))) 1) (Γ1 a b)
      exact (congrArg (deRhamMap (projSecToLocAway K X) 1) ha.symm).trans hb.symm
    rw [hfold]
    dsimp only [Γ1, jacΓ1]
    rw [deRhamMap_smul, deRhamMap_diff, SetLike.val_smul, deRhamDiff_coe]
    have h0_coe : (deRhamMap φ 0 (jacHSec0 f d hd hf a b)).1 =
        algebraMap L (DeRhamAlg K L) (φ (hSec a b)) := by
      rw [deRhamMap_coe]; exact deRhamAlgMap_algebraMap φ (hSec a b)
    rw [h0_coe, deRhamTotalDiff_algebraMap, ← map_smul, hφ_hInv, hφ_h]
    congr 1
    exact jacD_log_diff (toL (g8 a)) (toL (g8 b)) (invOf (g8 b * q)) (invOf (g8 a * q))
      (k8 a) (k8 b) (hk8_pos a) (hk8_pos b)
      (hinv_mul (g8 a) (g8 b * q) (by rw [hq]; ring))
      (hinv_mul (g8 b) (g8 a * q) (by rw [hq]; ring))

private lemma jacW8_m (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    (jacW8 f d hd hf).m = 8 := rfl

private lemma jacW8_le_pair (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (α : Fin 4 → Fin (jacW8 f d hd hf).m) (r s : Fin 4) :
    (jacW8 f d hd hf).inter α ≤
      Proj.basicOpen (P3Grad K) (jacG8 f (Fin.cast (jacW8_m f d hd hf) (α r)) *
        jacG8 f (Fin.cast (jacW8_m f d hd hf) (α s))) := by
  rw [Proj.basicOpen_mul]
  exact le_inf (opensInter_le (jacW8 f d hd hf).open_ α r) (opensInter_le (jacW8 f d hd hf).open_ α s)

private def jacΓ3Entry (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (α : Fin 4 → Fin (jacW8 f d hd hf).m) :
    deRhamSec (sP3 K) ((jacW8 f d hd hf).inter α) 3 :=
  let c := Fin.cast (jacW8_m f d hd hf)
  ⟨(deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 0 1) 1 (jacΓ1 f d hd hf (c (α 0)) (c (α 1)))).1 *
   (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 1 2) 1 (jacΓ1 f d hd hf (c (α 1)) (c (α 2)))).1 *
   (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 2 3) 1 (jacΓ1 f d hd hf (c (α 2)) (c (α 3)))).1,
    SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem
        (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 0 1) 1 (jacΓ1 f d hd hf (c (α 0)) (c (α 1)))).2
        (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 1 2) 1 (jacΓ1 f d hd hf (c (α 1)) (c (α 2)))).2)
      (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf α 2 3) 1 (jacΓ1 f d hd hf (c (α 2)) (c (α 3)))).2⟩

private def jacΓ3 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    (cechDeRhamComplex (sP3 K) (jacW8 f d hd hf)).obj 6 := fun p q _ α =>
  if hpq : p = 3 ∧ q = 3 then
    (by rcases hpq with ⟨rfl, rfl⟩; exact jacΓ3Entry f d hd hf α)
  else 0

private lemma jacΓ3Entry_loc (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (α : Fin 4 → Fin (jacW8 f d hd hf).m) (X : MvPolynomial (Fin 4) K) (dX : ℕ) (hdX : 0 < dX)
    (hX : X ∈ P3Grad K dX) (r4 : Fin 4 → MvPolynomial (Fin 4) K)
    (hr4 : ∀ j : Fin 4, X = jacG8 f (Fin.cast (jacW8_m f d hd hf) (α j)) * r4 j)
    (q01 q12 q23 : MvPolynomial (Fin 4) K) (dq01 dq12 dq23 : ℕ)
    (hq01_m : q01 ∈ P3Grad K dq01) (hq12_m : q12 ∈ P3Grad K dq12) (hq23_m : q23 ∈ P3Grad K dq23)
    (hq01 : X = jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 0)) * jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 1)) * q01)
    (hq12 : X = jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 1)) * jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 2)) * q12)
    (hq23 : X = jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 2)) * jacG8 f (Fin.cast (jacW8_m f d hd hf) (α 3)) * q23)
    (hd01 : dX = (jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 0)) + jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 1))) + dq01)
    (hd12 : dX = (jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 1)) + jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 2))) + dq12)
    (hd23 : dX = (jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 2)) + jacE8 d (Fin.cast (jacW8_m f d hd hf) (α 3))) + dq23)
    (hle : Proj.basicOpen (P3Grad K) X ≤ (jacW8 f d hd hf).inter α) :
    let eX := p3BasicEquiv K hX hdX
    let L := Localization.Away X
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let invOf : MvPolynomial (Fin 4) K → L := fun r =>
      Localization.mk r (⟨X, Submonoid.mem_powers X⟩ : Submonoid.powers X)
    let w : Fin 4 → KaehlerDifferential K L := fun j =>
      ((jacK8 d (Fin.cast (jacW8_m f d hd hf) (α j)) : K) • invOf (r4 j)) •
        KaehlerDifferential.D K L (toL (jacG8 f (Fin.cast (jacW8_m f d hd hf) (α j))))
    (deRhamMap (projSecToLocAway K X) 3 (deRhamMap eX.symm.toAlgHom 3
      (deRhamSecRes (sP3 K) hle 3 (jacΓ3Entry f d hd hf α)))).1 =
      ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) +
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) := by
    intro eX L toL invOf w
    let c := Fin.cast (jacW8_m f d hd hf)
    let g8 := jacG8 f; let e8 := jacE8 d; let W8 := jacW8 f d hd hf
    let Γ1 := jacΓ1 f d hd hf; let Γ3_entry := jacΓ3Entry f d hd hf
    have hW8_le_pair := jacW8_le_pair f d hd hf
    have hinv_uniq : ∀ (p r₁ r₂ : MvPolynomial (Fin 4) K), X = p * r₁ → X = p * r₂ → invOf r₁ = invOf r₂ := by
      intro p r₁ r₂ hr₁ hr₂
      have hm : ∀ r, X = p * r → invOf r * toL p = 1 := fun r hr => by
        rw [show toL p = algebraMap (MvPolynomial (Fin 4) K) L p from rfl, ← Localization.mk_one_eq_algebraMap]
        dsimp only [invOf]
        rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, hr]; ring⟩
      calc invOf r₁ = invOf r₁ * (toL p * invOf r₂) := by rw [mul_comm (toL p), hm r₂ hr₂, mul_one]
        _ = (invOf r₁ * toL p) * invOf r₂ := by ring
        _ = invOf r₂ := by rw [hm r₁ hr₁, one_mul]
    let φ : Sec (sP3 K) (W8.inter α) →ₐ[K] L :=
      (projSecToLocAway K X).comp (eX.symm.toAlgHom.comp (secRes (sP3 K) hle))
    have hcoe : (deRhamMap (projSecToLocAway K X) 3 (deRhamMap eX.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) hle 3 (Γ3_entry α)))).1 =
        (deRhamMap φ 1 (deRhamSecRes (sP3 K) (hW8_le_pair α 0 1) 1 (Γ1 (c (α 0)) (c (α 1))))).1 *
        (deRhamMap φ 1 (deRhamSecRes (sP3 K) (hW8_le_pair α 1 2) 1 (Γ1 (c (α 1)) (c (α 2))))).1 *
        (deRhamMap φ 1 (deRhamSecRes (sP3 K) (hW8_le_pair α 2 3) 1 (Γ1 (c (α 2)) (c (α 3))))).1 := by
      dsimp only [Γ3_entry, jacΓ3Entry, Γ1, φ, deRhamSecRes]
      simp only [deRhamMap_coe, map_mul, deRhamAlgMap_comp, AlgHom.comp_apply]
      rfl
    have hpair : ∀ (i j : Fin 4) (qij : MvPolynomial (Fin 4) K) (dqij : ℕ)
        (hqij_m : qij ∈ P3Grad K dqij) (hqij : X = g8 (c (α i)) * g8 (c (α j)) * qij)
        (hdij : dX = (e8 (c (α i)) + e8 (c (α j))) + dqij),
        (deRhamMap φ 1 (deRhamSecRes (sP3 K) (hW8_le_pair α i j) 1 (Γ1 (c (α i)) (c (α j))))).1 =
          ExteriorAlgebra.ι L (w j) - ExteriorAlgebra.ι L (w i) := by
      intro i j qij dqij hqij_m hqij hdij
      have hcomp : deRhamMap φ 1 (deRhamSecRes (sP3 K) (hW8_le_pair α i j) 1 (Γ1 (c (α i)) (c (α j)))) =
          deRhamMap (projSecToLocAway K X) 1 (deRhamMap eX.symm.toAlgHom 1
            (deRhamSecRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) (g8 (c (α i)) * g8 (c (α j))) X ⟨qij, hqij⟩) 1
              (Γ1 (c (α i)) (c (α j))))) := by
        have ha := LinearMap.congr_fun (deRhamMap_comp (projSecToLocAway K X)
          (eX.symm.toAlgHom.comp (secRes (sP3 K) hle)) 1)
          (deRhamSecRes (sP3 K) (hW8_le_pair α i j) 1 (Γ1 (c (α i)) (c (α j))))
        have hb := LinearMap.congr_fun (deRhamMap_comp eX.symm.toAlgHom (secRes (sP3 K) hle) 1)
          (deRhamSecRes (sP3 K) (hW8_le_pair α i j) 1 (Γ1 (c (α i)) (c (α j))))
        have hc := deRhamSecRes_comp_apply (sP3 K) hle (hW8_le_pair α i j) 1 (Γ1 (c (α i)) (c (α j)))
        exact ha.trans (congrArg (deRhamMap (projSecToLocAway K X) 1)
          (hb.trans (congrArg (deRhamMap eX.symm.toAlgHom 1) hc)))
      rw [hcomp, jacΓ1_loc f d hd hf (c (α i)) (c (α j)) X dX hdX hX qij dqij hqij_m hqij hdij, map_sub]
      have hri : invOf (g8 (c (α j)) * qij) = invOf (r4 i) :=
        hinv_uniq (g8 (c (α i))) _ _ (by rw [hqij]; ring) (hr4 i)
      have hrj : invOf (g8 (c (α i)) * qij) = invOf (r4 j) :=
        hinv_uniq (g8 (c (α j))) _ _ (by rw [hqij]; ring) (hr4 j)
      change ExteriorAlgebra.ι L (((jacK8 d (c (α j)) : K) • invOf (g8 (c (α i)) * qij)) •
          KaehlerDifferential.D K L (toL (g8 (c (α j))))) -
        ExteriorAlgebra.ι L (((jacK8 d (c (α i)) : K) • invOf (g8 (c (α j)) * qij)) •
          KaehlerDifferential.D K L (toL (g8 (c (α i))))) = _
      rw [hri, hrj]
    rw [hcoe, hpair 0 1 q01 dq01 hq01_m hq01 hd01, hpair 1 2 q12 dq12 hq12_m hq12 hd12,
        hpair 2 3 q23 dq23 hq23_m hq23 hd23, triple_diff_wedge]

private lemma jacΓ3_d_eq_zero (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    (cechDeRhamComplex (sP3 K) (jacW8 f d hd hf)).d 6 (jacΓ3 f d hd hf) = 0 := by
    let g8 := jacG8 f; let e8 := jacE8 d; let k8 := jacK8 d
    let W8 := jacW8 f d hd hf; let Γ3_entry := jacΓ3Entry f d hd hf
    let c := Fin.cast (jacW8_m f d hd hf)
    let Γ3 : (cechDeRhamBicomplex (sP3 K) W8).totObj 6 := jacΓ3 f d hd hf
    have he8_pos := jacE8_pos d hd; have hg8 := jacG8_mem f d hf
    have hΓ3_entry_loc := jacΓ3Entry_loc f d hd hf
    funext p q h α
    have hpq_sum : p + q = 7 := h.down
    change (cechDeRhamBicomplex (sP3 K) W8).totD 6 Γ3 p q h α = 0
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex (sP3 K) W8) 6 q' h Γ3]
        change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes (sP3 K) _ 0 (Γ3 0 q' _ _) = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have h0 : Γ3 0 q' ⟨by omega⟩ (α ∘ k.succAbove) = 0 := by
          dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨h1, _⟩; omega)]
        rw [h0, map_zero, smul_zero]
    | succ p' =>
      cases q with
      | zero =>
        rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (sP3 K) W8) 6 p' h Γ3]
        change deRhamDiff K _ p' (Γ3 p' 0 ⟨by omega⟩ α) = 0
        have h0 : Γ3 p' 0 ⟨by omega⟩ α = 0 := by dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨_, h2⟩; omega)]
        rw [h0, map_zero]
      | succ q' =>
        rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex (sP3 K) W8) 6 p' q' h Γ3]
        by_cases hp4 : p' = 3
        · subst hp4
          have hq3 : q' = 2 := by omega
          subst hq3
          have hopen : W8.inter α = Proj.basicOpen (P3Grad K) (∏ r : Fin 4, g8 (c (α r))) :=
            proj_iInf_basicOpen_eq_prod (fun r => g8 (c (α r)))
          have hdeg_pos : 0 < ∑ r : Fin 4, e8 (c (α r)) := by
            have h0 : 1 ≤ e8 (c (α 0)) := he8_pos (c (α 0))
            have hle : e8 (c (α 0)) ≤ ∑ r : Fin 4, e8 (c (α r)) :=
              Finset.single_le_sum (f := fun r : Fin 4 => e8 (c (α r))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
            omega
          have : Subsingleton (deRhamSec (sP3 K) (W8.inter α) 4) := by
            rw [hopen]
            exact p3BasicOpen_deRham4_subsingleton K hdeg_pos (∏ r : Fin 4, g8 (c (α r)))
              (prod_mem_P3Grad Finset.univ (fun r => g8 (c (α r))) (fun r => e8 (c (α r))) (fun r _ => hg8 (c (α r))))
          exact Subsingleton.elim _ _
        · by_cases hp3 : p' = 2
          · subst hp3
            have hq4 : q' = 3 := by omega
            subst hq4
            have h1 : Γ3 2 4 ⟨by omega⟩ α = 0 := by dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨h1, _⟩; omega)]
            change deRhamDiff K _ 2 (Γ3 2 4 ⟨by omega⟩ α) +
              (-1 : ℤ) ^ 3 • cechDiff (sP3 K) W8.open_ 3 3 (Γ3 3 3 ⟨by omega⟩) α = 0
            rw [h1, map_zero, zero_add]
            suffices hcech0 : cechDiff (sP3 K) W8.open_ 3 3 (Γ3 3 3 ⟨by omega⟩) α = 0 by
              rw [hcech0, smul_zero]
            let G5 : MvPolynomial (Fin 4) K := ∏ r : Fin 5, g8 (c (α r))
            let dG5 : ℕ := ∑ r : Fin 5, e8 (c (α r))
            have hdG5 : 0 < dG5 := by
              have h0 : 1 ≤ e8 (c (α 0)) := he8_pos (c (α 0))
              have hle : e8 (c (α 0)) ≤ dG5 :=
                Finset.single_le_sum (f := fun r : Fin 5 => e8 (c (α r))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
              omega
            have hG5 : G5 ∈ P3Grad K dG5 :=
              prod_mem_P3Grad Finset.univ (fun r : Fin 5 => g8 (c (α r))) (fun r => e8 (c (α r))) (fun r _ => hg8 (c (α r)))
            have hopen5 : W8.inter α = Proj.basicOpen (P3Grad K) G5 :=
              proj_iInf_basicOpen_eq_prod (fun r : Fin 5 => g8 (c (α r)))
            let e5 := p3BasicEquiv K hG5 hdG5
            apply deRhamSecRes_of_eq_injective (sP3 K) hopen5.symm 3
            apply deRhamMap_algEquiv_injective e5.symm 3
            apply deRhamMap_projSecToLocAway_injective K hdG5 G5 hG5 3
            simp only [map_zero]
            apply Subtype.ext
            have hΓ3_33 : ∀ β, Γ3 3 3 ⟨rfl⟩ β = Γ3_entry β := fun β => by dsimp only [Γ3, jacΓ3]; rw [dif_pos ⟨rfl, rfl⟩]
            change (deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
              (deRhamSecRes (sP3 K) (le_of_eq hopen5.symm) 3
                (∑ m : Fin 5, (-1 : ℤ) ^ m.1 •
                  deRhamSecRes (sP3 K) (opensInter_le_face W8.open_ α m) 3 (Γ3 3 3 ⟨rfl⟩ (α ∘ m.succAbove)))))).1 = 0
            simp_rw [hΓ3_33]
            simp only [map_sum, map_zsmul, Submodule.coe_sum, deRhamSecRes_comp_apply]
            let L := Localization.Away G5
            let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
            let invOf : MvPolynomial (Fin 4) K → L := fun r =>
              Localization.mk r (⟨G5, Submonoid.mem_powers G5⟩ : Submonoid.powers G5)
            let w5 : Fin 5 → KaehlerDifferential K L := fun r =>
              ((k8 (c (α r)) : K) • invOf (∏ t ∈ Finset.univ.erase r, g8 (c (α t)))) •
                KaehlerDifferential.D K L (toL (g8 (c (α r))))
            have hfac : ∀ m : Fin 5,
                (deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
                  (deRhamSecRes (sP3 K) ((le_of_eq hopen5.symm).trans (opensInter_le_face W8.open_ α m)) 3
                    (Γ3_entry (α ∘ m.succAbove))))).1 =
                  ExteriorAlgebra.ι L (w5 (m.succAbove 1)) * ExteriorAlgebra.ι L (w5 (m.succAbove 2)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) -
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 2)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) +
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 1)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) -
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 1)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 2)) := fun m => by
              have hpair_prod : ∀ (r s : Fin 5), r ≠ s →
                  G5 = g8 (c (α r)) * g8 (c (α s)) * ∏ t ∈ (Finset.univ.erase r).erase s, g8 (c (α t)) := fun r s hrs => by
                dsimp only [G5]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
                    ← Finset.mul_prod_erase (Finset.univ.erase r) _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
                    mul_assoc]
              have hpair_deg : ∀ (r s : Fin 5), r ≠ s →
                  dG5 = (e8 (c (α r)) + e8 (c (α s))) + ∑ t ∈ (Finset.univ.erase r).erase s, e8 (c (α t)) := fun r s hrs => by
                dsimp only [dG5]
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
                    ← Finset.add_sum_erase (Finset.univ.erase r) _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
                    add_assoc]
              exact hΓ3_entry_loc (α ∘ m.succAbove) G5 dG5 hdG5 hG5
                (fun j => ∏ t ∈ Finset.univ.erase (m.succAbove j), g8 (c (α t)))
                (fun j => (Finset.mul_prod_erase Finset.univ (fun r => g8 (c (α r))) (Finset.mem_univ (m.succAbove j))).symm)
                (∏ t ∈ (Finset.univ.erase (m.succAbove 0)).erase (m.succAbove 1), g8 (c (α t)))
                (∏ t ∈ (Finset.univ.erase (m.succAbove 1)).erase (m.succAbove 2), g8 (c (α t)))
                (∏ t ∈ (Finset.univ.erase (m.succAbove 2)).erase (m.succAbove 3), g8 (c (α t)))
                (∑ t ∈ (Finset.univ.erase (m.succAbove 0)).erase (m.succAbove 1), e8 (c (α t)))
                (∑ t ∈ (Finset.univ.erase (m.succAbove 1)).erase (m.succAbove 2), e8 (c (α t)))
                (∑ t ∈ (Finset.univ.erase (m.succAbove 2)).erase (m.succAbove 3), e8 (c (α t)))
                (prod_mem_P3Grad _ _ _ fun t _ => hg8 (c (α t)))
                (prod_mem_P3Grad _ _ _ fun t _ => hg8 (c (α t)))
                (prod_mem_P3Grad _ _ _ fun t _ => hg8 (c (α t)))
                (hpair_prod _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                (hpair_prod _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                (hpair_prod _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                (hpair_deg _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                (hpair_deg _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                (hpair_deg _ _ (fun h => by have := Fin.succAbove_right_injective h; omega))
                ((le_of_eq hopen5.symm).trans (opensInter_le_face W8.open_ α m))
            have hterm : ∀ m : Fin 5,
                (((-1 : ℤ) ^ m.1 • deRhamMap (projSecToLocAway K G5) 3 (deRhamMap e5.symm.toAlgHom 3
                  (deRhamSecRes (sP3 K) ((le_of_eq hopen5.symm).trans (opensInter_le_face W8.open_ α m)) 3
                    (Γ3_entry (α ∘ m.succAbove))))).1) =
                (-1 : ℤ) ^ m.1 •
                  (ExteriorAlgebra.ι L (w5 (m.succAbove 1)) * ExteriorAlgebra.ι L (w5 (m.succAbove 2)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) -
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 2)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) +
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 1)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 3)) -
                  ExteriorAlgebra.ι L (w5 (m.succAbove 0)) * ExteriorAlgebra.ι L (w5 (m.succAbove 1)) *
                    ExteriorAlgebra.ι L (w5 (m.succAbove 2))) := fun m => by
              rw [← hfac m]; exact map_zsmul (Submodule.subtype (⋀[L]^3 (KaehlerDifferential K L))) _ _
            simp_rw [hterm]
            rw [Fin.sum_univ_five]
            simp only [Fin.isValue, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
              neg_smul, one_zsmul, Fin.val_two, even_two, Even.neg_pow, one_pow,
              show (3 : Fin 5).1 = 3 by rfl, show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num,
              show (4 : Fin 5).1 = 4 by rfl, show (-1 : ℤ) ^ (4 : ℕ) = 1 by norm_num,
              show (0 : Fin 5).succAbove 0 = 1 by rfl, show (0 : Fin 5).succAbove 1 = 2 by rfl,
              show (0 : Fin 5).succAbove 2 = 3 by rfl, show (0 : Fin 5).succAbove 3 = 4 by rfl,
              show (1 : Fin 5).succAbove 0 = 0 by rfl, show (1 : Fin 5).succAbove 1 = 2 by rfl,
              show (1 : Fin 5).succAbove 2 = 3 by rfl, show (1 : Fin 5).succAbove 3 = 4 by rfl,
              show (2 : Fin 5).succAbove 0 = 0 by rfl, show (2 : Fin 5).succAbove 1 = 1 by rfl,
              show (2 : Fin 5).succAbove 2 = 3 by rfl, show (2 : Fin 5).succAbove 3 = 4 by rfl,
              show (3 : Fin 5).succAbove 0 = 0 by rfl, show (3 : Fin 5).succAbove 1 = 1 by rfl,
              show (3 : Fin 5).succAbove 2 = 2 by rfl, show (3 : Fin 5).succAbove 3 = 4 by rfl,
              show (4 : Fin 5).succAbove 0 = 0 by rfl, show (4 : Fin 5).succAbove 1 = 1 by rfl,
              show (4 : Fin 5).succAbove 2 = 2 by rfl, show (4 : Fin 5).succAbove 3 = 3 by rfl]
            abel
          · have h1 : Γ3 p' (q' + 1) ⟨by omega⟩ α = 0 := by
              dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨hp', _⟩; exact hp4 hp')]
            have h2 : ∀ k : Fin (q' + 2), Γ3 (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove) = 0 := fun k => by
              dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨hp', _⟩; omega)]
            change deRhamDiff K _ p' (Γ3 p' (q' + 1) ⟨by omega⟩ α) +
              (-1 : ℤ) ^ (p' + 1) • ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                deRhamSecRes (sP3 K) _ (p' + 1) (Γ3 (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove)) = 0
            rw [h1, map_zero, zero_add]
            have hsum0 : ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                deRhamSecRes (sP3 K) (opensInter_le_face W8.open_ α k) (p' + 1)
                  (Γ3 (p' + 1) q' ⟨by omega⟩ (α ∘ k.succAbove)) = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [h2 k, map_zero, smul_zero]
            rw [hsum0, smul_zero]

private def jacIotaU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    Fin (p3StdCover K).m → Fin (jacW8 f d hd hf).m := fun i =>
  ⟨i.1, by have h1 : (p3StdCover K).m = 4 := rfl; have h2 := jacW8_m f d hd hf; have := i.2; omega⟩

private lemma jacIotaU_le (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (i : Fin (p3StdCover K).m) :
    (p3StdCover K).open_ i ≤ (jacW8 f d hd hf).open_ (jacIotaU f d hd hf i) := by
  have hi : i.1 < 4 := by have h1 : (p3StdCover K).m = 4 := rfl; have := i.2; omega
  change Proj.basicOpen (P3Grad K) (MvPolynomial.X ⟨i.1, hi⟩) ≤
    Proj.basicOpen (P3Grad K) (jacG8 f ⟨i.1, by omega⟩)
  dsimp only [jacG8]; rw [dif_pos hi]

private def jacIotaV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f)) :
    Fin (p3BasicCover f d hd hf N hpow).m → Fin (jacW8 f d hd hf).m := fun j =>
  ⟨j.1 + 4, by have h1 : (p3BasicCover f d hd hf N hpow).m = 4 := rfl; have h2 := jacW8_m f d hd hf; have := j.2; omega⟩

private lemma jacIotaV_le (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (j : Fin (p3BasicCover f d hd hf N hpow).m) :
    (p3BasicCover f d hd hf N hpow).open_ j ≤ (jacW8 f d hd hf).open_ (jacIotaV f d hd hf N hpow j) := by
  have hj : j.1 < 4 := by have h1 : (p3BasicCover f d hd hf N hpow).m = 4 := rfl; have := j.2; omega
  change Proj.basicOpen (P3Grad K) (f ⟨j.1, hj⟩) ≤
    Proj.basicOpen (P3Grad K) (jacG8 f ⟨j.1 + 4, by omega⟩)
  dsimp only [jacG8]; rw [dif_neg (by omega)]
  exact le_of_eq (congrArg (fun k => Proj.basicOpen (P3Grad K) (f k)) (by ext; simp))

private lemma jacG8_iotaU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (r : Fin 4) :
    jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))) = MvPolynomial.X r := by
  have hval : (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))).1 = r.1 := rfl
  dsimp only [jacG8]
  exact (dif_pos (by rw [hval]; exact r.2)).trans (congrArg MvPolynomial.X (Fin.ext hval))

private lemma jacE8_iotaU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (r : Fin 4) :
    jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))) = 1 := by
  have hval : (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))).1 = r.1 := rfl
  dsimp only [jacE8]; exact dif_pos (by rw [hval]; exact r.2)

private lemma jacK8_iotaU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (r : Fin 4) :
    jacK8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))) = jacM d := by
  have hval : (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))).1 = r.1 := rfl
  dsimp only [jacK8, jacE8]; rw [dif_pos (by rw [hval]; exact r.2), Nat.div_one]

private lemma jacG8_iotaV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (j : Fin (p3BasicCover f d hd hf N hpow).m) :
    jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow j)) =
      f (Fin.cast (p3BasicCover_m f d hd hf N hpow) j) := by
  have hval : (jacIotaV f d hd hf N hpow j).1 = j.1 + 4 := rfl
  dsimp only [jacG8]
  exact (dif_neg (by simp only [Fin.val_cast, hval]; omega)).trans (congrArg f (Fin.ext (by simp [hval])))

private lemma jacE8_iotaV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (j : Fin (p3BasicCover f d hd hf N hpow).m) :
    jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow j)) =
      d (Fin.cast (p3BasicCover_m f d hd hf N hpow) j) := by
  have hval : (jacIotaV f d hd hf N hpow j).1 = j.1 + 4 := rfl
  dsimp only [jacE8]
  exact (dif_neg (by simp only [Fin.val_cast, hval]; omega)).trans (congrArg d (Fin.ext (by simp [hval])))

private lemma laurent3T_pow (r : Fin 3) (m : ℕ) :
    laurent3T K r ^ m = AddMonoidAlgebra.single (Pi.single r (m : ℤ)) 1 := by
  induction m with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; simp [Pi.single_apply]; split_ifs <;> omega

private lemma laurent3TInv_pow (r : Fin 3) (m : ℕ) :
    laurent3TInv K r ^ m = AddMonoidAlgebra.single (Pi.single r (-(m : ℤ))) 1 := by
  induction m with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; simp [Pi.single_apply]; split_ifs <;> omega

private lemma laurent3TInv_mul_T (r : Fin 3) :
    laurent3TInv K r * laurent3T K r = 1 := by
  rw [laurent3TInv, laurent3T, AddMonoidAlgebra.single_mul_single, mul_one, neg_add_cancel,
      ← AddMonoidAlgebra.one_def]

private abbrev jacResUPsi (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    Sec (sP3 K) ((jacW8 f d hd hf).inter (jacIotaU f d hd hf ∘ p3Id4 K)) →ₐ[K] Laurent3 K :=
  (p3Open0123EquivLaurent3 K).toAlgHom.comp (secRes (sP3 K)
    (opensInter_le_of_refinement (jacW8 f d hd hf).open_ (p3StdCover K).open_
      (jacIotaU f d hd hf) (jacIotaU_le f d hd hf) (p3Id4 K)))

private lemma jacΓ3_resU_hX_map (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (r s : Fin 4) (q : MvPolynomial (Fin 4) K) (hq_m : q ∈ P3Grad K 2)
    (hq : MvPolynomial.X 0 * x123Poly K =
      jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))) *
      jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K s))) * q)
    (n : ℕ) (p : MvPolynomial (Fin 4) K)
    (hp : p ∈ P3Grad K (n • (jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))) +
      jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K s)))))) :
    jacResUPsi f d hd hf
      (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) r s)
        (p3BasicEquiv K
          (SetLike.mul_mem_graded
            (jacG8_mem f d hf (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))))
            (jacG8_mem f d hf (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K s)))))
          (by have := jacE8_pos d hd (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))); omega)
          (ProjSecAway.mk (p3ZeroEquiv K)
            (SetLike.mul_mem_graded
              (jacG8_mem f d hf (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))))
              (jacG8_mem f d hf (Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K s)))))
            n p hp))) =
      polyToLaurent3 K (dehomogPoly K 0 (p * q ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := by
  let U := p3StdCover K; let W8 := jacW8 f d hd hf
  let ιU := jacIotaU f d hd hf; have hιU := jacIotaU_le f d hd hf
  let αU : Fin 4 → Fin 8 := fun k => Fin.cast (jacW8_m f d hd hf) (ιU (p3Id4 K k))
  let g8 := jacG8 f
  have he8_pos := jacE8_pos d hd; have hg8 := jacG8_mem f d hf
  have he_r : jacE8 d (αU r) = 1 := jacE8_iotaU f d hd hf r
  have he_s : jacE8 d (αU s) = 1 := jacE8_iotaU f d hd hf s
  have hres := p3BasicEquiv_res K (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s)))
    (by rw [he_r, he_s]; omega) hq_m hq (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hq⟩)
    (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s))) n p hp)
  have hdeg4 : jacE8 d (αU r) + jacE8 d (αU s) + 2 = 4 := by omega
  have hsec : secRes (sP3 K) (opensInter_le_of_refinement W8.open_ U.open_ ιU hιU (p3Id4 K))
      (secRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) r s)
        (p3BasicEquiv K (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s)))
          (by have := he8_pos (αU r); omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s))) n p hp))) =
      secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
        (p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (p * q ^ n) (by
            have h1 := SetLike.mul_mem_graded hp (SetLike.pow_mem_graded n hq_m)
            rwa [show n • (jacE8 d (αU r) + jacE8 d (αU s)) + n • 2 = n • 4 by
              rw [he_r, he_s]; simp only [smul_eq_mul]; omega] at h1))) := by
    let yP : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (g8 (αU r) * g8 (αU s))) :=
      p3BasicEquiv K (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s))) (by rw [he_r, he_s]; omega)
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (hg8 (αU r)) (hg8 (αU s))) n p hp)
    have hcomp1 : (secRes (sP3 K) (opensInter_le_of_refinement W8.open_ U.open_ ιU hιU (p3Id4 K))).comp
          (secRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) r s)) =
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))).comp
          (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hq⟩)) := by
      rw [secRes_comp, secRes_comp]
    refine (congrArg (fun φ => φ yP) hcomp1).trans (congrArg (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K)))
      (hres.trans ?_))
    have hcongr : ∀ {d₁ d₂ : ℕ} (hd12 : d₁ = d₂) (h1 : MvPolynomial.X 0 * x123Poly K ∈ P3Grad K d₁)
        (h2 : MvPolynomial.X 0 * x123Poly K ∈ P3Grad K d₂) (hp1 : 0 < d₁) (hp2 : 0 < d₂)
        (z1 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K))
        (z2 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X 0 * x123Poly K)),
        z1 = z2 → p3BasicEquiv K h1 hp1 z1 = p3BasicEquiv K h2 hp2 z2 := by
      intro d₁ d₂ hd12; subst hd12; intro _ _ _ _ z1 z2 hz; rw [hz]
    refine hcongr hdeg4 _ _ _ _ _ _ ?_
    apply HomogeneousLocalization.val_injective
    change (projAwayMapAlg (p3ZeroEquiv K) hq_m hq (HomogeneousLocalization.Away.mk (P3Grad K) _ n p hp)).val = _
    dsimp only [ProjSecAway.mk]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  change p3Open0123EquivLaurent3 K (secRes (sP3 K) _ _) = _
  rw [hsec, p3Open0123EquivLaurent3_apply_basic_mk]

private lemma jacΓ3_resU_Γ01 (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    let αU : Fin 4 → Fin 8 := fun r => Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K r))
    (deRhamMap (jacResUPsi f d hd hf) 1
      (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1) 1
        (jacΓ1 f d hd hf (αU 0) (αU 1)))).1 =
      ExteriorAlgebra.ι (Laurent3 K) (((jacM d : K) • laurent3TInv K 0) • laurent3Basis K 0) := by
  intro αU
  let M := jacM d; have hM_pos := jacM_pos d hd
  let ψ := jacResUPsi f d hd hf
  have hX_g8 : ∀ r : Fin 4, jacG8 f (αU r) = MvPolynomial.X r := jacG8_iotaU f d hd hf
  have hk_U : ∀ r : Fin 4, jacK8 d (αU r) = M := jacK8_iotaU f d hd hf
  have hL_X : ∀ (r : Fin 3), polyToLaurent3 K (dehomogPoly K 0 (MvPolynomial.X ((0 : Fin 4).succAbove r))) =
      laurent3T K r := fun r => by rw [dehomogPoly_X_succAbove, polyToLaurent3_X]
  have hq01 : MvPolynomial.X 0 * x123Poly K = jacG8 f (αU 0) * jacG8 f (αU 1) * (MvPolynomial.X 2 * MvPolynomial.X 3) := by
    rw [hX_g8 0, hX_g8 1, x123Poly]; ring
  have hh : ψ (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)
      (jacHSec f d hd hf (αU 0) (αU 1))) = laurent3T K 0 ^ M := by
    dsimp only [jacHSec]
    rw [jacΓ3_resU_hX_map f d hd hf 0 1 (MvPolynomial.X 2 * MvPolynomial.X 3)
      (SetLike.mul_mem_graded (mem_P3Grad_X K 2) (mem_P3Grad_X K 3)) hq01]
    simp only [hX_g8, hk_U, map_mul, map_pow, mul_pow,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      hL_X, laurent3T_pow, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> simp [Pi.single_apply] <;> omega
  have hhInv : ψ (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)
      (jacHSecInv f d hd hf (αU 0) (αU 1))) = laurent3TInv K 0 ^ M := by
    dsimp only [jacHSecInv]
    rw [jacΓ3_resU_hX_map f d hd hf 0 1 (MvPolynomial.X 2 * MvPolynomial.X 3)
      (SetLike.mul_mem_graded (mem_P3Grad_X K 2) (mem_P3Grad_X K 3)) hq01]
    simp only [hX_g8, hk_U, map_mul, map_pow, mul_pow, dehomogPoly_X_self, one_pow, one_mul,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      hL_X, laurent3T_pow, laurent3TInv_pow, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> simp [Pi.single_apply] <;> omega
  dsimp only [jacΓ1]
  have hdiff1 : deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)) 1
      (deRhamDiff K (Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f (αU 0) * jacG8 f (αU 1)))) 0
        (jacHSec0 f d hd hf (αU 0) (αU 1))) =
      deRhamDiff K _ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)) 0
        (jacHSec0 f d hd hf (αU 0) (αU 1))) :=
    deRhamMap_diff _ 0 _
  have hdiff2 : deRhamMap ψ 1
      (deRhamDiff K _ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)) 0
        (jacHSec0 f d hd hf (αU 0) (αU 1)))) =
      deRhamDiff K _ 0 (deRhamMap ψ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)) 0
        (jacHSec0 f d hd hf (αU 0) (αU 1)))) :=
    deRhamMap_diff ψ 0 _
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_smul, hdiff1, hdiff2, SetLike.val_smul, deRhamDiff_coe]
  have h0 : (deRhamMap ψ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)) 0
      (jacHSec0 f d hd hf (αU 0) (αU 1)))).1 =
      algebraMap (Laurent3 K) (DeRhamAlg K (Laurent3 K)) (laurent3T K 0 ^ M) := by
    rw [deRhamMap_coe, deRhamMap_coe]
    let A01 := Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f (αU 0) * jacG8 f (αU 1)))
    let f01 : A01 →ₐ[K] Sec (sP3 K) ((jacW8 f d hd hf).inter (jacIotaU f d hd hf ∘ p3Id4 K)) :=
      secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) 0 1)
    change deRhamAlgMap ψ (deRhamAlgMap f01 (algebraMap A01 (DeRhamAlg K A01) (jacHSec f d hd hf (αU 0) (αU 1)))) = _
    rw [deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap]; dsimp only [f01]; rw [hh]
  rw [h0, deRhamTotalDiff_algebraMap, ← map_smul, hhInv, jacD_pow (laurent3T K 0) M,
      smul_comm _ (M : K), smul_smul, smul_assoc, laurent3Basis_apply]
  congr 2
  refine congrArg (· • _) ?_
  have hM_pos' : 0 < M := hM_pos
  calc laurent3TInv K 0 ^ M * laurent3T K 0 ^ (M - 1)
      = laurent3TInv K 0 * (laurent3TInv K 0 ^ (M - 1) * laurent3T K 0 ^ (M - 1)) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hM_pos']
    _ = laurent3TInv K 0 := by
          rw [← mul_pow, laurent3TInv_mul_T 0, one_pow, mul_one]

private lemma jacΓ3_resU_Γstep (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (r : Fin 2) :
    let αU : Fin 4 → Fin 8 := fun k => Fin.cast (jacW8_m f d hd hf) (jacIotaU f d hd hf (p3Id4 K k))
    let a : Fin 4 := (0 : Fin 4).succAbove r.castSucc
    let b : Fin 4 := (0 : Fin 4).succAbove r.succ
    (deRhamMap (jacResUPsi f d hd hf) 1
      (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b) 1
        (jacΓ1 f d hd hf (αU a) (αU b)))).1 =
      ExteriorAlgebra.ι (Laurent3 K)
        (((jacM d : K) • laurent3TInv K r.succ) • laurent3Basis K r.succ -
         ((jacM d : K) • laurent3TInv K r.castSucc) • laurent3Basis K r.castSucc) := by
  intro αU a b
  let M := jacM d; have hM_pos := jacM_pos d hd
  let ψ := jacResUPsi f d hd hf
  have hX_g8 : ∀ k : Fin 4, jacG8 f (αU k) = MvPolynomial.X k := jacG8_iotaU f d hd hf
  have hk_U : ∀ k : Fin 4, jacK8 d (αU k) = M := jacK8_iotaU f d hd hf
  have hL_X : ∀ (j : Fin 3), polyToLaurent3 K (dehomogPoly K 0 (MvPolynomial.X ((0 : Fin 4).succAbove j))) =
      laurent3T K j := fun j => by rw [dehomogPoly_X_succAbove, polyToLaurent3_X]
  let qvar : Fin 4 := if r = 0 then 3 else 1
  have hr0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hr1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hqab : MvPolynomial.X 0 * x123Poly K = jacG8 f (αU a) * jacG8 f (αU b) * (MvPolynomial.X 0 * MvPolynomial.X qvar) := by
    rw [hX_g8 a, hX_g8 b]
    fin_cases r
    · change MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 1 * MvPolynomial.X 2 * (MvPolynomial.X 0 * MvPolynomial.X 3)
      rw [x123Poly]; ring
    · change MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 2 * MvPolynomial.X 3 * (MvPolynomial.X 0 * MvPolynomial.X 1)
      rw [x123Poly]; ring
  have hh : ψ (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)
      (jacHSec f d hd hf (αU a) (αU b))) =
      laurent3T K r.succ ^ M * laurent3TInv K r.castSucc ^ M := by
    dsimp only [jacHSec]
    rw [jacΓ3_resU_hX_map f d hd hf a b (MvPolynomial.X 0 * MvPolynomial.X qvar)
      (SetLike.mul_mem_graded (mem_P3Grad_X K 0) (mem_P3Grad_X K qvar)) hqab,
      hX_g8 b, hk_U b, hk_U a]
    fin_cases r <;> (
      simp only [a, b, qvar, hr0, hr1, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
        show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
        show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
        map_mul, map_pow, dehomogPoly_X_self, one_pow, one_mul,
        hL_X, laurent3T_pow, laurent3TInv_pow, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; funext j; fin_cases j <;> simp [Pi.single_apply] <;> omega)
  have hhInv : ψ (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)
      (jacHSecInv f d hd hf (αU a) (αU b))) =
      laurent3T K r.castSucc ^ M * laurent3TInv K r.succ ^ M := by
    dsimp only [jacHSecInv]
    rw [jacΓ3_resU_hX_map f d hd hf a b (MvPolynomial.X 0 * MvPolynomial.X qvar)
      (SetLike.mul_mem_graded (mem_P3Grad_X K 0) (mem_P3Grad_X K qvar)) hqab,
      hX_g8 a, hk_U a, hk_U b]
    fin_cases r <;> (
      simp only [a, b, qvar, hr0, hr1, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
        show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
        show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
        map_mul, map_pow, dehomogPoly_X_self, one_pow, one_mul,
        hL_X, laurent3T_pow, laurent3TInv_pow, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; funext j; fin_cases j <;> simp [Pi.single_apply] <;> omega)
  dsimp only [jacΓ1]
  have hdiff1 : deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)) 1
      (deRhamDiff K (Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f (αU a) * jacG8 f (αU b)))) 0
        (jacHSec0 f d hd hf (αU a) (αU b))) =
      deRhamDiff K _ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)) 0
        (jacHSec0 f d hd hf (αU a) (αU b))) :=
    deRhamMap_diff _ 0 _
  have hdiff2 : deRhamMap ψ 1
      (deRhamDiff K _ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)) 0
        (jacHSec0 f d hd hf (αU a) (αU b)))) =
      deRhamDiff K _ 0 (deRhamMap ψ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)) 0
        (jacHSec0 f d hd hf (αU a) (αU b)))) :=
    deRhamMap_diff ψ 0 _
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_smul, hdiff1, hdiff2, SetLike.val_smul, deRhamDiff_coe]
  have h0 : (deRhamMap ψ 0 (deRhamMap (secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)) 0
      (jacHSec0 f d hd hf (αU a) (αU b)))).1 =
      algebraMap (Laurent3 K) (DeRhamAlg K (Laurent3 K))
        (laurent3T K r.succ ^ M * laurent3TInv K r.castSucc ^ M) := by
    rw [deRhamMap_coe, deRhamMap_coe]
    let Aab := Sec (sP3 K) (Proj.basicOpen (P3Grad K) (jacG8 f (αU a) * jacG8 f (αU b)))
    let fab : Aab →ₐ[K] Sec (sP3 K) ((jacW8 f d hd hf).inter (jacIotaU f d hd hf ∘ p3Id4 K)) :=
      secRes (sP3 K) (jacW8_le_pair f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K) a b)
    change deRhamAlgMap ψ (deRhamAlgMap fab (algebraMap Aab (DeRhamAlg K Aab) (jacHSec f d hd hf (αU a) (αU b)))) = _
    rw [deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap]; dsimp only [fab]; rw [hh]
  rw [h0, deRhamTotalDiff_algebraMap, ← map_smul, hhInv, laurent3Basis_apply, laurent3Basis_apply]
  congr 1
  exact jacD_log_diff (laurent3T K r.castSucc) (laurent3T K r.succ)
    (laurent3TInv K r.castSucc) (laurent3TInv K r.succ) M M hM_pos hM_pos
    (laurent3TInv_mul_T r.castSucc) (laurent3TInv_mul_T r.succ)

private lemma jacΓ3_resU_wedge_eq {L : Type u} [CommRing L] [Algebra K L]
    (c : K) (t0 t1 t2 : L) (e0 e1 e2 : KaehlerDifferential K L) :
    ExteriorAlgebra.ι L ((c • t0) • e0) *
      ExteriorAlgebra.ι L ((c • t1) • e1 - (c • t0) • e0) *
      ExteriorAlgebra.ι L ((c • t2) • e2 - (c • t1) • e1) =
    (c ^ 3 • (t0 * t1 * t2)) • (ExteriorAlgebra.ι L e0 * ExteriorAlgebra.ι L e1 * ExteriorAlgebra.ι L e2) := by
  simp only [map_sub, map_smul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    ExteriorAlgebra.ι_sq_zero, sub_zero, smul_zero]
  have hkill : ExteriorAlgebra.ι L e0 * ExteriorAlgebra.ι L e1 * ExteriorAlgebra.ι L e1 = 0 := by
    rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
  rw [hkill, smul_zero, sub_zero]
  congr 1
  simp only [Algebra.smul_def, map_mul, map_pow]
  ring

private lemma laurent3Residue_eq_of_coe {ω : deRhamModule K (Laurent3 K) 3} {g : Laurent3 K}
    (h : ω.1 = g • (vol3 (laurent3Basis K)).1) :
    laurent3Residue K ω = g.coeff (fun _ => -1) := by
  have hω : ω = g • vol3 (laurent3Basis K) := Subtype.ext (by rw [h, SetLike.val_smul])
  rw [hω, laurent3Residue_smul_vol3]

private lemma deRhamMap_secRes_coe {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (hle : U ≤ V) {L : Type u} [CommRing L] [Algebra K L]
    (φ : Sec sX U →ₐ[K] L) (p : ℕ) (ω : deRhamSec sX V p) :
    (deRhamMap φ p (deRhamSecRes sX hle p ω)).1 =
      (deRhamMap (φ.comp (secRes sX hle)) p ω).1 := by
  rw [deRhamMap_coe, deRhamSecRes, deRhamMap_coe, deRhamMap_coe, deRhamAlgMap_comp]
  rfl

private lemma resP3_refinementMap_jac {W : FinAffineCover (P3 K)}
    (ιU : Fin (p3StdCover K).m → Fin W.m) (hιU : ∀ i, (p3StdCover K).open_ i ≤ W.open_ (ιU i))
    (c : (cechDeRhamComplex (sP3 K) W).obj 6)
    (hc : (cechDeRhamComplex (sP3 K) W).d 6 c = 0)
    (e : deRhamSec (sP3 K) (W.inter (ιU ∘ p3Id4 K)) 3)
    (he : (c : (cechDeRhamBicomplex (sP3 K) W).totObj 6) 3 3 ⟨rfl⟩ (ιU ∘ p3Id4 K) = e)
    (g : Laurent3 K)
    (hcoe : (deRhamMap ((p3Open0123EquivLaurent3 K).toAlgHom.comp
      (secRes (sP3 K) (opensInter_le_of_refinement W.open_ (p3StdCover K).open_ ιU hιU (p3Id4 K)))) 3 e).1 =
      g • (vol3 (laurent3Basis K)).1) :
    resP3 K (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
      ((refinementMap (sP3 K) W (p3StdCover K) ιU hιU).mapH 6
        ((cechDeRhamComplex (sP3 K) W).mkH 6 c hc))) = g.coeff (fun _ => -1) := by
  rw [KChainMap.mapH_mkH, resP3_mkH]
  let c' : (cechDeRhamBicomplex (sP3 K) W).totObj 6 := c
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
    (((refinementMap (sP3 K) W (p3StdCover K) ιU hιU).f (Int.ofNat 6)) c' 3 3 ⟨rfl⟩ (p3Id4 K))) = _
  rw [refinementMap_apply (sP3 K) W (p3StdCover K) ιU hιU 6 3 3 ⟨rfl⟩ c' (p3Id4 K)]
  refine laurent3Residue_eq_of_coe ?_
  have he' : c' 3 3 ⟨rfl⟩ (ιU ∘ p3Id4 K) = e := he
  rw [he']
  exact (deRhamMap_secRes_coe (sP3 K)
    (opensInter_le_of_refinement W.open_ (p3StdCover K).open_ ιU hιU (p3Id4 K))
    (p3Open0123EquivLaurent3 K).toAlgHom 3 e).trans hcoe

private lemma jacΓ3_resU_form_coe (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    (deRhamMap (jacResUPsi f d hd hf) 3
        (jacΓ3Entry f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K))).1 =
      ((jacM d : K) ^ 3 • (laurent3TInv K 0 * laurent3TInv K 1 * laurent3TInv K 2)) •
        (vol3 (laurent3Basis K)).1 := by
  let ιU := jacIotaU f d hd hf
  let αU : Fin 4 → Fin 8 := fun r => Fin.cast (jacW8_m f d hd hf) (ιU (p3Id4 K r))
  let ψ := jacResUPsi f d hd hf
  have hprod : (deRhamMap ψ 3 (jacΓ3Entry f d hd hf (ιU ∘ p3Id4 K))).1 =
      (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 0 1) 1 (jacΓ1 f d hd hf (αU 0) (αU 1)))).1 *
      (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 1 2) 1 (jacΓ1 f d hd hf (αU 1) (αU 2)))).1 *
      (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 2 3) 1 (jacΓ1 f d hd hf (αU 2) (αU 3)))).1 := by
    rw [deRhamMap_coe, deRhamMap_coe, deRhamMap_coe, deRhamMap_coe]
    dsimp only [jacΓ3Entry]; rw [map_mul, map_mul]; rfl
  have h01 : (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 0 1) 1
        (jacΓ1 f d hd hf (αU 0) (αU 1)))).1 =
      ExteriorAlgebra.ι (Laurent3 K) (((jacM d : K) • laurent3TInv K 0) • laurent3Basis K 0) :=
    jacΓ3_resU_Γ01 f d hd hf
  have h12 : (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 1 2) 1
        (jacΓ1 f d hd hf (αU 1) (αU 2)))).1 =
      ExteriorAlgebra.ι (Laurent3 K)
        (((jacM d : K) • laurent3TInv K 1) • laurent3Basis K 1 -
         ((jacM d : K) • laurent3TInv K 0) • laurent3Basis K 0) :=
    jacΓ3_resU_Γstep f d hd hf 0
  have h23 : (deRhamMap ψ 1 (deRhamSecRes (sP3 K) (jacW8_le_pair f d hd hf (ιU ∘ p3Id4 K) 2 3) 1
        (jacΓ1 f d hd hf (αU 2) (αU 3)))).1 =
      ExteriorAlgebra.ι (Laurent3 K)
        (((jacM d : K) • laurent3TInv K 2) • laurent3Basis K 2 -
         ((jacM d : K) • laurent3TInv K 1) • laurent3Basis K 1) :=
    jacΓ3_resU_Γstep f d hd hf 1
  dsimp only [vol3]
  exact hprod.trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) h01 h12) h23).trans
    (jacΓ3_resU_wedge_eq (jacM d : K) (laurent3TInv K 0) (laurent3TInv K 1) (laurent3TInv K 2)
      (laurent3Basis K 0) (laurent3Basis K 1) (laurent3Basis K 2)))

private lemma jacΓ3_resU (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) :
    resP3 K (H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
        ((refinementMap (sP3 K) (jacW8 f d hd hf) (p3StdCover K) (jacIotaU f d hd hf) (jacIotaU_le f d hd hf)).mapH 6
          ((cechDeRhamComplex (sP3 K) (jacW8 f d hd hf)).mkH 6 (jacΓ3 f d hd hf) (jacΓ3_d_eq_zero f d hd hf)))) =
      (jacM d : K) ^ 3 := by
  rw [resP3_refinementMap_jac (jacIotaU f d hd hf) (jacIotaU_le f d hd hf)
    (jacΓ3 f d hd hf) (jacΓ3_d_eq_zero f d hd hf)
    (jacΓ3Entry f d hd hf (jacIotaU f d hd hf ∘ p3Id4 K))
    (by dsimp only [jacΓ3]; exact dif_pos ⟨rfl, rfl⟩)
    ((jacM d : K) ^ 3 • (laurent3TInv K 0 * laurent3TInv K 1 * laurent3TInv K 2))
    (jacΓ3_resU_form_coe f d hd hf)]
  have hprod_inv : laurent3TInv K 0 * laurent3TInv K 1 * laurent3TInv K 2 =
      AddMonoidAlgebra.single (fun _ : Fin 3 => (-1 : ℤ)) 1 := by
    simp only [laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> simp
  rw [hprod_inv]
  simp [AddMonoidAlgebra.coeff_single]

private lemma interiorContraction_const_four {L : Type u} [CommRing L] [Algebra K L]
    (D : KaehlerDifferential K L →ₗ[L] L) (w : Fin 4 → KaehlerDifferential K L)
    (c : K) (hw : ∀ j : Fin 4, D (w j) = algebraMap K L c) :
    interiorContraction D
      (ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) *
        ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3)) =
    c • (ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) +
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2)) := by
  have hsmL : ∀ z : DeRhamAlg K L, algebraMap L (DeRhamAlg K L) (algebraMap K L c) * z = c • z := fun z => by
    rw [← IsScalarTower.algebraMap_apply K L (DeRhamAlg K L), Algebra.smul_def]
  have hsmR : ∀ z : DeRhamAlg K L, z * algebraMap L (DeRhamAlg K L) (algebraMap K L c) = c • z := fun z => by
    rw [← Algebra.commutes, hsmL]
  simp only [interiorContraction_mul, interiorContraction_ι, deRhamParity_ι, hw,
    hsmL, hsmR, mul_smul_comm, smul_mul_assoc, neg_one_smul, mul_neg, neg_mul, neg_neg,
    mul_add, smul_add, smul_neg, smul_sub, mul_assoc]
  abel

private lemma jacΓ3_refV_contr_vol4 (G4 : MvPolynomial (Fin 4) K) :
    let L := Localization.Away G4
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let bL : Module.Basis (Fin 4) L (KaehlerDifferential K L) :=
      ((poly4KaehlerBasis K).baseChange L).map
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
    let eulerFieldLoc : KaehlerDifferential K L →ₗ[L] L := bL.constr L (fun j => toL (MvPolynomial.X j))
    interiorContraction eulerFieldLoc
      (ExteriorAlgebra.ι L (bL 0) * ExteriorAlgebra.ι L (bL 1) *
        ExteriorAlgebra.ι L (bL 2) * ExteriorAlgebra.ι L (bL 3)) =
    deRhamAlgMap toL (eulerFormPoly K).1 := by
  intro L toL bL eulerFieldLoc
  have hbL_apply : ∀ j : Fin 4, bL j = KaehlerDifferential.D K L (toL (MvPolynomial.X j)) := fun j => by
    change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
      (((poly4KaehlerBasis K).baseChange L) j) = _
    rw [Module.Basis.baseChange_apply, poly4KaehlerBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]; rfl
  have heul_bL : ∀ j : Fin 4, eulerFieldLoc (bL j) = toL (MvPolynomial.X j) := fun j =>
    Module.Basis.constr_basis bL L (fun k => toL (MvPolynomial.X k)) j
  have hinter_comm : ∀ x : DeRhamAlg K (MvPolynomial (Fin 4) K),
      interiorContraction eulerFieldLoc (deRhamAlgMap toL x) =
        deRhamAlgMap toL (interiorContraction (eulerFieldPoly K) x) := fun x => by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a => rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap, map_zero]
    | ι η =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap]
      congr 1
      conv_lhs => rw [← (poly4KaehlerBasis K).sum_repr η]
      conv_rhs => rw [← (poly4KaehlerBasis K).sum_repr η]
      simp only [map_sum, map_smul, kaehlerMap_smul, smul_eq_mul, poly4KaehlerBasis_apply,
        kaehlerMap_D, ← hbL_apply, heul_bL, eulerFieldPoly_D_X, map_mul]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul u v hu hv =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          deRhamAlgMap_parity, hu, hv]
  have hvol_map : ExteriorAlgebra.ι L (bL 0) * ExteriorAlgebra.ι L (bL 1) *
        ExteriorAlgebra.ι L (bL 2) * ExteriorAlgebra.ι L (bL 3) =
      deRhamAlgMap toL (ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 0)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 1)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 2)) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin 4) K) (MvPolynomial.X 3))) := by
    simp only [map_mul, deRhamAlgMap_ι, kaehlerMap_D, hbL_apply]
  rw [hvol_map, hinter_comm, interiorContraction_eulerFieldPoly_vol4]

private lemma jacΓ3_refV_det (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (α4 : Fin 4 → Fin 4) :
    let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
    let L := Localization.Away G4
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let invOf : MvPolynomial (Fin 4) K → L := fun r =>
      Localization.mk r (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4)
    let bL : Module.Basis (Fin 4) L (KaehlerDifferential K L) :=
      ((poly4KaehlerBasis K).baseChange L).map
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
    let k4 : Fin 4 → ℕ := fun j => jacM d / d j
    let w : Fin 4 → KaehlerDifferential K L := fun j =>
      ((k4 (α4 j) : K) • invOf (∏ t ∈ Finset.univ.erase j, f (α4 t))) •
        KaehlerDifferential.D K L (toL (f (α4 j)))
    Matrix.det (Matrix.of fun r c : Fin 4 => bL.coord c (w r)) =
      (jacM d : K) ^ 3 • (Localization.mk (jacobianDet f * permDet K α4)
        (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : L) := by
  intro G4 L toL invOf bL k4 w
  let M := jacM d; have hM_pos := jacM_pos d hd
  have hk4_mul : ∀ j : Fin 4, k4 j * d j = M := fun j => by
    have hdvd : d j ∣ M := by
      have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      fin_cases j
      · rw [h0]; exact ⟨d 1 * d 2 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h1]; exact ⟨d 0 * d 2 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h2]; exact ⟨d 0 * d 1 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h3]; exact ⟨d 0 * d 1 * d 2, by dsimp only [M, jacM]; ring⟩
    exact Nat.div_mul_cancel hdvd
  have hbL_apply : ∀ j : Fin 4, bL j = KaehlerDifferential.D K L (toL (MvPolynomial.X j)) := fun j => by
    change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
      (((poly4KaehlerBasis K).baseChange L) j) = _
    rw [Module.Basis.baseChange_apply, poly4KaehlerBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]; rfl
  have hD_toL : ∀ P : MvPolynomial (Fin 4) K,
      KaehlerDifferential.D K L (toL P) = ∑ j : Fin 4, toL (MvPolynomial.pderiv j P) • bL j := fun P => by
    rw [← kaehlerMap_D toL P, poly4KaehlerBasis_D, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [kaehlerMap_smul, kaehlerMap_D, hbL_apply]
  let u : Fin 4 → L := fun r => (k4 (α4 r) : K) • invOf (∏ t ∈ Finset.univ.erase r, f (α4 t))
  let Pmat : Matrix (Fin 4) (Fin 4) L := Matrix.of fun r k => if α4 r = k then (1 : L) else 0
  let Jmat : Matrix (Fin 4) (Fin 4) L := Matrix.of fun k c => toL (MvPolynomial.pderiv c (f k))
  have hM_eq : Matrix.of (fun r c : Fin 4 => bL.coord c (w r)) = Matrix.diagonal u * (Pmat * Jmat) := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pmat, Jmat, w, map_smul, hD_toL,
      map_sum, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Finset.sum_ite_eq', smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [one_mul]
  rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hP_det : Pmat.det = toL (permDet K α4) := by
    rw [permDet]
    change Pmat.det = toL.toRingHom (Matrix.det _)
    rw [RingHom.map_det]; congr 1; ext r k; simp [Pmat]
  have hJ_det : Jmat.det = toL (jacobianDet f) := by
    rw [jacobianDet]
    change Jmat.det = toL.toRingHom (Matrix.det _)
    rw [RingHom.map_det]; congr 1
  rw [hP_det, hJ_det, ← map_mul, mul_comm (permDet K α4)]
  by_cases hinj : Function.Injective α4
  · have hbij : Function.Bijective α4 := Finite.injective_iff_bijective.mp hinj
    let eα := Equiv.ofBijective α4 hbij
    have hk_prod : ∏ r : Fin 4, (k4 (α4 r) : K) = (M : K) ^ 3 := by
      have hnat : ∏ r : Fin 4, k4 (α4 r) = M ^ 3 := by
        have hmul_d : (∏ r : Fin 4, k4 (α4 r)) * (∏ r : Fin 4, d (α4 r)) = M ^ 4 := by
          rw [← Finset.prod_mul_distrib]
          have hpt : ∀ r : Fin 4, k4 (α4 r) * d (α4 r) = M := fun r => hk4_mul (α4 r)
          simp [hpt]
        have hd_prod : ∏ r : Fin 4, d (α4 r) = M := by
          have h1 : ∏ r : Fin 4, d (eα r) = ∏ k : Fin 4, d k := Equiv.prod_comp eα d
          simpa only [eα, Equiv.ofBijective_apply, Fin.prod_univ_four, M, jacM] using h1
        rw [hd_prod, pow_succ] at hmul_d
        exact Nat.eq_of_mul_eq_mul_right hM_pos hmul_d
      rw [← Nat.cast_prod, hnat, Nat.cast_pow]
    have hinv_prod : (∏ r : Fin 4, invOf (∏ t ∈ Finset.univ.erase r, f (α4 t))) =
        Localization.mk 1 (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) := by
      have huG4 : IsUnit (toL G4) := IsLocalization.Away.algebraMap_isUnit G4
      apply huG4.mul_right_cancel
      have hL1 : (∏ r : Fin 4, invOf (∏ t ∈ Finset.univ.erase r, f (α4 t))) * toL G4 = 1 := by
        rw [show toL G4 = ∏ r : Fin 4, toL (f (α4 r)) from map_prod toL _ _,
            ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [show toL (f (α4 r)) = algebraMap (MvPolynomial (Fin 4) K) L (f (α4 r)) from rfl,
            ← Localization.mk_one_eq_algebraMap]
        dsimp only [invOf]
        rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one]
        dsimp only [G4]
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun s => f (α4 s)) (Finset.mem_univ r)]
      have hR1 : (Localization.mk 1 (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : L) * toL G4 = 1 := by
        rw [show toL G4 = algebraMap (MvPolynomial (Fin 4) K) L G4 from rfl,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      exact hL1.trans hR1.symm
    have hu_prod : ∏ r : Fin 4, u r = (M : K) ^ 3 •
        (Localization.mk 1 (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : L) := by
      dsimp only [u]
      have h1 : ∏ r : Fin 4, ((k4 (α4 r) : K) • (1 : L)) = (M : K) ^ 3 • (1 : L) := by
        rw [← hk_prod]; simp only [← Algebra.algebraMap_eq_smul_one, ← map_prod]
      calc ∏ r : Fin 4, (k4 (α4 r) : K) • invOf (∏ t ∈ Finset.univ.erase r, f (α4 t))
          = (∏ r : Fin 4, (k4 (α4 r) : K) • (1 : L)) *
              ∏ r : Fin 4, invOf (∏ t ∈ Finset.univ.erase r, f (α4 t)) := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ => by rw [smul_mul_assoc, one_mul]
        _ = ((M : K) ^ 3 • (1 : L)) * Localization.mk 1 (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) := by
            rw [h1, hinv_prod]
        _ = (M : K) ^ 3 • Localization.mk 1 (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) := by
            rw [smul_mul_assoc, one_mul]
    rw [hu_prod, smul_mul_assoc]
    congr 1
    rw [show toL (jacobianDet f * permDet K α4) =
          algebraMap (MvPolynomial (Fin 4) K) L (jacobianDet f * permDet K α4) from rfl,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
  · have hP0 : permDet K α4 = 0 := permDet_eq_zero_of_not_injective hinj
    rw [hP0, mul_zero, map_zero, mul_zero, Localization.mk_zero, smul_zero]

private lemma jacΓ3_refV_RHS_pos (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (α : Fin 4 → Fin (p3BasicCover f d hd hf N hpow).m)
    (hsum : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, d (Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r))) :
    let α4 : Fin 4 → Fin 4 := fun r => Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r)
    let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
    let dG4 : ℕ := ∑ r : Fin 4, d (α4 r)
    have hdG4 : 0 < dG4 := by
      have := hd (α4 0)
      have hle : d (α4 0) ≤ dG4 :=
        Finset.single_le_sum (f := fun r : Fin 4 => d (α4 r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
      omega
    have hG4 : G4 ∈ P3Grad K dG4 :=
      prod_mem_P3Grad Finset.univ (fun r : Fin 4 => f (α4 r)) (fun r => d (α4 r)) (fun r _ => hf (α4 r))
    have hopen4 : (p3BasicCover f d hd hf N hpow).inter α = Proj.basicOpen (P3Grad K) G4 :=
      proj_iInf_basicOpen_eq_prod (fun r : Fin 4 => f (α4 r))
    (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap (p3BasicEquiv K hG4 hdG4).symm.toAlgHom 3
      (deRhamSecRes (sP3 K) (le_of_eq hopen4.symm) 3
        (cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) 3 3 ⟨rfl⟩ α)))).1 =
      (Localization.mk (jacobianDet f * permDet K α4)
        (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : Localization.Away G4) •
        deRhamAlgMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G4)) (eulerFormPoly K).1 := by
  intro α4 G4 dG4 hdG4 hG4 hopen4
  dsimp only [cechTopCocycle, matrixEulerCocycle]
  rw [dif_pos ⟨rfl, rfl⟩, dif_pos hsum, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
  have hcongr : ∀ {d₁ d₂ : ℕ} (hd12 : d₁ = d₂) (h1 : G4 ∈ P3Grad K d₁) (h2 : G4 ∈ P3Grad K d₂)
      (hp1 : 0 < d₁) (hp2 : 0 < d₂) (ω : deRhamSec (sP3 K) (Proj.basicOpen (P3Grad K) G4) 3),
      deRhamMap (p3BasicEquiv K h1 hp1).symm.toAlgHom 3 ω =
        deRhamMap (p3BasicEquiv K h2 hp2).symm.toAlgHom 3 ω := by
    intro d₁ d₂ hd12; subst hd12; intro _ _ _ _ _; rfl
  have hdG4_eq : dG4 = (dG4 - 4) + 4 := by dsimp only [dG4, α4]; omega
  change (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap (p3BasicEquiv K hG4 hdG4).symm.toAlgHom 3
    (eulerTopForm K G4 _ (jacobianDet f * permDet K α4) _))).1 = _
  rw [hcongr hdG4_eq hG4 _ hdG4 (by omega)]
  exact (congrArg Subtype.val (eulerTopForm_toLocAway K G4 _ (jacobianDet f * permDet K α4) _)).trans (by
    rw [SetLike.val_smul, deRhamMap_coe])

private lemma jacΓ3_refV_RHS_neg (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (α : Fin 4 → Fin (p3BasicCover f d hd hf N hpow).m)
    (hsum : ¬ (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, d (Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r))) :
    let α4 : Fin 4 → Fin 4 := fun r => Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r)
    let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
    let dG4 : ℕ := ∑ r : Fin 4, d (α4 r)
    have hdG4 : 0 < dG4 := by
      have := hd (α4 0)
      have hle : d (α4 0) ≤ dG4 :=
        Finset.single_le_sum (f := fun r : Fin 4 => d (α4 r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
      omega
    have hG4 : G4 ∈ P3Grad K dG4 :=
      prod_mem_P3Grad Finset.univ (fun r : Fin 4 => f (α4 r)) (fun r => d (α4 r)) (fun r _ => hf (α4 r))
    have hopen4 : (p3BasicCover f d hd hf N hpow).inter α = Proj.basicOpen (P3Grad K) G4 :=
      proj_iInf_basicOpen_eq_prod (fun r : Fin 4 => f (α4 r))
    (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap (p3BasicEquiv K hG4 hdG4).symm.toAlgHom 3
      (deRhamSecRes (sP3 K) (le_of_eq hopen4.symm) 3
        (cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) 3 3 ⟨rfl⟩ α)))).1 =
      (Localization.mk (jacobianDet f * permDet K α4)
        (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : Localization.Away G4) •
        deRhamAlgMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G4)) (eulerFormPoly K).1 := by
  intro α4 G4 dG4 hdG4 hG4 hopen4
  dsimp only [cechTopCocycle, matrixEulerCocycle]
  rw [dif_pos ⟨rfl, rfl⟩, dif_neg hsum, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  have hnot_inj : ¬ Function.Injective α4 := by
    intro hinj
    have hbij : Function.Bijective α4 := Finite.injective_iff_bijective.mp hinj
    let eα := Equiv.ofBijective α4 hbij
    have hperm : dG4 = ∑ j : Fin 4, d j := Equiv.sum_comp eα d
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    change ¬ (∑ j : Fin 4, (d j - 1)) + 4 ≤ dG4 at hsum
    rw [Fin.sum_univ_four] at hsum hperm
    omega
  have hP0 : permDet K α4 = 0 := permDet_eq_zero_of_not_injective hnot_inj
  rw [hP0, mul_zero, Localization.mk_zero, zero_smul]; rfl

private lemma jacΓ3_refV_RHS (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (α : Fin 4 → Fin (p3BasicCover f d hd hf N hpow).m) :
    let α4 : Fin 4 → Fin 4 := fun r => Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r)
    let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
    let dG4 : ℕ := ∑ r : Fin 4, d (α4 r)
    have hdG4 : 0 < dG4 := by
      have := hd (α4 0)
      have hle : d (α4 0) ≤ dG4 :=
        Finset.single_le_sum (f := fun r : Fin 4 => d (α4 r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
      omega
    have hG4 : G4 ∈ P3Grad K dG4 :=
      prod_mem_P3Grad Finset.univ (fun r : Fin 4 => f (α4 r)) (fun r => d (α4 r)) (fun r _ => hf (α4 r))
    have hopen4 : (p3BasicCover f d hd hf N hpow).inter α = Proj.basicOpen (P3Grad K) G4 :=
      proj_iInf_basicOpen_eq_prod (fun r : Fin 4 => f (α4 r))
    (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap (p3BasicEquiv K hG4 hdG4).symm.toAlgHom 3
      (deRhamSecRes (sP3 K) (le_of_eq hopen4.symm) 3
        ((jacM d : K) ^ 2 • cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) 3 3 ⟨rfl⟩ α)))).1 =
      (jacM d : K) ^ 2 • ((Localization.mk (jacobianDet f * permDet K α4)
        (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : Localization.Away G4) •
        deRhamAlgMap (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (Localization.Away G4)) (eulerFormPoly K).1) := by
  intro α4 G4 dG4 hdG4 hG4 hopen4
  rw [map_smul, map_smul, map_smul, Submodule.coe_smul_of_tower]
  congr 1
  by_cases hsum : (∑ j : Fin 4, (d j - 1)) + 4 ≤ ∑ r : Fin 4, d (Fin.cast (p3BasicCover_m f d hd hf N hpow) (α r))
  · exact jacΓ3_refV_RHS_pos f d hd hf N hpow α hsum
  · exact jacΓ3_refV_RHS_neg f d hd hf N hpow α hsum

private lemma jacΓ3_refV_euler_eq (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j)) (α4 : Fin 4 → Fin 4) :
    let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
    let L := Localization.Away G4
    let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
    let invOf : MvPolynomial (Fin 4) K → L := fun r =>
      Localization.mk r (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4)
    let k4 : Fin 4 → ℕ := fun j => jacM d / d j
    let w : Fin 4 → KaehlerDifferential K L := fun j =>
      ((k4 (α4 j) : K) • invOf (∏ t ∈ Finset.univ.erase j, f (α4 t))) •
        KaehlerDifferential.D K L (toL (f (α4 j)))
    (jacM d : K) •
      (ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) -
       ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) +
       ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 3) -
       ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2)) =
    (jacM d : K) • ((jacM d : K) ^ 2 • ((Localization.mk (jacobianDet f * permDet K α4)
      (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : L) • deRhamAlgMap toL (eulerFormPoly K).1)) := by
  intro G4 L toL invOf k4 w
  let M := jacM d
  let bL : Module.Basis (Fin 4) L (KaehlerDifferential K L) :=
    ((poly4KaehlerBasis K).baseChange L).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
  have hbL_apply : ∀ j : Fin 4, bL j = KaehlerDifferential.D K L (toL (MvPolynomial.X j)) := fun j => by
    change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 4) K) L)
      (((poly4KaehlerBasis K).baseChange L) j) = _
    rw [Module.Basis.baseChange_apply, poly4KaehlerBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]; rfl
  have hD_toL : ∀ P : MvPolynomial (Fin 4) K,
      KaehlerDifferential.D K L (toL P) = ∑ j : Fin 4, toL (MvPolynomial.pderiv j P) • bL j := fun P => by
    rw [← kaehlerMap_D toL P, poly4KaehlerBasis_D, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [kaehlerMap_smul, kaehlerMap_D, hbL_apply]
  let eulerFieldLoc : KaehlerDifferential K L →ₗ[L] L := bL.constr L (fun j => toL (MvPolynomial.X j))
  have heul_bL : ∀ j : Fin 4, eulerFieldLoc (bL j) = toL (MvPolynomial.X j) := fun j =>
    Module.Basis.constr_basis bL L (fun k => toL (MvPolynomial.X k)) j
  have heul_D : ∀ {deg : ℕ} (P : MvPolynomial (Fin 4) K), P ∈ P3Grad K deg →
      eulerFieldLoc (KaehlerDifferential.D K L (toL P)) = (deg : K) • toL P := fun P hP => by
    rw [hD_toL P, map_sum]
    simp_rw [map_smul, heul_bL, smul_eq_mul]
    have hpoly := eulerFieldPoly_D_homog K P hP
    rw [poly4KaehlerBasis_D, map_sum] at hpoly
    simp_rw [map_smul, eulerFieldPoly_D_X, smul_eq_mul] at hpoly
    have hmap := congrArg toL hpoly
    rw [map_sum, map_smul] at hmap
    simpa [map_mul] using hmap
  have hk4_mul : ∀ j : Fin 4, k4 j * d j = M := fun j => by
    have hdvd : d j ∣ M := by
      have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      fin_cases j
      · rw [h0]; exact ⟨d 1 * d 2 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h1]; exact ⟨d 0 * d 2 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h2]; exact ⟨d 0 * d 1 * d 3, by dsimp only [M, jacM]; ring⟩
      · rw [h3]; exact ⟨d 0 * d 1 * d 2, by dsimp only [M, jacM]; ring⟩
    exact Nat.div_mul_cancel hdvd
  have heul_w : ∀ j : Fin 4, eulerFieldLoc (w j) = algebraMap K L (M : K) := fun j => by
    dsimp only [w]
    rw [map_smul, heul_D (f (α4 j)) (hf (α4 j)), smul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul1 : invOf (∏ t ∈ Finset.univ.erase j, f (α4 t)) * toL (f (α4 j)) = 1 := by
      rw [show toL (f (α4 j)) = algebraMap (MvPolynomial (Fin 4) K) L (f (α4 j)) from rfl,
          ← Localization.mk_one_eq_algebraMap]
      dsimp only [invOf]
      rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one]
      dsimp only [G4]
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun t => f (α4 t)) (Finset.mem_univ j)]
    rw [hmul1, Algebra.algebraMap_eq_smul_one]
    congr 1
    exact_mod_cast hk4_mul (α4 j)
  have hcontr_LHS := interiorContraction_const_four eulerFieldLoc w (M : K) heul_w
  have hcontr_vol4 := jacΓ3_refV_contr_vol4 G4
  have hdet_eq := jacΓ3_refV_det f d hd α4
  rw [← hcontr_LHS, four_wedge_eq_det_vol4 bL w, hdet_eq,
      map_smul, hcontr_vol4, smul_assoc, smul_smul, ← pow_succ']

private lemma jacΓ3_refV_entry (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f))
    (α : Fin 4 → Fin (p3BasicCover f d hd hf N hpow).m) :
    deRhamSecRes (sP3 K)
        (opensInter_le_of_refinement (jacW8 f d hd hf).open_ (p3BasicCover f d hd hf N hpow).open_
          (jacIotaV f d hd hf N hpow) (jacIotaV_le f d hd hf N hpow) α) 3
        (jacΓ3Entry f d hd hf (jacIotaV f d hd hf N hpow ∘ α)) =
      (jacM d : K) ^ 2 • cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) 3 3 ⟨rfl⟩ α := by
  let V := p3BasicCover f d hd hf N hpow; let W8 := jacW8 f d hd hf
  let ιV := jacIotaV f d hd hf N hpow; have hιV := jacIotaV_le f d hd hf N hpow
  let cV : Fin V.m → Fin 4 := Fin.cast (p3BasicCover_m f d hd hf N hpow)
  let α4 : Fin 4 → Fin 4 := fun r => cV (α r)
  let M := jacM d; have hM_pos := jacM_pos d hd
  have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  have hg8V := jacG8_iotaV f d hd hf N hpow
  have he8V := jacE8_iotaV f d hd hf N hpow
  let G4 : MvPolynomial (Fin 4) K := ∏ r : Fin 4, f (α4 r)
  let dG4 : ℕ := ∑ r : Fin 4, d (α4 r)
  have hdG4 : 0 < dG4 := by
    have := hd (α4 0)
    have hle : d (α4 0) ≤ dG4 :=
      Finset.single_le_sum (f := fun r : Fin 4 => d (α4 r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
    omega
  have hG4 : G4 ∈ P3Grad K dG4 :=
    prod_mem_P3Grad Finset.univ (fun r : Fin 4 => f (α4 r)) (fun r => d (α4 r)) (fun r _ => hf (α4 r))
  have hopen4 : V.inter α = Proj.basicOpen (P3Grad K) G4 :=
    proj_iInf_basicOpen_eq_prod (fun r : Fin 4 => f (α4 r))
  let e4 := p3BasicEquiv K hG4 hdG4
  apply deRhamSecRes_of_eq_injective (sP3 K) hopen4.symm 3
  apply deRhamMap_algEquiv_injective e4.symm 3
  apply deRhamMap_projSecToLocAway_injective K hdG4 G4 hG4 3
  let L := Localization.Away G4
  let toL : MvPolynomial (Fin 4) K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) L
  let invOf : MvPolynomial (Fin 4) K → L := fun r =>
    Localization.mk r (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4)
  let k4 : Fin 4 → ℕ := fun j => jacM d / d j
  have hk8V : ∀ j : Fin V.m, jacK8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow j)) = k4 (cV j) := fun j => by
    dsimp only [jacK8, k4]; rw [he8V j]
  let w : Fin 4 → KaehlerDifferential K L := fun j =>
    ((k4 (α4 j) : K) • invOf (∏ t ∈ Finset.univ.erase j, f (α4 t))) •
      KaehlerDifferential.D K L (toL (f (α4 j)))
  have hpair_prod : ∀ (r s : Fin 4), r ≠ s →
      G4 = jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α r))) *
        jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α s))) *
        ∏ t ∈ (Finset.univ.erase r).erase s, f (α4 t) := fun r s hrs => by
    rw [hg8V, hg8V]; dsimp only [G4]
    rw [← Finset.mul_prod_erase Finset.univ (fun t => f (α4 t)) (Finset.mem_univ r),
        ← Finset.mul_prod_erase (Finset.univ.erase r) (fun t => f (α4 t)) (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
        mul_assoc]
  have hpair_deg : ∀ (r s : Fin 4), r ≠ s →
      dG4 = (jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α r))) +
        jacE8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α s)))) +
        ∑ t ∈ (Finset.univ.erase r).erase s, d (α4 t) := fun r s hrs => by
    rw [he8V, he8V]; dsimp only [dG4]
    rw [← Finset.add_sum_erase Finset.univ (fun t => d (α4 t)) (Finset.mem_univ r),
        ← Finset.add_sum_erase (Finset.univ.erase r) (fun t => d (α4 t)) (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
        add_assoc]
  have hLHS_coe : (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap e4.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq hopen4.symm) 3
          (deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α) 3
            (jacΓ3Entry f d hd hf (ιV ∘ α)))))).1 =
      ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 2) * ExteriorAlgebra.ι L (w 3) +
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 3) -
      ExteriorAlgebra.ι L (w 0) * ExteriorAlgebra.ι L (w 1) * ExteriorAlgebra.ι L (w 2) := by
    rw [deRhamSecRes_comp_apply]
    have hloc := jacΓ3Entry_loc f d hd hf (ιV ∘ α) G4 dG4 hdG4 hG4
      (fun j => ∏ t ∈ Finset.univ.erase j, f (α4 t))
      (fun j => by
        dsimp only [Function.comp_apply]
        rw [hg8V]; exact (Finset.mul_prod_erase Finset.univ (fun t => f (α4 t)) (Finset.mem_univ j)).symm)
      (∏ t ∈ (Finset.univ.erase (0 : Fin 4)).erase 1, f (α4 t))
      (∏ t ∈ (Finset.univ.erase (1 : Fin 4)).erase 2, f (α4 t))
      (∏ t ∈ (Finset.univ.erase (2 : Fin 4)).erase 3, f (α4 t))
      (∑ t ∈ (Finset.univ.erase (0 : Fin 4)).erase 1, d (α4 t))
      (∑ t ∈ (Finset.univ.erase (1 : Fin 4)).erase 2, d (α4 t))
      (∑ t ∈ (Finset.univ.erase (2 : Fin 4)).erase 3, d (α4 t))
      (prod_mem_P3Grad _ _ _ fun t _ => hf (α4 t))
      (prod_mem_P3Grad _ _ _ fun t _ => hf (α4 t))
      (prod_mem_P3Grad _ _ _ fun t _ => hf (α4 t))
      (hpair_prod 0 1 (by decide)) (hpair_prod 1 2 (by decide)) (hpair_prod 2 3 (by decide))
      (hpair_deg 0 1 (by decide)) (hpair_deg 1 2 (by decide)) (hpair_deg 2 3 (by decide))
      ((le_of_eq hopen4.symm).trans (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α))
    dsimp only [Function.comp_apply] at hloc
    have hw_eq : ∀ j : Fin 4,
        ((jacK8 d (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α j))) : K) •
            invOf (∏ t ∈ Finset.univ.erase j, f (α4 t))) •
          KaehlerDifferential.D K L (toL (jacG8 f (Fin.cast (jacW8_m f d hd hf) (jacIotaV f d hd hf N hpow (α j))))) =
          w j := fun j => by
      dsimp only [w]; rw [hk8V, hg8V]
    exact hloc.trans (by
      change (ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ -
        ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ +
        ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ -
        ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _ * ExteriorAlgebra.ι L _) = _
      rw [hw_eq 0, hw_eq 1, hw_eq 2, hw_eq 3])
  have hRHS_coe := jacΓ3_refV_RHS f d hd hf N hpow α
  have hM_mul : (M : K) • (deRhamMap (projSecToLocAway K G4) 3 (deRhamMap e4.symm.toAlgHom 3
        (deRhamSecRes (sP3 K) (le_of_eq hopen4.symm) 3
          (deRhamSecRes (sP3 K) (opensInter_le_of_refinement W8.open_ V.open_ ιV hιV α) 3
            (jacΓ3Entry f d hd hf (ιV ∘ α)))))).1 =
      (M : K) • ((M : K) ^ 2 • ((Localization.mk (jacobianDet f * permDet K α4)
        (⟨G4, Submonoid.mem_powers G4⟩ : Submonoid.powers G4) : L) • deRhamAlgMap toL (eulerFormPoly K).1)) := by
    rw [hLHS_coe]
    exact jacΓ3_refV_euler_eq f d hd hf α4
  apply Subtype.ext
  rw [hRHS_coe]
  have hcancel := congrArg ((M : K)⁻¹ • ·) hM_mul
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul, one_smul] using hcancel

private lemma jacΓ3_refV (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f)) :
    (refinementMap (sP3 K) (jacW8 f d hd hf) (p3BasicCover f d hd hf N hpow)
        (jacIotaV f d hd hf N hpow) (jacIotaV_le f d hd hf N hpow)).f 6 (jacΓ3 f d hd hf) =
      (jacM d : K) ^ 2 • cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) := by
  let V := p3BasicCover f d hd hf N hpow; let W8 := jacW8 f d hd hf
  let ιV := jacIotaV f d hd hf N hpow; have hιV := jacIotaV_le f d hd hf N hpow
  let M := jacM d
  let Γ3 : (cechDeRhamBicomplex (sP3 K) W8).totObj 6 := jacΓ3 f d hd hf
  funext p q h α
  change ((refinementMap (sP3 K) W8 V ιV hιV).f (Int.ofNat 6)) Γ3 p q h α = _
  rw [refinementMap_apply (sP3 K) W8 V ιV hιV 6 p q h Γ3 α]
  by_cases hp : p = 3
  · subst hp
    have hq : q = 3 := by have hpq : 3 + q = 6 := h.down; omega
    subst hq
    dsimp only [Γ3, jacΓ3]; rw [dif_pos ⟨rfl, rfl⟩]
    exact jacΓ3_refV_entry f d hd hf N hpow α
  · change deRhamSecRes (sP3 K) _ p (Γ3 p q h (ιV ∘ α)) =
      (M : K) ^ 2 • cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) p q h α
    have hL0 : Γ3 p q h (ιV ∘ α) = 0 := by dsimp only [Γ3, jacΓ3]; rw [dif_neg (by intro ⟨hp', _⟩; exact hp hp')]
    have hR0 : cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf) p q h α = 0 := by
      dsimp only [cechTopCocycle, matrixEulerCocycle]; rw [dif_neg (by intro ⟨hp', _⟩; exact hp hp')]
    rw [hL0, hR0, map_zero, smul_zero]

/-- **Global Jacobian Residue Normalization (`algRes N A (jacobianDet f) = d₀ d₁ d₂ d₃`):**
Proved globally on `ℙ³` via the logarithmic-derivative cocycle `Γ3` on `W_8 = U ⊔ V`! -/
theorem algRes_det_jacobian (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j) :
    algRes N A (jacobianDet f) = ((d 0 * d 1 * d 2 * d 3 : ℕ) : K) := by
  have hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f) := fun i => by
    rw [hA i]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hM_ne : (jacM d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (jacM_pos d hd))
  have heq := res_refinement_eq (sP3 K) ⟨p3StdCover K⟩
    (jacW8 f d hd hf) (p3StdCover K) (p3BasicCover f d hd hf N hpow)
    (jacIotaU f d hd hf) (jacIotaU_le f d hd hf)
    (jacIotaV f d hd hf N hpow) (jacIotaV_le f d hd hf N hpow)
    6 (resP3 K)
    (jacΓ3 f d hd hf) (jacΓ3_d_eq_zero f d hd hf)
    (cechTopCocycle f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf))
    (cechTopCocycle_d_eq_zero f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf))
    ((jacM d : K) ^ 2) (jacΓ3_refV f d hd hf N hpow)
  change (jacM d : K) ^ 2 *
      resP3 K (cechTopClass f d hd hf N hpow (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf)) = _ at heq
  rw [resP3_cechTopClass_eq_algRes f d hd hf N hpow N hN hdN A hA_homog hA
        (jacobianDet f) (jacobianDet_mem_P3Grad f d hd hf),
      jacΓ3_resU f d hd hf] at heq
  have hM2_ne : (jacM d : K) ^ 2 ≠ 0 := pow_ne_zero 2 hM_ne
  exact mul_left_cancel₀ hM2_ne (by rw [heq]; ring)

/-- **Existence of Homogeneous Transformation Matrix `A`** (`x_i^N = ∑_j A_{ij} f_j`, `A_{ij}`
homogeneous of degree `N - d_j`) from `x_i^N ∈ (f₀, f₁, f₂, f₃)`! -/
theorem exists_homog_matrix (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hf : ∀ j, (f j).IsHomogeneous (d j)) (N : ℕ) (hdN : ∀ j, d j ≤ N)
    (hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f)) :
    ∃ A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K),
      (∀ i j, (A i j).IsHomogeneous (N - d j)) ∧
      (∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j) := by
  have hrow : ∀ i : Fin 4, ∃ row : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (row j).IsHomogeneous (N - d j)) ∧ (MvPolynomial.X i) ^ N = ∑ j : Fin 4, row j * f j := by
    intro i
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin 4) K)).mp (hpow i)
    refine ⟨fun j => MvPolynomial.homogeneousComponent (N - d j) (c j),
      fun j => MvPolynomial.homogeneousComponent_isHomogeneous (N - d j) (c j), ?_⟩
    have hXi_homog : ((MvPolynomial.X i : MvPolynomial (Fin 4) K) ^ N).IsHomogeneous N := by
      simpa using (MvPolynomial.isHomogeneous_X K i).pow N
    have hcomp := congrArg (MvPolynomial.homogeneousComponent N) hc.symm
    rw [MvPolynomial.homogeneousComponent_eq_self hXi_homog, map_sum] at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hdeg : m.degree = N
    · rw [if_pos hdeg, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hf0 : (f j).coeff ab.2 = 0
      · simp [hf0]
      · have hdeg2 : ab.2.degree = d j := by
          rw [Finsupp.degree_eq_weight_one]; exact hf j hf0
        have hdeg1 : ab.1.degree = N - d j := by
          have hadd : (ab.1 + ab.2).degree = N := by rwa [hab]
          rw [map_add, hdeg2] at hadd
          have := hdN j; omega
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg1]
    · rw [if_neg hdeg]
      symm
      have hmul_homog : (MvPolynomial.homogeneousComponent (N - d j) (c j) * f j).IsHomogeneous N := by
        have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (N - d j) (c j)).mul (hf j)
        rwa [Nat.sub_add_cancel (hdN j)] at h1
      by_contra hne
      apply hdeg
      rw [Finsupp.degree_eq_weight_one]
      exact hmul_homog hne
  exact ⟨Matrix.of fun i j => (hrow i).choose j, fun i j => (hrow i).choose_spec.1 j,
    fun i => (hrow i).choose_spec.2⟩

/-- **Global Socle Nondegeneracy (`algRes N A F ≠ 0 ↔ F ∉ (f₀, f₁, f₂, f₃)`):**
On the socle degree `s = ∑ (d_j - 1)`, `algRes N A` vanishes on `F` IF AND ONLY IF `F ∈ (f₀, f₁, f₂, f₃)`! -/
theorem algRes_ne_zero_iff_not_mem_ideal (f : Fin 4 → MvPolynomial (Fin 4) K) (d : Fin 4 → ℕ)
    (hd : ∀ j, 1 ≤ d j) (hf : ∀ j, (f j).IsHomogeneous (d j))
    (N : ℕ) (hN : 1 ≤ N) (hdN : ∀ j, d j ≤ N)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA_homog : ∀ i j, (A i j).IsHomogeneous (N - d j))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K (∑ j : Fin 4, (d j - 1))) :
    algRes N A F ≠ 0 ↔ F ∉ Ideal.span (Set.range f) := by
  constructor
  · intro hne hmem
    exact hne (algRes_eq_zero_of_mem_ideal f N hN A hA hmem)
  · intro hnot
    have hpow : ∀ i : Fin 4, (MvPolynomial.X i) ^ N ∈ Ideal.span (Set.range f) := fun i => by
      rw [hA i]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    set s := (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1)
    have hs_eq : ∑ j : Fin 4, (d j - 1) = s := by rw [Fin.sum_univ_four]
    have hF_s : F ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K s := by rwa [hs_eq] at hF
    have hJ_s : jacobianDet f ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K s := by
      have := jacobianDet_mem_P3Grad f d hd hf; rwa [hs_eq] at this
    have hfr1 : Module.finrank K (GradedQuot K (Ideal.span (Set.range f)) s) = 1 :=
      socle_finrank_eq_one f d hd hf N hpow
    let qF : GradedQuot K (Ideal.span (Set.range f)) s := Submodule.Quotient.mk ⟨F, hF_s⟩
    let qJ : GradedQuot K (Ideal.span (Set.range f)) s := Submodule.Quotient.mk ⟨jacobianDet f, hJ_s⟩
    have hqF_ne : qF ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      exact hnot h0
    have hspan_top : Submodule.span K ({qF} : Set (GradedQuot K (Ideal.span (Set.range f)) s)) = ⊤ := by
      haveI : FiniteDimensional K (GradedQuot K (Ideal.span (Set.range f)) s) :=
        Module.finite_of_finrank_pos (by omega)
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hqF_ne, hfr1]
    have hmem_span : qJ ∈ Submodule.span K ({qF} : Set (GradedQuot K (Ideal.span (Set.range f)) s)) := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    have hdiff_mem : jacobianDet f - c • F ∈ Ideal.span (Set.range f) := by
      have hsub0 : qJ - c • qF = 0 := sub_eq_zero.mpr hc.symm
      change (Submodule.Quotient.mk (⟨jacobianDet f - c • F, Submodule.sub_mem _ hJ_s (Submodule.smul_mem _ c hF_s)⟩ :
        MvPolynomial.homogeneousSubmodule (Fin 4) K s) : GradedQuot K (Ideal.span (Set.range f)) s) = 0 at hsub0
      rwa [Submodule.Quotient.mk_eq_zero] at hsub0
    have hres0 := algRes_eq_zero_of_mem_ideal f N hN A hA hdiff_mem
    have hlin := algRes_linear (R := K) N A
    have hsub_lin : algRes N A (jacobianDet f - c • F) = algRes N A (jacobianDet f) - c * algRes N A F := by
      rw [sub_eq_add_neg, hlin.1, ← neg_one_smul K (c • F), hlin.2, hlin.2]; ring
    rw [hsub_lin, sub_eq_zero, algRes_det_jacobian f d hd hf N hN hdN A hA_homog hA] at hres0
    have hM_ne : ((d 0 * d 1 * d 2 * d 3 : ℕ) : K) ≠ 0 := by
      have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
      exact Nat.cast_ne_zero.mpr (by positivity)
    intro hF0
    rw [hF0, mul_zero] at hres0
    exact hM_ne hres0

end GlobalResidueLaw

end GlobalResidueTheory

end FptResidueLaw
