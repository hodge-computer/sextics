import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.GroupTheory.Perm.Sign

/-!
# Čech–de Rham Operations: Alexander–Whitney Cup Product & Char-0 Alternating Retraction

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Alexander–Whitney Cup Product on `cechDeRhamComplex sX U`:**
   - `cechCup sX U m n : Tot^m →ₗ[K] Tot^n →ₗ[K] Tot^{m+n}` with sign `(-1)^{q₁ * p₂}`.
   - `cechCup_totD`: graded Leibniz rule `d(x ⌣ y) = d(x) ⌣ y + (-1)^m • x ⌣ d(y)`.
   - `cechCupH`: bilinear cup product on cohomology, commuting with `pullbackChainMap` and
     `refinementMap`, descending to canonical `H_dR_cup`.
2. **Char-0 Alternating Čech Subcomplex & Quasi-Isomorphism:**
   - `IsAltCech`, `cechAltBicomplex`, `cechAltComplex`.
   - `cechAltProjLin` (antisymmetrization divided by `(q + 1)!`), commuting with `deRhamDiff`
     and `cechDiff` via the explicit `shiftZero` / `extendZero` permutation-face bijection.
   - `cechAltIncl : cechAltComplex → cechDeRhamComplex` and retraction `cechAltRetract`
     (`retract ∘ incl = id`).
   - `cechAltIncl_isQuasiIso` via the 2-out-of-3 diagram on `E_{alt, full}(U, U) ↪ E(U, U)`.
   - `cechAltObj_subsingleton_of_ge`: strict vanishing in Čech degree `q ≥ U.m` (pigeonhole),
     ensuring top-bidegree uniqueness on finite covers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

/-! ## Part 1: Alexander–Whitney Cup Product -/

section CupProduct

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Front face inclusion `Fin (q₁ + 1) → Fin (q₁ + q₂ + 1)`, sending `k ↦ k`. -/
def awFront (q₁ q₂ : ℕ) : Fin (q₁ + 1) → Fin (q₁ + q₂ + 1) :=
  fun k => ⟨k.1, by omega⟩

/-- Back face inclusion `Fin (q₂ + 1) → Fin (q₁ + q₂ + 1)`, sending `k ↦ q₁ + k`. -/
def awBack (q₁ q₂ : ℕ) : Fin (q₂ + 1) → Fin (q₁ + q₂ + 1) :=
  fun k => ⟨q₁ + k.1, by omega⟩

lemma opensInter_le_awFront {m : ℕ} (V : Fin m → X.Opens) {q₁ q₂ : ℕ}
    (α : Fin (q₁ + q₂ + 1) → Fin m) :
    opensInter V α ≤ opensInter V (α ∘ awFront q₁ q₂) :=
  le_iInf fun k => opensInter_le V α (awFront q₁ q₂ k)

lemma opensInter_le_awBack {m : ℕ} (V : Fin m → X.Opens) {q₁ q₂ : ℕ}
    (α : Fin (q₁ + q₂ + 1) → Fin m) :
    opensInter V α ≤ opensInter V (α ∘ awBack q₁ q₂) :=
  le_iInf fun k => opensInter_le V α (awBack q₁ q₂ k)

/-- Single bidegree term of the Alexander–Whitney Čech–de Rham cup product at
`(p₁, q₁) × (p₂, q₂) → (p₁ + p₂, q₁ + q₂)`. -/
def cechCupTerm (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂) :
    cechObj sX U.open_ (p₁ + p₂) (q₁ + q₂) :=
  fun α =>
    (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamWedge K (Sec sX (U.inter α)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ α) p₁ (x (α ∘ awFront q₁ q₂)))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ α) p₂ (y (α ∘ awBack q₁ q₂)))

/-- Helper: `opensInter` is invariant under `finCongr`. -/
private lemma opensInter_finCongr {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

private lemma deRhamWedge_zsmul_left {R : Type u} [CommRing R] [Algebra K R]
    (p₁ p₂ : ℕ) (n : ℤ) (a : deRhamModule K R p₁) (b : deRhamModule K R p₂) :
    deRhamWedge K R p₁ p₂ (n • a) b = n • deRhamWedge K R p₁ p₂ a b :=
  LinearMap.congr_fun (map_zsmul (deRhamWedge K R p₁ p₂) n a) b

private lemma deRhamWedge_zsmul_right {R : Type u} [CommRing R] [Algebra K R]
    (p₁ p₂ : ℕ) (n : ℤ) (a : deRhamModule K R p₁) (b : deRhamModule K R p₂) :
    deRhamWedge K R p₁ p₂ a (n • b) = n • deRhamWedge K R p₁ p₂ a b :=
  map_zsmul (deRhamWedge K R p₁ p₂ a) n b

private lemma deRhamSecRes_zsmul {V W : X.Opens} (h : W ≤ V) (p : ℕ) (n : ℤ)
    (a : deRhamSec sX V p) :
    deRhamSecRes sX h p (n • a) = n • deRhamSecRes sX h p a :=
  map_zsmul (deRhamSecRes sX h p) n a

private lemma zsmul_3_eq_of_eq {M : Type*} [AddCommGroup M] {a b c d e f : ℤ}
    {x y : M} (h : a * (b * c) = d * (e * f)) (hxy : x = y) :
    a • b • c • x = d • e • f • y := by
  subst hxy; rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_assoc, mul_assoc, h]

/-- Pure Alexander–Whitney simplicial product (without `(-1)^{q₁ * p₂}` sign) satisfies the
simplicial Leibniz rule `δ(x ⌣_AW y) = (δ x) ⌣_AW y + (-1)^{q₁} • x ⌣_AW (δ y)`. -/
private lemma awWedge_cechDiff (U : FinAffineCover X) (p₁ q₁ p₂ q₂ : ℕ)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q₁ + q₂ + 1) + 1) → Fin U.m) :
    cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
        (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) +
      (-1 : ℤ) ^ q₁ •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (cechDiff sX U.open_ p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) := by
  -- Helper evaluating face `k` of `α`:
  let T : Fin ((q₁ + q₂ + 1) + 1) → deRhamSec sX (opensInter U.open_ α) (p₁ + p₂) := fun k =>
    (-1 : ℤ) ^ k.1 •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX
          ((opensInter_le_face U.open_ α k).trans (opensInter_le_awFront U.open_ (α ∘ k.succAbove)))
          p₁ (x ((α ∘ k.succAbove) ∘ awFront q₁ q₂)))
        (deRhamSecRes sX
          ((opensInter_le_face U.open_ α k).trans (opensInter_le_awBack U.open_ (α ∘ k.succAbove)))
          p₂ (y ((α ∘ k.succAbove) ∘ awBack q₁ q₂)))
  have hLHS : cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
      (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
        (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
        (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂)
          (deRhamWedge K _ p₁ p₂ _ _) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  -- Split `∑ k : Fin (q₁ + q₂ + 2), T k` into `k ≤ q₁` (`Fin (q₁ + 1)`) and `k > q₁` (`Fin (q₂ + 1)`):
  have hLHS_split : ∑ k : Fin ((q₁ + q₂ + 1) + 1), T k =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) +
      (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    let e : Fin (q₁ + 1) ⊕ Fin (q₂ + 1) ≃ Fin ((q₁ + q₂ + 1) + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.sum_equiv e (fun z => T (e z)) T (fun _ => rfl), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => congrArg T (Fin.ext (by simp [e]))
    · refine Finset.sum_congr rfl fun j _ => congrArg T (Fin.ext (by simp [e]))
  -- Define the cancelling middle term `M`:
  let M : deRhamSec sX (opensInter U.open_ α) (p₁ + p₂) :=
    (-1 : ℤ) ^ (q₁ + 1) •
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX (le_iInf fun r : Fin (q₁ + 1) => opensInter_le U.open_ α ⟨r.1, by omega⟩)
          p₁ (x (fun r => α ⟨r.1, by omega⟩)))
        (deRhamSecRes sX
          (le_iInf fun r : Fin (q₂ + 1) => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩)
          p₂ (y (fun r => α ⟨q₁ + 1 + r.1, by omega⟩)))
  -- 1st RHS term = `(∑ i : Fin (q₁ + 1), T ⟨i.1, _⟩) + M`!
  have hR1 :
      deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
        (deRhamSecRes sX
            ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
              (opensInter_le_awBack U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₂
          (y ((α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂))) =
      (∑ i : Fin (q₁ + 1), T ⟨i.1, by omega⟩) + M := by
    change deRhamWedge K _ p₁ p₂
        (deRhamSecRes sX
          ((le_of_eq (opensInter_finCongr U.open_ α (by omega : (q₁ + 1) + q₂ + 1 = q₁ + q₂ + 1 + 1))).trans
            (opensInter_le_awFront U.open_ (q₁ := q₁ + 1) (q₂ := q₂) (α ∘ finCongr (by omega)))) p₁
          (∑ i : Fin (q₁ + 2), _)) _ = _
    rw [map_sum, LinearMap.map_sum₂, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left, deRhamSecRes_comp_apply]
      dsimp only [T]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ i.castSucc.succAbove =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront, finCongr]
        by_cases hlt : r.castSucc < i.castSucc
        · have hlt' : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            change r.1 < i.1; exact hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          congr 1
        · have hge : i.castSucc ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            change i.1 ≤ r.1; exact hge
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (α ∘ (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack, finCongr]
        have hge : (⟨i.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
            (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
          change i.1 ≤ q₁ + r.1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        congr 1; apply Fin.ext; change q₁ + 1 + r.1 = (q₁ + r.1) + 1; omega
      exact congrArg ((-1 : ℤ) ^ i.1 • ·)
        (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
          (deRhamSecRes_cech_congr sX U.open_ x hf1 _ _)
          (deRhamSecRes_cech_congr sX U.open_ y hf2 _ _))
    · rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left, deRhamSecRes_comp_apply]
      dsimp only [M]
      have hval : (Fin.last (q₁ + 1)).1 = q₁ + 1 := rfl
      rw [hval]
      have hf1 : ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂) ∘ (Fin.last (q₁ + 1)).succAbove =
          (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r
        simp [awFront, finCongr, Fin.succAbove_last]
      have hf2 : (α ∘ finCongr (by omega)) ∘ awBack (q₁ + 1) q₂ =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp [awBack, finCongr]
      have hle1 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ (q₁ + 1) • ·)
        (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
          (deRhamSecRes_cech_congr sX U.open_ x hf1 _ hle1)
          (deRhamSecRes_cech_congr sX U.open_ y hf2 _ hle2))
  -- 2nd RHS term = `(-M) + (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, _⟩)`!
  have hR2 :
      (-1 : ℤ) ^ q₁ •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₁
            (x (α ∘ awFront q₁ (q₂ + 1))))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
            (cechDiff sX U.open_ p₂ q₂ y (α ∘ awBack q₁ (q₂ + 1)))) =
      (-M) + (∑ j : Fin (q₂ + 1), T ⟨q₁ + 1 + j.1, by omega⟩) := by
    change (-1 : ℤ) ^ q₁ • deRhamWedge K _ p₁ p₂ _
        (deRhamSecRes sX (opensInter_le_awBack U.open_ (q₁ := q₁) (q₂ := q₂ + 1) α) p₂
          (∑ j : Fin (q₂ + 2), _)) = _
    rw [map_sum, map_sum, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right, Fin.val_zero, pow_zero, one_zsmul,
          deRhamSecRes_comp_apply]
      dsimp only [M]
      have hsign : -((-1 : ℤ) ^ (q₁ + 1)) = (-1 : ℤ) ^ q₁ := by
        rw [pow_succ, mul_neg_one, neg_neg]
      rw [← neg_smul, hsign]
      have hf1 : α ∘ awFront q₁ (q₂ + 1) = (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) := by
        funext r; rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ (0 : Fin (q₂ + 2)).succAbove =
          (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) := by
        funext r
        simp only [Function.comp_apply, awBack, Fin.succAbove_zero, Fin.val_succ]
        congr 1; apply Fin.ext; change q₁ + (r.1 + 1) = q₁ + 1 + r.1; omega
      have hle1 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₁ + 1) => α ⟨r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨r.1, by omega⟩ hx
      have hle2 : opensInter U.open_ α ≤ opensInter U.open_ (fun r : Fin (q₂ + 1) => α ⟨q₁ + 1 + r.1, by omega⟩) :=
        fun _ hx => (mem_opensInter _ _ _).mpr fun r => opensInter_le U.open_ α ⟨q₁ + 1 + r.1, by omega⟩ hx
      exact congrArg ((-1 : ℤ) ^ q₁ • ·)
        (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
          (deRhamSecRes_cech_congr sX U.open_ x hf1 _ hle1)
          (deRhamSecRes_cech_congr sX U.open_ y hf2 _ hle2))
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right, ← mul_zsmul, ← pow_add,
          deRhamSecRes_comp_apply]
      dsimp only [T]
      have hsign : (-1 : ℤ) ^ (q₁ + j.succ.1) = (-1 : ℤ) ^ (q₁ + 1 + j.1) := by
        congr 1; simp [Fin.val_succ]; omega
      have hf1 : α ∘ awFront q₁ (q₂ + 1) =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awFront q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awFront]
        have hlt : (⟨r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
            (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
          change r.1 < q₁ + 1 + j.1; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      have hf2 : (α ∘ awBack q₁ (q₂ + 1)) ∘ j.succ.succAbove =
          (α ∘ (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)).succAbove) ∘ awBack q₁ q₂ := by
        funext r
        dsimp only [Function.comp_apply, awBack]
        by_cases hlt : r.castSucc < j.succ
        · have hlt' : (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc <
              (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) := by
            have hltv : r.1 < j.1 + 1 := hlt
            change q₁ + r.1 < q₁ + 1 + j.1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          rfl
        · have hge : j.succ ≤ r.castSucc := le_of_not_gt hlt
          have hge' : (⟨q₁ + 1 + j.1, by omega⟩ : Fin ((q₁ + q₂ + 1) + 1)) ≤
              (⟨q₁ + r.1, by omega⟩ : Fin (q₁ + q₂ + 1)).castSucc := by
            have hgev : j.1 + 1 ≤ r.1 := hge
            change q₁ + 1 + j.1 ≤ q₁ + r.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge']
          congr 1
      exact congrArg₂ (· • ·) hsign
        (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b)
          (deRhamSecRes_cech_congr sX U.open_ x hf1 _ _)
          (deRhamSecRes_cech_congr sX U.open_ y hf2 _ _))
  rw [hLHS, hLHS_split, hR1, hR2]
  have hadd : ∀ {G : Type u} [AddCommGroup G] (a b m : G), a + b = (a + m) + (-m + b) :=
    fun a b m => by abel
  exact hadd _ _ M

/-- Cupping with a Čech cocycle of a fixed form degree commutes with the
Čech differential up to the sign of its Čech degree. -/
theorem cechDiff_cechCupTerm_of_closed_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ : ℕ}
    (x : cechObj sX U.open_ p₁ q₁) (hx : cechDiff sX U.open_ p₁ q₁ x = 0)
    (y : cechObj sX U.open_ p₂ q₂) :
    cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂) (cechCupTerm sX U p₁ q₁ p₂ q₂ x y) =
      (-1 : ℤ) ^ q₁ • cechCupTerm sX U p₁ q₁ p₂ (q₂ + 1) x (cechDiff sX U.open_ p₂ q₂ y) := by
  let w : cechObj sX U.open_ (p₁ + p₂) (q₁ + q₂) := fun γ =>
    deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
      (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
      (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))
  change cechDiff sX U.open_ _ _ ((-1 : ℤ) ^ (q₁ * p₂) • w) = _
  rw [map_zsmul]
  funext α
  have h := awWedge_cechDiff sX U p₁ q₁ p₂ q₂ x y α
  have hzero (β) : cechDiff sX U.open_ p₁ q₁ x β = 0 := congrFun hx β
  rw [hzero, map_zero, map_zero, LinearMap.zero_apply, zero_add] at h
  have e := congrArg (fun z => (-1 : ℤ) ^ (q₁ * p₂) • z) h
  exact e.trans (smul_comm _ _ _)

/-- Transport a `p₁`-form to a `p₂`-form along `h : p₁ = p₂`. -/
private def castForm {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma castForm_deRhamMap {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule K A p₁) :
    deRhamMap f p₂ (castForm (K := K) h ω) = castForm (K := K) h (deRhamMap f p₁ ω) := by
  subst h; rfl

private lemma castForm_deRhamDiff {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ}
    (h : p₁ = p₂) (ω : deRhamModule K A p₁) :
    deRhamDiff K A p₂ (castForm (K := K) h ω) =
      castForm (K := K) (congrArg (· + 1) h) (deRhamDiff K A p₁ ω) := by
  subst h; rfl

/-- Single `(p₁, q₁, p₂, q₂)` summand of `cechCup` at `(p, q, α)` with `hp : p₁ + p₂ = p`
and `hq : q₁ + q₂ = q`. -/
private def cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm (K := K) hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCupPiece_zero_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq 0 y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ 0)
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = 0
  simp only [map_zero, LinearMap.zero_apply, smul_zero]

private lemma cechCupPiece_zero_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj sX U.open_ p₁ q₁)
    (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x 0 α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ 0))) = 0
  simp only [map_zero, smul_zero]

private lemma cechCupPiece_add_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x₁ x₂ : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq (x₁ + x₂) y α =
      cechCupPiece sX U hp hq x₁ y α + cechCupPiece sX U hp hq x₂ y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁
              (x₁ (γ ∘ awFront q₁ q₂) + x₂ (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))))) = _
  simp only [map_add, LinearMap.add_apply, smul_add]
  rfl

private lemma cechCupPiece_smul_left (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (r : K) (x : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq (r • x) y α = r • cechCupPiece sX U hp hq x y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  let A := Sec sX (U.inter γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (r • x (γ ∘ awFront q₁ q₂)))
            ω₂)) =
    r • ((-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)))
  rw [map_smul, ← algebraMap_smul A r ω₁, map_smul, LinearMap.smul_apply, algebraMap_smul,
      map_smul, map_smul, smul_comm]

private lemma cechCupPiece_add_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (x : cechObj sX U.open_ p₁ q₁)
    (y₁ y₂ : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x (y₁ + y₂) α =
      cechCupPiece sX U hp hq x y₁ α + cechCupPiece sX U hp hq x y₂ α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂
              (y₁ (γ ∘ awBack q₁ q₂) + y₂ (γ ∘ awBack q₁ q₂))))) = _
  simp only [map_add, smul_add]
  rfl

private lemma cechCupPiece_smul_right (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q) (r : K) (x : cechObj sX U.open_ p₁ q₁)
    (y : cechObj sX U.open_ p₂ q₂) (α : Fin (q + 1) → Fin U.m) :
    cechCupPiece sX U hp hq x (r • y) α = r • cechCupPiece sX U hp hq x y α := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  let A := Sec sX (U.inter γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  change (-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (r • y (γ ∘ awBack q₁ q₂))))) =
    r • ((-1 : ℤ) ^ (q₁ * p₂) •
      castForm (K := K) hp
        (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α (by omega))) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)))
  rw [map_smul, ← algebraMap_smul A r ω₂, map_smul, algebraMap_smul, map_smul, map_smul, smul_comm]

private lemma deRhamDiff_cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    deRhamDiff K (Sec sX (U.inter α)) p (cechCupPiece sX U hp hq x y α) =
      cechCupPiece sX U (by omega : (p₁ + 1) + p₂ = p + 1) hq
        (cechDeRhamDH sX U p₁ q₁ x) y α +
      (-1 : ℤ) ^ (p₁ + q₁) •
        cechCupPiece sX U (by omega : p₁ + (p₂ + 1) = p + 1) hq
          x (cechDeRhamDH sX U p₂ q₂ y) α := by
  subst hp; subst hq
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr rfl
  let A := Sec sX (opensInter U.open_ γ)
  let ω₁ : deRhamModule K A p₁ :=
    deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂))
  let ω₂ : deRhamModule K A p₂ :=
    deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))
  have hcast3 : castForm (K := K) (A := Sec sX (opensInter U.open_ α)) (rfl : p₁ + (p₂ + 1) = (p₁ + p₂) + 1) =
      LinearMap.id := rfl
  have hleib : deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂) =
      castForm (K := K) (Nat.succ_add p₁ p₂)
        (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂) +
      (-1 : ℤ) ^ p₁ • deRhamWedge K A p₁ (p₂ + 1) ω₁ (deRhamDiff K A p₂ ω₂) := by
    apply Subtype.ext
    have hcast_coe : ∀ (a b : ℕ) (hab : a = b) (η : deRhamModule K A a),
        (castForm (K := K) hab η).1 = η.1 := by
      intro a b hab η; subst hab; rfl
    change (deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂)).1 =
      (castForm (K := K) (Nat.succ_add p₁ p₂)
        (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂)).1 +
      ((-1 : ℤ) ^ p₁ • deRhamWedge K A p₁ (p₂ + 1) ω₁ (deRhamDiff K A p₂ ω₂)).1
    rw [hcast_coe]
    exact deRhamDiff_wedge K A p₁ p₂ ω₁ ω₂
  change deRhamDiff K (Sec sX (opensInter U.open_ α)) (p₁ + p₂)
      ((-1 : ℤ) ^ (q₁ * p₂) •
        deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂)
          (deRhamWedge K A p₁ p₂ ω₁ ω₂)) = _
  rw [map_zsmul, ← deRhamMap_diff (secRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)))]
  change (-1 : ℤ) ^ (q₁ * p₂) •
      deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
        (deRhamDiff K A (p₁ + p₂) (deRhamWedge K A p₁ p₂ ω₁ ω₂)) = _
  rw [hleib, map_add, smul_add, map_zsmul, smul_smul, ← pow_add]
  congr 1
  · have hd1 : deRhamDiff K A p₁ ω₁ =
        deRhamSecRes sX (opensInter_le_awFront U.open_ γ) (p₁ + 1)
          (cechDeRhamDH sX U p₁ q₁ x (γ ∘ awFront q₁ q₂)) :=
      (deRhamMap_diff (secRes sX (opensInter_le_awFront U.open_ γ)) p₁ (x (γ ∘ awFront q₁ q₂))).symm
    have heq : deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
        (castForm (K := K) (Nat.succ_add p₁ p₂)
          (deRhamWedge K A (p₁ + 1) p₂ (deRhamDiff K A p₁ ω₁) ω₂)) =
        castForm (K := K) (Nat.succ_add p₁ p₂)
          (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) ((p₁ + 1) + p₂)
            (deRhamWedge K A (p₁ + 1) p₂
              (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) (p₁ + 1)
                (cechDeRhamDH sX U p₁ q₁ x (γ ∘ awFront q₁ q₂))) ω₂)) := by
      rw [castForm_deRhamMap, hd1]
    rw [heq]
    rfl
  · have hd2 : deRhamDiff K A p₂ ω₂ =
        deRhamSecRes sX (opensInter_le_awBack U.open_ γ) (p₂ + 1)
          (cechDeRhamDH sX U p₂ q₂ y (γ ∘ awBack q₁ q₂)) :=
      (deRhamMap_diff (secRes sX (opensInter_le_awBack U.open_ γ)) p₂ (y (γ ∘ awBack q₁ q₂))).symm
    change (-1 : ℤ) ^ (q₁ * p₂ + p₁) •
        deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + p₂ + 1)
          (deRhamWedge K A p₁ (p₂ + 1) ω₁ (deRhamDiff K A p₂ ω₂)) =
      (-1 : ℤ) ^ (p₁ + q₁) • (-1 : ℤ) ^ (q₁ * (p₂ + 1)) •
        castForm (K := K) (rfl : p₁ + (p₂ + 1) = (p₁ + p₂) + 1)
          (deRhamSecRes sX (le_of_eq (opensInter_finCongr U.open_ α rfl)) (p₁ + (p₂ + 1))
            (deRhamWedge K A p₁ (p₂ + 1) ω₁
              (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) (p₂ + 1)
                (cechDeRhamDH sX U p₂ q₂ y (γ ∘ awBack q₁ q₂)))))
    rw [hcast3, LinearMap.id_apply, smul_smul, ← pow_add, hd2]
    have hpow : (-1 : ℤ) ^ (q₁ * p₂ + p₁) = (-1 : ℤ) ^ (p₁ + q₁ + q₁ * (p₂ + 1)) := by
      have h1 : p₁ + q₁ + q₁ * (p₂ + 1) = (q₁ * p₂ + p₁) + 2 * q₁ := by ring
      rw [h1, pow_add (-1 : ℤ) (q₁ * p₂ + p₁) (2 * q₁), pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow,
          mul_one]
    rw [hpow]
    rfl

private lemma cechDiff_cechCupPiece (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin ((q + 1) + 1) → Fin U.m) :
    (-1 : ℤ) ^ p • cechDiff sX U.open_ p q (cechCupPiece sX U hp hq x y) α =
      cechCupPiece sX U hp (by omega : (q₁ + 1) + q₂ = q + 1)
        ((-1 : ℤ) ^ p₁ • cechDiff sX U.open_ p₁ q₁ x) y α +
      (-1 : ℤ) ^ (p₁ + q₁) •
        cechCupPiece sX U hp (by omega : q₁ + (q₂ + 1) = q + 1)
          x ((-1 : ℤ) ^ p₂ • cechDiff sX U.open_ p₂ q₂ y) α := by
  subst hp; subst hq
  have hpiece_eq : cechCupPiece sX U rfl rfl x y =
      fun γ => (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂))) := by
    funext γ
    simp only [cechCupPiece, castForm, LinearMap.id_apply]
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    congr 1
  rw [hpiece_eq]
  have hpull : cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
      (fun γ => (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α =
      (-1 : ℤ) ^ (q₁ * p₂) •
        cechDiff sX U.open_ (p₁ + p₂) (q₁ + q₂)
          (fun γ => deRhamWedge K (Sec sX (opensInter U.open_ γ)) p₁ p₂
            (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
            (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))) α := by
    change ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂)
          ((-1 : ℤ) ^ (q₁ * p₂) • _) =
      (-1 : ℤ) ^ (q₁ * p₂) • ∑ k : Fin ((q₁ + q₂ + 1) + 1), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p₁ + p₂) _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_comm]
  rw [hpull, awWedge_cechDiff, smul_add, smul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · dsimp only [cechCupPiece, castForm]
    simp only [LinearMap.id_apply, deRhamMap_wedge, deRhamSecRes_comp_apply]
    change (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _ _ =
      (-1 : ℤ) ^ ((q₁ + 1) * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂
          (deRhamSecRes sX _ p₁
            ((-1 : ℤ) ^ p₁ • cechDiff sX U.open_ p₁ q₁ x ((α ∘ finCongr (by omega)) ∘ awFront (q₁ + 1) q₂)))
          _
    rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_left, ← mul_zsmul, ← mul_zsmul,
        ← pow_add, ← pow_add]
    have hsign : (-1 : ℤ) ^ ((p₁ + p₂) + q₁ * p₂) = (-1 : ℤ) ^ ((q₁ + 1) * p₂ + p₁) := by
      congr 1; ring
    exact congrArg₂ (· • ·) hsign
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b) rfl rfl)
  · dsimp only [cechCupPiece, castForm]
    simp only [LinearMap.id_apply, deRhamMap_wedge, deRhamSecRes_comp_apply]
    change (-1 : ℤ) ^ (p₁ + p₂) • (-1 : ℤ) ^ (q₁ * p₂) • (-1 : ℤ) ^ q₁ •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _ _ =
      (-1 : ℤ) ^ (p₁ + q₁) • (-1 : ℤ) ^ (q₁ * p₂) •
        deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ _
          (deRhamSecRes sX _ p₂
            ((-1 : ℤ) ^ p₂ • cechDiff sX U.open_ p₂ q₂ y ((α ∘ finCongr rfl) ∘ awBack q₁ (q₂ + 1))))
    rw [deRhamSecRes_zsmul, deRhamWedge_zsmul_right]
    exact zsmul_3_eq_of_eq
      (by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring)
      (congrArg₂ (fun a b => deRhamWedge K (Sec sX (opensInter U.open_ α)) p₁ p₂ a b) rfl rfl)

/-- Full Alexander–Whitney cup product on total Čech–de Rham cochains
`Tot^m(U) →ₗ[K] Tot^n(U) →ₗ[K] Tot^{m+n}(U)`. -/
def cechCup (U : FinAffineCover X) (m n : ℕ) :
    (cechDeRhamBicomplex sX U).totObj m →ₗ[K]
      (cechDeRhamBicomplex sX U).totObj n →ₗ[K]
        (cechDeRhamBicomplex sX U).totObj (m + n) :=
  LinearMap.mk₂ K
    (fun x y p q h α =>
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0)
    (fun x₁ x₂ y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₁ p₁.1 (m - p₁.1) ⟨by omega⟩ + x₂ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₁ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) +
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x₂ p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_add_left sX U _ _ _ _ _ α
      · exact (add_zero 0).symm)
    (fun r x y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (r • x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        r • ∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_smul_left sX U _ _ r _ _ α
      · exact (smul_zero r).symm)
    (fun x y₁ y₂ => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₁ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩ +
                y₂ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₁ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) +
        (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y₂ (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_add_right sX U _ _ _ _ _ α
      · exact (add_zero 0).symm)
    (fun r x y => by
      funext p q h α
      change (∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (r • y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0) =
        r • ∑ p₁ : Fin (p + 1),
          if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
              (p := p) (q := q) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
          else 0
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      split_ifs with hq₁
      · exact cechCupPiece_smul_right sX U _ _ r _ _ α
      · exact (smul_zero r).symm)

private def totDH (U : FinAffineCover X) (m : ℕ) (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) :=
  fun p q h =>
    match p with
    | 0 => 0
    | p' + 1 => cechDeRhamDH sX U p' q (x p' q ⟨by have := h.down; omega⟩)

private def totDV (U : FinAffineCover X) (m : ℕ) (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) :=
  fun p q h =>
    match q with
    | 0 => 0
    | q' + 1 => (-1 : ℤ) ^ p • cechDiff sX U.open_ p q' (x p q' ⟨by have := h.down; omega⟩)

private lemma totD_eq_totDH_add_totDV (U : FinAffineCover X) (m : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) :
    (cechDeRhamBicomplex sX U).totD m x = totDH sX U m x + totDV sX U m x := by
  funext p q h
  have hd : p + q = m + 1 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [KBicomplex.totD_zero_succ]
      change cechDiff sX U.open_ 0 q' (x 0 q' ⟨by omega⟩) =
        (0 : cechObj sX U.open_ 0 (q' + 1)) + (-1 : ℤ) ^ 0 • cechDiff sX U.open_ 0 q' (x 0 q' ⟨by omega⟩)
      conv_rhs => rw [zero_add, pow_zero, one_zsmul]
  | succ p' =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      change cechDeRhamDH sX U p' 0 (x p' 0 ⟨by omega⟩) =
        cechDeRhamDH sX U p' 0 (x p' 0 ⟨by omega⟩) + (0 : cechObj sX U.open_ (p' + 1) 0)
      conv_rhs => rw [add_zero]
    | succ q' =>
      rw [KBicomplex.totD_succ_succ]
      rfl

/-- Degree transport on `totObj` along `a = b` (proof-irrelevant `PLift` reindexing). -/
private def totObjCast (U : FinAffineCover X) {a b : ℕ} (hab : a = b) :
    (cechDeRhamBicomplex sX U).totObj a ≃ₗ[K] (cechDeRhamBicomplex sX U).totObj b where
  toFun x p q h := x p q ⟨h.down.trans hab.symm⟩
  invFun x p q h := x p q ⟨h.down.trans hab⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Graded Leibniz Rule for `cechCup`:**
`d(x ⌣ y) = (d x) ⌣ y + (-1)^m • x ⌣ (d y)` on total Čech–de Rham cochains! -/
theorem cechCup_totD (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n) :
    (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n ((cechDeRhamBicomplex sX U).totD m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x ((cechDeRhamBicomplex sX U).totD n y) := by
  rw [totD_eq_totDH_add_totDV, totD_eq_totDH_add_totDV sX U m x, totD_eq_totDH_add_totDV sX U n y,
      map_add, LinearMap.add_apply, map_add, map_add, smul_add]
  have hH : totDH sX U (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n (totDH sX U m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x (totDH sX U n y) := by
    funext p q h α
    have hd : p + q = m + n + 1 := h.down
    cases p with
    | zero =>
      change (0 : deRhamSec sX (U.inter α) 0) =
        (∑ p₁ : Fin 1, _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin 1, _
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 : (if hq₁ : 0 ≤ m + 1 ∧ m + 1 - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m + 1 - 0) (p₂ := 0 - 0) (q₂ := q - (m + 1 - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (totDH sX U m x 0 (m + 1 - 0) ⟨by omega⟩) (y (0 - 0) (q - (m + 1 - 0)) ⟨by omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_left sX U _ _ _ α
        · rfl
      have h2 : (if hq₁ : 0 ≤ m ∧ m - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m - 0) (p₂ := 0 - 0) (q₂ := q - (m - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (x 0 (m - 0) ⟨by omega⟩) (totDH sX U n y (0 - 0) (q - (m - 0)) ⟨by omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_right sX U _ _ _ α
        · rfl
      dsimp only [Fin.val_zero]
      change (0 : deRhamSec sX (U.inter α) 0) =
        (if hq₁ : 0 ≤ m + 1 ∧ m + 1 - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m + 1 - 0) (p₂ := 0 - 0) (q₂ := q - (m + 1 - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (totDH sX U m x 0 (m + 1 - 0) ⟨by omega⟩) (y (0 - 0) (q - (m + 1 - 0)) ⟨by omega⟩) α
          else 0) +
        (-1 : ℤ) ^ m •
        (if hq₁ : 0 ≤ m ∧ m - 0 ≤ q then
          cechCupPiece sX U (p₁ := 0) (q₁ := m - 0) (p₂ := 0 - 0) (q₂ := q - (m - 0))
            (p := 0) (q := q) (by omega) (by omega)
            (x 0 (m - 0) ⟨by omega⟩) (totDH sX U n y (0 - 0) (q - (m - 0)) ⟨by omega⟩) α
          else 0)
      rw [h1, h2, smul_zero, add_zero]
    | succ p' =>
      change deRhamDiff K _ p' (∑ p₁ : Fin (p' + 1), _) =
        (∑ p₁ : Fin (p' + 2), _) + (-1 : ℤ) ^ m • (∑ p₁ : Fin (p' + 2), _)
      rw [map_sum]
      conv_rhs =>
        arg 1
        rw [Fin.sum_univ_succ]
      conv_rhs =>
        arg 2
        arg 2
        rw [Fin.sum_univ_castSucc]
      have hzero1 : (if hq₁ : (0 : Fin (p' + 2)).1 ≤ m + 1 ∧ m + 1 - (0 : Fin (p' + 2)).1 ≤ q then
          cechCupPiece sX U (p₁ := (0 : Fin (p' + 2)).1) (q₁ := m + 1 - (0 : Fin (p' + 2)).1)
            (p₂ := p' + 1 - (0 : Fin (p' + 2)).1) (q₂ := q - (m + 1 - (0 : Fin (p' + 2)).1))
            (p := p' + 1) (q := q)
            (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero] at hq₁ ⊢; omega)
            (totDH sX U m x (0 : Fin (p' + 2)).1 (m + 1 - (0 : Fin (p' + 2)).1) ⟨by simp⟩)
            (y (p' + 1 - (0 : Fin (p' + 2)).1) (q - (m + 1 - (0 : Fin (p' + 2)).1))
              ⟨by simp only [Fin.val_zero] at hq₁ ⊢; omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · exact cechCupPiece_zero_left sX U _ _ _ α
        · rfl
      have hzero2 : (if hq₁ : (Fin.last (p' + 1)).1 ≤ m ∧ m - (Fin.last (p' + 1)).1 ≤ q then
          cechCupPiece sX U (p₁ := (Fin.last (p' + 1)).1) (q₁ := m - (Fin.last (p' + 1)).1)
            (p₂ := p' + 1 - (Fin.last (p' + 1)).1) (q₂ := q - (m - (Fin.last (p' + 1)).1))
            (p := p' + 1) (q := q)
            (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last] at hq₁ ⊢; omega)
            (x (Fin.last (p' + 1)).1 (m - (Fin.last (p' + 1)).1) ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩)
            (totDH sX U n y (p' + 1 - (Fin.last (p' + 1)).1) (q - (m - (Fin.last (p' + 1)).1))
              ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩) α
          else 0) = 0 := by
        split_ifs with hq₁
        · have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : (Fin.last (p' + 1)).1 + r = p' + 1),
              cechCupPiece sX U hp'
                (by simp only [Fin.val_last] at hq₁ ⊢; omega :
                  (m - (Fin.last (p' + 1)).1) + (q - (m - (Fin.last (p' + 1)).1)) = q)
                (x (Fin.last (p' + 1)).1 (m - (Fin.last (p' + 1)).1)
                  ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩)
                (totDH sX U n y r (q - (m - (Fin.last (p' + 1)).1))
                  ⟨by simp only [Fin.val_last] at hq₁ ⊢; omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
          exact hz (p' + 1 - (Fin.last (p' + 1)).1) (by simp only [Fin.val_last]; omega) _
        · rfl
      rw [hzero1, hzero2, zero_add, add_zero, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      have hiff1 : (p₁.succ.1 ≤ m + 1 ∧ m + 1 - p₁.succ.1 ≤ q) ↔ (p₁.1 ≤ m ∧ m - p₁.1 ≤ q) := by
        simp only [Fin.val_succ]; omega
      have hiff2 : (p₁.castSucc.1 ≤ m ∧ m - p₁.castSucc.1 ≤ q) ↔ (p₁.1 ≤ m ∧ m - p₁.1 ≤ q) := by
        simp only [Fin.val_castSucc]
      by_cases hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q
      · have hq₁' := hiff1.mpr hq₁
        have hq₁'' := hiff2.mpr hq₁
        rw [dite_eq_left hq₁, dite_eq_left hq₁', dite_eq_left hq₁'']
        let x1 : cechObj sX U.open_ p₁.1 (m - p₁.1) := x p₁.1 (m - p₁.1) ⟨by omega⟩
        let y1 : cechObj sX U.open_ (p' - p₁.1) (q - (m - p₁.1)) :=
          y (p' - p₁.1) (q - (m - p₁.1)) ⟨by omega⟩
        change deRhamDiff K (Sec sX (U.inter α)) p'
            (cechCupPiece sX U (by omega : p₁.1 + (p' - p₁.1) = p')
              (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q) x1 y1 α) = _
        rw [deRhamDiff_cechCupPiece sX U _ _ x1 y1 α]
        have hsign : (-1 : ℤ) ^ (p₁.1 + (m - p₁.1)) = (-1 : ℤ) ^ m := by
          congr 1; omega
        rw [hsign]
        congr 1
        · dsimp only [Fin.val_succ]
          have hsub : m + 1 - (p₁.1 + 1) = m - p₁.1 := by omega
          have hp2 : p' + 1 - (p₁.1 + 1) = p' - p₁.1 := by omega
          have hpiece1 : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ = m - p₁.1) (hk₂ : k₂ = p' - p₁.1)
              (hp' : (p₁.1 + 1) + k₂ = p' + 1) (hq' : k₁ + (q - k₁) = q),
              cechCupPiece sX U hp' hq'
                (totDH sX U m x (p₁.1 + 1) k₁ ⟨by omega⟩)
                (y k₂ (q - k₁) ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : (p₁.1 + 1) + (p' - p₁.1) = p' + 1)
                (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                (cechDeRhamDH sX U p₁.1 (m - p₁.1) x1) y1 α := by
            intro k₁ k₂ hk₁ hk₂ hp' hq'; subst hk₁; subst hk₂; rfl
          exact (hpiece1 (m + 1 - (p₁.1 + 1)) (p' + 1 - (p₁.1 + 1)) hsub hp2 _ _).symm
        · dsimp only [Fin.val_castSucc]
          have hp2 : p' + 1 - p₁.1 = (p' - p₁.1) + 1 := by omega
          have hpiece : ∀ (k : ℕ) (hk : k = p' - p₁.1 + 1) (hp' : p₁.1 + k = p' + 1),
              cechCupPiece sX U hp' (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                x1 (totDH sX U n y k (q - (m - p₁.1)) ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p' - p₁.1 + 1) = p' + 1)
                (by omega : (m - p₁.1) + (q - (m - p₁.1)) = q)
                x1 (cechDeRhamDH sX U (p' - p₁.1) (q - (m - p₁.1)) y1) α := by
            intro k hk hp'; subst hk; rfl
          exact congrArg ((-1 : ℤ) ^ m • ·) (hpiece (p' + 1 - p₁.1) hp2 _).symm
      · have hn1 := mt hiff1.mp hq₁
        have hn2 := mt hiff2.mp hq₁
        rw [dite_eq_right hq₁, dite_eq_right hn1, dite_eq_right hn2, map_zero, smul_zero, add_zero]
  have hV : totDV sX U (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n) (cechCup sX U (m + 1) n (totDV sX U m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x (totDV sX U n y) := by
    funext p q h α
    have hd : p + q = m + n + 1 := h.down
    cases q with
    | zero =>
      change (0 : deRhamSec sX (U.inter α) p) =
        (∑ p₁ : Fin (p + 1), _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin (p + 1), _
      have h1 : ∀ p₁ : Fin (p + 1),
          (if hq₁ : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ 0 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m + 1 - p₁.1) (p₂ := p - p₁.1)
              (q₂ := 0 - (m + 1 - p₁.1)) (p := p) (q := 0) (by omega) (by omega)
              (totDV sX U m x p₁.1 (m + 1 - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (0 - (m + 1 - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
        intro p₁
        split_ifs with hq₁
        · have hq0 : m + 1 - p₁.1 = 0 := by omega
          have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : r + (0 - r) = 0),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hp'
                (totDV sX U m x p₁.1 r ⟨by omega⟩) (y (p - p₁.1) (0 - r) ⟨by omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_left sX U _ _ _ α
          exact hz (m + 1 - p₁.1) hq0 _
        · rfl
      have h2 : ∀ p₁ : Fin (p + 1),
          (if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ 0 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
              (q₂ := 0 - (m - p₁.1)) (p := p) (q := 0) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (totDV sX U n y (p - p₁.1) (0 - (m - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
        intro p₁
        split_ifs with hq₁
        · have hq0 : 0 - (m - p₁.1) = 0 := by omega
          have hz : ∀ (r : ℕ) (hr : r = 0) (hp' : (m - p₁.1) + r = 0),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hp'
                (x p₁.1 (m - p₁.1) ⟨by omega⟩) (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α = 0 := by
            intro r hr hp'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
          exact hz (0 - (m - p₁.1)) hq0 _
        · rfl
      rw [Finset.sum_eq_zero fun p₁ _ => h1 p₁, Finset.sum_eq_zero fun p₁ _ => h2 p₁,
          smul_zero, add_zero]
    | succ q' =>
      change (-1 : ℤ) ^ p • cechDiff sX U.open_ p q' (fun γ => ∑ p₁ : Fin (p + 1), _) α =
        (∑ p₁ : Fin (p + 1), _) + (-1 : ℤ) ^ m • ∑ p₁ : Fin (p + 1), _
      have hdiff_sum : cechDiff sX U.open_ p q'
          (fun γ => ∑ p₁ : Fin (p + 1),
            if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' then
              cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
                (q₂ := q' - (m - p₁.1)) (by omega) (by omega)
                (x p₁.1 (m - p₁.1) ⟨by omega⟩) (y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩) γ
            else 0) α =
          ∑ p₁ : Fin (p + 1),
            if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' then
              cechDiff sX U.open_ p q'
                (cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
                  (q₂ := q' - (m - p₁.1)) (by omega) (by omega)
                  (x p₁.1 (m - p₁.1) ⟨by omega⟩) (y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩)) α
            else 0 := by
        change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face U.open_ α k) p (∑ p₁ : Fin (p + 1), _) = _
        simp_rw [map_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        split_ifs with hq₁
        · rfl
        · exact Finset.sum_eq_zero fun k _ => by rw [map_zero, smul_zero]
      rw [hdiff_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases h1 : p₁.1 ≤ m ∧ m - p₁.1 ≤ q'
      · have h2 : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ q' + 1 := by omega
        have h3 : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' + 1 := by omega
        rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
        let x1 : cechObj sX U.open_ p₁.1 (m - p₁.1) := x p₁.1 (m - p₁.1) ⟨by omega⟩
        let y1 : cechObj sX U.open_ (p - p₁.1) (q' - (m - p₁.1)) :=
          y (p - p₁.1) (q' - (m - p₁.1)) ⟨by omega⟩
        change (-1 : ℤ) ^ p • cechDiff sX U.open_ p q'
            (cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
              (by omega : (m - p₁.1) + (q' - (m - p₁.1)) = q') x1 y1) α = _
        rw [cechDiff_cechCupPiece sX U _ _ x1 y1 α]
        have hsign : (-1 : ℤ) ^ (p₁.1 + (m - p₁.1)) = (-1 : ℤ) ^ m := by
          congr 1; omega
        rw [hsign]
        congr 1
        · have hq1 : m + 1 - p₁.1 = (m - p₁.1) + 1 := by omega
          have hq2 : q' + 1 - (m + 1 - p₁.1) = q' - (m - p₁.1) := by omega
          have hz : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ = (m - p₁.1) + 1) (hr₂ : r₂ = q' - (m - p₁.1))
              (hq' : r₁ + r₂ = q' + 1),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                (totDV sX U m x p₁.1 r₁ ⟨by omega⟩) (y (p - p₁.1) r₂ ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
                (by omega : (m - p₁.1 + 1) + (q' - (m - p₁.1)) = q' + 1)
                ((-1 : ℤ) ^ p₁.1 • cechDiff sX U.open_ p₁.1 (m - p₁.1) x1) y1 α := by
            intro r₁ r₂ hr₁ hr₂ hq'; subst hr₁; subst hr₂; rfl
          exact (hz (m + 1 - p₁.1) (q' + 1 - (m + 1 - p₁.1)) hq1 hq2 _).symm
        · have hq2 : q' + 1 - (m - p₁.1) = (q' - (m - p₁.1)) + 1 := by omega
          have hz : ∀ (r : ℕ) (hr : r = (q' - (m - p₁.1)) + 1) (hq' : (m - p₁.1) + r = q' + 1),
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                x1 (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α =
              cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p)
                (by omega : (m - p₁.1) + (q' - (m - p₁.1) + 1) = q' + 1)
                x1 ((-1 : ℤ) ^ (p - p₁.1) • cechDiff sX U.open_ (p - p₁.1) (q' - (m - p₁.1)) y1) α := by
            intro r hr hq'; subst hr; rfl
          exact congrArg ((-1 : ℤ) ^ m • ·) (hz (q' + 1 - (m - p₁.1)) hq2 _).symm
      · rw [dite_eq_right h1, smul_zero]
        have hr1 : (if hq₁ : p₁.1 ≤ m + 1 ∧ m + 1 - p₁.1 ≤ q' + 1 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m + 1 - p₁.1) (p₂ := p - p₁.1)
              (q₂ := q' + 1 - (m + 1 - p₁.1)) (p := p) (q := q' + 1) (by omega) (by omega)
              (totDV sX U m x p₁.1 (m + 1 - p₁.1) ⟨by omega⟩)
              (y (p - p₁.1) (q' + 1 - (m + 1 - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
          split_ifs with h2
          · have hq0 : m + 1 - p₁.1 = 0 := by omega
            have hz : ∀ (r : ℕ) (hr : r = 0) (hq' : r + (q' + 1 - r) = q' + 1),
                cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                  (totDV sX U m x p₁.1 r ⟨by omega⟩) (y (p - p₁.1) (q' + 1 - r) ⟨by omega⟩) α = 0 := by
              intro r hr hq'; subst hr; exact cechCupPiece_zero_left sX U _ _ _ α
            exact hz (m + 1 - p₁.1) hq0 _
          · rfl
        have hr2 : (if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q' + 1 then
            cechCupPiece sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
              (q₂ := q' + 1 - (m - p₁.1)) (p := p) (q := q' + 1) (by omega) (by omega)
              (x p₁.1 (m - p₁.1) ⟨by omega⟩)
              (totDV sX U n y (p - p₁.1) (q' + 1 - (m - p₁.1)) ⟨by omega⟩) α else 0) = 0 := by
          split_ifs with h3
          · have hq0 : q' + 1 - (m - p₁.1) = 0 := by omega
            have hz : ∀ (r : ℕ) (hr : r = 0) (hq' : (m - p₁.1) + r = q' + 1),
                cechCupPiece sX U (by omega : p₁.1 + (p - p₁.1) = p) hq'
                  (x p₁.1 (m - p₁.1) ⟨by omega⟩) (totDV sX U n y (p - p₁.1) r ⟨by omega⟩) α = 0 := by
              intro r hr hq'; subst hr; exact cechCupPiece_zero_right sX U _ _ _ α
            exact hz (q' + 1 - (m - p₁.1)) hq0 _
          · rfl
        rw [hr1, hr2, smul_zero, add_zero]
  rw [hH, hV]
  exact add_add_add_comm _ _ _ _

/-- Naturality of `cechCup` under `pullbackChainMap` (hence also under `refinementMap`). -/
lemma cechCup_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamBicomplex sY V).totObj m)
    (y : (cechDeRhamBicomplex sY V).totObj n) :
    (pullbackChainMap hf U V ρ hρ).f (Int.ofNat (m + n)) (cechCup sY V m n x y) =
      cechCup sX U m n
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat n) y) := by
  funext p q h α
  have hd : p + q = m + n := h.down
  have hα : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) :=
    fun x hx => (mem_opensInter _ _ _).mpr fun k => hρ (α k) (opensInter_le U.open_ α k hx)
  change deRhamMap (secPullback hf hα) p (∑ p₁ : Fin (p + 1), _) = ∑ p₁ : Fin (p + 1), _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  split_ifs with hq₁
  · dsimp only [cechCupPiece]
    rw [map_zsmul, castForm_deRhamMap]
    congr 2
    have hq_eq : (m - p₁.1) + (q - (m - p₁.1)) + 1 = q + 1 := by omega
    let γU : Fin ((m - p₁.1) + (q - (m - p₁.1)) + 1) → Fin U.m := α ∘ finCongr hq_eq
    let γV : Fin ((m - p₁.1) + (q - (m - p₁.1)) + 1) → Fin V.m := (ρ ∘ α) ∘ finCongr hq_eq
    have hγU : U.inter α ≤ U.inter γU := le_of_eq (opensInter_finCongr U.open_ α hq_eq)
    have hγV : V.inter (ρ ∘ α) ≤ V.inter γV := le_of_eq (opensInter_finCongr V.open_ (ρ ∘ α) hq_eq)
    have hfrontU : U.inter γU ≤ U.inter (γU ∘ awFront (m - p₁.1) (q - (m - p₁.1))) :=
      opensInter_le_awFront U.open_ γU
    have hbackU : U.inter γU ≤ U.inter (γU ∘ awBack (m - p₁.1) (q - (m - p₁.1))) :=
      opensInter_le_awBack U.open_ γU
    have hfrontV : V.inter γV ≤ V.inter (γV ∘ awFront (m - p₁.1) (q - (m - p₁.1))) :=
      opensInter_le_awFront V.open_ γV
    have hbackV : V.inter γV ≤ V.inter (γV ∘ awBack (m - p₁.1) (q - (m - p₁.1))) :=
      opensInter_le_awBack V.open_ γV
    have hpb_front : U.inter (γU ∘ awFront (m - p₁.1) (q - (m - p₁.1))) ≤
        f ⁻¹ᵁ V.inter (γV ∘ awFront (m - p₁.1) (q - (m - p₁.1))) :=
      fun x hx => (mem_opensInter _ _ _).mpr fun k => hρ _ (opensInter_le U.open_ _ k hx)
    have hpb_back : U.inter (γU ∘ awBack (m - p₁.1) (q - (m - p₁.1))) ≤
        f ⁻¹ᵁ V.inter (γV ∘ awBack (m - p₁.1) (q - (m - p₁.1))) :=
      fun x hx => (mem_opensInter _ _ _).mpr fun k => hρ _ (opensInter_le U.open_ _ k hx)
    change deRhamMap (secPullback hf hα) (p₁.1 + (p - p₁.1))
        (deRhamSecRes sY hγV (p₁.1 + (p - p₁.1))
          (deRhamWedge K (Sec sY (V.inter γV)) p₁.1 (p - p₁.1)
            (deRhamSecRes sY hfrontV p₁.1 (x p₁.1 (m - p₁.1) ⟨by omega⟩ (γV ∘ awFront _ _)))
            (deRhamSecRes sY hbackV (p - p₁.1)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by omega⟩ (γV ∘ awBack _ _))))) =
      deRhamSecRes sX hγU (p₁.1 + (p - p₁.1))
        (deRhamWedge K (Sec sX (U.inter γU)) p₁.1 (p - p₁.1)
          (deRhamSecRes sX hfrontU p₁.1
            (deRhamMap (secPullback hf hpb_front) p₁.1
              (x p₁.1 (m - p₁.1) ⟨by omega⟩ (γV ∘ awFront _ _))))
          (deRhamSecRes sX hbackU (p - p₁.1)
            (deRhamMap (secPullback hf hpb_back) (p - p₁.1)
              (y (p - p₁.1) (q - (m - p₁.1)) ⟨by omega⟩ (γV ∘ awBack _ _)))))
    rw [deRhamMap_wedge, deRhamMap_wedge, deRhamMap_wedge]
    refine congrArg₂ (fun a b => deRhamWedge K (Sec sX (U.inter α)) p₁.1 (p - p₁.1) a b) ?_ ?_
    · change ((deRhamMap (secPullback hf hα) p₁.1).comp
          ((deRhamSecRes sY hγV p₁.1).comp (deRhamSecRes sY hfrontV p₁.1))) _ =
        ((deRhamSecRes sX hγU p₁.1).comp
          ((deRhamSecRes sX hfrontU p₁.1).comp (deRhamMap (secPullback hf hpb_front) p₁.1))) _
      simp only [deRhamSecRes, ← deRhamMap_comp]
      refine congrArg (fun φ => deRhamMap φ p₁.1 _) ?_
      ext a
      change (Y.presheaf.map (homOfLE hfrontV).op ≫
          Y.presheaf.map (homOfLE hγV).op ≫ f.appLE (V.inter (ρ ∘ α)) (U.inter α) hα).hom a =
        (f.appLE _ _ hpb_front ≫
          X.presheaf.map (homOfLE hfrontU).op ≫ X.presheaf.map (homOfLE hγU).op).hom a
      simp [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    · change ((deRhamMap (secPullback hf hα) (p - p₁.1)).comp
          ((deRhamSecRes sY hγV (p - p₁.1)).comp (deRhamSecRes sY hbackV (p - p₁.1)))) _ =
        ((deRhamSecRes sX hγU (p - p₁.1)).comp
          ((deRhamSecRes sX hbackU (p - p₁.1)).comp (deRhamMap (secPullback hf hpb_back) (p - p₁.1)))) _
      simp only [deRhamSecRes, ← deRhamMap_comp]
      refine congrArg (fun φ => deRhamMap φ (p - p₁.1) _) ?_
      ext a
      change (Y.presheaf.map (homOfLE hbackV).op ≫
          Y.presheaf.map (homOfLE hγV).op ≫ f.appLE (V.inter (ρ ∘ α)) (U.inter α) hα).hom a =
        (f.appLE _ _ hpb_back ≫
          X.presheaf.map (homOfLE hbackU).op ≫ X.presheaf.map (homOfLE hγU).op).hom a
      simp [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · exact map_zero _

/-- Bilinear cup product on Čech–de Rham cohomology `H^m(C(U)) →ₗ[K] H^n(C(U)) →ₗ[K] H^{m+n}(C(U))`. -/
def cechCupH (U : FinAffineCover X) (m n : ℕ) :
    (cechDeRhamComplex sX U).H (Int.ofNat m) →ₗ[K]
      (cechDeRhamComplex sX U).H (Int.ofNat n) →ₗ[K]
        (cechDeRhamComplex sX U).H (Int.ofNat (m + n)) :=
  Submodule.liftQ _
    { toFun := fun x =>
        Submodule.liftQ _
          { toFun := fun y =>
              KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat (m + n))
                (cechCup sX U m n x.1 y.1) (by
                  let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
                  let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
                  change (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x0 y0) = 0
                  have hx : (cechDeRhamBicomplex sX U).totD m x0 = 0 := x.2
                  have hy : (cechDeRhamBicomplex sX U).totD n y0 = 0 := y.2
                  rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero,
                      smul_zero, add_zero])
            map_add' := fun y₁ y₂ => by
              change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_add]
              congr 1; apply Subtype.ext; exact map_add (cechCup sX U m n x.1) y₁.1 y₂.1
            map_smul' := fun r y => by
              change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
              rw [← Submodule.Quotient.mk_smul]
              congr 1; apply Subtype.ext; exact map_smul (cechCup sX U m n x.1) r y.1 }
          (by
            intro y hy
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            cases n with
            | zero =>
              obtain ⟨z, hz⟩ := hy
              have hz0 : z = PUnit.unit := rfl
              subst hz0
              let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
              let y0 : (cechDeRhamBicomplex sX U).totObj 0 := y.1
              have hy0 : y0 = 0 := by
                have h0 : (cechDeRhamComplex sX U).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
                rw [h0] at hz; exact hz.symm
              have hc0 : cechCup sX U m 0 x0 y0 = 0 := by rw [hy0, map_zero]
              have hcyc : (⟨cechCup sX U m 0 x0 y0, by
                  change (cechDeRhamBicomplex sX U).totD (m + 0) (cechCup sX U m 0 x0 y0) = 0
                  rw [hc0, map_zero]⟩ : (cechDeRhamComplex sX U).cycles (Int.ofNat (m + 0))) = 0 :=
                Subtype.ext hc0
              change (⟨cechCup sX U m 0 x0 y0, _⟩ :
                  (cechDeRhamComplex sX U).cycles (Int.ofNat (m + 0))) ∈
                (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + 0))
              rw [hcyc]
              exact Submodule.zero_mem _
            | succ n' =>
              obtain ⟨y', hy'⟩ :=
                (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) n' y.1).mp hy
              let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
              let y0 : (cechDeRhamBicomplex sX U).totObj (n' + 1) := y.1
              let y'0 : (cechDeRhamBicomplex sX U).totObj n' := y'
              change (cechDeRhamBicomplex sX U).totD n' y'0 = y0 at hy'
              refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) (m + n') _).mpr
                ⟨(-1 : ℤ) ^ m • cechCup sX U m n' x0 y'0, ?_⟩
              change (cechDeRhamBicomplex sX U).totD (m + n')
                  ((-1 : ℤ) ^ m • cechCup sX U m n' x0 y'0) = cechCup sX U m (n' + 1) x0 y0
              have hx : (cechDeRhamBicomplex sX U).totD m x0 = 0 := x.2
              rw [map_zsmul, cechCup_totD, hx, map_zero, LinearMap.zero_apply, map_zero, zero_add,
                  smul_smul, ← pow_add, ← two_mul, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow,
                  one_zsmul, hy'])
      map_add' := fun x₁ x₂ => by
        refine LinearMap.ext fun ycls => ?_
        induction ycls using Submodule.Quotient.induction_on with | H y =>
        change Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ =
          Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ +
          Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_add (cechCup sX U m n) x₁.1 x₂.1) y.1
      map_smul' := fun r x => by
        refine LinearMap.ext fun ycls => ?_
        induction ycls using Submodule.Quotient.induction_on with | H y =>
        simp only [LinearMap.smul_apply, RingHom.id_apply]
        change Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ =
          r • Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_smul (cechCup sX U m n) r x.1) y.1 }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun ycls => ?_
      induction ycls using Submodule.Quotient.induction_on with | H y =>
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases m with
      | zero =>
        obtain ⟨z, hz⟩ := hx
        have hz0 : z = PUnit.unit := rfl
        subst hz0
        let x0 : (cechDeRhamBicomplex sX U).totObj 0 := x.1
        let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
        have hx0 : x0 = 0 := by
          have h0 : (cechDeRhamComplex sX U).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
          rw [h0] at hz; exact hz.symm
        have hc0 : cechCup sX U 0 n x0 y0 = 0 := by rw [hx0, map_zero, LinearMap.zero_apply]
        have hcyc : (⟨cechCup sX U 0 n x0 y0, by
            change (cechDeRhamBicomplex sX U).totD (0 + n) (cechCup sX U 0 n x0 y0) = 0
            rw [hc0, map_zero]⟩ : (cechDeRhamComplex sX U).cycles (Int.ofNat (0 + n))) = 0 :=
          Subtype.ext hc0
        change (⟨cechCup sX U 0 n x0 y0, _⟩ :
            (cechDeRhamComplex sX U).cycles (Int.ofNat (0 + n))) ∈
          (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (0 + n))
        rw [hcyc]
        exact Submodule.zero_mem _
      | succ m' =>
        obtain ⟨x', hx'⟩ :=
          (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) m' x.1).mp hx
        let x0 : (cechDeRhamBicomplex sX U).totObj (m' + 1) := x.1
        let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
        let x'0 : (cechDeRhamBicomplex sX U).totObj m' := x'
        change (cechDeRhamBicomplex sX U).totD m' x'0 = x0 at hx'
        have hstep : m' + 1 + n = (m' + n) + 1 := Nat.succ_add m' n
        have hmem : totObjCast sX U hstep (cechCup sX U (m' + 1) n x0 y0) ∈
            (cechDeRhamComplex sX U).boundaries (Int.ofNat ((m' + n) + 1)) := by
          refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) (m' + n) _).mpr
            ⟨cechCup sX U m' n x'0 y0, ?_⟩
          change (cechDeRhamBicomplex sX U).totD (m' + n) (cechCup sX U m' n x'0 y0) =
            totObjCast sX U hstep (cechCup sX U (m' + 1) n x0 y0)
          have hy : (cechDeRhamBicomplex sX U).totD n y0 = 0 := y.2
          rw [cechCup_totD, hy, map_zero, smul_zero, add_zero, hx']
        -- Transport membership across `hstep : m' + 1 + n = (m' + n) + 1`
        have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (w : (cechDeRhamBicomplex sX U).totObj k₁),
            totObjCast sX U hk w ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat k₂) →
            w ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat k₁) := by
          intro k₁ k₂ hk w hw; subst hk; exact hw
        exact htr (m' + 1 + n) ((m' + n) + 1) hstep (cechCup sX U (m' + 1) n x0 y0) hmem)

lemma cechCupH_mkH (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (hx : (cechDeRhamBicomplex sX U).totD m x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj n) (hy : (cechDeRhamBicomplex sX U).totD n y = 0) :
    cechCupH sX U m n
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat m) x hx)
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat n) y hy) =
      KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat (m + n)) (cechCup sX U m n x y) (by
        change (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) = 0
        rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero,
            add_zero]) :=
  rfl

lemma cechCupH_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamComplex sY V).H (Int.ofNat m))
    (y : (cechDeRhamComplex sY V).H (Int.ofNat n)) :
    (pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat (m + n)) (cechCupH sY V m n x y) =
      cechCupH sX U m n
        ((pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat n) y) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCup_pullback sX hf U V ρ hρ m n x.1 y.1

/-- Canonical cup product on `H_dR sX hX` (independent of cover!). -/
def H_dR_cup [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (m n : ℕ) :
    H_dR sX hX (Int.ofNat m) →ₗ[K] H_dR sX hX (Int.ofNat n) →ₗ[K]
      H_dR sX hX (Int.ofNat (m + n)) :=
  cechCupH sX (Classical.choice hX) m n

private lemma coverIso_H_dR_equiv [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U W : FinAffineCover X) (n : ℤ) (z : (cechDeRhamComplex sX U).H n) :
    coverIso sX (Classical.choice hX) W n (H_dR_equiv sX hX U n z) = coverIso sX U W n z := by
  rw [H_dR_equiv]
  exact LinearEquiv.congr_fun (coverIso_trans sX U (Classical.choice hX) W n) z

/-- `H_dR_cup` agrees with `cechCupH` on ANY finite affine cover `U` of `X`! -/
lemma H_dR_cup_eq_cechCupH [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (m n : ℕ)
    (x : H_dR sX hX (Int.ofNat m)) (y : H_dR sX hX (Int.ofNat n)) :
    H_dR_cup sX hX m n x y =
      H_dR_equiv sX hX U (Int.ofNat (m + n))
        (cechCupH sX U m n
          ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
          ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)) := by
  let W := (Classical.choice hX).interCover U
  have h1 := cechCupH_pullback sX (f := 𝟙 X) (Category.id_comp sX) W (Classical.choice hX)
    ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U) m n x y
  have h2 := cechCupH_pullback sX (f := 𝟙 X) (Category.id_comp sX) W U
    ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U) m n
    ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
    ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)
  change (refinementMap sX (Classical.choice hX) W
        ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _
      (cechCupH sX (Classical.choice hX) m n x y) =
    cechCupH sX W m n
      ((refinementMap sX (Classical.choice hX) W
          ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _ x)
      ((refinementMap sX (Classical.choice hX) W
          ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _ y) at h1
  change (refinementMap sX U W
        ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _
      (cechCupH sX U m n _ _) =
    cechCupH sX W m n
      ((refinementMap sX U W
          ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _ _)
      ((refinementMap sX U W
          ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _ _) at h2
  simp only [refinementMap_mapH_eq_coverIso, LinearEquiv.coe_coe] at h1 h2
  apply (coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))).injective
  have hx : coverIso sX U W (Int.ofNat m) ((H_dR_equiv sX hX U (Int.ofNat m)).symm x) =
      coverIso sX (Classical.choice hX) W (Int.ofNat m) x := by
    rw [← coverIso_H_dR_equiv, LinearEquiv.apply_symm_apply]
  have hy : coverIso sX U W (Int.ofNat n) ((H_dR_equiv sX hX U (Int.ofNat n)).symm y) =
      coverIso sX (Classical.choice hX) W (Int.ofNat n) y := by
    rw [← coverIso_H_dR_equiv, LinearEquiv.apply_symm_apply]
  change coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))
      (cechCupH sX (Classical.choice hX) m n x y) =
    coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))
      (H_dR_equiv sX hX U (Int.ofNat (m + n))
        (cechCupH sX U m n
          ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
          ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)))
  rw [coverIso_H_dR_equiv]
  exact h1.trans ((congrArg₂ (fun a b => cechCupH sX W m n a b) hx.symm hy.symm).trans h2.symm)

/-- Pullback respects cup products: `f^*(x ⌣ y) = f^*(x) ⌣ f^*(y)`! -/
lemma H_dR_pullback_cup {Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (m n : ℕ) (x : H_dR sY hY (Int.ofNat m)) (y : H_dR sY hY (Int.ofNat n)) :
    H_dR_pullback hf hX hY (Int.ofNat (m + n)) (H_dR_cup sY hY m n x y) =
      H_dR_cup sX hX m n
        (H_dR_pullback hf hX hY (Int.ofNat m) x)
        (H_dR_pullback hf hX hY (Int.ofNat n) y) := by
  let V := Classical.choice hY
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hX f V
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat (m + n)),
      H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat m),
      H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat n),
      H_dR_cup_eq_cechCupH sX hX U m n, H_dR_cup_eq_cechCupH sY hY V m n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact cechCupH_pullback sX hf U V ρ hρ m n _ _

end CupProduct

/-! ## Part 2: Char-0 Alternating Čech–de Rham Subcomplex & Retraction -/

section AlternatingCech

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Helper: `opensInter V (α ∘ σ) = opensInter V α` for any permutation `σ`. -/
lemma opensInter_comp_perm {m q : ℕ} (V : Fin m → X.Opens) (α : Fin (q + 1) → Fin m)
    (σ : Equiv.Perm (Fin (q + 1))) :
    opensInter V (α ∘ σ) = opensInter V α := by
  apply Opens.ext; ext x
  change x ∈ opensInter V (α ∘ σ) ↔ x ∈ opensInter V α
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩

/-- Explicit permutation `shiftZero k : Perm (Fin (q + 2))` sending `0 ↦ k` and
`j.succ ↦ k.succAbove j`, with sign `(-1)^k`. -/
def shiftZero {q : ℕ} : Fin (q + 2) → Equiv.Perm (Fin (q + 2)) := fun k =>
  Fin.induction 1 (fun k' acc => Equiv.swap k'.castSucc k'.succ * acc) k

lemma shiftZero_zero {q : ℕ} (k : Fin (q + 2)) : shiftZero k 0 = k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap k'.castSucc k'.succ (shiftZero k'.castSucc 0) = k'.succ
    rw [ih, Equiv.swap_apply_left]

lemma shiftZero_succ {q : ℕ} (k : Fin (q + 2)) (j : Fin (q + 1)) :
    shiftZero k j.succ = k.succAbove j := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap k'.castSucc k'.succ (shiftZero k'.castSucc j.succ) = k'.succ.succAbove j
    rw [ih]
    by_cases h1 : j.castSucc < k'.castSucc
    · have h2 : j.castSucc < k'.succ := lt_trans h1 Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      have hne1 : j.castSucc ≠ k'.castSucc := ne_of_lt h1
      have hne2 : j.castSucc ≠ k'.succ := ne_of_lt h2
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · by_cases h2 : j = k'
      · subst h2
        rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, Equiv.swap_apply_right]
      · have hgt : k' < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have hle1 : k'.castSucc ≤ j.castSucc := le_of_lt hgt
        have hle2 : k'.succ ≤ j.castSucc := by
          change k'.1 + 1 ≤ j.1; exact hgt
        rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2]
        have hne1 : j.succ ≠ k'.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : j.succ ≠ k'.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

lemma sign_shiftZero {q : ℕ} (k : Fin (q + 2)) :
    (Equiv.Perm.sign (shiftZero k) : ℤ) = (-1 : ℤ) ^ k.1 := by
  induction k using Fin.induction with
  | zero => simp [shiftZero]
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, map_mul, Units.val_mul]
    have hne : k'.castSucc ≠ k'.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [Equiv.Perm.sign_swap hne]
    change (-1 : ℤ) * (Equiv.Perm.sign (shiftZero k'.castSucc) : ℤ) = (-1 : ℤ) ^ (k'.1 + 1)
    rw [ih, Fin.val_castSucc, pow_succ, mul_comm]

/-- Extending a permutation `σ : Perm (Fin (q + 1))` to `Perm (Fin (q + 2))` fixing `0`. -/
def extendZero {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) : Equiv.Perm (Fin (q + 2)) where
  toFun := Fin.cases 0 (fun j => (σ j).succ)
  invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

lemma extendZero_mul {q : ℕ} (σ τ : Equiv.Perm (Fin (q + 1))) :
    extendZero (σ * τ) = extendZero σ * extendZero τ := by
  ext i; refine Fin.cases rfl (fun j => rfl) i

lemma sign_extendZero {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) :
    Equiv.Perm.sign (extendZero σ) = Equiv.Perm.sign σ := by
  -- Use induction via swaps (`Equiv.Perm.swap_induction_on`)!
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : extendZero (1 : Equiv.Perm (Fin (q + 1))) = 1 := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [extendZero_mul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hxy]
    have hsw : extendZero (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
      refine Equiv.ext fun i => ?_
      refine Fin.cases ?_ ?_ i
      · change (0 : Fin (q + 2)) = Equiv.swap x.succ y.succ 0
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      · intro j
        change (Equiv.swap x y j).succ = Equiv.swap x.succ y.succ j.succ
        by_cases hx : j = x
        · subst hx; simp
        · by_cases hy : j = y
          · subst hy; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hx hy,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hx)
                  (Fin.succ_injective _ |>.ne hy)]
    rw [hsw, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy)]

/-- Explicit bijection `Perm (Fin (q+2)) × Fin (q+2) ≃ (Fin (q+2) × Perm (Fin (q+1))) × Fin (q+2)`
factoring `τ = shiftZero (τ k) * extendZero σ * (shiftZero k)⁻¹`! -/
def permFaceEquiv (q : ℕ) :
    Equiv.Perm (Fin (q + 2)) × Fin (q + 2) ≃
      (Fin (q + 2) × Equiv.Perm (Fin (q + 1))) × Fin (q + 2) where
  toFun := fun ⟨τ, k⟩ =>
    let l := τ k
    let ρ := (shiftZero l)⁻¹ * τ * shiftZero k
    let h0 : ρ 0 = 0 := by
      simp only [ρ, Equiv.Perm.mul_apply, shiftZero_zero]
      exact (shiftZero l).symm_apply_eq.mpr (shiftZero_zero l).symm
    let σ : Equiv.Perm (Fin (q + 1)) :=
      { toFun := fun j => (ρ j.succ).pred (by
          intro hz
          have := ρ.injective (hz.trans h0.symm)
          exact Fin.succ_ne_zero j this)
        invFun := fun j => (ρ⁻¹ j.succ).pred (by
          intro hz
          have h0' : ρ⁻¹ 0 = 0 := ρ.symm_apply_eq.mpr h0.symm
          have := ρ⁻¹.injective (hz.trans h0'.symm)
          exact Fin.succ_ne_zero j this)
        left_inv := fun j => by
          have hne : ρ j.succ ≠ 0 := fun hz => Fin.succ_ne_zero j (ρ.injective (hz.trans h0.symm))
          have h1 : ((ρ j.succ).pred hne).succ = ρ j.succ := Fin.succ_pred _ _
          ext; simp [h1]
        right_inv := fun j => by
          have h0' : ρ⁻¹ 0 = 0 := ρ.symm_apply_eq.mpr h0.symm
          have hne : ρ⁻¹ j.succ ≠ 0 := fun hz => Fin.succ_ne_zero j (ρ⁻¹.injective (hz.trans h0'.symm))
          have _ : ((ρ⁻¹ j.succ).pred hne).succ = ρ⁻¹ j.succ := Fin.succ_pred _ _
          ext; simp }
    ((l, σ), k)
  invFun := fun ⟨⟨l, σ⟩, k⟩ => (shiftZero l * extendZero σ * (shiftZero k)⁻¹, k)
  left_inv := fun ⟨τ, k⟩ => by
    refine Prod.ext ?_ rfl
    refine Equiv.ext fun i => ?_
    simp only [Equiv.Perm.mul_apply]
    let j := (shiftZero k)⁻¹ i
    have hi : i = shiftZero k j := ((shiftZero k).apply_symm_apply i).symm
    have hinvj : (shiftZero k)⁻¹ (shiftZero k j) = j := by
      simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hi, hinvj]
    refine Fin.cases ?_ ?_ j
    · simp only [extendZero, Equiv.coe_fn_mk, Fin.cases_zero, shiftZero_zero]
    · intro r
      have hsr : shiftZero (τ k) ((shiftZero (τ k))⁻¹ (τ (shiftZero k r.succ))) =
          τ (shiftZero k r.succ) := by
        change (shiftZero (τ k) * (shiftZero (τ k))⁻¹) (τ (shiftZero k r.succ)) = _
        rw [mul_inv_cancel]; rfl
      simp only [extendZero, Equiv.coe_fn_mk, Fin.cases_succ, Fin.succ_pred, hsr]
  right_inv := fun ⟨⟨l, σ⟩, k⟩ => by
    have hl : (shiftZero l * extendZero σ * (shiftZero k)⁻¹) k = l := by
      simp only [Equiv.Perm.mul_apply]
      have hk : (shiftZero k)⁻¹ k = 0 := (shiftZero k).symm_apply_eq.mpr (shiftZero_zero k).symm
      rw [hk]
      exact shiftZero_zero l
    refine Prod.ext (Prod.ext hl ?_) rfl
    refine Equiv.ext fun r => ?_
    simp only [Equiv.coe_fn_mk]
    have hρ : (shiftZero l)⁻¹ * (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k =
        extendZero σ := by
      group
    change (((shiftZero ((shiftZero l * extendZero σ * (shiftZero k)⁻¹) k))⁻¹ *
        (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k) r.succ).pred _ = σ r
    have hρ' : (shiftZero ((shiftZero l * extendZero σ * (shiftZero k)⁻¹) k))⁻¹ *
        (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k = extendZero σ := by
      rw [hl]; exact hρ
    apply Fin.succ_injective
    rw [Fin.succ_pred, hρ']
    rfl

lemma permFaceEquiv_face (q : ℕ) (τ : Equiv.Perm (Fin (q + 2))) (k : Fin (q + 2)) :
    let p := permFaceEquiv q (τ, k)
    (τ : Fin (q + 2) → Fin (q + 2)) ∘ k.succAbove = p.1.1.succAbove ∘ p.1.2 := by
  intro p
  have hinv := (permFaceEquiv q).left_inv (τ, k)
  have hτ : τ = shiftZero p.1.1 * extendZero p.1.2 * (shiftZero k)⁻¹ :=
    (congrArg Prod.fst hinv).symm
  funext r
  rw [Function.comp_apply, Function.comp_apply, hτ]
  simp only [Equiv.Perm.mul_apply]
  have hinvk : (shiftZero k)⁻¹ (shiftZero k r.succ) = r.succ := by
    simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  rw [← shiftZero_succ k r, hinvk]
  exact shiftZero_succ p.1.1 (p.1.2 r)

lemma permFaceEquiv_sign (q : ℕ) (τ : Equiv.Perm (Fin (q + 2))) (k : Fin (q + 2)) :
    let p := permFaceEquiv q (τ, k)
    (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ k.1 =
      (-1 : ℤ) ^ p.1.1.1 * (Equiv.Perm.sign p.1.2 : ℤ) := by
  intro p
  have hinv := (permFaceEquiv q).left_inv (τ, k)
  have hτ : τ = shiftZero p.1.1 * extendZero p.1.2 * (shiftZero k)⁻¹ :=
    (congrArg Prod.fst hinv).symm
  rw [hτ, map_mul, map_mul, map_inv, sign_extendZero]
  simp only [Units.val_mul]
  have hinv_s : (((Equiv.Perm.sign (shiftZero k))⁻¹ : ℤˣ) : ℤ) = (-1 : ℤ) ^ k.1 := by
    have h1 : (Equiv.Perm.sign (shiftZero k))⁻¹ = Equiv.Perm.sign (shiftZero k) :=
      Int.units_inv_eq_self _
    rw [h1, sign_shiftZero]
  rw [sign_shiftZero, hinv_s, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      mul_one]

/-- Alternating Čech condition on a degree-`(p, q)` cochain. -/
def IsAltCech {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ} (c : cechObj sX V p q) : Prop :=
  (∀ α : Fin (q + 1) → Fin m, ¬ Function.Injective α → c α = 0) ∧
  (∀ (α : Fin (q + 1) → Fin m) (σ : Equiv.Perm (Fin (q + 1))),
    c (α ∘ σ) = (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (c α))

/-- Alternating Čech cochains as a `K`-submodule of `cechObj sX V p q`. -/
def cechAltSubmodule {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    Submodule K (cechObj sX V p q) where
  carrier := {c | IsAltCech sX V c}
  zero_mem' := ⟨fun _ _ => rfl, fun α σ => by
    change (0 : deRhamSec sX (opensInter V (α ∘ σ)) p) =
      (Equiv.Perm.sign σ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p 0
    simp only [map_zero, smul_zero]⟩
  add_mem' := fun {c₁ c₂} h₁ h₂ =>
    ⟨fun α hni => by change c₁ α + c₂ α = 0; rw [h₁.1 α hni, h₂.1 α hni, add_zero],
     fun α σ => by
       change c₁ (α ∘ σ) + c₂ (α ∘ σ) =
         (Equiv.Perm.sign σ : ℤ) •
           deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (c₁ α + c₂ α)
       rw [map_add, smul_add, h₁.2 α σ, h₂.2 α σ]⟩
  smul_mem' := fun r {c} hc =>
    ⟨fun α hni => by change r • c α = 0; rw [hc.1 α hni, smul_zero],
     fun α σ => by
       change r • c (α ∘ σ) =
         (Equiv.Perm.sign σ : ℤ) •
           deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (r • c α)
       rw [map_smul, hc.2 α σ, smul_comm]⟩

omit [CharZero K] in
/-- Strict vanishing of alternating Čech cochains in degree `q ≥ m` (pigeonhole!). -/
theorem cechAltSubmodule_subsingleton_of_ge {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ)
    (hq : m ≤ q) : Subsingleton (cechAltSubmodule sX V p q) := by
  refine ⟨fun c₁ c₂ => Subtype.ext (funext fun α => ?_)⟩
  have hni : ¬ Function.Injective α := fun hinj => by
    have hcard := Fintype.card_le_of_injective α hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [c₁.2.1 α hni, c₂.2.1 α hni]

/-- Char-0 antisymmetrization projector `Alt : C^q(V, Ω^p) →ₗ[K] C^q(V, Ω^p)`. -/
def cechAltProj {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cechObj sX V p q →ₗ[K] cechObj sX V p q where
  toFun c α :=
    (((q + 1).factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ))
  map_add' c₁ c₂ := by
    funext α
    change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₁ (α ∘ σ) + c₂ (α ∘ σ)) =
      (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₁ (α ∘ σ)) +
      (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₂ (α ∘ σ))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    funext α
    change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (r • c (α ∘ σ)) =
      r • ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)))
    rw [smul_comm r (((q + 1).factorial : K)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_comm]

lemma cechAltProj_isAlt {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX V p q) :
    IsAltCech sX V (cechAltProj sX V p q c) := by
  have hperm : ∀ (α : Fin (q + 1) → Fin m) (τ : Equiv.Perm (Fin (q + 1))),
      cechAltProj sX V p q c (α ∘ τ) = (Equiv.Perm.sign τ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) := by
    intro α τ
    change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ τ) σ).symm) p (c ((α ∘ τ) ∘ σ)) =
      (Equiv.Perm.sign τ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
        ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
          (Equiv.Perm.sign σ : ℤ) •
            deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)))
    rw [map_smul, smul_comm (Equiv.Perm.sign τ : ℤ) (((q + 1).factorial : K)⁻¹)]
    congr 1
    rw [map_sum, Finset.smul_sum]
    -- Reindex `σ ↦ τ * σ` (`Equiv.mulLeft τ`)!
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    change (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ τ) σ).symm) p (c ((α ∘ τ) ∘ σ)) =
      (Equiv.Perm.sign τ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
        ((Equiv.Perm.sign (τ * σ) : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α (τ * σ)).symm) p (c (α ∘ ⇑(τ * σ))))
    rw [map_zsmul, deRhamSecRes_comp_apply, smul_smul, map_mul, Units.val_mul, ← mul_assoc]
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hsq, one_mul]
    congr 1
  refine ⟨fun α hni => ?_, hperm⟩
  -- If `α` is not injective, pick `i ≠ j` with `α i = α j`; swapping `i, j` negates `Alt c α`!
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  let τ : Equiv.Perm (Fin (q + 1)) := Equiv.swap i j
  have hcomp : α ∘ τ = α := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp [τ, hij]
    · by_cases h2 : k = j
      · subst h2; simp [τ, hij]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1 := hperm α τ
  rw [Equiv.Perm.sign_swap hne] at h1
  have h2 : cechAltProj sX V p q c (α ∘ τ) =
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) := by
    have hle := deRhamSecRes_cech_congr sX V (cechAltProj sX V p q c) hcomp
      (le_refl _) (le_of_eq (opensInter_comp_perm V α τ))
    simpa [deRhamSecRes_id] using hle
  rw [h2] at h1
  have h3 : (2 : K) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
      (cechAltProj sX V p q c α) = 0 := by
    rw [two_smul]
    change deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) =
      (-1 : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) at h1
    rw [neg_one_zsmul] at h1
    exact eq_neg_iff_add_eq_zero.mp h1
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h4 : deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
      (cechAltProj sX V p q c α) = 0 := (smul_eq_zero.mp h3).resolve_left h2ne
  have h5 := congrArg (deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p) h4
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h5

lemma cechAltProj_of_isAlt {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ)
    (c : cechObj sX V p q) (hc : IsAltCech sX V c) :
    cechAltProj sX V p q c = c := by
  funext α
  change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α
  have hterm : ∀ σ : Equiv.Perm (Fin (q + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α := by
    intro σ
    rw [hc.2 α σ, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply,
        smul_smul]
    have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_zsmul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- `Alt` commutes with `cechDiff` (`Alt (δ c) = δ (Alt c)`) via `permFaceEquiv`! -/
lemma cechAltProj_comm_cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (cechAltProj sX V p (q + 1)).comp (cechDiff sX V p q) =
      (cechDiff sX V p q).comp (cechAltProj sX V p q) := by
  refine LinearMap.ext fun c => ?_
  funext α
  change (((q + 2).factorial : K)⁻¹) •
      ∑ τ : Equiv.Perm (Fin (q + 2)), (Equiv.Perm.sign τ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face V (α ∘ τ) k) p (c ((α ∘ τ) ∘ k.succAbove))) =
    ∑ l : Fin (q + 2), (-1 : ℤ) ^ l.1 •
      deRhamSecRes sX (opensInter_le_face V α l) p
        ((((q + 1).factorial : K)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
            deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ l.succAbove) σ).symm) p
              (c ((α ∘ l.succAbove) ∘ σ)))
  -- Push sums and scalars inside on LHS (keeping `fac⁻¹` outside the sum) and apply `permFaceEquiv q`!
  let F : Equiv.Perm (Fin (q + 2)) × Fin (q + 2) → deRhamSec sX (opensInter V α) p :=
    fun tk => ((Equiv.Perm.sign tk.1 : ℤ) * (-1 : ℤ) ^ tk.2.1) •
      deRhamSecRes sX ((le_of_eq (opensInter_comp_perm V α tk.1).symm).trans
        (opensInter_le_face V (α ∘ tk.1) tk.2)) p (c ((α ∘ tk.1) ∘ tk.2.succAbove))
  let G : Fin (q + 2) × Equiv.Perm (Fin (q + 1)) → deRhamSec sX (opensInter V α) p :=
    fun ls => ((-1 : ℤ) ^ ls.1.1 * (Equiv.Perm.sign ls.2 : ℤ)) •
      deRhamSecRes sX ((opensInter_le_face V α ls.1).trans
        (le_of_eq (opensInter_comp_perm V (α ∘ ls.1.succAbove) ls.2).symm)) p
          (c ((α ∘ ls.1.succAbove) ∘ ls.2))
  have hLHS : ∑ τ : Equiv.Perm (Fin (q + 2)), (Equiv.Perm.sign τ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face V (α ∘ τ) k) p (c ((α ∘ τ) ∘ k.succAbove))) =
      ∑ tk : Equiv.Perm (Fin (q + 2)) × Fin (q + 2), F tk := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, deRhamSecRes_comp_apply, smul_smul]
  rw [hLHS]
  have hbij : ∑ tk : Equiv.Perm (Fin (q + 2)) × Fin (q + 2), F tk =
      ∑ lsk : (Fin (q + 2) × Equiv.Perm (Fin (q + 1))) × Fin (q + 2), G lsk.1 :=
    Fintype.sum_equiv (permFaceEquiv q) F (fun lsk => G lsk.1) fun ⟨τ, k⟩ => by
      dsimp only [F, G]
      rw [permFaceEquiv_sign q τ k]
      congr 1
      have hcomp : (α ∘ τ) ∘ k.succAbove =
          (α ∘ (permFaceEquiv q (τ, k)).1.1.succAbove) ∘ (permFaceEquiv q (τ, k)).1.2 := by
        rw [Function.comp_assoc, Function.comp_assoc, permFaceEquiv_face q τ k]
      exact deRhamSecRes_cech_congr sX V c hcomp _ _
  rw [hbij, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have hfac : (((q + 2).factorial : K)⁻¹) * ((q + 2 : ℕ) : K) = (((q + 1).factorial : K)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((q + 2 : ℕ) : K)⁻¹), mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), mul_one]
  rw [hfac, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs =>
    rw [map_smul, smul_comm ((-1 : ℤ) ^ l.1) (((q + 1).factorial : K)⁻¹), map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by
    simp only [G, map_zsmul, deRhamSecRes_comp_apply, smul_smul]

omit [CharZero K] in
/-- `Alt` preserves `deRhamDiff` (`d (Alt c) = Alt (d c)`). -/
lemma cechAltProj_comm_deRhamDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX V p q)
    (α : Fin (q + 1) → Fin m) :
    deRhamDiff K (Sec sX (opensInter V α)) p (cechAltProj sX V p q c α) =
      cechAltProj sX V (p + 1) q (fun γ => deRhamDiff K (Sec sX (opensInter V γ)) p (c γ)) α := by
  change deRhamDiff K (Sec sX (opensInter V α)) p
      ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ))) =
    (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) (p + 1)
        (deRhamDiff K (Sec sX (opensInter V (α ∘ σ))) p (c (α ∘ σ)))
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by rw [map_zsmul, deRhamMap_diff]

/-- Alternating Čech–de Rham bicomplex of a finite affine cover `U` over a char-0 field `K`. -/
def cechAltBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := cechAltSubmodule sX U.open_ p q
  dH p q :=
    { toFun := fun c => ⟨cechDeRhamDH sX U p q c.1, by
        have hEq : cechAltProj sX U.open_ (p + 1) q (cechDeRhamDH sX U p q c.1) =
            cechDeRhamDH sX U p q c.1 := by
          funext α
          change cechAltProj sX U.open_ (p + 1) q
              (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p (c.1 γ)) α = _
          rw [← cechAltProj_comm_deRhamDiff sX U.open_ p q c.1 α,
              cechAltProj_of_isAlt sX U.open_ p q c.1 c.2]
          rfl
        rw [← hEq]
        exact cechAltProj_isAlt sX U.open_ (p + 1) q _⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cechDeRhamDH sX U p q) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDeRhamDH sX U p q) r c.1) }
  dV p q :=
    { toFun := fun c => ⟨cechDiff sX U.open_ p q c.1, by
        have hEq : cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q c.1) =
            cechDiff sX U.open_ p q c.1 := by
          have hc := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) c.1
          simpa [cechAltProj_of_isAlt sX U.open_ p q c.1 c.2] using hc
        rw [← hEq]
        exact cechAltProj_isAlt sX U.open_ p (q + 1) _⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cechDiff sX U.open_ p q) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDiff sX U.open_ p q) r c.1) }
  dH_dH p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dH_dH p q) c.1)
  dV_dV p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dV_dV p q) c.1)
  comm p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).comm p q) c.1)

/-- The alternating Čech–de Rham total complex `Tot(C•_alt(U, Ω•))`. -/
def cechAltComplex (U : FinAffineCover X) : KComplex.{u, u} K :=
  (cechAltBicomplex sX U).tot

/-- Inclusion chain map `Tot(C•_alt(U, Ω•)) → Tot(C•(U, Ω•))`. -/
def cechAltIncl (U : FinAffineCover X) :
    KChainMap (cechAltComplex sX U) (cechDeRhamComplex sX U) where
  f := fun n => match n with
    | Int.ofNat m =>
      { toFun := fun c p q h => (c p q h).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => LinearMap.ext fun c => by
      funext p q h
      cases p <;> cases q <;> rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Retraction chain map `Alt : Tot(C•(U, Ω•)) → Tot(C•_alt(U, Ω•))`. -/
def cechAltRetract (U : FinAffineCover X) :
    KChainMap (cechDeRhamComplex sX U) (cechAltComplex sX U) where
  f := fun n => match n with
    | Int.ofNat m =>
      { toFun := fun c p q h => ⟨cechAltProj sX U.open_ p q (c p q h),
          cechAltProj_isAlt sX U.open_ p q (c p q h)⟩
        map_add' := fun _ _ => by
          funext p q h; exact Subtype.ext (map_add (cechAltProj sX U.open_ p q) _ _)
        map_smul' := fun r c => by
          funext p q h; exact Subtype.ext (map_smul (cechAltProj sX U.open_ p q) r (c p q h)) }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => LinearMap.ext fun (c : (cechDeRhamBicomplex sX U).totObj m) => by
      funext p q h
      have hdp : p + q = m + 1 := h.down
      apply Subtype.ext
      let g : (cechAltBicomplex sX U).totObj m := fun p' q' h' =>
        ⟨cechAltProj sX U.open_ p' q' (c p' q' h'),
          cechAltProj_isAlt sX U.open_ p' q' (c p' q' h')⟩
      change ((cechAltBicomplex sX U).totD m g p q h).1 =
        cechAltProj sX U.open_ p q ((cechDeRhamBicomplex sX U).totD m c p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          exact (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ 0 q') _).symm
      | succ p' =>
        cases q with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          funext α
          exact cechAltProj_comm_deRhamDiff sX U.open_ p' 0 (c p' 0 ⟨by omega⟩) α
        | succ q' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
          funext α
          let c1 : cechObj sX U.open_ p' (q' + 1) := c p' (q' + 1) ⟨by omega⟩
          let c2 : cechObj sX U.open_ (p' + 1) q' := c (p' + 1) q' ⟨by omega⟩
          change deRhamDiff K _ p' (cechAltProj sX U.open_ p' (q' + 1) c1 α) +
              (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) q'
                (cechAltProj sX U.open_ (p' + 1) q' c2) α =
            cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (cechDeRhamDH sX U p' (q' + 1) c1 +
                (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) q' c2) α
          rw [map_add, map_zsmul]
          change _ = cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p' (c1 γ)) α +
            (-1 : ℤ) ^ (p' + 1) • cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (cechDiff sX U.open_ (p' + 1) q' c2) α
          have h1 := cechAltProj_comm_deRhamDiff sX U.open_ p' (q' + 1) c1 α
          have h2 := congrFun (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ (p' + 1) q') c2) α
          change cechAltProj sX U.open_ (p' + 1) (q' + 1) (cechDiff sX U.open_ (p' + 1) q' c2) α =
            cechDiff sX U.open_ (p' + 1) q' (cechAltProj sX U.open_ (p' + 1) q' c2) α at h2
          rw [h1, h2]
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h; apply Subtype.ext
      change (0 : cechObj sX U.open_ p q) = cechAltProj sX U.open_ p q 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma cechAltRetract_comp_incl (U : FinAffineCover X) :
    (cechAltRetract sX U).comp (cechAltIncl sX U) = KChainMap.id (cechAltComplex sX U) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h
    exact Subtype.ext (cechAltProj_of_isAlt sX U.open_ p q (c p q h).1 (c p q h).2)

omit [CharZero K] in
lemma cechAltProj_zero_eq_id {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) (c : cechObj sX V p 0) :
    cechAltProj sX V p 0 c = c := by
  funext α
  change (((0 + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin 1),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α
  have huniq : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ =>
    Equiv.ext fun i => Subsingleton.elim _ _
  have hsum : ∑ σ : Equiv.Perm (Fin 1),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
    · simp only [map_one, Units.val_one, one_zsmul]
      have hid : α ∘ (1 : Equiv.Perm (Fin 1)) = α := rfl
      simpa [deRhamSecRes_id] using
        deRhamSecRes_cech_congr sX V c hid (le_of_eq (opensInter_comp_perm V α 1).symm) (le_refl _)
    · intro σ _ hne; exact absurd (huniq σ) hne
    · intro h; exact absurd (Finset.mem_univ 1) h
  rw [hsum]
  simp

lemma isAltCech_zero {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) (c : cechObj sX V p 0) :
    IsAltCech sX V c := by
  rw [← cechAltProj_zero_eq_id sX V p c]
  exact cechAltProj_isAlt sX V p 0 c

private lemma cechAltDiff_mem {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ)
    (c : cechAltSubmodule sX V p q) :
    cechDiff sX V p q c.1 ∈ cechAltSubmodule sX V p (q + 1) := by
  have h := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX V p q) c.1
  change cechAltProj sX V p (q + 1) (cechDiff sX V p q c.1) =
    cechDiff sX V p q (cechAltProj sX V p q c.1) at h
  rw [cechAltProj_of_isAlt sX V p q c.1 c.2] at h
  exact h ▸ cechAltProj_isAlt sX V p (q + 1) (cechDiff sX V p q c.1)

private def cechAltDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cechAltSubmodule sX V p q →ₗ[K] cechAltSubmodule sX V p (q + 1) :=
  (cechDiff sX V p q).restrict fun _ hc => cechAltDiff_mem sX V p q ⟨_, hc⟩

private lemma cechAltDiff_comp {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (cechAltDiff sX V p (q + 1)).comp (cechAltDiff sX V p q) = 0 :=
  LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun (cechDiff_comp_cechDiff sX V p q) c.1)

/-- Pure alternating Čech complex `C•_alt(V, Ω^p)` in fixed form degree `p`, for any finite open
family `V`. -/
def cechAltPureComplex {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) : KComplex.{u, u} K :=
  KComplex.ofNat (fun q => cechAltSubmodule sX V p q)
    (fun q => cechAltDiff sX V p q)
    (fun q => cechAltDiff_comp sX V p q)

def cechAltPureIncl {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) :
    KChainMap (cechAltPureComplex sX V p) (cechCohomComplex sX V p) where
  f := fun n => match n with
    | Int.ofNat q => (cechAltSubmodule sX V p q).subtype
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat _ => LinearMap.ext fun _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

def cechAltPureRetract {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) :
    KChainMap (cechCohomComplex sX V p) (cechAltPureComplex sX V p) where
  f := fun n => match n with
    | Int.ofNat q =>
      { toFun := fun c => ⟨cechAltProj sX V p q c, cechAltProj_isAlt sX V p q c⟩
        map_add' := fun _ _ => Subtype.ext (map_add (cechAltProj sX V p q) _ _)
        map_smul' := fun r c => Subtype.ext (map_smul (cechAltProj sX V p q) r c) }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat q => LinearMap.ext fun c => Subtype.ext
        (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX V p q) c).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (by
        change (0 : cechObj sX V p 0) = cechAltProj sX V p 0 0; exact (map_zero _).symm)
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma cechAltPureRetract_comp_incl {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) :
    (cechAltPureRetract sX V p).comp (cechAltPureIncl sX V p) =
      KChainMap.id (cechAltPureComplex sX V p) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat q =>
    refine LinearMap.ext fun c => Subtype.ext ?_
    exact cechAltProj_of_isAlt sX V p q c.1 c.2

/-- Antisymmetrization along the first (`α`) index on `pureDoubleCechObj sX V V p a b`. -/
private def pureDoubleAltProj {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ) :
    pureDoubleCechObj sX V V p a b →ₗ[K] pureDoubleCechObj sX V V p a b where
  toFun c α β :=
    (((a + 1).factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c (α ∘ σ) β)
  map_add' c₁ c₂ := by
    funext α β
    change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c₁ (α ∘ σ) β + c₂ (α ∘ σ) β) =
      (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c₁ (α ∘ σ) β) +
      (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c₂ (α ∘ σ) β)
    simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    funext α β
    change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (r • c (α ∘ σ) β) =
      r • ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c (α ∘ σ) β))
    rw [smul_comm r (((a + 1).factorial : K)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_comm]

omit [CharZero K] in
private lemma pureDoubleAltProj_eq_row {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b)
    (α : Fin (a + 1) → Fin m) (β : Fin (b + 1) → Fin m) :
    deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
        (pureDoubleAltProj sX V p a b c α β) =
      cechAltProj sX (fun i => V i ⊓ opensInter V β) p a
        (fun α' => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (c α' β)) α := by
  change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
      ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p (c (α ∘ σ) β)) =
    (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => V i ⊓ opensInter V β) α σ).symm) p
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ σ))) p
          (c (α ∘ σ) β))
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by
    rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private lemma pureDoubleAltProj_comm_dH {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b) :
    pureDoubleAltProj sX V p (a + 1) b (pureDoubleCechDH sX V V p a b c) =
      pureDoubleCechDH sX V V p a b (pureDoubleAltProj sX V p a b c) := by
  funext α β
  let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter V β
  let cβ : cechObj sX rowFam p a := fun α' =>
    deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p (c α' β)
  have hcomm := congrFun (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX rowFam p a) cβ) α
  have htr := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p) hcomm
  have hL : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
      (cechAltProj sX rowFam p (a + 1) (cechDiff sX rowFam p a cβ) α) =
      pureDoubleAltProj sX V p (a + 1) b (pureDoubleCechDH sX V V p a b c) α β := by
    have hdh : cechDiff sX rowFam p a cβ = fun α' =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (pureDoubleCechDH sX V V p a b c α' β) := by
      funext α'
      change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face rowFam α' i) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α' ∘ i.succAbove))) p
            (c (α' ∘ i.succAbove) β)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α' i)) p
              (c (α' ∘ i.succAbove) β))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    rw [hdh, ← pureDoubleAltProj_eq_row, deRhamSecRes_comp_apply, deRhamSecRes_id,
        LinearMap.id_apply]
  have hR : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
      (cechDiff sX rowFam p a (cechAltProj sX rowFam p a cβ) α) =
      pureDoubleCechDH sX V V p a b (pureDoubleAltProj sX V p a b c) α β := by
    have halt : cechAltProj sX rowFam p a cβ = fun α' =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (pureDoubleAltProj sX V p a b c α' β) := by
      funext α'; exact (pureDoubleAltProj_eq_row sX V p a b c α' β).symm
    rw [halt]
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face rowFam α i) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ i.succAbove))) p
            (pureDoubleAltProj sX V p a b c (α ∘ i.succAbove) β))) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
          (pureDoubleAltProj sX V p a b c (α ∘ i.succAbove) β)
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  exact hL.symm.trans (htr.trans hR)

omit [CharZero K] in
private lemma pureDoubleAltProj_comm_dV {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b) :
    pureDoubleAltProj sX V p a (b + 1) (pureDoubleCechDV sX V V p a b c) =
      pureDoubleCechDV sX V V p a b (pureDoubleAltProj sX V p a b c) := by
  funext α β
  change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (inf_le_inf_right (opensInter V β)
        (le_of_eq (opensInter_comp_perm V α σ).symm)) p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (opensInter V (α ∘ σ)) (opensInter_le_face V β j)) p
            (c (α ∘ σ) (β ∘ j.succAbove))) =
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
        ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (inf_le_inf_right (opensInter V (β ∘ j.succAbove))
            (le_of_eq (opensInter_comp_perm V α σ).symm)) p
              (c (α ∘ σ) (β ∘ j.succAbove)))
  have hLHS : ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (opensInter V β)
          (le_of_eq (opensInter_comp_perm V α σ).symm)) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V (α ∘ σ)) (opensInter_le_face V β j)) p
              (c (α ∘ σ) (β ∘ j.succAbove))) =
      ∑ σ : Equiv.Perm (Fin (a + 1)), ∑ j : Fin (b + 2),
        (Equiv.Perm.sign σ : ℤ) • (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX ((inf_le_inf_right (opensInter V β)
            (le_of_eq (opensInter_comp_perm V α σ).symm)).trans
              (inf_le_inf_left (opensInter V (α ∘ σ)) (opensInter_le_face V β j))) p
            (c (α ∘ σ) (β ∘ j.succAbove)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, deRhamSecRes_comp_apply]
  rw [hLHS, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm ((-1 : ℤ) ^ j.1) (((a + 1).factorial : K)⁻¹)]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => by
    rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ j.1)]

private def altDoubleSubmodule {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ) :
    Submodule K (pureDoubleCechObj sX V V p a b) where
  carrier := {c | ∀ β, IsAltCech sX (fun i => V i ⊓ opensInter V β)
    (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
      (c α β))}
  zero_mem' := fun β => ⟨fun _ _ => map_zero _, fun α σ => by
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ σ))) p 0 =
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => V i ⊓ opensInter V β) α σ)) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p 0)
    simp only [map_zero, smul_zero]⟩
  add_mem' := fun {c₁ c₂} h₁ h₂ β =>
    ⟨fun α hni => by
      have ha₁ := (h₁ β).1 α hni; dsimp only at ha₁
      have ha₂ := (h₂ β).1 α hni; dsimp only at ha₂
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
        (c₁ α β + c₂ α β) = 0
      rw [map_add, ha₁, ha₂, add_zero],
     fun α σ => by
      have ha₁ := (h₁ β).2 α σ; dsimp only at ha₁
      have ha₂ := (h₂ β).2 α σ; dsimp only at ha₂
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ σ))) p
          (c₁ (α ∘ σ) β + c₂ (α ∘ σ) β) =
        (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => V i ⊓ opensInter V β) α σ)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
              (c₁ α β + c₂ α β))
      rw [map_add, map_add, map_add, smul_add, ha₁, ha₂]⟩
  smul_mem' := fun r {c} hc β =>
    ⟨fun α hni => by
      have ha := (hc β).1 α hni; dsimp only at ha
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
        (r • c α β) = 0
      rw [map_smul, ha, smul_zero],
     fun α σ => by
      have ha := (hc β).2 α σ; dsimp only at ha
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ σ))) p
          (r • c (α ∘ σ) β) =
        (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => V i ⊓ opensInter V β) α σ)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
              (r • c α β))
      rw [map_smul, map_smul, map_smul, ha, smul_comm]⟩

private lemma pureDoubleAltProj_mem {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ)
    (c : pureDoubleCechObj sX V V p a b) :
    pureDoubleAltProj sX V p a b c ∈ altDoubleSubmodule sX V p a b := by
  intro β
  have heq : (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
      (pureDoubleAltProj sX V p a b c α β)) =
      cechAltProj sX (fun i => V i ⊓ opensInter V β) p a
        (fun α' => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α')) p
          (c α' β)) := funext fun α => pureDoubleAltProj_eq_row sX V p a b c α β
  rw [heq]
  exact cechAltProj_isAlt sX _ p a _

private lemma pureDoubleAltProj_of_mem {m : ℕ} (V : Fin m → X.Opens) (p a b : ℕ)
    {c : pureDoubleCechObj sX V V p a b}
    (hc : c ∈ altDoubleSubmodule sX V p a b) :
    pureDoubleAltProj sX V p a b c = c := by
  funext α β
  have h1 := pureDoubleAltProj_eq_row sX V p a b c α β
  rw [cechAltProj_of_isAlt sX _ p a _ (hc β)] at h1
  have h2 := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p) h1
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h2

/-- Sub-bicomplex of `pureDoubleCech U U p` alternating in the first (`α`) index. -/
private def altDoubleCech {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) : KBicomplex.{u, u} K where
  obj a b := altDoubleSubmodule sX V p a b
  dH a b :=
    ((pureDoubleCechDH sX V V p a b).comp
      (altDoubleSubmodule sX V p a b).subtype).codRestrict
      (altDoubleSubmodule sX V p (a + 1) b) fun c => by
        change pureDoubleCechDH sX V V p a b c.1 ∈ _
        rw [← pureDoubleAltProj_of_mem sX V p a b c.2, ← pureDoubleAltProj_comm_dH]
        exact pureDoubleAltProj_mem sX V p (a + 1) b _
  dV a b :=
    ((pureDoubleCechDV sX V V p a b).comp
      (altDoubleSubmodule sX V p a b).subtype).codRestrict
      (altDoubleSubmodule sX V p a (b + 1)) fun c => by
        change pureDoubleCechDV sX V V p a b c.1 ∈ _
        rw [← pureDoubleAltProj_of_mem sX V p a b c.2, ← pureDoubleAltProj_comm_dV]
        exact pureDoubleAltProj_mem sX V p a (b + 1) _
  dH_dH a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX V V p).dH_dH a b) c.1)
  dV_dV a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX V V p).dV_dV a b) c.1)
  comm a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX V V p).comm a b) c.1)

private lemma augToTot_comp_map {K' : Type u} [CommRing K']
    (B₁ B₂ : KBicomplex.{u, u} K')
    (ιB : ∀ a b, B₁.obj a b →ₗ[K'] B₂.obj a b)
    (A₁ A₂ : ℕ → Type u)
    [∀ a, AddCommGroup (A₁ a)] [∀ a, Module K' (A₁ a)]
    [∀ a, AddCommGroup (A₂ a)] [∀ a, Module K' (A₂ a)]
    (dA₁ : ∀ a, A₁ a →ₗ[K'] A₁ (a + 1)) (hdA₁ : ∀ a, (dA₁ (a + 1)).comp (dA₁ a) = 0)
    (dA₂ : ∀ a, A₂ a →ₗ[K'] A₂ (a + 1)) (hdA₂ : ∀ a, (dA₂ (a + 1)).comp (dA₂ a) = 0)
    (ε₁ : ∀ a, A₁ a →ₗ[K'] B₁.obj a 0) (hεH₁ : _) (hεV₁ : _)
    (ε₂ : ∀ a, A₂ a →ₗ[K'] B₂.obj a 0) (hεH₂ : _) (hεV₂ : _)
    (φB : KChainMap B₁.tot B₂.tot)
    (hφB : ∀ m x a b h, φB.f (Int.ofNat m) x a b h = ιB a b (x a b h))
    (φA : KChainMap (KComplex.ofNat A₁ dA₁ hdA₁) (KComplex.ofNat A₂ dA₂ hdA₂))
    (hε : ∀ a x, ιB a 0 (ε₁ a x) = ε₂ a (φA.f (Int.ofNat a) x)) :
    φB.comp (B₁.augToTot A₁ dA₁ hdA₁ ε₁ hεH₁ hεV₁) =
      (B₂.augToTot A₂ dA₂ hdA₂ ε₂ hεH₂ hεV₂).comp φA := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun a => ?_
    funext p₀ q₀ h
    change φB.f (Int.ofNat m) ((B₁.augToTot A₁ dA₁ hdA₁ ε₁ hεH₁ hεV₁).f (Int.ofNat m) a) p₀ q₀ h = _
    rw [hφB]
    cases q₀ with
    | zero =>
      have hp : m = p₀ := by have := h.down; omega
      subst hp
      exact hε m a
    | succ q' =>
      exact map_zero (ιB p₀ (q' + 1))

private lemma isQuasiIso_of_comp_eq {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hf : f.IsQuasiIso) (hh : h.IsQuasiIso) : g.IsQuasiIso := fun n => by
  have hlin : (g.mapH n).comp (f.mapH n) = h.mapH n :=
    (KChainMap.mapH_comp g f n).symm.trans (congrArg (fun φ => φ.mapH n) hcomp)
  have hfun : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) :=
    funext fun x => LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff (g.mapH n) (hf n)).mp (hfun ▸ hh n)

private lemma isQuasiIso_left_of_comp_eq {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hg : g.IsQuasiIso) (hh : h.IsQuasiIso) : f.IsQuasiIso := fun n => by
  have hlin : (g.mapH n).comp (f.mapH n) = h.mapH n :=
    (KChainMap.mapH_comp g f n).symm.trans (congrArg (fun φ => φ.mapH n) hcomp)
  have hfun : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) :=
    funext fun x => LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff' (hg n) (f.mapH n)).mp (hfun ▸ hh n)

private lemma isQuasiIso_comp_map {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C}
    (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso := fun n => by
  rw [KChainMap.mapH_comp]
  exact (hg n).comp (hf n)

/-- Pure fixed-`p` quasi-isomorphism `C•_alt(U, Ω^p) ↪ C•(U, Ω^p)` via 2-out-of-3 on
`altDoubleCech U p ↪ pureDoubleCech U U p`! -/
theorem cechAltPureIncl_isQuasiIso [X.IsSeparated] {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) :
    (cechAltPureIncl sX V p).IsQuasiIso := by
  have hinter : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m), IsAffineOpen (opensInter V α) := by
    intro q
    induction q with
    | zero =>
      intro α
      have h : opensInter V α = V (α 0) := by
        apply Opens.ext; ext x
        change x ∈ opensInter V α ↔ x ∈ V (α 0)
        simp only [mem_opensInter]
        exact ⟨fun hx => hx 0, fun hx k => by rw [Fin.eq_zero k]; exact hx⟩
      rw [h]; exact hV (α 0)
    | succ q ih =>
      intro α
      have h : opensInter V α = V (α 0) ⊓ opensInter V (fun k : Fin (q + 1) => α k.succ) := by
        apply Opens.ext; ext x
        change x ∈ opensInter V α ↔ x ∈ V (α 0) ⊓ opensInter V (fun k : Fin (q + 1) => α k.succ)
        simp only [Opens.mem_inf, mem_opensInter]
        exact ⟨fun hx => ⟨hx 0, fun k => hx k.succ⟩,
               fun ⟨h0, hs⟩ k => Fin.cases h0 (fun j => hs j) k⟩
      rw [h]; exact (hV (α 0)).inf (ih _)
  -- Affine cover exactness for columns and rows of `pureDoubleCech V V p`:
  have hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ V j) (opensInter V α) (fun _ => inf_le_left) p := by
    intro a α
    have hcov : ⨆ j : Fin m, (opensInter V α ⊓ V j) = opensInter V α := by
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin m, opensInter V α ⊓ V j) ↔ x ∈ opensInter V α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      exact ⟨fun ⟨_, h1, _⟩ => h1, fun hx => ⟨α 0, hx, opensInter_le V α 0 hx⟩⟩
    exact cechAugExact_of_affine sX (hinter α) (fun j => opensInter V α ⊓ V j)
      (fun j => (hinter α).inf (hV j)) hcov p
  have hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin m),
      CechAugExact sX (fun i => V i ⊓ opensInter V β) (opensInter V β) (fun _ => inf_le_right) p := by
    intro b β
    have hcov : ⨆ i : Fin m, (V i ⊓ opensInter V β) = opensInter V β := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin m, V i ⊓ opensInter V β) ↔ x ∈ opensInter V β
      simp only [Opens.mem_iSup, Opens.mem_inf]
      exact ⟨fun ⟨_, _, h2⟩ => h2, fun hx => ⟨β 0, opensInter_le V β 0 hx, hx⟩⟩
    exact cechAugExact_of_affine sX (hinter β) (fun i => V i ⊓ opensInter V β)
      (fun i => (hV i).inf (hinter β)) hcov p
  have hqisColFull := pureDoubleCechColMap_isQuasiIso sX V V p hcolExact
  have hqisRowFull := pureDoubleCechRowMap_isQuasiIso sX V V p hrowExact
  -- Inclusion `inclD : (altDoubleCech U p).tot → (pureDoubleCech U U p).tot`
  let inclD : KChainMap (altDoubleCech sX V p).tot (pureDoubleCech sX V V p).tot :=
    { f := fun n => match n with
        | Int.ofNat m =>
          { toFun := fun c a b h => (c a b h).1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat m => LinearMap.ext fun c => by funext a b h; cases a <;> cases b <;> rfl
        | Int.negSucc 0 => LinearMap.ext fun _ => rfl
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  -- Column augmentation `εCol : cechAltSubmodule U p a →ₗ[K] (altDoubleCech U p).obj a 0`
  let εCol : ∀ a, cechAltSubmodule sX V p a →ₗ[K] (altDoubleCech sX V p).obj a 0 := fun a =>
    { toFun := fun c => ⟨pureDoubleCechAugV sX V V p a c.1, fun β =>
        ⟨fun α hni => by
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
            (deRhamSecRes sX inf_le_left p (c.1 α)) = 0
          rw [c.2.1 α hni, map_zero, map_zero],
         fun α σ => by
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ σ))) p
              (deRhamSecRes sX inf_le_left p (c.1 (α ∘ σ))) =
            (Equiv.Perm.sign σ : ℤ) •
              deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => V i ⊓ opensInter V β) α σ)) p
                (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
                  (deRhamSecRes sX inf_le_left p (c.1 α)))
          rw [c.2.2 α σ, map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
              deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add (pureDoubleCechAugV sX V V p a) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (pureDoubleCechAugV sX V V p a) r c.1) }
  let jL' : KChainMap (cechAltPureComplex sX V p) (altDoubleCech sX V p).tot :=
    (altDoubleCech sX V p).augToTot
      (fun a => cechAltSubmodule sX V p a)
      (fun a => cechAltDiff sX V p a)
      (fun a => cechAltDiff_comp sX V p a)
      εCol
      (fun a => LinearMap.ext fun c => Subtype.ext (by
        funext α β
        change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
              (deRhamSecRes sX inf_le_left p (c.1 (α ∘ i.succAbove))) =
          deRhamSecRes sX inf_le_left p
            (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face V α i) p (c.1 (α ∘ i.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]))
      (fun a => LinearMap.ext fun c => Subtype.ext (by
        funext α β
        change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
              (deRhamSecRes sX inf_le_left p (c.1 α)) = 0
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
          deRhamSecRes_comp_apply, add_neg_cancel]))
  have hjL' : jL'.IsQuasiIso := by
    refine (altDoubleCech sX V p).augToTot_isQuasiIso _ _ _ εCol _ _ ?_ ?_ ?_
    · intro a c₁ c₂ hEq
      apply Subtype.ext
      funext α
      refine (hcolExact a α).inj ?_
      funext β
      have h0 := congrFun (congrFun (congrArg Subtype.val hEq) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p) h0
      change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p
          (deRhamSecRes sX inf_le_left p (c₁.1 α)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p
          (deRhamSecRes sX inf_le_left p (c₂.1 α)) at h1
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
      exact h1
    · intro a y hy
      have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ x : deRhamSec sX (opensInter V α) p,
          ∀ β : Fin 1 → Fin m, deRhamSecRes sX inf_le_left p x = y.1 α β := by
        intro α
        let colFam : Fin m → X.Opens := fun j => opensInter V α ⊓ V j
        let yα : cechObj sX colFam p 0 := fun β =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p (y.1 α β)
        have hyα : cechDiff sX colFam p 0 yα = 0 := by
          funext β
          have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
          have h1 := congrArg
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p) h0
          change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p 0 at h1
          rw [map_zero] at h1
          change _ = (0 : deRhamSec sX (opensInter colFam β) p)
          rw [← h1]
          change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (opensInter_le_face colFam β j) p
                (deRhamSecRes sX
                  (le_of_eq (opensInter_inf_left_fam (opensInter V α) V (β ∘ j.succAbove))) p
                  (y.1 α (β ∘ j.succAbove))) =
            deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p
              (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
                  (y.1 α (β ∘ j.succAbove)))
          simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
        obtain ⟨x, hx⟩ := (hcolExact a α).exact0 yα hyα
        refine ⟨x, fun β => ?_⟩
        have hβ := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p)
          (congrFun hx β)
        change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p
            (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_left) β) p x) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p
              (y.1 α β)) at hβ
        simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
      choose c hc using hpt
      refine ⟨⟨cechAltProj sX V p a c, cechAltProj_isAlt sX V p a c⟩, Subtype.ext ?_⟩
      funext α β
      have haug_comm : pureDoubleCechAugV sX V V p a (cechAltProj sX V p a c) =
          pureDoubleAltProj sX V p a 0 (pureDoubleCechAugV sX V V p a c) := by
        funext α' β'
        change deRhamSecRes sX inf_le_left p
            ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
              deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α' σ).symm) p (c (α' ∘ σ))) =
          (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
            deRhamSecRes sX (inf_le_inf_right (opensInter V β')
              (le_of_eq (opensInter_comp_perm V α' σ).symm)) p
                (deRhamSecRes sX inf_le_left p (c (α' ∘ σ)))
        rw [map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => by
          rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      have hce : pureDoubleCechAugV sX V V p a c = y.1 := by
        funext α' β'; exact hc α' β'
      change pureDoubleCechAugV sX V V p a (cechAltProj sX V p a c) α β = y.1 α β
      rw [haug_comm, hce, pureDoubleAltProj_of_mem sX V p a 0 y.2]
    · intro a b y hy
      have hpt : ∀ α : Fin (a + 1) → Fin m, ∃ zα : (β : Fin (b + 1) → Fin m) →
          deRhamSec sX (opensInter V α ⊓ opensInter V β) p,
          ∀ β : Fin (b + 2) → Fin m,
            ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
                (zα (β ∘ j.succAbove)) = y.1 α β := by
        intro α
        let colFam : Fin m → X.Opens := fun j => opensInter V α ⊓ V j
        let yα : cechObj sX colFam p (b + 1) := fun β =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p (y.1 α β)
        have hyα : cechDiff sX colFam p (b + 1) yα = 0 := by
          funext β
          have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
          have h1 := congrArg
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p) h0
          change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p 0 at h1
          rw [map_zero] at h1
          change _ = (0 : deRhamSec sX (opensInter colFam β) p)
          rw [← h1]
          change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (opensInter_le_face colFam β j) p
                (deRhamSecRes sX
                  (le_of_eq (opensInter_inf_left_fam (opensInter V α) V (β ∘ j.succAbove))) p
                  (y.1 α (β ∘ j.succAbove))) =
            deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β)) p
              (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
                  (y.1 α (β ∘ j.succAbove)))
          simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
        obtain ⟨z', hz'⟩ := (hcolExact a α).exactSucc b yα hyα
        refine ⟨fun β =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p (z' β),
          fun β => ?_⟩
        have hβ := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p)
          (congrFun hz' β)
        have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p
            (cechDiff sX colFam p b z' β) = y.1 α β := by
          simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
        rw [← hβ']
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
              (deRhamSecRes sX
                (le_of_eq (opensInter_inf_left_fam (opensInter V α) V (β ∘ j.succAbove)).symm) p
                (z' (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (opensInter V α) V β).symm) p
            (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (opensInter_le_face colFam β j) p (z' (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      choose z hz using hpt
      refine ⟨⟨pureDoubleAltProj sX V p a b z, pureDoubleAltProj_mem sX V p a b z⟩, Subtype.ext ?_⟩
      change pureDoubleCechDV sX V V p a b (pureDoubleAltProj sX V p a b z) = y.1
      rw [← pureDoubleAltProj_comm_dV]
      have hdz : pureDoubleCechDV sX V V p a b z = y.1 := by
        funext α β; exact hz α β
      rw [hdz, pureDoubleAltProj_of_mem sX V p a (b + 1) y.2]
  -- Row augmentation `εRow : cechObj U p b →ₗ[K] (altDoubleCech U p).obj 0 b`
  let εRow : ∀ b, cechObj sX V p b →ₗ[K] (altDoubleCech sX V p).obj 0 b := fun b =>
    { toFun := fun c => ⟨pureDoubleCechAugD sX V V p b c, fun β =>
        isAltCech_zero sX (fun i => V i ⊓ opensInter V β) p _⟩
      map_add' := fun _ _ => Subtype.ext (map_add (pureDoubleCechAugD sX V V p b) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (pureDoubleCechAugD sX V V p b) r c) }
  let jR' : KChainMap (cechCohomComplex sX V p) (altDoubleCech sX V p).tot :=
    (altDoubleCech sX V p).augRowToTot (cechObj sX V p) (cechDiff sX V p)
      (cechDiff_comp_cechDiff sX V p) εRow
      (fun b => LinearMap.ext fun c => Subtype.ext (by
        funext α β
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (opensInter V α) (opensInter_le_face V β j)) p
              (deRhamSecRes sX inf_le_right p (c (β ∘ j.succAbove))) =
          deRhamSecRes sX inf_le_right p
            (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (opensInter_le_face V β j) p (c (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]))
      (fun b => LinearMap.ext fun c => Subtype.ext (by
        funext α β
        change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
              (deRhamSecRes sX inf_le_right p (c β)) = 0
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
          deRhamSecRes_comp_apply, add_neg_cancel]))
  have hjR' : jR'.IsQuasiIso := by
    refine (altDoubleCech sX V p).augRowToTot_isQuasiIso _ _ _ εRow _ _ ?_ ?_ ?_
    · intro b c₁ c₂ hEq
      funext β
      refine (hrowExact b β).inj ?_
      funext α
      have h0 := congrFun (congrFun (congrArg Subtype.val hEq) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p) h0
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
          (deRhamSecRes sX inf_le_right p (c₁ β)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
          (deRhamSecRes sX inf_le_right p (c₂ β)) at h1
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
      exact h1
    · intro b y hy
      have hpt : ∀ β : Fin (b + 1) → Fin m, ∃ x : deRhamSec sX (opensInter V β) p,
          ∀ α : Fin 1 → Fin m, deRhamSecRes sX inf_le_right p x = y.1 α β := by
        intro β
        let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter V β
        let yβ : cechObj sX rowFam p 0 := fun α =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p (y.1 α β)
        have hyβ : cechDiff sX rowFam p 0 yβ = 0 := by
          funext α
          have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
          have h1 := congrArg
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p) h0
          change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p 0 at h1
          rw [map_zero] at h1
          change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
          rw [← h1]
          change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face rowFam α i) p
                (deRhamSecRes sX
                  (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ i.succAbove))) p
                  (y.1 (α ∘ i.succAbove) β)) =
            deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
              (∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
                  (y.1 (α ∘ i.succAbove) β))
          simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
        obtain ⟨x, hx⟩ := (hrowExact b β).exact0 yβ hyβ
        refine ⟨x, fun α => ?_⟩
        have hα := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p)
          (congrFun hx α)
        change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
            (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_right) α) p x) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
              (y.1 α β)) at hα
        simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
      choose c hc using hpt
      exact ⟨c, Subtype.ext (by funext α β; exact hc β α)⟩
    · intro a b y hy
      have hpt : ∀ β : Fin (b + 1) → Fin m, ∃ zβ : (α : Fin (a + 1) → Fin m) →
          deRhamSec sX (opensInter V α ⊓ opensInter V β) p,
          ∀ α : Fin (a + 2) → Fin m,
            ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
                (zβ (α ∘ i.succAbove)) = y.1 α β := by
        intro β
        let rowFam : Fin m → X.Opens := fun i => V i ⊓ opensInter V β
        let yβ : cechObj sX rowFam p (a + 1) := fun α =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p (y.1 α β)
        have hyβ : cechDiff sX rowFam p (a + 1) yβ = 0 := by
          funext α
          have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
          have h1 := congrArg
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p) h0
          change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p 0 at h1
          rw [map_zero] at h1
          change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
          rw [← h1]
          change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face rowFam α i) p
                (deRhamSecRes sX
                  (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ i.succAbove))) p
                  (y.1 (α ∘ i.succAbove) β)) =
            deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α)) p
              (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
                  (y.1 (α ∘ i.succAbove) β))
          simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
        obtain ⟨z', hz'⟩ := (hrowExact b β).exactSucc a yβ hyβ
        refine ⟨fun α =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p (z' α),
          fun α => ?_⟩
        have hα := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p)
          (congrFun hz' α)
        have hα' : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
            (cechDiff sX rowFam p a z' α) = y.1 α β := by
          simpa [yβ, deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
        rw [← hα']
        change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (opensInter V β) (opensInter_le_face V α i)) p
              (deRhamSecRes sX
                (le_of_eq (opensInter_inf_right_fam V (opensInter V β) (α ∘ i.succAbove)).symm) p
                (z' (α ∘ i.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam V (opensInter V β) α).symm) p
            (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face rowFam α i) p (z' (α ∘ i.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      choose z hz using hpt
      let z' : pureDoubleCechObj sX V V p a b := fun α β => z β α
      refine ⟨⟨pureDoubleAltProj sX V p a b z', pureDoubleAltProj_mem sX V p a b z'⟩, Subtype.ext ?_⟩
      change pureDoubleCechDH sX V V p a b (pureDoubleAltProj sX V p a b z') = y.1
      rw [← pureDoubleAltProj_comm_dH]
      have hdz : pureDoubleCechDH sX V V p a b z' = y.1 := by
        funext α β; exact hz β α
      rw [hdz, pureDoubleAltProj_of_mem sX V p (a + 1) b y.2]
  -- 2-out-of-3 on `inclD ∘ jR' = pureDoubleCechRowMap` and `inclD ∘ jL' = pureDoubleCechColMap ∘ incl`!
  have hsqR : inclD.comp jR' = pureDoubleCechRowMap sX V V p := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      refine LinearMap.ext fun c => ?_
      funext a b h
      cases a with
      | zero =>
        have hb : b = m := by have := h.down; omega
        subst hb; rfl
      | succ a' => rfl
  have hsqL : inclD.comp jL' =
      (pureDoubleCechColMap sX V V p).comp (cechAltPureIncl sX V p) :=
    augToTot_comp_map (altDoubleCech sX V p) (pureDoubleCech sX V V p)
      (fun a b => { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      _ _ _ _ _ _ εCol _ _ (pureDoubleCechAugV sX V V p) _ _
      inclD (fun _ _ _ _ _ => rfl) (cechAltPureIncl sX V p) (fun _ _ => rfl)
  have hinclD : inclD.IsQuasiIso := isQuasiIso_of_comp_eq hsqR hjR' hqisRowFull
  exact isQuasiIso_left_of_comp_eq hsqL.symm hqisColFull (isQuasiIso_comp_map hinclD hjL')

/-- The pure alternating retraction is a quasi-isomorphism on any finite affine open family. -/
theorem cechAltPureRetract_isQuasiIso [X.IsSeparated] {m : ℕ} (V : Fin m → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (p : ℕ) :
    (cechAltPureRetract sX V p).IsQuasiIso :=
  isQuasiIso_of_comp_eq (cechAltPureRetract_comp_incl sX V p)
    (cechAltPureIncl_isQuasiIso sX V hV p) (fun n => by
      rw [KChainMap.mapH_id]; exact Function.bijective_id)

/-- Kernel sub-bicomplex `ker(Alt)` of `cechDeRhamBicomplex sX U`. -/
private def altKerBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := LinearMap.ker (cechAltProj sX U.open_ p q)
  dH p q :=
    { toFun := fun c => ⟨cechDeRhamDH sX U p q c.1, by
        rw [LinearMap.mem_ker]
        funext α
        change cechAltProj sX U.open_ (p + 1) q
            (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p (c.1 γ)) α = 0
        rw [← cechAltProj_comm_deRhamDiff sX U.open_ p q c.1 α,
            LinearMap.mem_ker.mp c.2]
        exact map_zero _⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (cechDeRhamDH sX U p q) c₁.1 c₂.1)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDeRhamDH sX U p q) r c.1) }
  dV p q :=
    { toFun := fun c => ⟨cechDiff sX U.open_ p q c.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) c.1
        change cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q c.1) =
          cechDiff sX U.open_ p q (cechAltProj sX U.open_ p q c.1) at hc
        rw [hc, LinearMap.mem_ker.mp c.2, map_zero]⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (cechDiff sX U.open_ p q) c₁.1 c₂.1)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDiff sX U.open_ p q) r c.1) }
  dH_dH p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dH_dH p q) c.1)
  dV_dV p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dV_dV p q) c.1)
  comm p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).comm p q) c.1)

/-- **Char-0 Alternating Quasi-Isomorphism:** On any separated `K`-scheme over a
char-0 field `K`, `cechAltIncl : Tot(C•_alt(U, Ω•)) → Tot(C•(U, Ω•))` is a quasi-isomorphism! -/
theorem cechAltIncl_isQuasiIso [X.IsSeparated] (U : FinAffineCover X) :
    (cechAltIncl sX U).IsQuasiIso := by
  -- Every column of `altKerBicomplex sX U` is exact (0 at `q = 0`, acyclic at `q + 1`),
  -- hence `Tot(altKerBicomplex sX U)` is acyclic by `augToTot_isQuasiIso` with zero complex!
  let Z : ℕ → Type u := fun _ => (⊥ : Submodule K (cechObj sX U.open_ 0 0))
  let hqisKer := (altKerBicomplex sX U).augToTot_isQuasiIso Z (fun _ => 0)
    (fun _ => LinearMap.ext fun _ => rfl) (fun _ => 0)
    (fun _ => LinearMap.ext fun _ => Subtype.ext (by
      change cechDeRhamDH sX U _ 0 0 = 0; exact map_zero _))
    (fun _ => LinearMap.ext fun _ => Subtype.ext (by
      change cechDiff sX U.open_ _ 0 0 = 0; exact map_zero _))
    (fun _ x₁ x₂ _ => Subsingleton.elim x₁ x₂)
    (fun p y _ => ⟨0, Subtype.ext (by
      have hy := LinearMap.mem_ker.mp y.2
      rw [cechAltProj_zero_eq_id] at hy
      exact hy.symm)⟩)
    (fun p q y hy => by
      have hy' : (cechCohomComplex sX U.open_ p).d (Int.ofNat (q + 1)) y.1 = 0 :=
        congrArg Subtype.val hy
      have hpure := cechAltPureIncl_isQuasiIso sX U.open_ U.isAffine p (Int.ofNat (q + 1))
      have hret_comp : (cechAltPureRetract sX U.open_ p).mapH (Int.ofNat (q + 1)) ∘
          (cechAltPureIncl sX U.open_ p).mapH (Int.ofNat (q + 1)) = id := by
        have := congrArg (fun φ => (φ.mapH (Int.ofNat (q + 1)) : _ → _))
          (cechAltPureRetract_comp_incl sX U.open_ p)
        simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
      have hret_bij : Function.Bijective
          ((cechAltPureRetract sX U.open_ p).mapH (Int.ofNat (q + 1))) :=
        (Function.Bijective.of_comp_iff _ hpure).mp (hret_comp ▸ Function.bijective_id)
      have hcls0 : (cechAltPureRetract sX U.open_ p).mapH (Int.ofNat (q + 1))
          (KComplex.mkH (cechCohomComplex sX U.open_ p) (Int.ofNat (q + 1)) y.1 hy') = 0 := by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        let yval : (cechCohomComplex sX U.open_ p).obj (Int.ofNat (q + 1)) := y.1
        have hval : (cechAltPureRetract sX U.open_ p).f (Int.ofNat (q + 1)) yval = 0 :=
          Subtype.ext (LinearMap.mem_ker.mp y.2)
        have hzero : (⟨(cechAltPureRetract sX U.open_ p).f (Int.ofNat (q + 1)) yval, by
            simp only [KComplex.cycles, LinearMap.mem_ker]
            rw [(cechAltPureRetract sX U.open_ p).comm_apply _ yval, hy', map_zero]⟩ :
            (cechAltPureComplex sX U.open_ p).cycles (Int.ofNat (q + 1))) = 0 := Subtype.ext hval
        change (⟨(cechAltPureRetract sX U.open_ p).f (Int.ofNat (q + 1)) yval, _⟩ :
            (cechAltPureComplex sX U.open_ p).cycles (Int.ofNat (q + 1))) ∈ _
        rw [hzero]
        exact Submodule.zero_mem _
      have hy_cls0 : KComplex.mkH (cechCohomComplex sX U.open_ p) (Int.ofNat (q + 1)) y.1 hy' = 0 :=
        hret_bij.1 (hcls0.trans (map_zero _).symm)
      have hmem : y.1 ∈ (cechCohomComplex sX U.open_ p).boundaries (Int.ofNat (q + 1)) := by
        have hbic : (⟨y.1, hy'⟩ : (cechCohomComplex sX U.open_ p).cycles (Int.ofNat (q + 1))) ∈
            (cechCohomComplex sX U.open_ p).boundariesInCycles (Int.ofNat (q + 1)) :=
          (Submodule.Quotient.mk_eq_zero _).mp hy_cls0
        exact Submodule.mem_comap.mp hbic
      obtain ⟨b, hb⟩ :=
        (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX U.open_ p) q y.1).mp hmem
      let b' : cechObj sX U.open_ p q := b
      refine ⟨⟨b' - cechAltProj sX U.open_ p q b', by
        rw [LinearMap.mem_ker, map_sub,
            cechAltProj_of_isAlt sX U.open_ p q _ (cechAltProj_isAlt sX U.open_ p q b'),
            sub_self]⟩, Subtype.ext ?_⟩
      change cechDiff sX U.open_ p q (b' - cechAltProj sX U.open_ p q b') = y.1
      have hcomm := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) b'
      change cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q b') =
        cechDiff sX U.open_ p q (cechAltProj sX U.open_ p q b') at hcomm
      have hdb : cechDiff sX U.open_ p q b' = y.1 := hb
      rw [map_sub, ← hcomm, hdb, LinearMap.mem_ker.mp y.2, sub_zero])
  -- Now deduce `Function.Bijective ((cechAltIncl sX U).mapH n)`!
  intro n
  have hcomp : (cechAltRetract sX U).mapH n ∘ (cechAltIncl sX U).mapH n = id := by
    have := congrArg (fun φ => (φ.mapH n : _ → _)) (cechAltRetract_comp_incl sX U)
    simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
  refine ⟨Function.HasLeftInverse.injective ⟨_, congrFun hcomp⟩, ?_⟩
  intro xcls
  induction xcls using Submodule.Quotient.induction_on with | H x =>
  refine ⟨(cechAltRetract sX U).mapH n (Submodule.Quotient.mk x), ?_⟩
  cases n with
  | negSucc k =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
  | ofNat m =>
    have hZsub : Subsingleton ((KComplex.ofNat (K := K) Z (fun _ => 0)
        (fun _ => LinearMap.ext fun _ => rfl)).H (Int.ofNat m)) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; apply Subtype.ext
      exact Subsingleton.elim (α := Z m) a.1 b.1
    have hKsub : Subsingleton ((altKerBicomplex sX U).tot.H (Int.ofNat m)) :=
      @Equiv.subsingleton _ _ (hqisKer.equiv (Int.ofNat m)).symm.toEquiv hZsub
    -- Helper: underlying value of `totD` on `altKerBicomplex` agrees with `totD` on `cechDeRhamBicomplex`
    have htotD_val : ∀ (k : ℕ) (v : (altKerBicomplex sX U).totObj k) (p q : ℕ)
        (h : PLift (p + q = k + 1)),
        ((altKerBicomplex sX U).totD k v p q h).1 =
          (cechDeRhamBicomplex sX U).totD k (fun p' q' h' => (v p' q' h').1) p q h := by
      intro k v p q h
      cases p <;> cases q <;> rfl
    -- Build `w := x - incl (Alt x)` in `(altKerBicomplex sX U).tot.obj (Int.ofNat m)`:
    let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj m :=
      (cechAltIncl sX U).f (Int.ofNat m) ((cechAltRetract sX U).f (Int.ofNat m) x0)
    let diff : (cechDeRhamBicomplex sX U).totObj m := x0 - y0
    let w : (altKerBicomplex sX U).totObj m := fun p q h =>
      let xpq : cechObj sX U.open_ p q := x0 p q h
      ⟨xpq - cechAltProj sX U.open_ p q xpq, by
        rw [LinearMap.mem_ker, map_sub,
            cechAltProj_of_isAlt sX U.open_ p q _ (cechAltProj_isAlt sX U.open_ p q _),
            sub_self]⟩
    have hw_val : (fun p q h => (w p q h).1) = diff := by
      funext p q h; rfl
    have hw_cocyc : (altKerBicomplex sX U).tot.d (Int.ofNat m) w = 0 := by
      have hd_sub : (cechDeRhamBicomplex sX U).totD m diff = 0 := by
        change (cechDeRhamComplex sX U).d (Int.ofNat m)
          (x.1 - (cechAltIncl sX U).f (Int.ofNat m) ((cechAltRetract sX U).f (Int.ofNat m) x.1)) = 0
        rw [map_sub, x.2, (cechAltIncl sX U).comm_apply, (cechAltRetract sX U).comm_apply,
            x.2, map_zero, map_zero, sub_self]
      funext p q h
      apply Subtype.ext
      change ((altKerBicomplex sX U).totD m w p q h).1 = 0
      rw [htotD_val, hw_val]
      exact congrFun (congrFun (congrFun hd_sub p) q) h
    have hw_mem : w ∈ (altKerBicomplex sX U).tot.boundaries (Int.ofNat m) :=
      (KComplex.H_subsingleton_iff (altKerBicomplex sX U).tot (Int.ofNat m)).mp hKsub hw_cocyc
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [eq_comm, Submodule.Quotient.eq]
    apply Submodule.mem_comap.mpr
    change diff ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat m)
    cases m with
    | zero =>
      obtain ⟨z, hz⟩ := hw_mem
      have hz0 : z = PUnit.unit := rfl
      subst hz0
      have hw0 : w = 0 := by
        have h0 : (altKerBicomplex sX U).tot.dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
        rw [h0] at hz; exact hz.symm
      have hdiff0 : diff = 0 := by
        rw [← hw_val]; funext p q h
        exact congrArg Subtype.val (congrFun (congrFun (congrFun hw0 p) q) h)
      rw [hdiff0]
      exact Submodule.zero_mem _
    | succ m' =>
      obtain ⟨u, hu⟩ :=
        (KComplex.mem_boundaries_succ_iff (altKerBicomplex sX U).tot m' w).mp hw_mem
      let u0 : (altKerBicomplex sX U).totObj m' := u
      refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) m' diff).mpr
        ⟨fun p q h => (u0 p q h).1, ?_⟩
      funext p q h
      rw [← hw_val]
      change (cechDeRhamBicomplex sX U).totD m' (fun p' q' h' => (u0 p' q' h').1) p q h = (w p q h).1
      rw [← htotD_val]
      exact congrArg Subtype.val (congrFun (congrFun (congrFun hu p) q) h)

end AlternatingCech

end HodgeComputer.CechDeRham
