import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.Operations
import HodgeComputer.Constructions.CechDeRham.Support
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# KunnethAlgebra: Algebraic de Rham Künneth Theorem for Separated Schemes over a Field

Over a base field `K`, this module establishes:
1. **Pure Linear-Algebraic Künneth over a Field `K` (`KComplex K`):**
   - `tensorBicomplex`, `tensorComplex A B`, `tensorChainMap φ ψ`, homotopy invariance.
   - Over `[Field K]`, every non-negative `KComplex K` splits into a chain homotopy equivalence
     `C ≃_h cohomComplex C` (zero differential), yielding the canonical Künneth isomorphism
     `kunnethAlgEquiv : (∀ p q, PLift (p + q = n) → A.H p ⊗[K] B.H q) ≃ₗ[K] (tensorComplex A B).H n`
     and `tensorChainMap_isQuasiIso`.
   - 5-lemma twin `fibMap_isQuasiIso_left` and degreewise isomorphism
     `tensorFibMap : tensorComplex (fib f) C ≃ fib (f ⊗ id_C)`.
2. **Affine Algebraic de Rham Künneth Isomorphism:**
   - For any pushout square `Algebra.IsPushout K A B P`, `Ω¹_{P/K} ≃ₗ[P] (P ⊗_A Ω¹_{A/K}) × (P ⊗_B Ω¹_{B/K})`,
     giving the degreewise-bijective chain map
     `deRhamTensorMap : tensorComplex (deRhamComplex K A) (deRhamComplex K B) → deRhamComplex K P`
     via `ExteriorAlgebra.prodEquivTensor` and `ExteriorAlgebra.baseChangeEquiv`.
The scheme-level Künneth theorem (product covers, external cross-product, Mayer–Vietoris
induction, `H_dR_kunnethEquiv`) is built on top of this module in `KunnethProduct`,
`KunnethCup`, `KunnethMayerVietoris`, `KunnethScheme`, `KunnethInduction`, and `Kunneth`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Pure Linear-Algebraic Künneth & Tensor-Fiber Compatibility over a Field `K` -/

section AlgebraicKunneth

variable {K : Type u} [CommRing K]

/-- Non-negative support predicate on a `KComplex K` (`obj (negSucc k)` is subsingleton). -/
def KComplex.IsNatSupported (A : KComplex.{u, v} K) : Prop :=
  ∀ k : ℕ, Subsingleton (A.obj (Int.negSucc k))

lemma KComplex.ofNat_isNatSupported (X : ℕ → Type v) [∀ n, AddCommGroup (X n)]
    [∀ n, Module K (X n)] (d : ∀ n, X n →ₗ[K] X (n + 1))
    (hd : ∀ n, (d (n + 1)).comp (d n) = 0) :
    (KComplex.ofNat X d hd).IsNatSupported :=
  fun _ => inferInstanceAs (Subsingleton PUnit)

lemma KComplex.fib_isNatSupported {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) :
    (KComplex.fib φ).IsNatSupported := fun k => by
  have h1 : Subsingleton (A.obj (Int.negSucc k)) := hA k
  have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
  have h2 : Subsingleton (B.obj (Int.negSucc k - 1)) := by rw [hneg]; exact hB (k + 1)
  exact @instSubsingletonProd _ _ h1 h2

/-- Helper differential `A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat (p + 1))`. -/
def KComplex.dNat (A : KComplex.{u, v} K) (p : ℕ) :
    A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat (p + 1)) :=
  A.d (Int.ofNat p)

lemma KComplex.dNat_comp_dNat (A : KComplex.{u, v} K) (p : ℕ) :
    (A.dNat (p + 1)).comp (A.dNat p) = 0 := by
  ext x
  exact A.d_d (Int.ofNat p) x

lemma KChainMap.comm_dNat {A B : KComplex.{u, v} K} (φ : KChainMap A B) (p : ℕ)
    (x : A.obj (Int.ofNat p)) :
    B.dNat p (φ.f (Int.ofNat p) x) = φ.f (Int.ofNat (p + 1)) (A.dNat p x) :=
  φ.comm_dEq (rfl : Int.ofNat p + 1 = Int.ofNat (p + 1)) x

/-- First-quadrant tensor-product bicomplex `(A ⊗_K B)^{p,q} = A^p ⊗_K B^q`. -/
abbrev tensorBicomplex (A B : KComplex.{u, v} K) : KBicomplex.{u, v} K where
  obj p q := A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat q)
  dH p q := (A.dNat p).rTensor (B.obj (Int.ofNat q))
  dV p q := (B.dNat q).lTensor (A.obj (Int.ofNat p))
  dH_dH p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.zero_apply]
    have h0 : A.dNat (p + 1) (A.dNat p a) = 0 := LinearMap.congr_fun (A.dNat_comp_dNat p) a
    rw [h0, TensorProduct.zero_tmul]
  dV_dV p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.zero_apply]
    have h0 : B.dNat (q + 1) (B.dNat q b) = 0 := LinearMap.congr_fun (B.dNat_comp_dNat q) b
    rw [h0, TensorProduct.tmul_zero]
  comm p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

/-- Total tensor-product complex `A ⊗_K B := Tot(tensorBicomplex A B)`. -/
abbrev tensorComplex (A B : KComplex.{u, v} K) : KComplex.{u, v} K :=
  (tensorBicomplex A B).tot

lemma tensorComplex_isNatSupported (A B : KComplex.{u, v} K) :
    (tensorComplex A B).IsNatSupported :=
  KComplex.ofNat_isNatSupported _ _ (tensorBicomplex A B).totD_comp_totD

/-- Degree-`m` map on total tensor objects induced by chain maps `φ : A₁ → A₂`, `ψ : B₁ → B₂`. -/
def tensorChainMapFun {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (m : ℕ) :
    (tensorBicomplex A₁ B₁).totObj m →ₗ[K] (tensorBicomplex A₂ B₂).totObj m where
  toFun x p q h := TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q)) (x p q h)
  map_add' x₁ x₂ := by
    funext p q h
    exact map_add (TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q))) (x₁ p q h) (x₂ p q h)
  map_smul' r x := by
    funext p q h
    exact map_smul (TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q))) r (x p q h)

/-- Functorial tensor product of chain maps `φ ⊗ ψ : A₁ ⊗ B₁ → A₂ ⊗ B₂`. -/
def tensorChainMap {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) :
    KChainMap (tensorComplex A₁ B₁) (tensorComplex A₂ B₂) where
  f n := match n with
    | Int.ofNat m => tensorChainMapFun φ ψ m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => by
        funext p q h
        have hd : p + q = m + 1 := h.down
        have hdH : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')),
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat q'))
              (TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q')) v) =
            TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat q'))
              ((A₁.dNat p').rTensor (B₁.obj (Int.ofNat q')) v) := by
          intro p' q' v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, φ.comm_dNat]
          | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        have hdV : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')),
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat p'))
              (TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q')) v) =
            TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat (q' + 1)))
              ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat p')) v) := by
          intro p' q' v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, ψ.comm_dNat]
          | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) 0 (q' + 1) h =
              TensorProduct.map (φ.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1)))
                ((tensorBicomplex A₁ B₁).totD m x 0 (q' + 1) h)
            rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
            exact hdV 0 q' (x 0 q' ⟨by omega⟩)
        | succ p' =>
          cases q with
          | zero =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) (p' + 1) 0 h =
              TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0))
                ((tensorBicomplex A₁ B₁).totD m x (p' + 1) 0 h)
            rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
            exact hdH p' 0 (x p' 0 ⟨by omega⟩)
          | succ q' =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) (p' + 1) (q' + 1) h =
              TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1)))
                ((tensorBicomplex A₁ B₁).totD m x (p' + 1) (q' + 1) h)
            rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
            exact congrArg₂ (· + ·) (hdH p' (q' + 1) _) (congrArg ((-1 : ℤ) ^ (p' + 1) • ·) (hdV (p' + 1) q' _))
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        funext p q h
        change (0 : A₂.obj (Int.ofNat p) ⊗[K] B₂.obj (Int.ofNat q)) =
          TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q)) 0
        exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma tensorChainMap_id (A B : KComplex.{u, v} K) :
    tensorChainMap (KChainMap.id A) (KChainMap.id B) = KChainMap.id (tensorComplex A B) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A B).totObj m) => ?_
    funext p q h
    change TensorProduct.map LinearMap.id LinearMap.id (x p q h) = x p q h
    rw [TensorProduct.map_id, LinearMap.id_apply]

lemma tensorChainMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : KComplex.{u, v} K}
    (φ₂ : KChainMap A₂ A₃) (φ₁ : KChainMap A₁ A₂)
    (ψ₂ : KChainMap B₂ B₃) (ψ₁ : KChainMap B₁ B₂) :
    tensorChainMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) =
      (tensorChainMap φ₂ ψ₂).comp (tensorChainMap φ₁ ψ₁) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => ?_
    funext p q h
    change TensorProduct.map ((φ₂.f (Int.ofNat p)).comp (φ₁.f (Int.ofNat p)))
        ((ψ₂.f (Int.ofNat q)).comp (ψ₁.f (Int.ofNat q))) (x p q h) =
      TensorProduct.map (φ₂.f (Int.ofNat p)) (ψ₂.f (Int.ofNat q))
        (TensorProduct.map (φ₁.f (Int.ofNat p)) (ψ₁.f (Int.ofNat q)) (x p q h))
    rw [TensorProduct.map_comp, LinearMap.comp_apply]

/-- Pure-tensor element in `(tensorComplex A B).obj (Int.ofNat (p + q))` concentrated at `(p, q)`. -/
def tensorSingle {A B : KComplex.{u, v} K} (p q : ℕ) :
    A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat q) →ₗ[K] (tensorBicomplex A B).totObj (p + q) where
  toFun v p' q' _ :=
    if hp : p' = p then
      if hq : q' = q then hp ▸ hq ▸ v else 0
    else 0
  map_add' v₁ v₂ := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp
      by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]
  map_smul' r v := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp
      by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]

/-- Chain homotopy `φ₁ ~ φ₂` induces a chain homotopy `φ₁ ⊗ ψ ~ φ₂ ⊗ ψ` on `tensorComplex`
(when `A₂` is `ofNat`-supported). -/
def tensorHomotopyLeft {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    {φ₁ φ₂ : KChainMap A₁ A₂} (H : KHomotopy φ₁ φ₂) (ψ : KChainMap B₁ B₂)
    (hA₂ : A₂.IsNatSupported) :
    KHomotopy (tensorChainMap φ₁ ψ) (tensorChainMap φ₂ ψ) := by
  let hNat : ∀ (p : ℕ), A₁.obj (Int.ofNat (p + 1)) →ₗ[K] A₂.obj (Int.ofNat p) := fun p =>
    (A₂.objEq (show Int.ofNat (p + 1) - 1 = Int.ofNat p by change (p + 1 : ℤ) - 1 = p; omega)).toLinearMap.comp
      (H.h (Int.ofNat (p + 1)))
  have hH_zero : ∀ a : A₁.obj (Int.ofNat 0),
      φ₁.f (Int.ofNat 0) a - φ₂.f (Int.ofNat 0) a = hNat 0 (A₁.dNat 0 a) := by
    intro a
    have heq := H.eq (Int.ofNat 0) a
    have hsub0 : Subsingleton (A₂.obj (Int.ofNat 0 - 1)) := by
      have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
      rw [this]; exact hA₂ 0
    have h0 : H.h (Int.ofNat 0) a = 0 := @Subsingleton.elim _ hsub0 _ _
    rw [h0, map_zero, zero_add] at heq
    exact heq
  have hH_succ : ∀ (p : ℕ) (a : A₁.obj (Int.ofNat (p + 1))),
      φ₁.f (Int.ofNat (p + 1)) a - φ₂.f (Int.ofNat (p + 1)) a =
        A₂.dNat p (hNat p a) + hNat (p + 1) (A₁.dNat (p + 1) a) := by
    intro p a
    have heq := H.eq (Int.ofNat (p + 1)) a
    have hd : A₂.dEq (sub_add_cancel (Int.ofNat (p + 1)) 1) (H.h (Int.ofNat (p + 1)) a) =
        A₂.dNat p (hNat p a) := by
      have haux : ∀ (i j : ℤ) (hij : i = j) (hik : i + 1 = j + 1) (z : A₂.obj i),
          A₂.dEq hik z = A₂.d j (A₂.objEq hij z) := by
        intro i j hij hik z; subst hij; rfl
      exact haux (Int.ofNat (p + 1) - 1) (Int.ofNat p)
        (by change (p + 1 : ℤ) - 1 = p; omega) (sub_add_cancel (Int.ofNat (p + 1)) 1) _
    rw [hd] at heq
    exact heq
  let hMap : ∀ n : ℤ, (tensorComplex A₁ B₁).obj n →ₗ[K] (tensorComplex A₂ B₂).obj (n - 1) := fun n =>
    match n with
    | Int.ofNat 0 => 0
    | Int.ofNat (m' + 1) =>
      ((tensorComplex A₂ B₂).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
        change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)).toLinearMap.comp
      ({ toFun := fun x p q h =>
           TensorProduct.map (hNat p) (ψ.f (Int.ofNat q)) (x (p + 1) q ⟨by have := h.down; omega⟩)
         map_add' := fun x₁ x₂ => by
           funext p q h; exact map_add (TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))) _ _
         map_smul' := fun r x => by
           funext p q h; exact map_smul (TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))) r _ } :
         (tensorBicomplex A₁ B₁).totObj (m' + 1) →ₗ[K] (tensorBicomplex A₂ B₂).totObj m')
    | Int.negSucc _ => 0
  refine ⟨hMap, fun n x => ?_⟩
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((tensorComplex A₂ B₂).obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    exact @Subsingleton.elim _ hsub _ _
  | ofNat m =>
    have hobj_succ : ∀ (z : (tensorBicomplex A₂ B₂).totObj m),
        (tensorComplex A₂ B₂).objEq (add_sub_cancel_right (Int.ofNat m) 1)
          ((tensorComplex A₂ B₂).objEq (show Int.ofNat m = Int.ofNat (m + 1) - 1 by
            change (m : ℤ) = (m + 1 : ℤ) - 1; omega) z) = z := by
      intro z
      have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex A₂ B₂).obj i),
          (tensorComplex A₂ B₂).objEq h2 ((tensorComplex A₂ B₂).objEq h1 v) = v := by
        intro i j h1 h2 v; subst h1; rfl
      exact haux (Int.ofNat m) (Int.ofNat (m + 1) - 1) _ _ z
    let x0 : (tensorBicomplex A₁ B₁).totObj m := x
    have hR : (tensorComplex A₂ B₂).objEq (add_sub_cancel_right (Int.ofNat m) 1)
        (hMap (Int.ofNat m + 1) ((tensorComplex A₁ B₁).d (Int.ofNat m) x)) =
        (fun p q h => TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))
          ((tensorBicomplex A₁ B₁).totD m x0 (p + 1) q ⟨by have := h.down; omega⟩) :
            (tensorBicomplex A₂ B₂).totObj m) :=
      hobj_succ _
    rw [hR]
    cases m with
    | zero =>
      have hd0 : (tensorComplex A₂ B₂).dEq (sub_add_cancel (Int.ofNat 0) 1) (hMap (Int.ofNat 0) x) = 0 := rfl
      rw [hd0]
      funext p q h
      have hpq : p + q = 0 := h.down
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) -
          TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) =
        0 + TensorProduct.map (hNat 0) (ψ.f (Int.ofNat 0))
          ((tensorBicomplex A₁ B₁).totD 0 x0 1 0 ⟨rfl⟩)
      rw [zero_add, KBicomplex.totD_succ_zero (tensorBicomplex A₁ B₁) 0 0]
      change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) -
          TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) =
        TensorProduct.map (hNat 0) (ψ.f (Int.ofNat 0))
          ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat 0)) (x0 0 0 h))
      generalize x0 0 0 h = v
      induction v using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul, hH_zero]
      | add v₁ v₂ h1 h2 =>
        rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, h1, h2]
    | succ m' =>
      let hx0 : (tensorBicomplex A₂ B₂).totObj m' :=
        fun p q h => TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))
          (x0 (p + 1) q ⟨by have := h.down; omega⟩)
      have hL : (tensorComplex A₂ B₂).dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1)
          (hMap (Int.ofNat (m' + 1)) x) =
          (tensorBicomplex A₂ B₂).totD m' hx0 := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (h1 : j + 1 = Int.ofNat (m' + 1))
            (h2 : i + 1 = Int.ofNat (m' + 1)) (v : (tensorComplex A₂ B₂).obj i),
            (tensorComplex A₂ B₂).dEq h1 ((tensorComplex A₂ B₂).objEq hij v) =
              (tensorComplex A₂ B₂).dEq h2 v := by
          intro i j hij h1 h2 v; subst hij; rfl
        exact haux (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ rfl _
      rw [hL]
      funext p q h
      have hd : p + q = m' + 1 := h.down
      have hVcomm : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat (p' + 1)) ⊗[K] B₁.obj (Int.ofNat q')),
          (B₂.dNat q').lTensor (A₂.obj (Int.ofNat p'))
            (TensorProduct.map (hNat p') (ψ.f (Int.ofNat q')) v) =
          TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1)))
            ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 1))) v) := by
        intro p' q' v
        induction v using TensorProduct.inductionOn with
        | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, ψ.comm_dNat]
        | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 0 (q' + 1) h :
              A₂.obj (Int.ofNat 0) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) =
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0)) (hx0 0 q' ⟨by omega⟩) :=
            KBicomplex.totD_zero_succ (tensorBicomplex A₂ B₂) m' q' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 1 (q' + 1) ⟨by omega⟩ :
              A₁.obj (Int.ofNat 1) ⊗[K] B₁.obj (Int.ofNat (q' + 1))) =
            (A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) +
            (-1 : ℤ) ^ (1 : ℕ) • (B₁.dNat q').lTensor (A₁.obj (Int.ofNat 1)) (x0 1 q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₁ B₁) (m' + 1) 0 q' ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 0 (q' + 1) h :
              A₂.obj (Int.ofNat 0) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) +
            TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 1 (q' + 1) ⟨by omega⟩)
          rw [htotA, htotB, map_add, map_zsmul, pow_one, neg_one_zsmul]
          have hV0 := hVcomm 0 q' (x0 1 q' ⟨by omega⟩)
          change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) =
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)) +
            (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) +
              -(TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat 1)) (x0 1 q' ⟨by omega⟩))))
          rw [← hV0]
          have hcancel : (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)) +
            (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) +
             -((B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
                (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)))) =
            TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
              ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) := by abel
          rw [hcancel]
          generalize x0 0 (q' + 1) h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul, hH_zero]
          | add v₁ v₂ h1 h2 =>
            rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, h1, h2]
      | succ p' =>
        cases q with
        | zero =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) 0 h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat 0)) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat 0)) (hx0 p' 0 ⟨by omega⟩) :=
            KBicomplex.totD_succ_zero (tensorBicomplex A₂ B₂) m' p' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) 0 ⟨by omega⟩ :
              A₁.obj (Int.ofNat (p' + 2)) ⊗[K] B₁.obj (Int.ofNat 0)) =
            (A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat 0)) (x0 (p' + 1) 0 h) :=
            KBicomplex.totD_succ_zero (tensorBicomplex A₁ B₁) (m' + 1) (p' + 1) ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) 0 h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat 0)) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat 0))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) 0 ⟨by omega⟩)
          rw [htotA, htotB]
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat p') (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h)) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat 0))
              ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat 0)) (x0 (p' + 1) 0 h))
          generalize x0 (p' + 1) 0 h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul,
              ← TensorProduct.add_tmul, hH_succ]
          | add v₁ v₂ h1 h2 =>
            simp only [map_add]
            rw [← sub_add_sub_comm, h1, h2]; abel
        | succ q' =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) (q' + 1) h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1))) (hx0 p' (q' + 1) ⟨by omega⟩) +
            (-1 : ℤ) ^ (p' + 1) • (B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1))) (hx0 (p' + 1) q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₂ B₂) m' p' q' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) (q' + 1) ⟨by omega⟩ :
              A₁.obj (Int.ofNat (p' + 2)) ⊗[K] B₁.obj (Int.ofNat (q' + 1))) =
            (A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) +
            (-1 : ℤ) ^ (p' + 2) • (B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 2))) (x0 (p' + 2) q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₁ B₁) (m' + 1) (p' + 1) q' ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) (q' + 1) h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) (q' + 1) ⟨by omega⟩)
          rw [htotA, htotB, map_add, map_zsmul]
          have hVp := hVcomm (p' + 1) q' (x0 (p' + 2) q' ⟨by omega⟩)
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) =
            ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) +
              (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
               (-1 : ℤ) ^ (p' + 2) •
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                    ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 2))) (x0 (p' + 2) q' ⟨by omega⟩))))
          rw [← hVp]
          have hsign : (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩))) +
              (-1 : ℤ) ^ (p' + 2) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩))) = 0 := by
            rw [← add_zsmul, pow_succ (-1 : ℤ) (p' + 1), mul_neg_one, add_neg_cancel, zero_zsmul]
          have hrearr : ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) +
              (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
               (-1 : ℤ) ^ (p' + 2) •
                  ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                    (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) =
              (A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) := by
            calc _ = ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                  (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
                TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h))) +
                ((-1 : ℤ) ^ (p' + 1) • _ + (-1 : ℤ) ^ (p' + 2) • _) := by abel
              _ = _ := by rw [hsign, add_zero]
          rw [hrearr]
          generalize x0 (p' + 1) (q' + 1) h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul,
              ← TensorProduct.add_tmul, hH_succ]
          | add v₁ v₂ h1 h2 =>
            simp only [map_add]
            rw [← sub_add_sub_comm, h1, h2]; abel

/-- Symmetry isomorphism `tensorComplex A B ≃ tensorComplex B A` via `(p, q) ↦ (-1)^(pq) • swap`. -/
def tensorSwap (A B : KComplex.{u, v} K) :
    KChainMap (tensorComplex A B) (tensorComplex B A) :=
  let swB : KChainMap (tensorBicomplex A B).transpose.tot (tensorComplex B A) :=
    { f := fun n => match n with
        | Int.ofNat m =>
          { toFun := fun (x : (tensorBicomplex A B).transpose.totObj m) p q h =>
              TensorProduct.comm K _ _ (x p q h)
            map_add' := fun (x₁ x₂ : (tensorBicomplex A B).transpose.totObj m) => by
              funext p q h; exact map_add (TensorProduct.comm K _ _) _ _
            map_smul' := fun r (x : (tensorBicomplex A B).transpose.totObj m) => by
              funext p q h; exact map_smul (TensorProduct.comm K _ _) r _ }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat m => LinearMap.ext fun (x : (tensorBicomplex A B).transpose.totObj m) => by
            let sx : (tensorBicomplex B A).totObj m := fun p q h => TensorProduct.comm K _ _ (x p q h)
            funext p q h
            have hd : p + q = m + 1 := h.down
            cases p with
            | zero =>
              cases q with
              | zero => omega
              | succ q' =>
                change (tensorBicomplex B A).totD m sx 0 (q' + 1) h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x 0 (q' + 1) h)
                rw [KBicomplex.totD_zero_succ (tensorBicomplex B A) m q' h sx,
                    KBicomplex.totD_zero_succ (tensorBicomplex A B).transpose m q' h x]
                change (A.dNat q').lTensor (B.obj (Int.ofNat 0)) (TensorProduct.comm K _ _ (x 0 q' ⟨by omega⟩)) =
                  TensorProduct.comm K _ _ ((A.dNat q').rTensor (B.obj (Int.ofNat 0)) (x 0 q' ⟨by omega⟩))
                generalize (x 0 q' ⟨by omega⟩ : A.obj (Int.ofNat q') ⊗[K] B.obj (Int.ofNat 0)) = v
                induction v using TensorProduct.inductionOn with
                | tmul a b => simp
                | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
            | succ p' =>
              cases q with
              | zero =>
                change (tensorBicomplex B A).totD m sx (p' + 1) 0 h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x (p' + 1) 0 h)
                rw [KBicomplex.totD_succ_zero (tensorBicomplex B A) m p' h sx,
                    KBicomplex.totD_succ_zero (tensorBicomplex A B).transpose m p' h x]
                change (B.dNat p').rTensor (A.obj (Int.ofNat 0)) (TensorProduct.comm K _ _ (x p' 0 ⟨by omega⟩)) =
                  TensorProduct.comm K _ _ ((B.dNat p').lTensor (A.obj (Int.ofNat 0)) (x p' 0 ⟨by omega⟩))
                generalize (x p' 0 ⟨by omega⟩ : A.obj (Int.ofNat 0) ⊗[K] B.obj (Int.ofNat p')) = v
                induction v using TensorProduct.inductionOn with
                | tmul a b => simp
                | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
              | succ q' =>
                change (tensorBicomplex B A).totD m sx (p' + 1) (q' + 1) h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x (p' + 1) (q' + 1) h)
                rw [KBicomplex.totD_succ_succ (tensorBicomplex B A) m p' q' h sx,
                    KBicomplex.totD_succ_succ (tensorBicomplex A B).transpose m p' q' h x]
                change (B.dNat p').rTensor (A.obj (Int.ofNat (q' + 1)))
                      (TensorProduct.comm K _ _ (x p' (q' + 1) ⟨by omega⟩)) +
                    (-1 : ℤ) ^ (p' + 1) • (A.dNat q').lTensor (B.obj (Int.ofNat (p' + 1)))
                      (TensorProduct.comm K _ _ (x (p' + 1) q' ⟨by omega⟩)) =
                  TensorProduct.comm K _ _
                    ((B.dNat p').lTensor (A.obj (Int.ofNat (q' + 1))) (x p' (q' + 1) ⟨by omega⟩) +
                     (-1 : ℤ) ^ (p' + 1) • (A.dNat q').rTensor (B.obj (Int.ofNat (p' + 1))) (x (p' + 1) q' ⟨by omega⟩))
                rw [map_add, map_zsmul]
                congr 1
                · generalize (x p' (q' + 1) ⟨by omega⟩ : A.obj (Int.ofNat (q' + 1)) ⊗[K] B.obj (Int.ofNat p')) = v
                  induction v using TensorProduct.inductionOn with
                  | tmul a b => simp
                  | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
                · congr 1
                  generalize (x (p' + 1) q' ⟨by omega⟩ : A.obj (Int.ofNat q') ⊗[K] B.obj (Int.ofNat (p' + 1))) = v
                  induction v using TensorProduct.inductionOn with
                  | tmul a b => simp
                  | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        | Int.negSucc 0 => LinearMap.ext fun _ => by
            funext p q h; change (0 : _) = TensorProduct.comm K _ _ 0; exact (map_zero _).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  swB.comp (tensorBicomplex A B).totTransposeMap

lemma tensorSwap_comp_self (A B : KComplex.{u, v} K) :
    (tensorSwap B A).comp (tensorSwap A B) = KChainMap.id (tensorComplex A B) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A B).totObj m) => ?_
    funext p q h
    change TensorProduct.comm K _ _
        ((-1 : ℤ) ^ (p * q) • TensorProduct.comm K _ _ ((-1 : ℤ) ^ (q * p) • x p q h)) = x p q h
    rw [map_zsmul, map_zsmul, map_zsmul, ← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply,
        smul_smul, mul_comm p q, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]

lemma tensorSwap_natural {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) :
    (tensorSwap A₂ B₂).comp (tensorChainMap φ ψ) =
      (tensorChainMap ψ φ).comp (tensorSwap A₁ B₁) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => ?_
    funext p q h
    change TensorProduct.comm K _ _ ((-1 : ℤ) ^ (p * q) •
        TensorProduct.map (φ.f (Int.ofNat q)) (ψ.f (Int.ofNat p)) (x q p ⟨by have := h.down; omega⟩)) =
      TensorProduct.map (ψ.f (Int.ofNat p)) (φ.f (Int.ofNat q))
        (TensorProduct.comm K _ _ ((-1 : ℤ) ^ (p * q) • x q p ⟨by have := h.down; omega⟩))
    rw [map_zsmul, map_zsmul, map_zsmul]
    congr 1
    generalize x q p ⟨by have := h.down; omega⟩ = v
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]

/-- Chain homotopy `ψ₁ ~ ψ₂` induces `φ ⊗ ψ₁ ~ φ ⊗ ψ₂` on cohomology (via `tensorSwap`). -/
lemma tensorChainMap_mapH_eq_right {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) {ψ₁ ψ₂ : KChainMap B₁ B₂} (H : KHomotopy ψ₁ ψ₂)
    (hB₂ : B₂.IsNatSupported) (n : ℤ) :
    (tensorChainMap φ ψ₁).mapH n = (tensorChainMap φ ψ₂).mapH n := by
  have hL := (tensorHomotopyLeft H φ hB₂).mapH_eq n
  have h1 := congrArg (fun f => KChainMap.mapH f n) (tensorSwap_natural φ ψ₁)
  have h2 := congrArg (fun f => KChainMap.mapH f n) (tensorSwap_natural φ ψ₂)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h1 h2
  refine LinearMap.ext fun z => ?_
  have hsw_inj : Function.Injective ((tensorSwap A₂ B₂).mapH n) :=
    Function.LeftInverse.injective (g := (tensorSwap B₂ A₂).mapH n) fun w => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorSwap B₂ A₂) (tensorSwap A₂ B₂) n).symm w
      rw [tensorSwap_comp_self, KChainMap.mapH_id] at this
      exact this
  apply hsw_inj
  have e1 := LinearMap.congr_fun h1 z
  have e2 := LinearMap.congr_fun h2 z
  simp only [LinearMap.comp_apply] at e1 e2
  rw [e1, e2, hL]

/-- **5-Lemma (Left Factor) for Mapping Fibers:** If `fibMap fA fB hsq` and `fB` are quasi-isos,
then `fA` is a quasi-iso! -/
theorem fibMap_isQuasiIso_left {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (hFib : (KComplex.fibMap fA fB hsq).IsQuasiIso) (hfB : fB.IsQuasiIso) :
    fA.IsQuasiIso := by
  intro n
  have hsqH : ∀ k, (φ₂.mapH k).comp (fA.mapH k) = (fB.mapH k).comp (φ₁.mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, hsq, KChainMap.mapH_comp]
  have hprojH : ∀ k, ((KComplex.fibProj φ₂).mapH k).comp ((KComplex.fibMap fA fB hsq).mapH k) =
      (fA.mapH k).comp ((KComplex.fibProj φ₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, KComplex.fibMap_proj, KChainMap.mapH_comp]
  constructor
  · intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set a := x₁ - x₂
    have hφa2 : fB.mapH n (φ₁.mapH n a) = 0 := by
      have := LinearMap.congr_fun (hsqH n) a
      simp only [LinearMap.comp_apply] at this
      rw [← this, hEq, map_zero]
    have hφa1 : φ₁.mapH n a = 0 := (hfB n).1 (by simpa using hφa2)
    obtain ⟨z₁, hz₁⟩ := (KComplex.fib_exact_at_A φ₁ n a).mp hφa1
    have hproj2 : (KComplex.fibProj φ₂).mapH n ((KComplex.fibMap fA fB hsq).mapH n z₁) = 0 := by
      have := LinearMap.congr_fun (hprojH n) z₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₁, hEq]
    obtain ⟨b₂, hb₂⟩ := (KComplex.fib_exact_at_fib φ₂ n _).mp hproj2
    obtain ⟨b₁, hb₁⟩ := (hfB (n - 1)).2 b₂
    have hEqz : (KComplex.fibMap fA fB hsq).mapH n z₁ =
        (KComplex.fibMap fA fB hsq).mapH n (KComplex.fibConnecting φ₁ n b₁) := by
      have := LinearMap.congr_fun (KComplex.fibMap_connecting fA fB hsq n) b₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hb₁, hb₂]
    have hz_eq : z₁ = KComplex.fibConnecting φ₁ n b₁ := (hFib n).1 hEqz
    rw [← hz₁, hz_eq]
    exact (KComplex.fib_exact_at_fib φ₁ n _).mpr ⟨b₁, rfl⟩
  · intro a₂
    obtain ⟨b₁, hb₁⟩ := (hfB n).2 (φ₂.mapH n a₂)
    have hconn2 : (KComplex.fibMap fA fB hsq).mapH (n + 1) (KComplex.fibConnecting φ₁ (n + 1)
        (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁)) = 0 := by
      have h1 := LinearMap.congr_fun (KComplex.fibMap_connecting fA fB hsq (n + 1))
        (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁)
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      have hcomm : fB.mapH (n + 1 - 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) =
          B₂.H_equiv (add_sub_cancel_right n 1).symm (fB.mapH n b₁) := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (v : B₁.H i),
            fB.mapH j (B₁.H_equiv hij v) = B₂.H_equiv hij (fB.mapH i v) := by
          intro i j hij v; subst hij; rfl
        exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm b₁
      rw [hcomm, hb₁]
      refine (KComplex.fib_exact_at_B φ₂ (n + 1) _).mpr ⟨A₂.H_equiv (add_sub_cancel_right n 1).symm a₂, ?_⟩
      have haux : ∀ (i j : ℤ) (hij : i = j) (v : A₂.H i),
          φ₂.mapH j (A₂.H_equiv hij v) = B₂.H_equiv hij (φ₂.mapH i v) := by
        intro i j hij v; subst hij; rfl
      exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm a₂
    have hconn1 : KComplex.fibConnecting φ₁ (n + 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) = 0 :=
      (hFib (n + 1)).1 (by simpa using hconn2)
    obtain ⟨a₁', ha₁'⟩ := (KComplex.fib_exact_at_B φ₁ (n + 1) _).mp hconn1
    let a₁ : A₁.H n := A₁.H_equiv (add_sub_cancel_right n 1) a₁'
    have hφa₁ : φ₁.mapH n a₁ = b₁ := by
      have haux : ∀ (i j : ℤ) (hij : i = j) (v : A₁.H i),
          φ₁.mapH j (A₁.H_equiv hij v) = B₁.H_equiv hij (φ₁.mapH i v) := by
        intro i j hij v; subst hij; rfl
      have h1 := haux (n + 1 - 1) n (add_sub_cancel_right n 1) a₁'
      rw [ha₁'] at h1
      have h2 : B₁.H_equiv (add_sub_cancel_right n 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) = b₁ := by
        have haux2 : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B₁.H i),
            B₁.H_equiv h2 (B₁.H_equiv h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
        exact haux2 n (n + 1 - 1) _ _ b₁
      exact h1.trans h2
    have hdiff_φ : φ₂.mapH n (a₂ - fA.mapH n a₁) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun (hsqH n) a₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hφa₁, hb₁, sub_self]
    obtain ⟨z₂, hz₂⟩ := (KComplex.fib_exact_at_A φ₂ n _).mp hdiff_φ
    obtain ⟨z₁, hz₁⟩ := (hFib n).2 z₂
    refine ⟨a₁ + (KComplex.fibProj φ₁).mapH n z₁, ?_⟩
    rw [map_add]
    have := LinearMap.congr_fun (hprojH n) z₁
    simp only [LinearMap.comp_apply] at this
    rw [← this, hz₁, hz₂, add_sub_cancel]

/-- Helper linear map on degree `m` for `tensorFibMap`. -/
def tensorFibMapFun {A B C : KComplex.{u, v} K} (f : KChainMap A B) (m : ℕ) :
    (tensorComplex (KComplex.fib f) C).obj (Int.ofNat m) →ₗ[K]
      (KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.ofNat m) :=
  let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
    fun p => LinearMap.fst K _ _
  let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
    fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
      change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
  { toFun := fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) =>
      ((fun p q h => TensorProduct.map (projA p) LinearMap.id (x p q h) :
          (tensorBicomplex A C).totObj m),
       match m, x with
       | 0, _ => (tensorComplex B C).objEq (show Int.negSucc 0 = Int.ofNat 0 - 1 from rfl) PUnit.unit
       | m' + 1, x =>
         (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
           change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
           (fun p' q h => TensorProduct.map (projB p') LinearMap.id
             (x (p' + 1) q ⟨by have := h.down; omega⟩)))
    map_add' := fun (x₁ x₂ : (tensorBicomplex (KComplex.fib f) C).totObj m) => by
      refine Prod.ext (by funext p q h; exact map_add (TensorProduct.map (projA p) LinearMap.id) _ _) ?_
      cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        let e := (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
        let fB : (tensorBicomplex (KComplex.fib f) C).totObj (m' + 1) → (tensorComplex B C).obj (Int.ofNat m') :=
          fun y p' q h => TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change e (fB (x₁ + x₂)) = e (fB x₁) + e (fB x₂)
        rw [← map_add e]; congr 1
        funext p' q h; exact map_add (TensorProduct.map (projB p') LinearMap.id) _ _
    map_smul' := fun r (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => by
      refine Prod.ext (by funext p q h; exact map_smul (TensorProduct.map (projA p) LinearMap.id) r _) ?_
      cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        let e := (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
        let fB : (tensorBicomplex (KComplex.fib f) C).totObj (m' + 1) → (tensorComplex B C).obj (Int.ofNat m') :=
          fun y p' q h => TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change e (fB (r • x)) = r • e (fB x)
        rw [← map_smul e]; congr 1
        funext p' q h; exact map_smul (TensorProduct.map (projB p') LinearMap.id) r _ }

/-- Degreewise bijective chain map `tensorComplex (fib f) C → fib (f ⊗ id_C)` for `ofNat`-supported
complexes `A, B, C`. -/
def tensorFibMap {A B C : KComplex.{u, v} K} (f : KChainMap A B)
    (hB : B.IsNatSupported) :
    KChainMap (tensorComplex (KComplex.fib f) C) (KComplex.fib (tensorChainMap f (KChainMap.id C))) where
  f n := match n with
    | Int.ofNat m => tensorFibMapFun (C := C) f m
    | Int.negSucc _ => 0
  comm n := by
    let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
      fun p => LinearMap.fst K _ _
    let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
      fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
        change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
    have hprojB_d0 : ∀ z : (KComplex.fib f).obj (Int.ofNat 0),
        projB 0 ((KComplex.fib f).dNat 0 z) = f.f (Int.ofNat 0) z.1 := by
      intro z
      have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
          B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
      have h0 : B.dEq (sub_add_cancel (Int.ofNat 0) 1) z.2 = 0 := by
        have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact hB 0
        have hz2 : z.2 = 0 := @Subsingleton.elim _ hsub _ _
        rw [hz2, map_zero]
      have h1 := hcomp (Int.ofNat 0) (Int.ofNat (0 + 1) - 1)
        (add_sub_cancel_right (Int.ofNat 0) 1).symm
        (show Int.ofNat (0 + 1) - 1 = Int.ofNat 0 by change (0 + 1 : ℤ) - 1 = 0; omega)
        (f.f (Int.ofNat 0) z.1 - B.dEq (sub_add_cancel (Int.ofNat 0) 1) z.2)
      exact h1.trans (by rw [h0, sub_zero])
    have hprojB_dSucc : ∀ (p' : ℕ) (z : (KComplex.fib f).obj (Int.ofNat (p' + 1))),
        projB (p' + 1) ((KComplex.fib f).dNat (p' + 1) z) =
          f.f (Int.ofNat (p' + 1)) z.1 - B.dNat p' (projB p' z) := by
      intro p' z
      have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
          B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
      have hd : B.dEq (sub_add_cancel (Int.ofNat (p' + 1)) 1) z.2 = B.dNat p' (projB p' z) := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (hik : i + 1 = j + 1) (v : B.obj i),
            B.dEq hik v = B.d j (B.objEq hij v) := by intro i j hij hik v; subst hij; rfl
        exact haux (Int.ofNat (p' + 1) - 1) (Int.ofNat p')
          (by change (p' + 1 : ℤ) - 1 = p'; omega) (sub_add_cancel (Int.ofNat (p' + 1)) 1) _
      have h1 := hcomp (Int.ofNat (p' + 1)) (Int.ofNat ((p' + 1) + 1) - 1)
        (add_sub_cancel_right (Int.ofNat (p' + 1)) 1).symm
        (show Int.ofNat ((p' + 1) + 1) - 1 = Int.ofNat (p' + 1) by change (p' + 2 : ℤ) - 1 = p' + 1; omega)
        (f.f (Int.ofNat (p' + 1)) z.1 - B.dEq (sub_add_cancel (Int.ofNat (p' + 1)) 1) z.2)
      exact h1.trans (by rw [hd])
    cases n with
    | negSucc k =>
      cases k with
      | zero =>
        refine LinearMap.ext fun _ => Prod.ext (by funext p q h; exact (map_zero _).symm) ?_
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      refine LinearMap.ext fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => ?_
      let fx1 : (tensorBicomplex A C).totObj m :=
        fun p q h => TensorProduct.map (projA p) LinearMap.id (x p q h)
      refine Prod.ext ?_ ?_
      · -- First component (A ⊗ C):
        funext p q h
        have hd : p + q = m + 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            change (tensorBicomplex A C).totD m fx1 0 (q' + 1) h =
              TensorProduct.map (projA 0) LinearMap.id ((tensorBicomplex (KComplex.fib f) C).totD m x 0 (q' + 1) h)
            rw [KBicomplex.totD_zero_succ (tensorBicomplex A C) m q' h fx1,
                KBicomplex.totD_zero_succ (tensorBicomplex (KComplex.fib f) C) m q' h x]
            change (C.dNat q').lTensor (A.obj (Int.ofNat 0)) (TensorProduct.map (projA 0) LinearMap.id (x 0 q' ⟨by omega⟩)) =
              TensorProduct.map (projA 0) LinearMap.id ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat 0)) (x 0 q' ⟨by omega⟩))
            generalize x 0 q' ⟨by omega⟩ = v
            induction v using TensorProduct.inductionOn with
            | tmul a c => simp
            | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
        | succ p' =>
          cases q with
          | zero =>
            change (tensorBicomplex A C).totD m fx1 (p' + 1) 0 h =
              TensorProduct.map (projA (p' + 1)) LinearMap.id ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) 0 h)
            rw [KBicomplex.totD_succ_zero (tensorBicomplex A C) m p' h fx1,
                KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) m p' h x]
            change (A.dNat p').rTensor (C.obj (Int.ofNat 0)) (TensorProduct.map (projA p') LinearMap.id (x p' 0 ⟨by omega⟩)) =
              TensorProduct.map (projA (p' + 1)) LinearMap.id (((KComplex.fib f).dNat p').rTensor (C.obj (Int.ofNat 0)) (x p' 0 ⟨by omega⟩))
            generalize x p' 0 ⟨by omega⟩ = v
            induction v using TensorProduct.inductionOn with
            | tmul a c => simp [projA]; rfl
            | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
          | succ q' =>
            change (tensorBicomplex A C).totD m fx1 (p' + 1) (q' + 1) h =
              TensorProduct.map (projA (p' + 1)) LinearMap.id
                ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) (q' + 1) h)
            rw [KBicomplex.totD_succ_succ (tensorBicomplex A C) m p' q' h fx1,
                KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) m p' q' h x,
                map_add, map_zsmul]
            congr 1
            · change (A.dNat p').rTensor (C.obj (Int.ofNat (q' + 1)))
                  (TensorProduct.map (projA p') LinearMap.id (x p' (q' + 1) ⟨by omega⟩)) =
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat p').rTensor (C.obj (Int.ofNat (q' + 1))) (x p' (q' + 1) ⟨by omega⟩))
              generalize x p' (q' + 1) ⟨by omega⟩ = v
              induction v using TensorProduct.inductionOn with
              | tmul a c => simp [projA]; rfl
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
            · congr 1
              change (C.dNat q').lTensor (A.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (projA (p' + 1)) LinearMap.id (x (p' + 1) q' ⟨by omega⟩)) =
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat (p' + 1))) (x (p' + 1) q' ⟨by omega⟩))
              generalize x (p' + 1) q' ⟨by omega⟩ = v
              induction v using TensorProduct.inductionOn with
              | tmul a c => simp
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
      · -- Second component (B ⊗ C):
        apply ((tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)).injective
        have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
            (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
          intro i j h1 h2 v; subst h1; rfl
        change (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (((KComplex.fib (tensorChainMap f (KChainMap.id C))).d (Int.ofNat m) (tensorFibMapFun (C := C) f m x)).2) =
          (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            ((tensorFibMapFun (C := C) f (m + 1) ((tensorComplex (KComplex.fib f) C).d (Int.ofNat m) x)).2)
        have hLHS : (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (((KComplex.fib (tensorChainMap f (KChainMap.id C))).d (Int.ofNat m) (tensorFibMapFun (C := C) f m x)).2) =
            (tensorChainMap f (KChainMap.id C)).f (Int.ofNat m) (tensorFibMapFun (C := C) f m x).1 -
              (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat m) 1) (tensorFibMapFun (C := C) f m x).2 :=
          hcomp (Int.ofNat m) (Int.ofNat m + 1 - 1) _ _ _
        have hRHS : (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            ((tensorFibMapFun (C := C) f (m + 1) ((tensorComplex (KComplex.fib f) C).d (Int.ofNat m) x)).2) =
            (fun p' q h => TensorProduct.map (projB p') LinearMap.id
              ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) q ⟨by have := h.down; omega⟩) :
                (tensorBicomplex B C).totObj m) :=
          hcomp (Int.ofNat m) (Int.ofNat (m + 1) - 1) _ _ _
        rw [hLHS, hRHS]
        cases m with
        | zero =>
          have hd0 : (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat 0) 1) (tensorFibMapFun (C := C) f 0 x).2 = 0 := by
            have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
              have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
              rw [this]; exact inferInstanceAs (Subsingleton PUnit)
            have hz : (tensorFibMapFun (C := C) f 0 x).2 = 0 := @Subsingleton.elim _ hsub _ _
            rw [hz, map_zero]
          rw [hd0, sub_zero]
          funext p' q h
          have hpq : p' + q = 0 := h.down
          have hp : p' = 0 := by omega
          have hq : q = 0 := by omega
          subst hp; subst hq
          change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
              (TensorProduct.map (projA 0) LinearMap.id (x 0 0 h)) =
            TensorProduct.map (projB 0) LinearMap.id
              ((tensorBicomplex (KComplex.fib f) C).totD 0 x 1 0 ⟨rfl⟩)
          rw [KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) 0 0]
          change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
              (TensorProduct.map (projA 0) LinearMap.id (x 0 0 h)) =
            TensorProduct.map (projB 0) LinearMap.id
              (((KComplex.fib f).dNat 0).rTensor (C.obj (Int.ofNat 0)) (x 0 0 h))
          generalize x 0 0 h = v
          induction v using TensorProduct.inductionOn with
          | tmul z c =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, hprojB_d0]
            rfl
          | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
        | succ m' =>
          let gx : (tensorBicomplex B C).totObj m' :=
            fun p' q h => TensorProduct.map (projB p') LinearMap.id (x (p' + 1) q ⟨by have := h.down; omega⟩)
          have hd_m : (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1) (tensorFibMapFun (C := C) f (m' + 1) x).2 =
              (tensorBicomplex B C).totD m' gx := by
            have haux : ∀ (i j : ℤ) (hij : i = j) (h1 : j + 1 = Int.ofNat (m' + 1))
                (h2 : i + 1 = Int.ofNat (m' + 1)) (v : (tensorComplex B C).obj i),
                (tensorComplex B C).dEq h1 ((tensorComplex B C).objEq hij v) =
                  (tensorComplex B C).dEq h2 v := by intro i j hij h1 h2 v; subst hij; rfl
            exact haux (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ rfl _
          rw [hd_m]
          funext p' q h
          have hd : p' + q = m' + 1 := h.down
          have hV_id : ∀ (a : ℕ) (b : ℕ) (v : (KComplex.fib f).obj (Int.ofNat (a + 1)) ⊗[K] C.obj (Int.ofNat b)),
              (C.dNat b).lTensor (B.obj (Int.ofNat a)) (TensorProduct.map (projB a) LinearMap.id v) =
                TensorProduct.map (projB a) LinearMap.id
                  ((C.dNat b).lTensor ((KComplex.fib f).obj (Int.ofNat (a + 1))) v) := by
            intro a b v
            induction v using TensorProduct.inductionOn with
            | tmul z c => simp
            | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
          cases p' with
          | zero =>
            cases q with
            | zero => omega
            | succ q' =>
              change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
                  (TensorProduct.map (projA 0) LinearMap.id (x 0 (q' + 1) h)) -
                  ((tensorBicomplex B C).totD m' gx 0 (q' + 1) h :
                    B.obj (Int.ofNat 0) ⊗[K] C.obj (Int.ofNat (q' + 1))) =
                TensorProduct.map (projB 0) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x 1 (q' + 1) ⟨by omega⟩)
              rw [KBicomplex.totD_zero_succ (tensorBicomplex B C) m' q' h gx,
                  KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) (m' + 1) 0 q' ⟨by omega⟩ x,
                  map_add, map_zsmul, pow_one, neg_one_zsmul]
              have hV0 := hV_id 0 q' (x 1 q' ⟨by omega⟩)
              change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
                  (TensorProduct.map (projA 0) LinearMap.id (x 0 (q' + 1) h)) -
                  (C.dNat q').lTensor (B.obj (Int.ofNat 0))
                    (TensorProduct.map (projB 0) LinearMap.id (x 1 q' ⟨by omega⟩)) =
                TensorProduct.map (projB 0) LinearMap.id
                  (((KComplex.fib f).dNat 0).rTensor (C.obj (Int.ofNat (q' + 1))) (x 0 (q' + 1) h)) +
                -(TensorProduct.map (projB 0) LinearMap.id
                  ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat 1)) (x 1 q' ⟨by omega⟩)))
              rw [← hV0, sub_eq_add_neg]
              congr 1
              generalize x 0 (q' + 1) h = v
              induction v using TensorProduct.inductionOn with
              | tmul z c =>
                simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, hprojB_d0]
                rfl
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
          | succ p'' =>
            cases q with
            | zero =>
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) 0 h)) -
                  ((tensorBicomplex B C).totD m' gx (p'' + 1) 0 h :
                    B.obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat 0)) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x (p'' + 2) 0 ⟨by omega⟩)
              rw [KBicomplex.totD_succ_zero (tensorBicomplex B C) m' p'' h gx,
                  KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) (m' + 1) (p'' + 1) ⟨by omega⟩ x]
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) 0 h)) -
                  (B.dNat p'').rTensor (C.obj (Int.ofNat 0))
                    (TensorProduct.map (projB p'') LinearMap.id (x (p'' + 1) 0 h)) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat 0)) (x (p'' + 1) 0 h))
              generalize x (p'' + 1) 0 h = v
              induction v using TensorProduct.inductionOn with
              | tmul z c =>
                simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                  hprojB_dSucc, TensorProduct.sub_tmul]
                rfl
              | add v₁ v₂ h1 h2 =>
                simp only [map_add]
                rw [← sub_add_sub_comm, h1, h2]
            | succ q' =>
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) (q' + 1) h)) -
                  ((tensorBicomplex B C).totD m' gx (p'' + 1) (q' + 1) h :
                    B.obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat (q' + 1))) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x (p'' + 2) (q' + 1) ⟨by omega⟩)
              rw [KBicomplex.totD_succ_succ (tensorBicomplex B C) m' p'' q' h gx,
                  KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) (m' + 1) (p'' + 1) q' ⟨by omega⟩ x,
                  map_add, map_zsmul]
              have hVp := hV_id (p'' + 1) q' (x (p'' + 2) q' ⟨by omega⟩)
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) (q' + 1) h)) -
                  ((B.dNat p'').rTensor (C.obj (Int.ofNat (q' + 1)))
                      (TensorProduct.map (projB p'') LinearMap.id (x (p'' + 1) (q' + 1) h)) +
                    (-1 : ℤ) ^ (p'' + 1) •
                      ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                        (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩)))) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat (q' + 1)))
                    (x (p'' + 1) (q' + 1) h)) +
                (-1 : ℤ) ^ (p'' + 2) •
                  (TensorProduct.map (projB (p'' + 1)) LinearMap.id
                    ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat (p'' + 2)))
                      (x (p'' + 2) q' ⟨by omega⟩)))
              rw [← hVp]
              have hpart1 : ∀ (v : (KComplex.fib f).obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat (q' + 1))),
                  TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                    (TensorProduct.map (projA (p'' + 1)) LinearMap.id v) -
                  (B.dNat p'').rTensor (C.obj (Int.ofNat (q' + 1)))
                    (TensorProduct.map (projB p'') LinearMap.id v) =
                  TensorProduct.map (projB (p'' + 1)) LinearMap.id
                    (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat (q' + 1))) v) := by
                intro v
                induction v using TensorProduct.inductionOn with
                | tmul z c =>
                  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                    hprojB_dSucc, TensorProduct.sub_tmul]
                  rfl
                | add v₁ v₂ h1 h2 =>
                  simp only [map_add]
                  rw [← sub_add_sub_comm, h1, h2]
              have hsign : -((-1 : ℤ) ^ (p'' + 1) •
                  ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                    (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩)))) =
                  (-1 : ℤ) ^ (p'' + 2) •
                    ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                      (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩))) := by
                rw [pow_succ (-1 : ℤ) (p'' + 1), mul_neg_one, neg_smul]
              rw [sub_add_eq_sub_sub, hpart1, sub_eq_add_neg, hsign]

lemma tensorFibMap_isQuasiIso {A B C : KComplex.{u, v} K} (f : KChainMap A B)
    (hB : B.IsNatSupported) :
    (tensorFibMap (C := C) f hB).IsQuasiIso := by
  intro n
  -- Prove degreewise bijectivity directly (hence bijective on cohomology!):
  suffices hbij : ∀ k : ℤ, Function.Bijective ((tensorFibMap (C := C) f hB).f k) by
    let inv : KChainMap (KComplex.fib (tensorChainMap f (KChainMap.id C)))
        (tensorComplex (KComplex.fib f) C) :=
      { f := fun k => (LinearEquiv.ofBijective _ (hbij k)).symm.toLinearMap
        comm := fun k => LinearMap.ext fun y => by
          apply (hbij (k + 1)).1
          have h1 := (tensorFibMap (C := C) f hB).comm_apply k ((LinearEquiv.ofBijective _ (hbij k)).symm y)
          have h2 : (tensorFibMap (C := C) f hB).f k ((LinearEquiv.ofBijective _ (hbij k)).symm y) = y :=
            (LinearEquiv.ofBijective _ (hbij k)).apply_symm_apply y
          have h3 : (tensorFibMap (C := C) f hB).f (k + 1)
              ((LinearEquiv.ofBijective _ (hbij (k + 1))).symm
                ((KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y)) =
              (KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y :=
            (LinearEquiv.ofBijective _ (hbij (k + 1))).apply_symm_apply _
          change (tensorFibMap (C := C) f hB).f (k + 1)
              ((tensorComplex (KComplex.fib f) C).d k ((LinearEquiv.ofBijective _ (hbij k)).symm y)) =
            (tensorFibMap (C := C) f hB).f (k + 1)
              ((LinearEquiv.ofBijective _ (hbij (k + 1))).symm
                ((KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y))
          rw [← h1, h2, h3] }
    have hL : inv.comp (tensorFibMap (C := C) f hB) = KChainMap.id _ := by
      apply KChainMap.ext; intro k; refine LinearMap.ext fun x => ?_
      exact (LinearEquiv.ofBijective _ (hbij k)).symm_apply_apply x
    have hR : (tensorFibMap (C := C) f hB).comp inv = KChainMap.id _ := by
      apply KChainMap.ext; intro k; refine LinearMap.ext fun y => ?_
      exact (LinearEquiv.ofBijective _ (hbij k)).apply_symm_apply y
    exact ⟨Function.LeftInverse.injective (g := inv.mapH n) fun x => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp inv (tensorFibMap (C := C) f hB) n).symm x
        rw [hL, KChainMap.mapH_id] at this; exact this,
      Function.RightInverse.surjective (g := inv.mapH n) fun y => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorFibMap (C := C) f hB) inv n).symm y
        rw [hR, KChainMap.mapH_id] at this; exact this⟩
  intro k
  cases k with
  | negSucc j =>
    have h1 : Subsingleton ((tensorComplex (KComplex.fib f) C).obj (Int.negSucc j)) :=
      inferInstanceAs (Subsingleton PUnit)
    have h2 : Subsingleton ((KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.negSucc j)) :=
      KComplex.fib_isNatSupported _ (tensorComplex_isNatSupported A C) (tensorComplex_isNatSupported B C) j
    refine ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
            fun _ => ⟨PUnit.unit, @Subsingleton.elim _ h2 _ _⟩⟩
  | ofNat m =>
    -- Explicit inverse on `(A ⊗ C)^m × (B ⊗ C)^{m-1} → (Fib f ⊗ C)^m`!
    let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
      fun p => LinearMap.fst K _ _
    let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
      fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
        change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
    let inclA : ∀ p : ℕ, A.obj (Int.ofNat p) →ₗ[K] (KComplex.fib f).obj (Int.ofNat p) :=
      fun p => LinearMap.inl K _ _
    let inclB : ∀ p' : ℕ, B.obj (Int.ofNat p') →ₗ[K] (KComplex.fib f).obj (Int.ofNat (p' + 1)) :=
      fun p' => (LinearMap.inr K _ _).comp
        (B.objEq (show Int.ofNat p' = Int.ofNat (p' + 1) - 1 by
          change (p' : ℤ) = (p' + 1 : ℤ) - 1; omega)).toLinearMap
    let invFun : (KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.ofNat m) →
        (tensorBicomplex (KComplex.fib f) C).totObj m := fun xy p q h =>
      match p, h with
      | 0, h => TensorProduct.map (inclA 0) LinearMap.id (xy.1 0 q h)
      | p' + 1, h =>
        match m, h with
        | 0, h => absurd h.down (by omega)
        | m' + 1, h =>
          let yB : (tensorBicomplex B C).totObj m' :=
            (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
          TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy.1 (p' + 1) q h) +
          TensorProduct.map (inclB p') LinearMap.id (yB p' q ⟨by have := h.down; omega⟩)
    refine ⟨Function.LeftInverse.injective (g := invFun) fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => ?_,
            Function.RightInverse.surjective (g := invFun) fun xy => ?_⟩
    · funext p q h
      cases p with
      | zero =>
        change TensorProduct.map (inclA 0) LinearMap.id
            (TensorProduct.map (projA 0) LinearMap.id (x 0 q h)) = x 0 q h
        generalize x 0 q h = v
        induction v using TensorProduct.inductionOn with
        | tmul z c =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
          congr 1
          refine Prod.ext rfl ?_
          have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact hB 0
          exact @Subsingleton.elim _ hsub _ _
        | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
      | succ p' =>
        cases m with
        | zero => exact absurd h.down (by omega)
        | succ m' =>
          have hcompBC : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
              (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
            intro i j h1 h2 v; subst h1; rfl
          let xC : (tensorComplex (KComplex.fib f) C).obj (Int.ofNat (m' + 1)) := x
          have hyB : (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) xC).2) =
              (fun a b hab => TensorProduct.map (projB a) LinearMap.id
                (x (a + 1) b ⟨by have := hab.down; omega⟩) : (tensorBicomplex B C).totObj m') :=
            hcompBC (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ _
          change TensorProduct.map (inclA (p' + 1)) LinearMap.id
              (TensorProduct.map (projA (p' + 1)) LinearMap.id (x (p' + 1) q h)) +
            TensorProduct.map (inclB p') LinearMap.id
              (((tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
                change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) xC).2))
                p' q ⟨by have := h.down; omega⟩) = x (p' + 1) q h
          rw [hyB]
          dsimp only
          generalize x (p' + 1) q h = v
          induction v using TensorProduct.inductionOn with
          | tmul z c =>
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
                TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
                ← TensorProduct.add_tmul]
            congr 1
            refine Prod.ext (add_zero z.1) ?_
            have hcompB : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
                B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
            change 0 + B.objEq _ (B.objEq _ z.2) = z.2
            rw [zero_add, hcompB (Int.ofNat (p' + 1) - 1) (Int.ofNat p')]
          | add v₁ v₂ h1 h2 =>
            rw [map_add, map_add, map_add, map_add]
            calc _ = (TensorProduct.map (inclA (p' + 1)) LinearMap.id
                    (TensorProduct.map (projA (p' + 1)) LinearMap.id v₁) +
                  TensorProduct.map (inclB p') LinearMap.id
                    (TensorProduct.map (projB p') LinearMap.id v₁)) +
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id
                    (TensorProduct.map (projA (p' + 1)) LinearMap.id v₂) +
                  TensorProduct.map (inclB p') LinearMap.id
                    (TensorProduct.map (projB p') LinearMap.id v₂)) := by abel
              _ = v₁ + v₂ := by rw [h1, h2]
    · let xy1 : (tensorBicomplex A C).totObj m := xy.1
      refine Prod.ext ?_ ?_
      · funext p q h
        cases p with
        | zero =>
          change TensorProduct.map (projA 0) LinearMap.id
              (TensorProduct.map (inclA 0) LinearMap.id (xy1 0 q h)) = xy1 0 q h
          generalize xy1 0 q h = v
          induction v using TensorProduct.inductionOn with
          | tmul a c =>
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
            rfl
          | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
        | succ p' =>
          cases m with
          | zero => exact absurd h.down (by omega)
          | succ m' =>
            let yB : (tensorBicomplex B C).totObj m' :=
              (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
                change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
            change TensorProduct.map (projA (p' + 1)) LinearMap.id
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy1 (p' + 1) q h) +
                 TensorProduct.map (inclB p') LinearMap.id (yB p' q ⟨by have := h.down; omega⟩)) = xy1 (p' + 1) q h
            rw [map_add (TensorProduct.map (projA (p' + 1)) LinearMap.id)]
            have h1 : ∀ (v : A.obj (Int.ofNat (p' + 1)) ⊗[K] C.obj (Int.ofNat q)),
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (TensorProduct.map (inclA (p' + 1)) LinearMap.id v) = v := by
              intro v
              induction v using TensorProduct.inductionOn with
              | tmul a c =>
                rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
                rfl
              | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb]
            have h2 : ∀ (v : B.obj (Int.ofNat p') ⊗[K] C.obj (Int.ofNat q)),
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (TensorProduct.map (inclB p') LinearMap.id v) = 0 := by
              intro v
              induction v using TensorProduct.inductionOn with
              | tmul b c =>
                rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
                exact TensorProduct.zero_tmul _ _
              | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb, add_zero]
            rw [h1, h2, add_zero]
      · cases m with
        | zero =>
          have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsub _ _
        | succ m' =>
          apply ((tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
            change (m' + 1 : ℤ) - 1 = m'; omega)).injective
          have hcompBC : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
              (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
            intro i j h1 h2 v; subst h1; rfl
          let yB : (tensorComplex B C).obj (Int.ofNat m') :=
            (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
          have hLHS : (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) (invFun xy)).2) =
              (fun p' q h => TensorProduct.map (projB p') LinearMap.id
                (invFun xy (p' + 1) q ⟨by have := h.down; omega⟩) : (tensorComplex B C).obj (Int.ofNat m')) :=
            hcompBC (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ _
          change (tensorComplex B C).objEq _ (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) (invFun xy)).2) = yB
          rw [hLHS]
          funext p' q h
          change TensorProduct.map (projB p') LinearMap.id
              (TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy1 (p' + 1) q ⟨by have := h.down; omega⟩) +
               TensorProduct.map (inclB p') LinearMap.id (yB p' q h)) = yB p' q h
          rw [map_add (TensorProduct.map (projB p') LinearMap.id)]
          have h1 : ∀ (v : A.obj (Int.ofNat (p' + 1)) ⊗[K] C.obj (Int.ofNat q)),
              TensorProduct.map (projB p') LinearMap.id
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id v) = 0 := by
            intro v
            induction v using TensorProduct.inductionOn with
            | tmul a c =>
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
              have h0 : projB p' (inclA (p' + 1) a) = 0 := map_zero (B.objEq _)
              rw [h0, TensorProduct.zero_tmul]
            | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb, add_zero]
          have h2 : ∀ (v : B.obj (Int.ofNat p') ⊗[K] C.obj (Int.ofNat q)),
              TensorProduct.map (projB p') LinearMap.id
                (TensorProduct.map (inclB p') LinearMap.id v) = v := by
            intro v
            induction v using TensorProduct.inductionOn with
            | tmul b c =>
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
              congr 1
              have hcompB : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
                  B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
              exact hcompB (Int.ofNat p') (Int.ofNat (p' + 1) - 1) _ _ b
            | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb]
          rw [h1, h2, zero_add]

end AlgebraicKunneth

/-! ### Splitting & Pure Linear-Algebraic Künneth over a Field `K` -/

section FieldKunneth

variable {K : Type u} [Field K]

/-- Zero-differential cohomology complex `H•(C)`. -/
abbrev cohomComplex (C : KComplex.{u, v} K) : KComplex.{u, v} K where
  obj n := C.H n
  d _ := 0
  d_comp_d _ := by ext; rfl

lemma cohomComplex_isNatSupported (C : KComplex.{u, v} K) (hC : C.IsNatSupported) :
    (cohomComplex C).IsNatSupported := fun k => by
  have hsub : Subsingleton (C.obj (Int.negSucc k)) := hC k
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | H a =>
  induction b using Submodule.Quotient.induction_on with | H b =>
  congr 1; apply Subtype.ext; exact @Subsingleton.elim _ hsub _ _

/-- For a zero-differential complex `C`, `H^n(C) ≃ₗ[K] C.obj n`. -/
def H_equiv_of_d_eq_zero (C : KComplex.{u, v} K) (hd : ∀ n, C.d n = 0) (n : ℤ) :
    C.H n ≃ₗ[K] C.obj n := by
  have hcyc : C.cycles n = ⊤ := by
    rw [KComplex.cycles, hd n, LinearMap.ker_zero]
  have hbd : C.boundariesInCycles n = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change x = 0
    have hd0 : C.dEq (sub_add_cancel n 1) y = 0 := by
      have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i), C.dEq hij v = 0 := by
        intro i j hij v; subst hij; change C.d i v = 0; rw [hd i]; rfl
      exact haux (n - 1) n (sub_add_cancel n 1) y
    exact hy.symm.trans hd0
  exact (Submodule.quotEquivOfEqBot (C.boundariesInCycles n) hbd).trans
    (LinearEquiv.ofBijective (C.cycles n).subtype
      ⟨Submodule.injective_subtype _, fun x => ⟨⟨x, by rw [hcyc]; trivial⟩, rfl⟩⟩)

/-- Over a field `K`, every `KComplex K` is chain-homotopy-equivalent to its zero-differential
cohomology complex `cohomComplex C`! -/
structure FieldComplexSplit (C : KComplex.{u, v} K) where
  sect : KChainMap (cohomComplex C) C
  retract : KChainMap C (cohomComplex C)
  retract_comp_sect : retract.comp sect = KChainMap.id (cohomComplex C)
  sect_comp_retract : KHomotopy (sect.comp retract) (KChainMap.id C)
  retract_on_cycles : ∀ (n : ℤ) (x : C.obj n) (hx : C.d n x = 0),
    retract.f n x = C.mkH n x hx

/-- Construct a `FieldComplexSplit C` for any `KComplex K` over a field `K`. -/
def fieldComplexSplit (C : KComplex.{u, v} K) : FieldComplexSplit C := by
  classical
  -- Step 1: Split `C.obj n = C.cycles n ⊕ S n` via `Submodule.exists_isCompl`.
  have hS : ∀ n : ℤ, ∃ S : Submodule K (C.obj n), IsCompl (C.cycles n) S :=
    fun n => Submodule.exists_isCompl (C.cycles n)
  choose S hS_compl using hS
  -- Step 2: Split `C.cycles n = (C.boundariesInCycles n) ⊕ Hsub n`.
  have hH : ∀ n : ℤ, ∃ Hsub : Submodule K (C.cycles n), IsCompl (C.boundariesInCycles n) Hsub :=
    fun n => Submodule.exists_isCompl (C.boundariesInCycles n)
  choose Hsub hH_compl using hH
  -- Projection `projZ n : C.obj n →ₗ[K] C.cycles n` along `S n`:
  let projZ : ∀ n : ℤ, C.obj n →ₗ[K] C.cycles n := fun n =>
    (C.cycles n).projectionOnto (S n) (hS_compl n)
  let projS : ∀ n : ℤ, C.obj n →ₗ[K] S n := fun n =>
    (S n).projectionOnto (C.cycles n) (hS_compl n).symm
  -- Decomposition `x = projZ x + projS x`:
  have hZS_add : ∀ (n : ℤ) (x : C.obj n), (projZ n x : C.obj n) + (projS n x : C.obj n) = x :=
    fun n x => Submodule.projection_add_projection_eq_self (hS_compl n) x
  -- Inside `C.cycles n`, `projB` and `projH`:
  let projB : ∀ n : ℤ, C.cycles n →ₗ[K] C.boundariesInCycles n := fun n =>
    (C.boundariesInCycles n).projectionOnto (Hsub n) (hH_compl n)
  let projH : ∀ n : ℤ, C.cycles n →ₗ[K] Hsub n := fun n =>
    (Hsub n).projectionOnto (C.boundariesInCycles n) (hH_compl n).symm
  have hBH_add : ∀ (n : ℤ) (z : C.cycles n), (projB n z : C.cycles n) + (projH n z : C.cycles n) = z :=
    fun n z => Submodule.projection_add_projection_eq_self (hH_compl n) z
  -- `Hsub n ≃ₗ[K] C.H n` via quotient map:
  let eH : ∀ n : ℤ, Hsub n ≃ₗ[K] C.H n := fun n =>
    LinearEquiv.ofBijective ((C.boundariesInCycles n).mkQ.comp (Hsub n).subtype)
      ⟨fun u v hEq => by
        rw [← sub_eq_zero] at hEq ⊢
        have hmem : (u - v : C.cycles n) ∈ C.boundariesInCycles n := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (C.boundariesInCycles n).mkQ (u.1 - v.1) = 0
          rw [map_sub]; exact hEq
        have hmemH : (u - v : C.cycles n) ∈ Hsub n := (Hsub n).sub_mem u.2 v.2
        have h0 : (u - v : C.cycles n) = 0 :=
          Submodule.disjoint_def.mp (hH_compl n).disjoint _ hmem hmemH
        exact Subtype.ext h0,
       fun q => by
        induction q using Submodule.Quotient.induction_on with | H z =>
        refine ⟨projH n z, ?_⟩
        change Submodule.Quotient.mk (projH n z : C.cycles n) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        have heq : (projH n z : C.cycles n) - z = -(projB n z : C.cycles n) := by
          have h := hBH_add n z
          set b : C.cycles n := (projB n z : C.cycles n)
          set c : C.cycles n := (projH n z : C.cycles n)
          rw [← h]; abel
        rw [heq]; exact Submodule.neg_mem _ (projB n z).2⟩
  -- `S (n - 1) ≃ₗ[K] C.boundariesInCycles n` via `C.dEq (sub_add_cancel n 1)`:
  let dToB : ∀ n : ℤ, S (n - 1) →ₗ[K] C.boundariesInCycles n := fun n =>
    { toFun := fun s => ⟨⟨C.dEq (sub_add_cancel n 1) s.1, C.d_dEq (sub_add_cancel n 1) s.1⟩,
        ⟨s.1, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let eSB : ∀ n : ℤ, S (n - 1) ≃ₗ[K] C.boundariesInCycles n := fun n =>
    LinearEquiv.ofBijective (dToB n)
      ⟨fun s₁ s₂ hEq => by
        have hd : C.dEq (sub_add_cancel n 1) (s₁.1 - s₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg (fun b => b.1.1) hEq
        have hcyc : s₁.1 - s₂.1 ∈ C.cycles (n - 1) := by
          have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i),
              C.dEq hij v = 0 → C.d i v = 0 := by intro i j hij v hv; subst hij; exact hv
          exact haux (n - 1) n (sub_add_cancel n 1) _ hd
        have hs : s₁.1 - s₂.1 ∈ S (n - 1) := (S (n - 1)).sub_mem s₁.2 s₂.2
        have h0 : s₁.1 - s₂.1 = 0 :=
          Submodule.disjoint_def.mp (hS_compl (n - 1)).disjoint _ hcyc hs
        exact Subtype.ext (sub_eq_zero.mp h0),
       fun b => by
        obtain ⟨y, hy⟩ : b.1.1 ∈ C.boundaries n := b.2
        refine ⟨projS (n - 1) y, Subtype.ext (Subtype.ext ?_)⟩
        change C.dEq (sub_add_cancel n 1) (projS (n - 1) y : C.obj (n - 1)) = b.1.1
        have hdz : C.dEq (sub_add_cancel n 1) (projZ (n - 1) y : C.obj (n - 1)) = 0 := by
          have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i),
              C.d i v = 0 → C.dEq hij v = 0 := by intro i j hij v hv; subst hij; exact hv
          exact haux (n - 1) n (sub_add_cancel n 1) _ (projZ (n - 1) y).2
        have hsum := congrArg (C.dEq (sub_add_cancel n 1)) (hZS_add (n - 1) y)
        rw [map_add, hdz, zero_add] at hsum
        exact hsum.trans hy⟩
  -- Section `cohomComplex C → C`:
  let sect : KChainMap (cohomComplex C) C :=
    { f := fun n => (C.cycles n).subtype.comp ((Hsub n).subtype.comp (eH n).symm.toLinearMap)
      comm := fun n => LinearMap.ext fun (q : C.H n) => by
        change C.d n ((Hsub n).subtype ((eH n).symm q) : C.obj n) =
          (C.cycles (n + 1)).subtype ((Hsub (n + 1)).subtype ((eH (n + 1)).symm 0))
        have h0 : C.d n ((Hsub n).subtype ((eH n).symm q) : C.obj n) = 0 :=
          ((Hsub n).subtype ((eH n).symm q)).2
        rw [h0, map_zero, map_zero, map_zero] }
  -- Retraction `C → cohomComplex C`:
  let retract : KChainMap C (cohomComplex C) :=
    { f := fun n => (C.boundariesInCycles n).mkQ.comp (projZ n)
      comm := fun n => LinearMap.ext fun x => by
        change (0 : C.H (n + 1)) = (C.boundariesInCycles (n + 1)).mkQ (projZ (n + 1) (C.d n x))
        have hdx_cyc : C.d n x ∈ C.cycles (n + 1) := C.d_d n x
        have hpz : projZ (n + 1) (C.d n x) = ⟨C.d n x, hdx_cyc⟩ :=
          Submodule.projectionOnto_apply_left (hS_compl (n + 1)) ⟨C.d n x, hdx_cyc⟩
        rw [hpz]
        symm
        change Submodule.Quotient.mk (⟨C.d n x, hdx_cyc⟩ : C.cycles (n + 1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change C.d n x ∈ C.boundaries (n + 1)
        exact (C.mem_boundaries_succ_iff n (C.d n x)).mpr ⟨x, rfl⟩ }
  -- Contracting homotopy `h n : C.obj n →ₗ[K] C.obj (n - 1)` sending `x ↦ - (eSB n)⁻¹ (projB n (projZ n x))`:
  let hMap : ∀ n : ℤ, C.obj n →ₗ[K] C.obj (n - 1) := fun n =>
    -((S (n - 1)).subtype.comp ((eSB n).symm.toLinearMap.comp ((projB n).comp (projZ n))))
  refine
    { sect := sect
      retract := retract
      retract_comp_sect := by
        apply KChainMap.ext; intro n; refine LinearMap.ext fun (q : C.H n) => ?_
        change (C.boundariesInCycles n).mkQ (projZ n ((Hsub n).subtype ((eH n).symm q) : C.obj n)) = q
        have hpz : projZ n ((Hsub n).subtype ((eH n).symm q) : C.obj n) = (Hsub n).subtype ((eH n).symm q) :=
          Submodule.projectionOnto_apply_left (hS_compl n) ((Hsub n).subtype ((eH n).symm q))
        rw [hpz]
        exact (eH n).apply_symm_apply q
      sect_comp_retract :=
        { h := hMap
          eq := fun n x => by
            -- `sect (retract x) = (projH n (projZ n x) : C.obj n)`!
            have hsr : sect.f n (retract.f n x) = (projH n (projZ n x) : C.obj n) := by
              have hq : retract.f n x = eH n (projH n (projZ n x)) := by
                change Submodule.Quotient.mk (projZ n x) = Submodule.Quotient.mk (projH n (projZ n x) : C.cycles n)
                rw [Submodule.Quotient.eq]
                have heq : projZ n x - (projH n (projZ n x) : C.cycles n) = (projB n (projZ n x) : C.cycles n) := by
                  have h := hBH_add n (projZ n x)
                  set b : C.cycles n := (projB n (projZ n x) : C.cycles n)
                  set c : C.cycles n := (projH n (projZ n x) : C.cycles n)
                  rw [← h]; abel
                rw [heq]; exact (projB n (projZ n x)).2
              change ((Hsub n).subtype ((eH n).symm (retract.f n x)) : C.obj n) = _
              rw [hq, (eH n).symm_apply_apply]; rfl
            -- `dEq (hMap n x) = - (projB n (projZ n x) : C.obj n)`!
            have hdh : C.dEq (sub_add_cancel n 1) (hMap n x) = -(projB n (projZ n x) : C.obj n) := by
              change C.dEq (sub_add_cancel n 1) (-((eSB n).symm (projB n (projZ n x)) : C.obj (n - 1))) = _
              rw [map_neg]
              congr 1
              have happ := (eSB n).apply_symm_apply (projB n (projZ n x))
              exact congrArg (fun b => b.1.1) happ
            -- `objEq (hMap (n + 1) (C.d n x)) = - (projS n x : C.obj n)`!
            have hhd : C.objEq (add_sub_cancel_right n 1) (hMap (n + 1) (C.d n x)) =
                -(projS n x : C.obj n) := by
              have hdx_eq : C.d n x = C.d n (projS n x : C.obj n) := by
                have := congrArg (C.d n) (hZS_add n x)
                rw [map_add, LinearMap.mem_ker.mp (projZ n x).2, zero_add] at this
                exact this.symm
              have hdx_cyc : C.d n x ∈ C.cycles (n + 1) := C.d_d n x
              have hpz : projZ (n + 1) (C.d n x) = ⟨C.d n x, hdx_cyc⟩ :=
                Submodule.projectionOnto_apply_left (hS_compl (n + 1)) ⟨C.d n x, hdx_cyc⟩
              have hmemB : (⟨C.d n x, hdx_cyc⟩ : C.cycles (n + 1)) ∈ C.boundariesInCycles (n + 1) :=
                (C.mem_boundaries_succ_iff n (C.d n x)).mpr ⟨x, rfl⟩
              have hpb : projB (n + 1) ⟨C.d n x, hdx_cyc⟩ = ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ :=
                Submodule.projectionOnto_apply_left (hH_compl (n + 1)) ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩
              let s' : S (n + 1 - 1) :=
                ⟨C.objEq (add_sub_cancel_right n 1).symm (projS n x : C.obj n), by
                  have haux : ∀ (i j : ℤ) (hij : i = j) (v : C.obj i),
                      v ∈ S i → C.objEq hij v ∈ S j := by intro i j hij v hv; subst hij; exact hv
                  exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm _ (projS n x).2⟩
              have hesb : eSB (n + 1) s' = ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ := by
                apply Subtype.ext; apply Subtype.ext
                change C.dEq (sub_add_cancel (n + 1) 1) (C.objEq (add_sub_cancel_right n 1).symm (projS n x : C.obj n)) =
                  C.d n x
                have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j + 1 = i + 1) (v : C.obj i),
                    C.dEq h2 (C.objEq h1 v) = C.d i v := by intro i j h1 h2 v; subst h1; rfl
                exact (haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm _ _).trans hdx_eq.symm
              have hsymm : (eSB (n + 1)).symm ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ = s' :=
                (eSB (n + 1)).symm_apply_eq.mpr hesb.symm
              change C.objEq (add_sub_cancel_right n 1)
                  (-((eSB (n + 1)).symm (projB (n + 1) (projZ (n + 1) (C.d n x))) : C.obj (n + 1 - 1))) = _
              rw [hpz, hpb, hsymm, map_neg]
              congr 1
              have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : C.obj i),
                  C.objEq h2 (C.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
              exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm (add_sub_cancel_right n 1) (projS n x).1
            change sect.f n (retract.f n x) - x = _
            rw [hsr, hdh, hhd]
            have h1 := congrArg (fun z : C.cycles n => (z : C.obj n)) (hBH_add n (projZ n x))
            have h2 := hZS_add n x
            rw [← h1] at h2
            change ((projB n (projZ n x) : C.obj n) + (projH n (projZ n x) : C.obj n)) +
                (projS n x : C.obj n) = x at h2
            set vb : C.obj n := (projB n (projZ n x) : C.obj n)
            set vh : C.obj n := (projH n (projZ n x) : C.obj n)
            set vs : C.obj n := (projS n x : C.obj n)
            rw [← h2]; abel }
      retract_on_cycles := fun n x hx => by
        change (C.boundariesInCycles n).mkQ (projZ n x) = C.mkH n x hx
        have hpz : projZ n x = ⟨x, hx⟩ :=
          Submodule.projectionOnto_apply_left (hS_compl n) ⟨x, hx⟩
        rw [hpz]; rfl }

/-- Helper: `tensorSingle` differential on a tensor `a ⊗ₜ b`. -/
private lemma tensorSingle_totD {A B : KComplex.{u, v} K} (p q : ℕ)
    (a : A.obj (Int.ofNat p)) (b : B.obj (Int.ofNat q)) :
    (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) =
      (fun (p' q' : ℕ) (_ : PLift (p' + q' = p + q + 1)) =>
        if hp : p' = p + 1 then
          if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0
        else 0 : (tensorBicomplex A B).totObj (p + q + 1)) +
      (-1 : ℤ) ^ p • (fun (p' q' : ℕ) (_ : PLift (p' + q' = p + q + 1)) =>
        if hp : p' = p then
          if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0
        else 0 : (tensorBicomplex A B).totObj (p + q + 1)) := by
  funext p' q' h
  have hd : p' + q' = p + q + 1 := h.down
  change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) p' q' h =
    (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0) +
    (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0)
  cases p' with
  | zero =>
    cases q' with
    | zero => omega
    | succ q'' =>
      rw [KBicomplex.totD_zero_succ]
      have hL0 : (if hp : 0 = p + 1 then if hq : q'' + 1 = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0 :
          A.obj (Int.ofNat 0) ⊗[K] B.obj (Int.ofNat (q'' + 1))) = 0 := by simp
      rw [hL0]
      conv_rhs => rw [zero_add]
      change (B.dNat q'').lTensor (A.obj (Int.ofNat 0)) (tensorSingle p q (a ⊗ₜ b) 0 q'' _) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : 0 = p
      · subst hp
        simp only [↓reduceDIte, pow_zero, one_zsmul]
        by_cases hq : q'' = q
        · subst hq; simp only [↓reduceDIte]; exact LinearMap.lTensor_tmul _ _ _ _
        · have hq1 : ¬ (q'' + 1 = q + 1) := fun e => hq (Nat.succ.inj e)
          simp only [hq, hq1, ↓reduceDIte, map_zero]
      · simp only [hp, ↓reduceDIte, map_zero, smul_zero]
  | succ p'' =>
    cases q' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      have hR0 : (if hp : p'' + 1 = p then if hq : 0 = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0 :
          A.obj (Int.ofNat (p'' + 1)) ⊗[K] B.obj (Int.ofNat 0)) = 0 := by
        by_cases hp : p'' + 1 = p
        · simp [hp]
        · simp [hp]
      rw [hR0, smul_zero]
      conv_rhs => rw [add_zero]
      change (A.dNat p'').rTensor (B.obj (Int.ofNat 0)) (tensorSingle p q (a ⊗ₜ b) p'' 0 _) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : p'' = p
      · subst hp
        simp only [↓reduceDIte]
        by_cases hq : 0 = q
        · subst hq; simp only [↓reduceDIte]; exact LinearMap.rTensor_tmul _ _ _ _
        · simp only [hq, ↓reduceDIte, map_zero]
      · have hp1 : ¬ (p'' + 1 = p + 1) := fun e => hp (Nat.succ.inj e)
        simp only [hp, hp1, ↓reduceDIte, map_zero]
    | succ q'' =>
      rw [KBicomplex.totD_succ_succ]
      change (A.dNat p'').rTensor _ (tensorSingle p q (a ⊗ₜ b) p'' (q'' + 1) _) +
          (-1 : ℤ) ^ (p'' + 1) • (B.dNat q'').lTensor _ (tensorSingle p q (a ⊗ₜ b) (p'' + 1) q'' _) = _
      congr 1
      · dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hp : p'' = p
        · subst hp
          simp only [↓reduceDIte]
          by_cases hq : q'' + 1 = q
          · subst hq; simp only [↓reduceDIte]; exact LinearMap.rTensor_tmul _ _ _ _
          · simp only [hq, ↓reduceDIte, map_zero]
        · have hp1 : ¬ (p'' + 1 = p + 1) := fun e => hp (Nat.succ.inj e)
          simp only [hp, hp1, ↓reduceDIte, map_zero]
      · dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hp : p'' + 1 = p
        · subst hp
          simp only [↓reduceDIte]
          by_cases hq : q'' = q
          · subst hq; simp only [↓reduceDIte]; congr 1
          · have hq1 : ¬ (q'' + 1 = q + 1) := fun e => hq (Nat.succ.inj e)
            simp only [hq, hq1, ↓reduceDIte, map_zero, smul_zero]
        · simp only [hp, ↓reduceDIte, map_zero, smul_zero]

/-- Canonical bilinear cross-product on cohomology of `tensorComplex A B`:
`H^p(A) ⊗_K H^q(B) → H^{p+q}(A ⊗_K B)`. -/
def tensorCohomPair (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (p q : ℕ) :
    A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) := by
  have hcyc : ∀ (a : A.cycles (Int.ofNat p)) (b : B.cycles (Int.ofNat q)),
      (tensorComplex A B).d (Int.ofNat (p + q)) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) = 0 := by
    intro a b
    change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) = 0
    rw [tensorSingle_totD]
    have hda : A.dNat p a.1 = 0 := a.2
    have hdb : B.dNat q b.1 = 0 := b.2
    funext p' q' h
    change (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a.1 ⊗ₜ[K] b.1) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) +
      (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] B.dNat q b.1) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0
    rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    have h1 : (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q)) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
      by_cases hp : p' = p + 1
      · subst hp; by_cases hq : q' = q
        · subst hq; simp
        · simp [hq]
      · simp [hp]
    have h2 : (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (0 : A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
      by_cases hp : p' = p
      · subst hp; by_cases hq : q' = q + 1
        · subst hq; simp
        · simp [hq]
      · simp [hp]
    rw [h1, h2, smul_zero, add_zero]
  let mkB : ∀ (a : A.cycles (Int.ofNat p)), B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) :=
    fun a =>
      Submodule.liftQ (B.boundariesInCycles (Int.ofNat q))
        { toFun := fun b => (tensorComplex A B).mkH (Int.ofNat (p + q))
            (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) (hcyc a b)
          map_add' := fun b₁ b₂ => by
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
            change tensorSingle p q (a.1 ⊗ₜ (b₁.1 + b₂.1)) =
              tensorSingle p q (a.1 ⊗ₜ b₁.1) + tensorSingle p q (a.1 ⊗ₜ b₂.1)
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r b₁ => by
            change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
            change tensorSingle p q (a.1 ⊗ₜ (r • b₁.1)) = r • tensorSingle p q (a.1 ⊗ₜ b₁.1)
            rw [TensorProduct.tmul_smul, map_smul] }
        (by
          rintro b hb
          let v : (tensorComplex A B).obj (Int.ofNat (p + q)) := tensorSingle p q (a.1 ⊗ₜ[K] b.1)
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) v (hcyc a b) = 0
          rw [KComplex.mkH_eq_zero_iff]
          cases q with
          | zero =>
            obtain ⟨y, hy⟩ : b.1 ∈ B.boundaries (Int.ofNat 0) := hb
            have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
              have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
              rw [this]; exact hB 0
            have hy0 : y = 0 := @Subsingleton.elim _ hsub _ _
            have hb0 : b.1 = 0 := by rw [← hy, hy0, map_zero]
            have hts : v = 0 := by
              change tensorSingle p 0 (a.1 ⊗ₜ[K] b.1) = 0
              rw [hb0, TensorProduct.tmul_zero, map_zero]
            rw [hts]; exact Submodule.zero_mem _
          | succ q' =>
            obtain ⟨y, hy⟩ := (B.mem_boundaries_succ_iff (Int.ofNat q') b.1).mp hb
            have hy' : B.dNat q' y = b.1 := hy
            refine (KComplex.mem_boundaries_succ_iff (tensorComplex A B) (Int.ofNat (p + q')) v).mpr ?_
            refine ⟨(-1 : ℤ) ^ p • tensorSingle p q' (a.1 ⊗ₜ[K] y), ?_⟩
            change (tensorBicomplex A B).totD (p + q') ((-1 : ℤ) ^ p • tensorSingle p q' (a.1 ⊗ₜ[K] y)) =
              tensorSingle p (q' + 1) (a.1 ⊗ₜ[K] b.1)
            rw [map_zsmul, tensorSingle_totD, smul_add]
            have hda : A.dNat p a.1 = 0 := a.2
            funext p' q'' h
            change (-1 : ℤ) ^ p • (if hp : p' = p + 1 then if hq : q'' = q' then
                  hp ▸ hq ▸ (A.dNat p a.1 ⊗ₜ[K] y) else 0 else 0 :
                  A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q'')) +
                (-1 : ℤ) ^ p • ((-1 : ℤ) ^ p • (if hp : p' = p then if hq : q'' = q' + 1 then
                  hp ▸ hq ▸ (a.1 ⊗ₜ[K] B.dNat q' y) else 0 else 0 :
                  A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q''))) =
              if hp : p' = p then if hq : q'' = q' + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] b.1) else 0 else 0
            rw [hda, TensorProduct.zero_tmul, hy', smul_smul, ← pow_add, ← two_mul, pow_mul,
                neg_one_sq, one_pow, one_zsmul]
            have h1 : (if hp : p' = p + 1 then if hq : q'' = q' then
                hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q')) else 0 else 0 :
                A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q'')) = 0 := by
              by_cases hp : p' = p + 1
              · subst hp; by_cases hq : q'' = q'
                · subst hq; simp
                · simp [hq]
              · simp [hp]
            rw [h1, smul_zero, zero_add])
  let bilin : A.H (Int.ofNat p) →ₗ[K] B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) :=
    Submodule.liftQ (A.boundariesInCycles (Int.ofNat p))
      { toFun := mkB
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
          induction b using Submodule.Quotient.induction_on with | H b =>
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q ((a₁.1 + a₂.1) ⊗ₜ[K] b.1)) _ =
            (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a₁.1 ⊗ₜ[K] b.1)) _ +
            (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a₂.1 ⊗ₜ[K] b.1)) _
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
          change tensorSingle p q ((a₁.1 + a₂.1) ⊗ₜ b.1) =
            tensorSingle p q (a₁.1 ⊗ₜ b.1) + tensorSingle p q (a₂.1 ⊗ₜ b.1)
          rw [TensorProduct.add_tmul, map_add]
        map_smul' := fun r a => LinearMap.ext fun b => by
          induction b using Submodule.Quotient.induction_on with | H b =>
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q ((r • a.1) ⊗ₜ[K] b.1)) _ =
            r • (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) _
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          change tensorSingle p q ((r • a.1) ⊗ₜ b.1) = r • tensorSingle p q (a.1 ⊗ₜ b.1)
          rw [← TensorProduct.smul_tmul', map_smul] }
      (by
        rintro a ha
        refine LinearMap.ext fun b => ?_
        induction b using Submodule.Quotient.induction_on with | H b =>
        let v : (tensorComplex A B).obj (Int.ofNat (p + q)) := tensorSingle p q (a.1 ⊗ₜ[K] b.1)
        change (tensorComplex A B).mkH (Int.ofNat (p + q)) v (hcyc a b) = 0
        rw [KComplex.mkH_eq_zero_iff]
        cases p with
        | zero =>
          obtain ⟨x, hx⟩ : a.1 ∈ A.boundaries (Int.ofNat 0) := ha
          have hsub : Subsingleton (A.obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact hA 0
          have hx0 : x = 0 := @Subsingleton.elim _ hsub _ _
          have ha0 : a.1 = 0 := by rw [← hx, hx0, map_zero]
          have hts : v = 0 := by
            change tensorSingle 0 q (a.1 ⊗ₜ[K] b.1) = 0
            rw [ha0, TensorProduct.zero_tmul, map_zero]
          rw [hts]; exact Submodule.zero_mem _
        | succ p' =>
          obtain ⟨x, hx⟩ := (A.mem_boundaries_succ_iff (Int.ofNat p') a.1).mp ha
          have hx' : A.dNat p' x = a.1 := hx
          have hstep : Int.ofNat ((p' + 1) + q) = Int.ofNat ((p' + q) + 1) := by
            congr 1; omega
          have hmem : (tensorComplex A B).objEq hstep v ∈
              (tensorComplex A B).boundaries (Int.ofNat ((p' + q) + 1)) := by
            refine (KComplex.mem_boundaries_succ_iff (tensorComplex A B) (Int.ofNat (p' + q)) _).mpr ?_
            refine ⟨tensorSingle p' q (x ⊗ₜ[K] b.1), ?_⟩
            change (tensorBicomplex A B).totD (p' + q) (tensorSingle p' q (x ⊗ₜ[K] b.1)) =
              (tensorComplex A B).objEq hstep (tensorSingle (p' + 1) q (a.1 ⊗ₜ[K] b.1))
            rw [tensorSingle_totD]
            have hdb : B.dNat q b.1 = 0 := b.2
            have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (v : (tensorBicomplex A B).totObj k₁)
                (p'' q'' : ℕ) (h : PLift (p'' + q'' = k₂)),
                ((tensorComplex A B).objEq (congrArg Int.ofNat hk) v) p'' q'' h =
                  v p'' q'' ⟨h.down.trans hk.symm⟩ := by
              intro k₁ k₂ hk v p'' q'' h; subst hk; rfl
            funext p'' q'' h
            rw [htr ((p' + 1) + q) ((p' + q) + 1) (by omega) _ p'' q'' h]
            change (if hp : p'' = p' + 1 then if hq : q'' = q then hp ▸ hq ▸ (A.dNat p' x ⊗ₜ[K] b.1) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) +
              (-1 : ℤ) ^ p' • (if hp : p'' = p' then if hq : q'' = q + 1 then hp ▸ hq ▸ (x ⊗ₜ[K] B.dNat q b.1) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) =
              if hp : p'' = p' + 1 then if hq : q'' = q then hp ▸ hq ▸ (a.1 ⊗ₜ[K] b.1) else 0 else 0
            rw [hx', hdb, TensorProduct.tmul_zero]
            have h2 : (if hp : p'' = p' then if hq : q'' = q + 1 then
                hp ▸ hq ▸ (0 : A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) = 0 := by
              by_cases hp : p'' = p'
              · subst hp; by_cases hq : q'' = q + 1
                · subst hq; simp
                · simp [hq]
              · simp [hp]
            rw [h2, smul_zero, add_zero]
          have hback : ∀ (i j : ℤ) (hij : i = j) (w : (tensorComplex A B).obj i),
              (tensorComplex A B).objEq hij w ∈ (tensorComplex A B).boundaries j →
              w ∈ (tensorComplex A B).boundaries i := by
            intro i j hij w hw; subst hij; exact hw
          exact hback _ _ hstep v hmem)
  exact TensorProduct.lift bilin

lemma tensorCohomPair_mkH (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (p q : ℕ) (a : A.obj (Int.ofNat p)) (ha : A.d (Int.ofNat p) a = 0)
    (b : B.obj (Int.ofNat q)) (hb : B.d (Int.ofNat q) b = 0) :
    tensorCohomPair A B hA hB p q (A.mkH (Int.ofNat p) a ha ⊗ₜ[K] B.mkH (Int.ofNat q) b hb) =
      (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a ⊗ₜ[K] b)) (by
        change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) = 0
        rw [tensorSingle_totD]
        have hda : A.dNat p a = 0 := ha
        have hdb : B.dNat q b = 0 := hb
        funext p' q' h
        change (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) +
          (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0
        rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        have h1 : (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q)) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p + 1
          · subst hp; by_cases hq : q' = q
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        have h2 : (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (0 : A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p
          · subst hp; by_cases hq : q' = q + 1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        rw [h1, h2, smul_zero, add_zero]) :=
  rfl

/-- Canonical total algebraic Künneth map
`kunnethAlgMap : (∀ p q, PLift (p + q = n) → H^p(A) ⊗_K H^q(B)) →ₗ[K] H^n(A ⊗_K B)`. -/
def kunnethAlgMap (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (n : ℕ) :
    (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n →ₗ[K]
      (tensorComplex A B).H (Int.ofNat n) where
  toFun z := ∑ p : Fin (n + 1),
    (tensorComplex A B).H_equiv (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by
      congr 1; omega)
      (tensorCohomPair A B hA hB p.1 (n - p.1) (z p.1 (n - p.1) ⟨by omega⟩))
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    let v₁ : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z₁ p.1 (n - p.1) ⟨by omega⟩
    let v₂ : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z₂ p.1 (n - p.1) ⟨by omega⟩
    change (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) (v₁ + v₂)) =
      (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v₁) +
      (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v₂)
    rw [map_add (tensorCohomPair A B hA hB p.1 (n - p.1)), map_add]
  map_smul' r z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let v : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z p.1 (n - p.1) ⟨by omega⟩
    change (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) (r • v)) =
      r • (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v)
    rw [map_smul (tensorCohomPair A B hA hB p.1 (n - p.1)), map_smul]

/-- **Pure Linear-Algebraic Künneth Theorem over a Field `K`:**
For any two non-negatively supported `KComplex K`s `A, B` over a field `K`,
`kunnethAlgMap` is a `K`-linear isomorphism! -/
theorem kunnethAlgMap_bijective (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (n : ℕ) :
    Function.Bijective (kunnethAlgMap A B hA hB n) := by
  let sA := fieldComplexSplit A
  let sB := fieldComplexSplit B
  let φ : KChainMap (tensorComplex (cohomComplex A) (cohomComplex B)) (tensorComplex A B) :=
    tensorChainMap sA.sect sB.sect
  let ψ : KChainMap (tensorComplex A B) (tensorComplex (cohomComplex A) (cohomComplex B)) :=
    tensorChainMap sA.retract sB.retract
  have hψφ : ψ.comp φ = KChainMap.id _ := by
    rw [← tensorChainMap_comp, sA.retract_comp_sect, sB.retract_comp_sect, tensorChainMap_id]
  have hφψ_H : (φ.comp ψ).mapH (Int.ofNat n) = LinearMap.id := by
    have hcomp : φ.comp ψ = (tensorChainMap (sA.sect.comp sA.retract) (KChainMap.id B)).comp
        (tensorChainMap (KChainMap.id A) (sB.sect.comp sB.retract)) := by
      have h1 := tensorChainMap_comp (sA.sect.comp sA.retract) (KChainMap.id A)
        (KChainMap.id B) (sB.sect.comp sB.retract)
      rw [KChainMap.comp_id, KChainMap.id_comp] at h1
      exact (tensorChainMap_comp sA.sect sA.retract sB.sect sB.retract).symm.trans h1
    rw [hcomp, KChainMap.mapH_comp]
    have hL : (tensorChainMap (sA.sect.comp sA.retract) (KChainMap.id B)).mapH (Int.ofNat n) =
        (tensorChainMap (KChainMap.id A) (KChainMap.id B)).mapH (Int.ofNat n) :=
      (tensorHomotopyLeft sA.sect_comp_retract (KChainMap.id B) hA).mapH_eq (Int.ofNat n)
    have hR : (tensorChainMap (KChainMap.id A) (sB.sect.comp sB.retract)).mapH (Int.ofNat n) =
        (tensorChainMap (KChainMap.id A) (KChainMap.id B)).mapH (Int.ofNat n) :=
      tensorChainMap_mapH_eq_right (KChainMap.id A) sB.sect_comp_retract hB (Int.ofNat n)
    rw [hL, hR, tensorChainMap_id, KChainMap.mapH_id, LinearMap.id_comp]
  have hφ_bij : Function.Bijective (φ.mapH (Int.ofNat n)) :=
    ⟨Function.LeftInverse.injective (g := ψ.mapH (Int.ofNat n)) fun x => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ (Int.ofNat n)).symm x
        rw [hψφ, KChainMap.mapH_id] at this; exact this,
     Function.RightInverse.surjective (g := ψ.mapH (Int.ofNat n)) fun y => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ (Int.ofNat n)).symm y
        rw [hφψ_H] at this; exact this⟩
  have hd0 : ∀ k : ℤ, (tensorComplex (cohomComplex A) (cohomComplex B)).d k = 0 := by
    intro k; cases k with
    | negSucc _ => ext; rfl
    | ofNat m =>
      refine LinearMap.ext fun (z : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj m) => ?_
      funext p q h
      have hd : p + q = m + 1 := h.down
      have hdH0 : ∀ (p' q' : ℕ), (tensorBicomplex (cohomComplex A) (cohomComplex B)).dH p' q' = 0 := fun p' q' => by
        apply TensorProduct.ext'; intro a b
        change ((cohomComplex A).dNat p' a) ⊗ₜ[K] b = 0
        have h0 : (cohomComplex A).dNat p' a = 0 := rfl
        rw [h0, TensorProduct.zero_tmul]
      have hdV0 : ∀ (p' q' : ℕ), (tensorBicomplex (cohomComplex A) (cohomComplex B)).dV p' q' = 0 := fun p' q' => by
        apply TensorProduct.ext'; intro a b
        change a ⊗ₜ[K] ((cohomComplex B).dNat q' b) = 0
        have h0 : (cohomComplex B).dNat q' b = 0 := rfl
        rw [h0, TensorProduct.tmul_zero]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z 0 (q' + 1) h = 0
          rw [KBicomplex.totD_zero_succ (tensorBicomplex (cohomComplex A) (cohomComplex B)) m q' h z, hdV0]; rfl
      | succ p' =>
        cases q with
        | zero =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z (p' + 1) 0 h = 0
          rw [KBicomplex.totD_succ_zero (tensorBicomplex (cohomComplex A) (cohomComplex B)) m p' h z, hdH0]; rfl
        | succ q' =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z (p' + 1) (q' + 1) h = 0
          rw [KBicomplex.totD_succ_succ (tensorBicomplex (cohomComplex A) (cohomComplex B)) m p' q' h z,
              hdH0, hdV0]; simp
  let e0 := H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat n)
  -- Show `kunnethAlgMap = φ.mapH (Int.ofNat n) ∘ e0.symm`:
  have hEq : kunnethAlgMap A B hA hB n = (φ.mapH (Int.ofNat n)).comp e0.symm.toLinearMap := by
    refine LinearMap.ext fun (z : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n) => ?_
    let term : Fin (n + 1) → (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n) := fun p =>
      (tensorComplex (cohomComplex A) (cohomComplex B)).objEq
        (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)
        (tensorSingle p.1 (n - p.1) (z p.1 (n - p.1) ⟨by omega⟩))
    have hz_decomp : (z : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n)) =
        ∑ p : Fin (n + 1), term p := by
      funext a b hab
      have ha_lt : a < n + 1 := by have := hab.down; omega
      have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (v : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj k₁)
          (p'' q'' : ℕ) (h : PLift (p'' + q'' = k₂)),
          ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq (congrArg Int.ofNat hk) v) p'' q'' h =
            v p'' q'' ⟨h.down.trans hk.symm⟩ := by intro k₁ k₂ hk v p'' q'' h; subst hk; rfl
      have hsum_eval : ∀ (S : Finset (Fin (n + 1))),
          (∑ p ∈ S, term p) a b hab = ∑ p ∈ S, (term p) a b hab := by
        intro S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons x s hx ih => simp only [Finset.sum_cons]; exact congrArg (_ + ·) ih
      rw [hsum_eval, Finset.sum_eq_single ⟨a, ha_lt⟩]
      · dsimp only [term]
        rw [htr (a + (n - a)) n (by omega)]
        dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        have hb_eq : b = n - a := by have := hab.down; omega
        subst hb_eq; simp only [↓reduceDIte]
      · intro p _ hpne
        dsimp only [term]
        rw [htr (p.1 + (n - p.1)) n (by omega)]
        dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        have hne : a ≠ p.1 := fun h => hpne (Fin.ext h.symm)
        simp only [hne, ↓reduceDIte]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    change kunnethAlgMap A B hA hB n z = φ.mapH (Int.ofNat n) (e0.symm z)
    conv_rhs => rw [hz_decomp]
    rw [map_sum e0.symm, map_sum (φ.mapH (Int.ofNat n))]
    change ∑ p : Fin (n + 1), _ = ∑ p : Fin (n + 1), _
    refine Finset.sum_congr rfl fun p _ => ?_
    let sMap : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) →ₗ[K]
        (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n) :=
      ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq
        (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)).toLinearMap.comp
        (tensorSingle (A := cohomComplex A) (B := cohomComplex B) p.1 (n - p.1) :
          A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) →ₗ[K]
            (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat (p.1 + (n - p.1))))
    have hpt : ∀ (v : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1))),
        (tensorComplex A B).H_equiv (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)
          (tensorCohomPair A B hA hB p.1 (n - p.1) v) =
        φ.mapH (Int.ofNat n) (e0.symm (sMap v)) := by
      intro v
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h1 h2 =>
        rw [map_add (tensorCohomPair A B hA hB p.1 (n - p.1)), map_add, h1, h2,
            map_add sMap, map_add e0.symm, map_add (φ.mapH (Int.ofNat n))]
      | tmul α β =>
        have hsecA_cyc : A.d (Int.ofNat p.1) (sA.sect.f (Int.ofNat p.1) α) = 0 := by
          rw [sA.sect.comm_apply]; exact map_zero _
        have hsecB_cyc : B.d (Int.ofNat (n - p.1)) (sB.sect.f (Int.ofNat (n - p.1)) β) = 0 := by
          rw [sB.sect.comm_apply]; exact map_zero _
        have hα : A.mkH (Int.ofNat p.1) (sA.sect.f (Int.ofNat p.1) α) hsecA_cyc = α := by
          rw [← sA.retract_on_cycles]
          exact LinearMap.congr_fun (congrArg (fun f => f.f (Int.ofNat p.1)) sA.retract_comp_sect) α
        have hβ : B.mkH (Int.ofNat (n - p.1)) (sB.sect.f (Int.ofNat (n - p.1)) β) hsecB_cyc = β := by
          rw [← sB.retract_on_cycles]
          exact LinearMap.congr_fun (congrArg (fun f => f.f (Int.ofNat (n - p.1))) sB.retract_comp_sect) β
        conv_lhs => rw [← hα, ← hβ, tensorCohomPair_mkH]
        have haux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (w : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat k₁))
            (hw1 : (tensorComplex (cohomComplex A) (cohomComplex B)).d (Int.ofNat k₁) w = 0)
            (hw2 : (tensorComplex A B).d (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) = 0),
            (tensorComplex A B).H_equiv (congrArg Int.ofNat hk)
              ((tensorComplex A B).mkH (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) hw2) =
            φ.mapH (Int.ofNat k₂)
              ((H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat k₂)).symm
                ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq (congrArg Int.ofNat hk) w)) := by
          intro k₁ k₂ hk w hw1 hw2
          subst hk
          change (tensorComplex A B).mkH (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) hw2 = _
          have he0 : (H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat k₁)).symm w =
              (tensorComplex (cohomComplex A) (cohomComplex B)).mkH (Int.ofNat k₁) w hw1 := by
            apply (H_equiv_of_d_eq_zero _ hd0 (Int.ofNat k₁)).injective
            rw [LinearEquiv.apply_symm_apply]; rfl
          rw [KComplex.objEq_refl, LinearEquiv.refl_apply, he0, KChainMap.mapH_mkH]
        let t0 : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat (p.1 + (n - p.1))) :=
          tensorSingle p.1 (n - p.1) (α ⊗ₜ[K] β)
        have hφ_single : φ.f (Int.ofNat (p.1 + (n - p.1))) t0 =
            tensorSingle p.1 (n - p.1) (sA.sect.f (Int.ofNat p.1) α ⊗ₜ[K] sB.sect.f (Int.ofNat (n - p.1)) β) := by
          funext a b hab
          change TensorProduct.map (sA.sect.f (Int.ofNat a)) (sB.sect.f (Int.ofNat b))
              (tensorSingle p.1 (n - p.1) (α ⊗ₜ[K] β) a b hab) = _
          dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hp hq
          · subst hp; subst hq; simp
          · simp
          · simp
        have hv1 : (tensorComplex (cohomComplex A) (cohomComplex B)).d (Int.ofNat (p.1 + (n - p.1))) t0 = 0 := by
          rw [hd0]; rfl
        have hv2 : (tensorComplex A B).d (Int.ofNat (p.1 + (n - p.1))) (φ.f (Int.ofNat (p.1 + (n - p.1))) t0) = 0 := by
          rw [φ.comm_apply, hv1, map_zero]
        have hres := haux (p.1 + (n - p.1)) n (by omega) t0 hv1 hv2
        change (tensorComplex A B).H_equiv _ _ = φ.mapH (Int.ofNat n)
          ((H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat n)).symm
            ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq _ t0))
        rw [← hres]
        congr 1
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; exact hφ_single.symm
    exact hpt (z p.1 (n - p.1) ⟨by omega⟩)
  rw [hEq]
  exact hφ_bij.comp e0.symm.bijective

/-- **Algebraic Künneth Isomorphism over a Field `K`:**
`(∀ p q, PLift (p + q = n) → H^p(A) ⊗_K H^q(B)) ≃ₗ[K] H^n(A ⊗_K B)`. -/
def kunnethAlgEquiv (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (n : ℕ) :
    (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n ≃ₗ[K]
      (tensorComplex A B).H (Int.ofNat n) :=
  LinearEquiv.ofBijective (kunnethAlgMap A B hA hB n) (kunnethAlgMap_bijective A B hA hB n)

/-- Naturality of `kunnethAlgMap` with respect to chain maps `φ : A₁ → A₂`, `ψ : B₁ → B₂`. -/
lemma kunnethAlgMap_natural {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (n : ℕ)
    (z : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj n) :
    (tensorChainMap φ ψ).mapH (Int.ofNat n) (kunnethAlgMap A₁ B₁ hA₁ hB₁ n z) =
      kunnethAlgMap A₂ B₂ hA₂ hB₂ n
        (fun p q h => TensorProduct.map (φ.mapH (Int.ofNat p)) (ψ.mapH (Int.ofNat q)) (z p q h)) := by
  change (tensorChainMap φ ψ).mapH (Int.ofNat n) (∑ p : Fin (n + 1), _) = ∑ p : Fin (n + 1), _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (v : (tensorComplex A₁ B₁).H i),
      (tensorChainMap φ ψ).mapH j ((tensorComplex A₁ B₁).H_equiv hij v) =
        (tensorComplex A₂ B₂).H_equiv hij ((tensorChainMap φ ψ).mapH i v) := by
    intro i j hij v; subst hij; rfl
  rw [hcomm_H]
  congr 1
  have hpt : ∀ (v : A₁.H (Int.ofNat p.1) ⊗[K] B₁.H (Int.ofNat (n - p.1))),
      (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
        (tensorCohomPair A₁ B₁ hA₁ hB₁ p.1 (n - p.1) v) =
      tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
        (TensorProduct.map (φ.mapH (Int.ofNat p.1)) (ψ.mapH (Int.ofNat (n - p.1))) v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
    | tmul α β =>
      induction α using Submodule.Quotient.induction_on with | H a =>
      induction β using Submodule.Quotient.induction_on with | H b =>
      have ha : A₁.d (Int.ofNat p.1) a.1 = 0 := a.2
      have hb : B₁.d (Int.ofNat (n - p.1)) b.1 = 0 := b.2
      change (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
          (tensorCohomPair A₁ B₁ hA₁ hB₁ p.1 (n - p.1)
            (A₁.mkH (Int.ofNat p.1) a.1 ha ⊗ₜ B₁.mkH (Int.ofNat (n - p.1)) b.1 hb)) =
        tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
          (φ.mapH (Int.ofNat p.1) (A₁.mkH (Int.ofNat p.1) a.1 ha) ⊗ₜ
           ψ.mapH (Int.ofNat (n - p.1)) (B₁.mkH (Int.ofNat (n - p.1)) b.1 hb))
      rw [tensorCohomPair_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH]
      let t1 : (tensorComplex A₁ B₁).obj (Int.ofNat (p.1 + (n - p.1))) :=
        tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1)
      have hdt1 : (tensorComplex A₁ B₁).d (Int.ofNat (p.1 + (n - p.1))) t1 = 0 := by
        change (tensorBicomplex A₁ B₁).totD (p.1 + (n - p.1)) (tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1)) = 0
        rw [tensorSingle_totD]
        have hda : A₁.dNat p.1 a.1 = 0 := ha
        have hdb : B₁.dNat (n - p.1) b.1 = 0 := hb
        funext p' q' h
        change (if hp : p' = p.1 + 1 then if hq : q' = n - p.1 then hp ▸ hq ▸ (A₁.dNat p.1 a.1 ⊗ₜ[K] b.1) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) +
          (-1 : ℤ) ^ p.1 • (if hp : p' = p.1 then if hq : q' = (n - p.1) + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] B₁.dNat (n - p.1) b.1) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0
        rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        have h1 : (if hp : p' = p.1 + 1 then if hq : q' = n - p.1 then hp ▸ hq ▸ (0 : A₁.obj (Int.ofNat (p.1 + 1)) ⊗[K] B₁.obj (Int.ofNat (n - p.1))) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p.1 + 1
          · subst hp; by_cases hq : q' = n - p.1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        have h2 : (if hp : p' = p.1 then if hq : q' = (n - p.1) + 1 then hp ▸ hq ▸ (0 : A₁.obj (Int.ofNat p.1) ⊗[K] B₁.obj (Int.ofNat ((n - p.1) + 1))) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p.1
          · subst hp; by_cases hq : q' = (n - p.1) + 1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        rw [h1, h2, smul_zero, add_zero]
      change (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
          ((tensorComplex A₁ B₁).mkH (Int.ofNat (p.1 + (n - p.1))) t1 hdt1) =
        tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
          (A₂.mkH (Int.ofNat p.1) (φ.f (Int.ofNat p.1) a.1) _ ⊗ₜ
           B₂.mkH (Int.ofNat (n - p.1)) (ψ.f (Int.ofNat (n - p.1)) b.1) _)
      rw [KChainMap.mapH_mkH, tensorCohomPair_mkH]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      funext p' q' h
      change TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q'))
          (tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1) p' q' h) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hp hq
      · subst hp; subst hq; simp
      · simp
      · simp
  exact hpt (z p.1 (n - p.1) ⟨by omega⟩)

/-- Over a field `K`, tensoring two quasi-isomorphisms of non-negatively supported complexes yields
a quasi-isomorphism! -/
theorem tensorChainMap_isQuasiIso {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    {φ : KChainMap A₁ A₂} {ψ : KChainMap B₁ B₂}
    (hφ : φ.IsQuasiIso) (hψ : ψ.IsQuasiIso) :
    (tensorChainMap φ ψ).IsQuasiIso := fun n => by
  cases n with
  | negSucc k =>
    have h1 : Subsingleton ((tensorComplex A₁ B₁).H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext; exact PUnit.ext _ _
    have h2 : Subsingleton ((tensorComplex A₂ B₂).H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext; exact PUnit.ext _ _
    exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
           fun _ => ⟨0, @Subsingleton.elim _ h2 _ _⟩⟩
  | ofNat m =>
    let eH : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj m ≃ₗ[K]
        (tensorBicomplex (cohomComplex A₂) (cohomComplex B₂)).totObj m :=
      { toFun := fun z p q h =>
          TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q)) (z p q h)
        invFun := fun w p q h =>
          (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))).symm (w p q h)
        left_inv := fun z => by funext p q h; exact LinearEquiv.symm_apply_apply _ _
        right_inv := fun w => by funext p q h; exact LinearEquiv.apply_symm_apply _ _
        map_add' := fun _ _ => by
          funext p q h; exact map_add (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))) _ _
        map_smul' := fun r _ => by
          funext p q h; exact map_smul (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))) r _ }
    have hEq : (tensorChainMap φ ψ).mapH (Int.ofNat m) =
        ((kunnethAlgEquiv A₂ B₂ hA₂ hB₂ m).toLinearMap.comp eH.toLinearMap).comp
          (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).symm.toLinearMap := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact kunnethAlgMap_natural hA₁ hB₁ hA₂ hB₂ φ ψ m z
    rw [hEq]
    exact ((kunnethAlgEquiv A₂ B₂ hA₂ hB₂ m).bijective.comp eH.bijective).comp
      (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).symm.bijective

end FieldKunneth

/-! ## Part 2: Affine Algebraic de Rham Künneth (`Ω•_{A/K} ⊗_K Ω•_{B/K} ≃ Ω•_{P/K}`) -/

section AffineDeRhamKunneth

variable (K : Type u) [CommRing K]

/-- Transport a `p₁`-form to a `p₂`-form along `p₁ = p₂` without changing its underlying element
in `DeRhamAlg K A`. -/
private def deRhamCast {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ where
  toFun ω := ⟨ω.1, h ▸ ω.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma deRhamCast_coe {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule K A p₁) : (deRhamCast K h ω).1 = ω.1 := rfl

private lemma deRhamModuleProj_of_ne {A : Type u} [CommRing A] [Algebra K A]
    (p q : ℕ) (h : q ≠ p) (x : deRhamModule K A q) :
    deRhamModuleProj K A p x.1 = 0 := by
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (ExteriorAlgebra.GradedAlgebra.liftι A (KaehlerDifferential K A) x.1) = 0
  rw [ExteriorAlgebra.GradedAlgebra.liftι_eq A (KaehlerDifferential K A) q x]
  change DirectSum.component A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) p
    (DirectSum.lof A ℕ (fun i => ⋀[A]^i (KaehlerDifferential K A)) q x) = 0
  rw [DirectSum.component.of, dite_eq_right_iff.mpr (fun e => absurd e h)]

section PushoutDeRham

variable (A B P : Type u) [CommRing A] [CommRing B] [CommRing P]
variable [Algebra K A] [Algebra K B] [Algebra K P]
variable [Algebra A P] [Algebra B P] [IsScalarTower K A P] [IsScalarTower K B P]
variable [Algebra.IsPushout K A B P]

/-- Forward map `(P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K]) →ₗ[P] Ω[P⁄K]` for a pushout `P ≃ A ⊗_K B`. -/
def kpFwd :
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) →ₗ[P]
      KaehlerDifferential K P :=
  ((KaehlerDifferential.map K K A P).liftBaseChange P).coprod
    ((KaehlerDifferential.map K K B P).liftBaseChange P)

omit [Algebra.IsPushout K A B P] in
lemma kpFwd_inl (p : P) (ω : KaehlerDifferential K A) :
    kpFwd K A B P (p ⊗ₜ[A] ω, 0) = p • KaehlerDifferential.map K K A P ω := by
  change ((KaehlerDifferential.map K K A P).liftBaseChange P) (p ⊗ₜ[A] ω) +
      ((KaehlerDifferential.map K K B P).liftBaseChange P) 0 = _
  rw [map_zero, add_zero, LinearMap.liftBaseChange_tmul]

omit [Algebra.IsPushout K A B P] in
lemma kpFwd_inr (p : P) (η : KaehlerDifferential K B) :
    kpFwd K A B P (0, p ⊗ₜ[B] η) = p • KaehlerDifferential.map K K B P η := by
  change ((KaehlerDifferential.map K K A P).liftBaseChange P) 0 +
      ((KaehlerDifferential.map K K B P).liftBaseChange P) (p ⊗ₜ[B] η) = _
  rw [map_zero, zero_add, LinearMap.liftBaseChange_tmul]

/-- The `A`-direction derivation `P → P ⊗[A] Ω[A⁄K]` (via `Ω[P⁄B] ≃ P ⊗[A] Ω[A⁄K]`). -/
def kpDerL : Derivation K P (P ⊗[A] KaehlerDifferential K A) :=
  haveI : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  { toLinearMap :=
      { toFun := fun p => (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
          (KaehlerDifferential.D B P p)
        map_add' := fun p₁ p₂ => by rw [map_add, map_add]
        map_smul' := fun k p => by
          rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz,
              IsScalarTower.algebraMap_apply K B P k, Derivation.map_algebraMap,
              smul_zero, add_zero, map_smul, ← IsScalarTower.algebraMap_apply K B P k,
              algebraMap_smul] }
    map_one_eq_zero' := by
      change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun p₁ p₂ => by
      change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P (p₁ * p₂)) =
        p₁ • (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P p₂) +
        p₂ • (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm (KaehlerDifferential.D B P p₁)
      rw [Derivation.leibniz, map_add, map_smul, map_smul] }

/-- The `B`-direction derivation `P → P ⊗[B] Ω[B⁄K]` (via `Ω[P⁄A] ≃ P ⊗[B] Ω[B⁄K]`). -/
def kpDerR : Derivation K P (P ⊗[B] KaehlerDifferential K B) :=
  { toLinearMap :=
      { toFun := fun p => (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
          (KaehlerDifferential.D A P p)
        map_add' := fun p₁ p₂ => by rw [map_add, map_add]
        map_smul' := fun k p => by
          rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz,
              IsScalarTower.algebraMap_apply K A P k, Derivation.map_algebraMap,
              smul_zero, add_zero, map_smul, ← IsScalarTower.algebraMap_apply K A P k,
              algebraMap_smul] }
    map_one_eq_zero' := by
      change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun p₁ p₂ => by
      change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P (p₁ * p₂)) =
        p₁ • (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P p₂) +
        p₂ • (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm (KaehlerDifferential.D A P p₁)
      rw [Derivation.leibniz, map_add, map_smul, map_smul] }

lemma kpDerL_A (a : A) :
    kpDerL K A B P (algebraMap A P a) = 1 ⊗ₜ[A] KaehlerDifferential.D K A a := by
  have : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
    (KaehlerDifferential.D B P (algebraMap A P a)) = _
  rw [LinearEquiv.symm_apply_eq, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

lemma kpDerL_B (b : B) : kpDerL K A B P (algebraMap B P b) = 0 := by
  have : Algebra.IsPushout K B A P := Algebra.IsPushout.symm inferInstance
  change (KaehlerDifferential.tensorKaehlerEquiv K B A P).symm
    (KaehlerDifferential.D B P (algebraMap B P b)) = 0
  rw [Derivation.map_algebraMap, map_zero]

lemma kpDerR_A (a : A) : kpDerR K A B P (algebraMap A P a) = 0 := by
  change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
    (KaehlerDifferential.D A P (algebraMap A P a)) = 0
  rw [Derivation.map_algebraMap, map_zero]

lemma kpDerR_B (b : B) :
    kpDerR K A B P (algebraMap B P b) = 1 ⊗ₜ[B] KaehlerDifferential.D K B b := by
  change (KaehlerDifferential.tensorKaehlerEquiv K A B P).symm
    (KaehlerDifferential.D A P (algebraMap B P b)) = _
  rw [LinearEquiv.symm_apply_eq, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

/-- Backward map `Ω[P⁄K] →ₗ[P] (P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K])`. -/
def kpBwd : KaehlerDifferential K P →ₗ[P]
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) :=
  (kpDerL K A B P).liftKaehlerDifferential.prod (kpDerR K A B P).liftKaehlerDifferential

lemma kpBwd_D (p : P) :
    kpBwd K A B P (KaehlerDifferential.D K P p) = (kpDerL K A B P p, kpDerR K A B P p) := by
  change ((kpDerL K A B P).liftKaehlerDifferential (KaehlerDifferential.D K P p),
      (kpDerR K A B P).liftKaehlerDifferential (KaehlerDifferential.D K P p)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]

lemma kpFwd_bwd_D_A (a : A) :
    kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P (algebraMap A P a))) =
      KaehlerDifferential.D K P (algebraMap A P a) := by
  rw [kpBwd_D, kpDerL_A, kpDerR_A, kpFwd_inl, one_smul, KaehlerDifferential.map_D]

lemma kpFwd_bwd_D_B (b : B) :
    kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P (algebraMap B P b))) =
      KaehlerDifferential.D K P (algebraMap B P b) := by
  rw [kpBwd_D, kpDerL_B, kpDerR_B, kpFwd_inr, one_smul, KaehlerDifferential.map_D]

lemma kpFwd_bwd : (kpFwd K A B P).comp (kpBwd K A B P) = LinearMap.id := by
  apply Derivation.liftKaehlerDifferential_unique
  refine Derivation.ext fun p => ?_
  change kpFwd K A B P (kpBwd K A B P (KaehlerDifferential.D K P p)) = KaehlerDifferential.D K P p
  obtain ⟨t, rfl⟩ := (Algebra.IsPushout.equiv K A B P).surjective p
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.IsPushout.equiv_tmul, Derivation.leibniz]
    simp only [map_add, map_smul, kpFwd_bwd_D_A, kpFwd_bwd_D_B]
  | add t₁ t₂ h1 h2 => simp only [map_add, h1, h2]

lemma kpBwd_fwd_inl (p : P) (ω : KaehlerDifferential K A) :
    kpBwd K A B P (kpFwd K A B P (p ⊗ₜ[A] ω, 0)) = (p ⊗ₜ[A] ω, 0) := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [kpFwd_inl, KaehlerDifferential.map_D, map_smul, kpBwd_D, kpDerL_A, kpDerR_A,
      Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | zero => rw [TensorProduct.tmul_zero, Prod.mk_zero_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have h : (p ⊗ₜ[A] (x + y), (0 : P ⊗[B] KaehlerDifferential K B)) =
        (p ⊗ₜ[A] x, 0) + (p ⊗ₜ[A] y, 0) := by
      rw [Prod.mk_add_mk, add_zero, TensorProduct.tmul_add]
    rw [h, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    have h : (p ⊗ₜ[A] (a • x), (0 : P ⊗[B] KaehlerDifferential K B)) =
        algebraMap A P a • (p ⊗ₜ[A] x, (0 : P ⊗[B] KaehlerDifferential K B)) := by
      rw [Prod.smul_mk, smul_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, Algebra.smul_def]
    rw [h, map_smul, map_smul, hx]

lemma kpBwd_fwd_inr (p : P) (η : KaehlerDifferential K B) :
    kpBwd K A B P (kpFwd K A B P (0, p ⊗ₜ[B] η)) = (0, p ⊗ₜ[B] η) := by
  have hmem : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [kpFwd_inr, KaehlerDifferential.map_D, map_smul, kpBwd_D, kpDerL_B, kpDerR_B,
      Prod.smul_mk, smul_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | zero => rw [TensorProduct.tmul_zero, Prod.mk_zero_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have h : ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] (x + y)) =
        (0, p ⊗ₜ[B] x) + (0, p ⊗ₜ[B] y) := by
      rw [Prod.mk_add_mk, add_zero, TensorProduct.tmul_add]
    rw [h, map_add, map_add, hx, hy]
  | smul b x _ hx =>
    have h : ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] (b • x)) =
        algebraMap B P b • ((0 : P ⊗[A] KaehlerDifferential K A), p ⊗ₜ[B] x) := by
      rw [Prod.smul_mk, smul_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, Algebra.smul_def]
    rw [h, map_smul, map_smul, hx]

lemma kpBwd_fwd : (kpBwd K A B P).comp (kpFwd K A B P) = LinearMap.id := by
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro p ω
    exact kpBwd_fwd_inl K A B P p ω
  · apply TensorProduct.AlgebraTensorModule.ext
    intro p η
    exact kpBwd_fwd_inr K A B P p η

/-- For a pushout `P ≃ A ⊗_K B`, Kähler differentials split as
`((P ⊗[A] Ω[A⁄K]) × (P ⊗[B] Ω[B⁄K])) ≃ₗ[P] Ω[P⁄K]`. -/
def kaehlerPushoutEquiv :
    ((P ⊗[A] KaehlerDifferential K A) × (P ⊗[B] KaehlerDifferential K B)) ≃ₗ[P]
      KaehlerDifferential K P :=
  LinearEquiv.ofLinearMap (kpFwd K A B P) (kpBwd K A B P) (kpFwd_bwd K A B P) (kpBwd_fwd K A B P)

lemma kaehlerPushoutEquiv_inl (p : P) (ω : KaehlerDifferential K A) :
    kaehlerPushoutEquiv K A B P (p ⊗ₜ[A] ω, 0) = p • KaehlerDifferential.map K K A P ω :=
  kpFwd_inl K A B P p ω

lemma kaehlerPushoutEquiv_inr (p : P) (η : KaehlerDifferential K B) :
    kaehlerPushoutEquiv K A B P (0, p ⊗ₜ[B] η) = p • KaehlerDifferential.map K K B P η :=
  kpFwd_inr K A B P p η

/-- For a pushout `P ≃ A ⊗_K B`, any `A`-module `M` and `B`-module `N` satisfy
`(P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[K] M ⊗[K] N`. -/
def pushoutTensorEquiv (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] :
    (P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[K] M ⊗[K] N := by
  let e1 : (P ⊗[A] M) ⊗[P] (P ⊗[B] N) ≃ₗ[P] (P ⊗[B] N) ⊗[P] (P ⊗[A] M) :=
    TensorProduct.comm P (P ⊗[A] M) (P ⊗[B] N)
  let e2 : (P ⊗[B] N) ⊗[P] (P ⊗[A] M) ≃ₗ[P] (P ⊗[B] N) ⊗[A] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A P P (P ⊗[B] N) M
  let e3 : (P ⊗[B] N) ⊗[A] M ≃ₗ[A] (A ⊗[K] N) ⊗[A] M :=
    TensorProduct.congr (Algebra.IsPushout.cancelBaseChange K A B P N) (LinearEquiv.refl A M)
  let e4 : (A ⊗[K] N) ⊗[A] M ≃ₗ[A] M ⊗[A] (A ⊗[K] N) :=
    TensorProduct.comm A (A ⊗[K] N) M
  let e5 : M ⊗[A] (A ⊗[K] N) ≃ₗ[A] M ⊗[K] N :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange K A A M N
  exact (e1.restrictScalars K).trans
    ((e2.restrictScalars K).trans
      ((e3.restrictScalars K).trans
        ((e4.restrictScalars K).trans (e5.restrictScalars K))))

lemma pushoutTensorEquiv_tmul (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] (m : M) (n : N) :
    pushoutTensorEquiv K A B P M N ((1 ⊗ₜ[A] m) ⊗ₜ[P] (1 ⊗ₜ[B] n)) = m ⊗ₜ[K] n := by
  simp [pushoutTensorEquiv]

lemma pushoutTensorEquiv_symm_tmul (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module B N] [IsScalarTower K B N] (m : M) (n : N) :
    (pushoutTensorEquiv K A B P M N).symm (m ⊗ₜ[K] n) = (1 ⊗ₜ[A] m) ⊗ₜ[P] (1 ⊗ₜ[B] n) := by
  rw [LinearEquiv.symm_apply_eq, pushoutTensorEquiv_tmul]

/-- Full exterior-algebra Künneth equivalence `DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P`
for a pushout `P ≃ A ⊗_K B`, sending `x ⊗ₜ y ↦ ι₁(x) * ι₂(y)`. -/
def deRhamAlgPushoutEquiv :
    DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P :=
  (pushoutTensorEquiv K A B P (DeRhamAlg K A) (DeRhamAlg K B)).symm.trans
    (((TensorProduct.congr
        (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P).toLinearEquiv
        (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P).toLinearEquiv).trans
      ((GradedTensorProduct.of P
          (fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
          (fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B))).trans
        ((ExteriorAlgebra.prodEquivTensor P
            (P ⊗[A] KaehlerDifferential K A)
            (P ⊗[B] KaehlerDifferential K B)).symm.toLinearEquiv.trans
          (exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toLinearEquiv))).restrictScalars K)

lemma deRhamAlgPushoutEquiv_tmul (x : DeRhamAlg K A) (y : DeRhamAlg K B) :
    deRhamAlgPushoutEquiv K A B P (x ⊗ₜ[K] y) =
      deRhamAlgMap (IsScalarTower.toAlgHom K A P) x *
      deRhamAlgMap (IsScalarTower.toAlgHom K B P) y := by
  let eLeft : DeRhamAlg K A →ₐ[A] DeRhamAlg K P :=
    ((((exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toAlgHom.comp
      (ExteriorAlgebra.map (LinearMap.inl P
        (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))).comp
        (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P).toAlgHom).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : DeRhamAlg K A →ₐ[A] P ⊗[A] DeRhamAlg K A)
  let eRight : DeRhamAlg K B →ₐ[B] DeRhamAlg K P :=
    ((((exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)).toAlgHom.comp
      (ExteriorAlgebra.map (LinearMap.inr P
        (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))).comp
        (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P).toAlgHom).restrictScalars B).comp
      (Algebra.TensorProduct.includeRight : DeRhamAlg K B →ₐ[B] P ⊗[B] DeRhamAlg K B)
  have hL : eLeft x = deRhamAlgMap (IsScalarTower.toAlgHom K A P) x := by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      have h1 : (1 : P) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a =
          algebraMap P (P ⊗[A] DeRhamAlg K A) (algebraMap A P a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inl P _ _)
            (ExteriorAlgebra.baseChangeEquiv A _ P ((1 : P) ⊗ₜ[A] algebraMap A (DeRhamAlg K A) a))) = _
      rw [h1, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι ω =>
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inl P _ _)
            (ExteriorAlgebra.baseChangeEquiv A _ P ((1 : P) ⊗ₜ[A] ExteriorAlgebra.ι A ω))) = _
      rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι, exteriorAlgebraEquiv_ι,
          LinearMap.inl_apply, kaehlerPushoutEquiv_inl, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨a, rfl⟩; rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro a u _ hu; rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul P a]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hR : eRight y = deRhamAlgMap (IsScalarTower.toAlgHom K B P) y := by
    induction y using ExteriorAlgebra.induction with
    | algebraMap b =>
      have h1 : (1 : P) ⊗ₜ[B] algebraMap B (DeRhamAlg K B) b =
          algebraMap P (P ⊗[B] DeRhamAlg K B) (algebraMap B P b) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply]
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inr P _ _)
            (ExteriorAlgebra.baseChangeEquiv B _ P ((1 : P) ⊗ₜ[B] algebraMap B (DeRhamAlg K B) b))) = _
      rw [h1, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes, deRhamAlgMap_algebraMap]
      rfl
    | ι η =>
      change exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
          (ExteriorAlgebra.map (LinearMap.inr P _ _)
            (ExteriorAlgebra.baseChangeEquiv B _ P ((1 : P) ⊗ₜ[B] ExteriorAlgebra.ι B η))) = _
      rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.map_apply_ι, exteriorAlgebraEquiv_ι,
          LinearMap.inr_apply, kaehlerPushoutEquiv_inr, one_smul, deRhamAlgMap_ι]
      congr 1
      have hmem : η ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨b, rfl⟩; rw [KaehlerDifferential.map_D, kaehlerMap_D]; rfl
      · simp
      · intro u v _ _ hu hv; simp [map_add, hu, hv]
      · intro b u _ hu; rw [map_smul, kaehlerMap_smul, hu, ← algebraMap_smul P b]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  have hmul : deRhamAlgPushoutEquiv K A B P (x ⊗ₜ[K] y) = eLeft x * eRight y := by
    have hsymm : ∀ (a : ExteriorAlgebra P (P ⊗[A] KaehlerDifferential K A))
        (b : ExteriorAlgebra P (P ⊗[B] KaehlerDifferential K B)),
        (ExteriorAlgebra.prodEquivTensor P (P ⊗[A] KaehlerDifferential K A)
            (P ⊗[B] KaehlerDifferential K B)).symm
          (GradedTensorProduct.of P (fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
            (fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B)) (a ⊗ₜ[P] b)) =
        ExteriorAlgebra.map (LinearMap.inl P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)) a *
          ExteriorAlgebra.map (LinearMap.inr P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)) b :=
      fun a b => GradedTensorProduct.lift_tmul (R := P)
        (𝒜 := fun i => ⋀[P]^i (P ⊗[A] KaehlerDifferential K A))
        (ℬ := fun i => ⋀[P]^i (P ⊗[B] KaehlerDifferential K B))
        (f := ExteriorAlgebra.map (LinearMap.inl P
          (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))
        (g := ExteriorAlgebra.map (LinearMap.inr P
          (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B)))
        (h_anti_commutes := ExteriorAlgebra.map_inl_inr_anticomm P) (a := a) (b := b)
    have heL : eLeft x = exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
        (ExteriorAlgebra.map (LinearMap.inl P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B))
          (ExteriorAlgebra.baseChangeEquiv A (KaehlerDifferential K A) P (1 ⊗ₜ[A] x))) := rfl
    have heR : eRight y = exteriorAlgebraEquiv (kaehlerPushoutEquiv K A B P)
        (ExteriorAlgebra.map (LinearMap.inr P
            (P ⊗[A] KaehlerDifferential K A) (P ⊗[B] KaehlerDifferential K B))
          (ExteriorAlgebra.baseChangeEquiv B (KaehlerDifferential K B) P (1 ⊗ₜ[B] y))) := rfl
    simp only [deRhamAlgPushoutEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      pushoutTensorEquiv_symm_tmul, TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv]
    rw [hsymm, map_mul, heL, heR]
  rw [hmul, hL, hR]

end PushoutDeRham

/-- Degree-`n` wedge-product linear map `(Ω•_{A/K} ⊗_K Ω•_{B/K})^n →ₗ[K] Ω^n_{P/K}` induced by
any `K`-algebra homomorphisms `f : A →ₐ[K] P`, `g : B →ₐ[K] P`. -/
def deRhamTensorMapFun {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (n : ℕ) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n →ₗ[K]
      deRhamModule K P n :=
  { toFun := fun z =>
      ∑ p : Fin (n + 1),
        TensorProduct.lift
          (LinearMap.mk₂ K
            (fun (α : deRhamModule K A p.1) (β : deRhamModule K B (n - p.1)) =>
              deRhamCast K (show p.1 + (n - p.1) = n by omega)
                (deRhamWedge K P p.1 (n - p.1) (deRhamMap f p.1 α) (deRhamMap g (n - p.1) β)))
            (fun _ _ _ => by apply Subtype.ext; simp [map_add])
            (fun _ _ _ => by apply Subtype.ext; simp [map_smul])
            (fun _ _ _ => by apply Subtype.ext; simp [map_add])
            (fun _ _ _ => by apply Subtype.ext; simp [map_smul]))
          (z p.1 (n - p.1) ⟨by omega⟩)
    map_add' := fun z₁ z₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => map_add _ _ _
    map_smul' := fun r z => by
      rw [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => map_smul _ r _ }

/-- Chain map `deRhamTensorMap : Ω•_{A/K} ⊗_K Ω•_{B/K} → Ω•_{P/K}` induced by `f : A →ₐ[K] P`
and `g : B →ₐ[K] P`. -/
def deRhamTensorMap {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) :
    KChainMap (tensorComplex (deRhamComplex K A) (deRhamComplex K B)) (deRhamComplex K P) where
  f n := match n with
    | Int.ofNat m => deRhamTensorMapFun K f g m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : deRhamModule K P 0) = deRhamTensorMapFun K f g 0 0
        exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl
    | Int.ofNat m => LinearMap.ext fun (z : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj m) => by
        apply Subtype.ext
        change (deRhamDiff K P m (deRhamTensorMapFun K f g m z)).1 =
          (deRhamTensorMapFun K f g (m + 1) ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z)).1
        -- Expand both sides as sums of wedge products in `DeRhamAlg K P`:
        let pairAlg : ∀ (p q : ℕ), deRhamModule K A p ⊗[K] deRhamModule K B q →ₗ[K] DeRhamAlg K P := fun p q =>
          TensorProduct.lift (LinearMap.mk₂ K
            (fun α β => deRhamAlgMap f α.1 * deRhamAlgMap g β.1)
            (fun _ _ _ => by simp [map_add, add_mul])
            (fun _ _ _ => by simp [map_smul])
            (fun _ _ _ => by simp [map_add, mul_add])
            (fun _ _ _ => by simp [map_smul]))
        have hcoe : ∀ (k : ℕ) (w : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj k),
            (deRhamTensorMapFun K f g k w).1 =
              ∑ p : Fin (k + 1), pairAlg p.1 (k - p.1) (w p.1 (k - p.1) ⟨by omega⟩) := by
          intro k w
          change (⋀[P]^k (KaehlerDifferential K P)).subtype (∑ p : Fin (k + 1), _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          obtain ⟨v, hv⟩ : ∃ v : deRhamModule K A p.1 ⊗[K] deRhamModule K B (k - p.1),
              v = w p.1 (k - p.1) ⟨by omega⟩ := ⟨_, rfl⟩
          rw [← hv]
          clear hv
          induction v using TensorProduct.inductionOn with
          | tmul α β => rfl
          | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
        have hdiff_pair : ∀ (p q : ℕ) (v : deRhamModule K A p ⊗[K] deRhamModule K B q),
            deRhamTotalDiff K P (pairAlg p q v) =
              pairAlg (p + 1) q ((deRhamDiff K A p).rTensor _ v) +
              (-1 : ℤ) ^ p • pairAlg p (q + 1) ((deRhamDiff K B q).lTensor _ v) := by
          intro p q v
          induction v using TensorProduct.inductionOn with
          | tmul α β =>
            change deRhamTotalDiff K P (deRhamAlgMap f α.1 * deRhamAlgMap g β.1) =
              deRhamAlgMap f (deRhamDiff K A p α).1 * deRhamAlgMap g β.1 +
              (-1 : ℤ) ^ p • (deRhamAlgMap f α.1 * deRhamAlgMap g (deRhamDiff K B q β).1)
            rw [deRhamTotalDiff_mul, deRhamParity_mem_exteriorPower K P (deRhamAlgMap_mem_exteriorPower f α.2),
                smul_mul_assoc, deRhamDiff_coe, deRhamDiff_coe, deRhamAlgMap_totalDiff, deRhamAlgMap_totalDiff]
          | add v₁ v₂ h1 h2 =>
            rw [map_add, map_add, map_add, map_add, map_add, map_add, smul_add, h1, h2]; abel
        rw [deRhamDiff_coe, hcoe m z, hcoe (m + 1), map_sum]
        have hL_sum : ∑ p : Fin (m + 1), deRhamTotalDiff K P (pairAlg p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩)) =
            (∑ p : Fin (m + 1), pairAlg (p.1 + 1) (m - p.1)
                ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
            (∑ p : Fin (m + 1), (-1 : ℤ) ^ p.1 • pairAlg p.1 ((m - p.1) + 1)
                ((deRhamDiff K B (m - p.1)).lTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => hdiff_pair p.1 (m - p.1) _
        rw [hL_sum]
        -- Split the RHS sum over `Fin (m + 2)` into `0`, middle `1..m`, and `m + 1`:
        have hR_split : ∀ (F : Fin (m + 2) → DeRhamAlg K P),
            ∑ p : Fin (m + 2), F p = F 0 + ∑ p : Fin (m + 1), F p.succ := fun F =>
          Fin.sum_univ_succ F
        rw [hR_split]
        have hR0 : pairAlg 0 (m + 1) ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z 0 (m + 1) ⟨by omega⟩) =
            (-1 : ℤ) ^ (0 : ℕ) • pairAlg 0 (m + 1)
              ((deRhamDiff K B m).lTensor _ (z 0 m ⟨by omega⟩)) := by
          rw [KBicomplex.totD_zero_succ, pow_zero, one_zsmul]; rfl
        have hR_succ : ∑ p : Fin (m + 1),
            pairAlg (p.1 + 1) (m - p.1)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
            (∑ p : Fin (m + 1), pairAlg (p.1 + 1) (m - p.1)
                ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
            (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
                ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
          rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
            pairAlg (p.1 + 1) (m - p.1)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩))]
          rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
            pairAlg (p.1 + 1) (m - p.1)
              ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩)))]
          have hlast : pairAlg (m + 1) (m - m)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (m + 1) (m - m) ⟨by omega⟩) =
              pairAlg (m + 1) (m - m) ((deRhamDiff K A m).rTensor _ (z m (m - m) ⟨by omega⟩)) := by
            have h0 : m - m = 0 := Nat.sub_self m
            have haux : ∀ (q' : ℕ) (hq : q' = 0) (hh : PLift ((m + 1) + q' = m + 1)),
                pairAlg (m + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (m + 1) q' hh) =
                pairAlg (m + 1) q' ((deRhamDiff K A m).rTensor _ (z m q' ⟨by have := hh.down; omega⟩)) := by
              intro q' hq hh; subst hq; rw [KBicomplex.totD_succ_zero]; rfl
            exact haux (m - m) h0 _
          have hmid : ∑ p : Fin m, pairAlg (p.1 + 1) (m - p.1)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
              (∑ p : Fin m, pairAlg (p.1 + 1) (m - p.1)
                ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
              (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
                ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hq : m - p.1 = (m - (p.1 + 1)) + 1 := by omega
            have haux : ∀ (q' : ℕ) (hq' : q' = (m - (p.1 + 1)) + 1) (hh : PLift ((p.1 + 1) + q' = m + 1)),
                pairAlg (p.1 + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) q' hh) =
                pairAlg (p.1 + 1) q' ((deRhamDiff K A p.1).rTensor _ (z p.1 q' ⟨by have := hh.down; omega⟩)) +
                (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
                  ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) := by
              intro q' hq' hh; subst hq'
              rw [KBicomplex.totD_succ_succ]
              change pairAlg (p.1 + 1) (m - (p.1 + 1) + 1)
                (((deRhamDiff K A p.1).rTensor (deRhamModule K B (m - (p.1 + 1) + 1))
                    (z p.1 (m - (p.1 + 1) + 1) ⟨by omega⟩)) +
                 (-1 : ℤ) ^ (p.1 + 1) • ((deRhamDiff K B (m - (p.1 + 1))).lTensor (deRhamModule K A (p.1 + 1))
                    (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) = _
              rw [map_add, map_zsmul]
            exact haux (m - p.1) hq _
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [hmid, hlast]; abel
        have hV_split : ∑ p : Fin (m + 1), (-1 : ℤ) ^ p.1 • pairAlg p.1 ((m - p.1) + 1)
            ((deRhamDiff K B (m - p.1)).lTensor _ (z p.1 (m - p.1) ⟨by omega⟩)) =
            (-1 : ℤ) ^ (0 : ℕ) • pairAlg 0 (m + 1) ((deRhamDiff K B m).lTensor _ (z 0 m ⟨by omega⟩)) +
            ∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
              ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) :=
          Fin.sum_univ_succ _
        have hRHS_eq : ∑ p : Fin (m + 1),
            pairAlg (p.succ.1) ((m + 1) - p.succ.1)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z p.succ.1 ((m + 1) - p.succ.1) ⟨by omega⟩) =
            ∑ p : Fin (m + 1),
            pairAlg (p.1 + 1) (m - p.1)
              ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hsub : (m + 1) - (p.1 + 1) = m - p.1 := Nat.add_sub_add_right m 1 p.1
          have haux : ∀ (q' : ℕ) (hq' : q' = m - p.1) (hh : PLift ((p.1 + 1) + q' = m + 1)),
              pairAlg (p.1 + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) q' hh) =
              pairAlg (p.1 + 1) (m - p.1)
                ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
            intro q' hq' hh; subst hq'; rfl
          exact haux ((m + 1) - (p.1 + 1)) hsub _
        rw [hRHS_eq, hR_succ, hV_split]
        change _ = pairAlg 0 (m + 1) ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z 0 (m + 1) ⟨by omega⟩) + _
        rw [hR0]; abel

/-- **Affine Algebraic de Rham Künneth Theorem:**
If `f : A →ₐ[K] P` and `g : B →ₐ[K] P` exhibit `P` as `A ⊗_K B` (i.e., `A ⊗_K B →ₐ[K] P` is
bijective), then `deRhamTensorMap K f g` is degreewise bijective, hence a quasi-isomorphism! -/
theorem deRhamTensorMap_bijective {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)))
    (n : ℕ) :
    Function.Bijective (deRhamTensorMapFun K f g n) := by
  let _ : Algebra A P := f.toRingHom.toAlgebra
  let _ : Algebra B P := g.toRingHom.toAlgebra
  have _ : IsScalarTower K A P := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  have _ : IsScalarTower K B P := IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
  let eP : A ⊗[K] B ≃ₐ[K] P := AlgEquiv.ofBijective _ hbij
  have _ : Algebra.IsPushout K A B P :=
    ⟨IsBaseChange.of_equiv
      { __ := eP.toAddEquiv
        map_smul' := fun a t => by
          induction t using TensorProduct.inductionOn with
          | tmul a' b =>
            change f (a * a') * g b = f a * (f a' * g b)
            rw [map_mul, mul_assoc]
          | add x y hx hy =>
            change eP (a • (x + y)) = a • eP (x + y)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hx hy }
      (fun b => by change f 1 * g b = g b; rw [map_one, one_mul])⟩
  -- Check `IsScalarTower.toAlgHom K A P = f` and `IsScalarTower.toAlgHom K B P = g`:
  have hf_eq : IsScalarTower.toAlgHom K A P = f := AlgHom.ext fun _ => rfl
  have hg_eq : IsScalarTower.toAlgHom K B P = g := AlgHom.ext fun _ => rfl
  let eAlg : DeRhamAlg K A ⊗[K] DeRhamAlg K B ≃ₗ[K] DeRhamAlg K P :=
    deRhamAlgPushoutEquiv K A B P
  have heAlg_tmul : ∀ (x : DeRhamAlg K A) (y : DeRhamAlg K B),
      eAlg (x ⊗ₜ[K] y) = deRhamAlgMap f x * deRhamAlgMap g y := fun x y => by
    rw [← hf_eq, ← hg_eq]; exact deRhamAlgPushoutEquiv_tmul K A B P x y
  -- Typed projection map `DeRhamAlg A ⊗ DeRhamAlg B →ₗ[K] Tot^n`:
  let projTot : DeRhamAlg K A ⊗[K] DeRhamAlg K B →ₗ[K]
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n :=
    { toFun := fun t p q _ =>
        TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
          ((deRhamModuleProj K B q).restrictScalars K) t
      map_add' := fun t₁ t₂ => by funext p q _; exact map_add _ t₁ t₂
      map_smul' := fun r t => by funext p q _; exact map_smul _ r t }
  let invFun : deRhamModule K P n →
      (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n :=
    fun ω => projTot (eAlg.symm ω.1)
  have hcoe_fwd : ∀ z : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n,
      (deRhamTensorMapFun K f g n z).1 =
        eAlg (∑ p : Fin (n + 1),
          TensorProduct.map ((⋀[A]^p.1 (KaehlerDifferential K A)).subtype.restrictScalars K)
            ((⋀[B]^(n - p.1) (KaehlerDifferential K B)).subtype.restrictScalars K)
            (z p.1 (n - p.1) ⟨by omega⟩)) := by
    intro z
    rw [map_sum eAlg]
    change (⋀[P]^n (KaehlerDifferential K P)).subtype (∑ p : Fin (n + 1), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨v, hv⟩ : ∃ v : deRhamModule K A p.1 ⊗[K] deRhamModule K B (n - p.1),
        v = z p.1 (n - p.1) ⟨by omega⟩ := ⟨_, rfl⟩
    rw [← hv]
    clear hv
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      change deRhamAlgMap f α.1 * deRhamAlgMap g β.1 = eAlg (α.1 ⊗ₜ[K] β.1)
      exact (heAlg_tmul α.1 β.1).symm
    | add v₁ v₂ h1 h2 =>
      rw [map_add, map_add, map_add, map_add, h1, h2]
  have hproj_same : ∀ (p q : ℕ) (v : deRhamModule K A p ⊗[K] deRhamModule K B q),
      TensorProduct.map ((deRhamModuleProj K A p).restrictScalars K)
        ((deRhamModuleProj K B q).restrictScalars K)
        (TensorProduct.map ((⋀[A]^p (KaehlerDifferential K A)).subtype.restrictScalars K)
          ((⋀[B]^q (KaehlerDifferential K B)).subtype.restrictScalars K) v) = v := by
    intro p q v
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      change deRhamModuleProj K A p α.1 ⊗ₜ[K] deRhamModuleProj K B q β.1 = α ⊗ₜ[K] β
      rw [deRhamModuleProj_coe, deRhamModuleProj_coe]
    | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
  have hproj_ne : ∀ (p p' q q' : ℕ) (_hne : p ≠ p') (v : deRhamModule K A p ⊗[K] deRhamModule K B q),
      TensorProduct.map ((deRhamModuleProj K A p').restrictScalars K)
        ((deRhamModuleProj K B q').restrictScalars K)
        (TensorProduct.map ((⋀[A]^p (KaehlerDifferential K A)).subtype.restrictScalars K)
          ((⋀[B]^q (KaehlerDifferential K B)).subtype.restrictScalars K) v) = 0 := by
    intro p p' q q' hne v
    induction v using TensorProduct.inductionOn with
    | tmul α β =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      change deRhamModuleProj K A p' α.1 ⊗ₜ[K] deRhamModuleProj K B q' β.1 = 0
      rw [deRhamModuleProj_of_ne K p' p hne α, TensorProduct.zero_tmul]
    | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
  refine ⟨Function.LeftInverse.injective (g := invFun) fun z => ?_,
          Function.RightInverse.surjective (g := invFun) fun ω => ?_⟩
  · funext p' q' h
    change TensorProduct.map ((deRhamModuleProj K A p').restrictScalars K)
      ((deRhamModuleProj K B q').restrictScalars K) (eAlg.symm (deRhamTensorMapFun K f g n z).1) = _
    rw [hcoe_fwd z, LinearEquiv.symm_apply_apply, map_sum]
    have hp'_lt : p' < n + 1 := by have := h.down; omega
    rw [Finset.sum_eq_single ⟨p', hp'_lt⟩]
    · have hq'_eq : n - p' = q' := by have := h.down; omega
      subst hq'_eq
      exact hproj_same p' (n - p') (z p' (n - p') h)
    · intro p _ hpne
      have hne : p.1 ≠ p' := fun e => hpne (Fin.ext e)
      exact hproj_ne p.1 p' (n - p.1) q' hne (z p.1 (n - p.1) ⟨by omega⟩)
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · have hproj : ∀ t : DeRhamAlg K A ⊗[K] DeRhamAlg K B,
        deRhamModuleProj K P n (eAlg t) = deRhamTensorMapFun K f g n (projTot t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h1 h2 =>
        rw [map_add eAlg, map_add (deRhamModuleProj K P n), map_add projTot,
            map_add (deRhamTensorMapFun K f g n), h1, h2]
      | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn (fun i => ⋀[A]^i (KaehlerDifferential K A)) with
        | zero =>
          rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [TensorProduct.add_tmul, map_add eAlg, map_add (deRhamModuleProj K P n),
              map_add projTot, map_add (deRhamTensorMapFun K f g n), hx₁, hx₂]
        | @homogeneous i α =>
          induction y using DirectSum.Decomposition.inductionOn (fun j => ⋀[B]^j (KaehlerDifferential K B)) with
          | zero =>
            rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [TensorProduct.tmul_add, map_add eAlg, map_add (deRhamModuleProj K P n),
                map_add projTot, map_add (deRhamTensorMapFun K f g n), hy₁, hy₂]
          | @homogeneous j β =>
            have hmem : eAlg (α.1 ⊗ₜ[K] β.1) ∈ ⋀[P]^(i + j) (KaehlerDifferential K P) := by
              rw [heAlg_tmul]
              exact SetLike.GradedMul.mul_mem (deRhamAlgMap_mem_exteriorPower f α.2)
                (deRhamAlgMap_mem_exteriorPower g β.2)
            by_cases hij : i + j = n
            · subst hij
              have hLHS : deRhamModuleProj K P (i + j) (eAlg (α.1 ⊗ₜ[K] β.1)) =
                  ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩ :=
                deRhamModuleProj_coe K P (i + j) ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩
              rw [hLHS]
              change _ = ∑ p : Fin (i + j + 1), _
              rw [Finset.sum_eq_single ⟨i, by omega⟩]
              · apply Subtype.ext
                have hprojβ : ∀ q' : ℕ, q' = j →
                    ((deRhamModuleProj K B q' β.1 : deRhamModule K B q') : DeRhamAlg K B) = β.1 := by
                  rintro q' rfl; rw [deRhamModuleProj_coe]
                change eAlg (α.1 ⊗ₜ[K] β.1) =
                  (deRhamCast K (show i + (i + j - i) = i + j by omega)
                    (deRhamWedge K P i (i + j - i) (deRhamMap f i (deRhamModuleProj K A i α.1))
                      (deRhamMap g (i + j - i) (deRhamModuleProj K B (i + j - i) β.1)))).1
                rw [deRhamCast_coe, deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe,
                  deRhamModuleProj_coe K A i α, hprojβ (i + j - i) (by omega), heAlg_tmul]
              · intro p _ hpne
                have hne : i ≠ p.1 := fun e => hpne (Fin.ext e.symm)
                change TensorProduct.lift _ (TensorProduct.map ((deRhamModuleProj K A p.1).restrictScalars K)
                  ((deRhamModuleProj K B (i + j - p.1)).restrictScalars K) (α.1 ⊗ₜ[K] β.1)) = 0
                rw [TensorProduct.map_tmul]
                change TensorProduct.lift _ ((deRhamModuleProj K A p.1 α.1) ⊗ₜ[K] _) = 0
                rw [deRhamModuleProj_of_ne K p.1 i hne α, TensorProduct.zero_tmul, map_zero]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            · have hLHS : deRhamModuleProj K P n (eAlg (α.1 ⊗ₜ[K] β.1)) = 0 :=
                deRhamModuleProj_of_ne K n (i + j) hij ⟨eAlg (α.1 ⊗ₜ[K] β.1), hmem⟩
              rw [hLHS]
              symm
              change ∑ p : Fin (n + 1), _ = 0
              refine Finset.sum_eq_zero fun p _ => ?_
              change TensorProduct.lift _ (TensorProduct.map ((deRhamModuleProj K A p.1).restrictScalars K)
                ((deRhamModuleProj K B (n - p.1)).restrictScalars K) (α.1 ⊗ₜ[K] β.1)) = 0
              rw [TensorProduct.map_tmul]
              change TensorProduct.lift _ ((deRhamModuleProj K A p.1 α.1) ⊗ₜ[K] (deRhamModuleProj K B (n - p.1) β.1)) = 0
              by_cases hpi : i = p.1
              · have hqj : j ≠ n - p.1 := by omega
                rw [deRhamModuleProj_of_ne K (n - p.1) j hqj β, TensorProduct.tmul_zero, map_zero]
              · rw [deRhamModuleProj_of_ne K p.1 i hpi α, TensorProduct.zero_tmul, map_zero]
    have hres := hproj (eAlg.symm ω.1)
    rw [LinearEquiv.apply_symm_apply, deRhamModuleProj_coe] at hres
    exact hres.symm

theorem deRhamTensorMap_isQuasiIso {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P)
    (hbij : Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _))) :
    (deRhamTensorMap K f g).IsQuasiIso := by
  have hdeg : ∀ k : ℤ, Function.Bijective ((deRhamTensorMap K f g).f k) := fun k => by
    cases k with
    | ofNat m => exact deRhamTensorMap_bijective K f g hbij m
    | negSucc j =>
      have h1 : Subsingleton ((tensorComplex (deRhamComplex K A) (deRhamComplex K B)).obj (Int.negSucc j)) :=
        inferInstanceAs (Subsingleton PUnit)
      have h2 : Subsingleton ((deRhamComplex K P).obj (Int.negSucc j)) :=
        inferInstanceAs (Subsingleton PUnit)
      exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
             fun _ => ⟨PUnit.unit, @Subsingleton.elim _ h2 _ _⟩⟩
  let inv : KChainMap (deRhamComplex K P) (tensorComplex (deRhamComplex K A) (deRhamComplex K B)) :=
    { f := fun k => (LinearEquiv.ofBijective _ (hdeg k)).symm.toLinearMap
      comm := fun k => LinearMap.ext fun y => by
        apply (hdeg (k + 1)).1
        have h1 := (deRhamTensorMap K f g).comm_apply k ((LinearEquiv.ofBijective _ (hdeg k)).symm y)
        have h2 : (deRhamTensorMap K f g).f k ((LinearEquiv.ofBijective _ (hdeg k)).symm y) = y :=
          (LinearEquiv.ofBijective _ (hdeg k)).apply_symm_apply y
        have h3 : (deRhamTensorMap K f g).f (k + 1)
            ((LinearEquiv.ofBijective _ (hdeg (k + 1))).symm ((deRhamComplex K P).d k y)) =
            (deRhamComplex K P).d k y :=
          (LinearEquiv.ofBijective _ (hdeg (k + 1))).apply_symm_apply _
        change (deRhamTensorMap K f g).f (k + 1)
            ((tensorComplex (deRhamComplex K A) (deRhamComplex K B)).d k
              ((LinearEquiv.ofBijective _ (hdeg k)).symm y)) =
          (deRhamTensorMap K f g).f (k + 1)
            ((LinearEquiv.ofBijective _ (hdeg (k + 1))).symm ((deRhamComplex K P).d k y))
        rw [← h1, h2, h3] }
  have hL : inv.comp (deRhamTensorMap K f g) = KChainMap.id _ := by
    apply KChainMap.ext; intro k; refine LinearMap.ext fun x => ?_
    exact (LinearEquiv.ofBijective _ (hdeg k)).symm_apply_apply x
  have hR : (deRhamTensorMap K f g).comp inv = KChainMap.id _ := by
    apply KChainMap.ext; intro k; refine LinearMap.ext fun y => ?_
    exact (LinearEquiv.ofBijective _ (hdeg k)).apply_symm_apply y
  intro n
  exact ⟨Function.LeftInverse.injective (g := inv.mapH n) fun x => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp inv (deRhamTensorMap K f g) n).symm x
      rw [hL, KChainMap.mapH_id] at this; exact this,
    Function.RightInverse.surjective (g := inv.mapH n) fun y => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp (deRhamTensorMap K f g) inv n).symm y
      rw [hR, KChainMap.mapH_id] at this; exact this⟩

end AffineDeRhamKunneth

end HodgeComputer.CechDeRham
