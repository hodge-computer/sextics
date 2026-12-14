import HodgeComputer.Constructions.CechDeRham.Bicomplex

/-!
# Comparison of first-quadrant Čech bicomplexes

A quasi-isomorphism on the rows induces an isomorphism on total cohomology. The row comparison adapts the argument in the four-plus-two residual solution by Benjamin Diamond.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
set_option autoImplicit false
noncomputable section
namespace HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K]

/-- A morphism of first-quadrant bicomplexes `B₁ → B₂`. -/
structure KBicomplexMap (B₁ B₂ : KBicomplex.{u, v} K) where
  f : ∀ p q : ℕ, B₁.obj p q →ₗ[K] B₂.obj p q
  commH : ∀ p q : ℕ, (B₂.dH p q).comp (f p q) = (f (p + 1) q).comp (B₁.dH p q)
  commV : ∀ p q : ℕ, (B₂.dV p q).comp (f p q) = (f p (q + 1)).comp (B₁.dV p q)

namespace KBicomplexMap

lemma commH_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dH p q (Φ.f p q x) = Φ.f (p + 1) q (B₁.dH p q x) :=
  LinearMap.congr_fun (Φ.commH p q) x

lemma commV_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dV p q (Φ.f p q x) = Φ.f p (q + 1) (B₁.dV p q x) :=
  LinearMap.congr_fun (Φ.commV p q) x

/-- The `q`-th horizontal row complex `B^{•, q}` of a first-quadrant bicomplex. -/
def rowComplex (B : KBicomplex.{u, v} K) (q : ℕ) : KComplex.{u, v} K :=
  KComplex.ofNat (fun p => B.obj p q) (fun p => B.dH p q) (fun p => B.dH_dH p q)

/-- The `q`-th horizontal row chain map `B₁^{•, q} → B₂^{•, q}`. -/
def rowMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (q : ℕ) :
    KChainMap (rowComplex B₁ q) (rowComplex B₂ q) where
  f n := match n with
    | Int.ofNat p => Φ.f p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => Φ.commH p q
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : B₂.obj 0 q) = Φ.f 0 q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Degree-`m` total linear map `B₁.totObj m →ₗ[K] B₂.totObj m`. -/
def totMapFun {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (m : ℕ) :
    B₁.totObj m →ₗ[K] B₂.totObj m where
  toFun x p q h := Φ.f p q (x p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' _ _ := by funext p q h; exact map_smul _ _ _

/-- Induced chain map on total complexes `Tot(B₁) → Tot(B₂)`. -/
def totMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) :
    KChainMap B₁.tot B₂.tot where
  f n := match n with
    | Int.ofNat m => Φ.totMapFun m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun (x : B₁.totObj m) => by
      funext p q h
      have hd : p + q = m + 1 := h.down
      change B₂.totD m (Φ.totMapFun m x) p q h = Φ.f p q (B₁.totD m x p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          exact Φ.commV_apply 0 q' (x 0 q' ⟨by omega⟩)
      | succ p' =>
        cases q with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          exact Φ.commH_apply p' 0 (x p' 0 ⟨by omega⟩)
        | succ q' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
          congr 1
          · exact Φ.commH_apply p' (q' + 1) (x p' (q' + 1) ⟨by omega⟩)
          · congr 1
            exact Φ.commV_apply (p' + 1) q' (x (p' + 1) q' ⟨by omega⟩)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h; change (0 : B₂.obj p q) = Φ.f p q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- First-quadrant row-fiber bicomplex `Fib_H(Φ)` with `(p, q)` entry `B₁^{p, q} × B₂^{p-1, q}`
(and `B₁^{0, q}` at `p = 0`), horizontal differential `(dH a, Φ a - dH b)`, and vertical
differential `(dV a, dV b)`. -/
private def rowFibBicomplex {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) :
    KBicomplex.{u, v} K where
  obj p q := match p with
    | 0 => B₁.obj 0 q
    | p' + 1 => B₁.obj (p' + 1) q × B₂.obj p' q
  addCommGroup p q := match p with
    | 0 => B₁.addCommGroup 0 q
    | p' + 1 => @Prod.instAddCommGroup _ _ (B₁.addCommGroup (p' + 1) q) (B₂.addCommGroup p' q)
  module p q := match p with
    | 0 => B₁.module 0 q
    | p' + 1 => @Prod.instModule _ _ _ _ _ _ (B₁.module (p' + 1) q) (B₂.module p' q)
  dH p q := match p with
    | 0 =>
      { toFun := fun a => (B₁.dH 0 q a, Φ.f 0 q a)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
    | p' + 1 =>
      { toFun := fun ab => (B₁.dH (p' + 1) q ab.1, Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (by simp [map_add]; abel)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (by simp [map_smul, smul_sub]) }
  dV p q := match p with
    | 0 => B₁.dV 0 q
    | p' + 1 =>
      { toFun := fun ab => (B₁.dV (p' + 1) q ab.1, B₂.dV p' q ab.2)
        map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  dH_dH p q := match p with
    | 0 => LinearMap.ext fun a => Prod.ext (B₁.dH_dH_apply 0 q a) <| by
        change Φ.f 1 q (B₁.dH 0 q a) - B₂.dH 0 q (Φ.f 0 q a) = 0
        rw [Φ.commH_apply 0 q a, sub_self]
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.dH_dH_apply (p' + 1) q ab.1) <| by
        change Φ.f (p' + 2) q (B₁.dH (p' + 1) q ab.1) -
          B₂.dH (p' + 1) q (Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2) = 0
        rw [map_sub, B₂.dH_dH_apply, sub_zero, Φ.commH_apply (p' + 1) q ab.1, sub_self]
  dV_dV p q := match p with
    | 0 => B₁.dV_dV 0 q
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.dV_dV_apply (p' + 1) q ab.1) (B₂.dV_dV_apply p' q ab.2)
  comm p q := match p with
    | 0 => LinearMap.ext fun a => Prod.ext (B₁.comm_apply 0 q a) (Φ.commV_apply 0 q a)
    | p' + 1 => LinearMap.ext fun ab => Prod.ext (B₁.comm_apply (p' + 1) q ab.1) <| by
        change B₂.dV (p' + 1) q (Φ.f (p' + 1) q ab.1 - B₂.dH p' q ab.2) =
          Φ.f (p' + 1) (q + 1) (B₁.dV (p' + 1) q ab.1) - B₂.dH p' (q + 1) (B₂.dV p' q ab.2)
        rw [map_sub, Φ.commV_apply (p' + 1) q ab.1, B₂.comm_apply]

/-- Helper packing `(a, b) ∈ B₁.totObj (m + 1) × B₂.totObj m` into `(rowFibBicomplex Φ).totObj (m + 1)`. -/
private def mkRowFibTot {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (m : ℕ) (a : B₁.totObj (m + 1)) (b : B₂.totObj m) :
    (rowFibBicomplex Φ).totObj (m + 1) :=
  fun p q h =>
    match p with
    | 0 => a 0 q h
    | p' + 1 => (a (p' + 1) q h, b p' q ⟨by have := h.down; omega⟩)

/-- Differential of `mkRowFibTot`: first component is `B₁.totD (m + 1) a`, second is `Φ(a) - B₂.totD m b`. -/
private lemma totD_mkRowFibTot {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (m : ℕ) (a : B₁.totObj (m + 1)) (b : B₂.totObj m) :
    (rowFibBicomplex Φ).totD (m + 1) (mkRowFibTot Φ m a b) =
      mkRowFibTot Φ (m + 1) (B₁.totD (m + 1) a) (Φ.totMapFun (m + 1) a - B₂.totD m b) := by
  funext p q h
  have hd : p + q = m + 2 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [KBicomplex.totD_zero_succ]
      change B₁.dV 0 q' (a 0 q' ⟨by omega⟩) = B₁.totD (m + 1) a 0 (q' + 1) h
      rw [KBicomplex.totD_zero_succ]
  | succ p' =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      refine Prod.ext ?_ ?_
      · cases p' with
        | zero => omega
        | succ p'' =>
          change B₁.dH (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) = B₁.totD (m + 1) a (p'' + 2) 0 h
          rw [KBicomplex.totD_succ_zero]
      · cases p' with
        | zero => omega
        | succ p'' =>
          change Φ.f (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) - B₂.dH p'' 0 (b p'' 0 ⟨by omega⟩) =
            Φ.f (p'' + 1) 0 (a (p'' + 1) 0 ⟨by omega⟩) - B₂.totD m b (p'' + 1) 0 ⟨by omega⟩
          rw [KBicomplex.totD_succ_zero]
    | succ q' =>
      rw [KBicomplex.totD_succ_succ]
      refine Prod.ext ?_ ?_
      · cases p' with
        | zero =>
          change B₁.dH 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ 1 • B₁.dV 1 q' (a 1 q' ⟨by omega⟩) =
            B₁.totD (m + 1) a 1 (q' + 1) h
          rw [KBicomplex.totD_succ_succ]
        | succ p'' =>
          change B₁.dH (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ (p'' + 2) • B₁.dV (p'' + 2) q' (a (p'' + 2) q' ⟨by omega⟩) =
            B₁.totD (m + 1) a (p'' + 2) (q' + 1) h
          rw [KBicomplex.totD_succ_succ]
      · cases p' with
        | zero =>
          change Φ.f 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) +
              (-1 : ℤ) ^ 1 • B₂.dV 0 q' (b 0 q' ⟨by omega⟩) =
            Φ.f 0 (q' + 1) (a 0 (q' + 1) ⟨by omega⟩) - B₂.totD m b 0 (q' + 1) ⟨by omega⟩
          rw [KBicomplex.totD_zero_succ, pow_one, neg_smul, one_zsmul, sub_eq_add_neg]
        | succ p'' =>
          change (Φ.f (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) -
              B₂.dH p'' (q' + 1) (b p'' (q' + 1) ⟨by omega⟩)) +
              (-1 : ℤ) ^ (p'' + 2) • B₂.dV (p'' + 1) q' (b (p'' + 1) q' ⟨by omega⟩) =
            Φ.f (p'' + 1) (q' + 1) (a (p'' + 1) (q' + 1) ⟨by omega⟩) -
              B₂.totD m b (p'' + 1) (q' + 1) ⟨by omega⟩
          rw [KBicomplex.totD_succ_succ, pow_succ, mul_neg_one, neg_smul]
          abel

/-- Helper packing `a ∈ B₁.totObj 0` into `(rowFibBicomplex Φ).totObj 0`. -/
private def mkRowFibTot0 {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (a : B₁.totObj 0) : (rowFibBicomplex Φ).totObj 0 :=
  fun p q h =>
    match p, q with
    | 0, 0 => a 0 0 h
    | _ + 1, _ => (by have := h.down; omega)
    | 0, _ + 1 => (by have := h.down; omega)

private lemma totD_mkRowFibTot0 {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂)
    (a : B₁.totObj 0) :
    (rowFibBicomplex Φ).totD 0 (mkRowFibTot0 Φ a) =
      mkRowFibTot Φ 0 (B₁.totD 0 a) (Φ.totMapFun 0 a) := by
  funext p q h
  have hd : p + q = 1 := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      have hq : q' = 0 := by omega
      subst hq
      rw [KBicomplex.totD_zero_succ]
      change B₁.dV 0 0 (a 0 0 ⟨rfl⟩) = B₁.totD 0 a 0 1 ⟨rfl⟩
      rw [KBicomplex.totD_zero_succ]
  | succ p' =>
    have hp : p' = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [KBicomplex.totD_succ_zero]
    refine Prod.ext ?_ rfl
    change B₁.dH 0 0 (a 0 0 ⟨rfl⟩) = B₁.totD 0 a 1 0 ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero]

/-- **First-Quadrant Bicomplex Row-Quasi-Isomorphism Theorem:**
If a morphism `Φ : B₁ → B₂` of first-quadrant bicomplexes induces a quasi-isomorphism on every
horizontal row `B₁^{•, q} → B₂^{•, q}`, then `Φ.totMap : Tot(B₁) → Tot(B₂)` is a
quasi-isomorphism! -/
theorem totMap_isQuasiIso_of_row_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K}
    (Φ : KBicomplexMap B₁ B₂) (hrow : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso) :
    Φ.totMap.IsQuasiIso := by
  -- 1. Every row of `rowFibBicomplex Φ` is exact (augmented by `0`), so `Tot(rowFibBicomplex Φ)` is acyclic.
  have haug :
      ((rowFibBicomplex Φ).augRowToTot (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)
        (fun _ => 0) (fun q => by ext; simp) (fun q => by ext; simp)).IsQuasiIso := by
    refine (rowFibBicomplex Φ).augRowToTot_isQuasiIso
      (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)
      (fun _ => 0) (fun q => by ext; simp) (fun q => by ext; simp) ?_ ?_ ?_
    · intro _ _ _ _; rfl
    · intro q a ha
      refine ⟨PUnit.unit, ?_⟩
      let a₀ : (rowComplex B₁ q).obj 0 := a
      have ha1 : (rowComplex B₁ q).d 0 a₀ = 0 := congrArg Prod.fst ha
      have ha2 : (Φ.rowMap q).f 0 a₀ = 0 := congrArg Prod.snd ha
      have h0 : (Φ.rowMap q).mapH 0 ((rowComplex B₁ q).mkH 0 a₀ ha1) = 0 := by
        rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        rw [ha2]; exact Submodule.zero_mem _
      have hinj : (rowComplex B₁ q).mkH 0 a₀ ha1 = 0 := (hrow q 0).1 (h0.trans (map_zero _).symm)
      rw [KComplex.mkH_eq_zero_iff] at hinj
      obtain ⟨y, hy⟩ := hinj
      have hy0 : y = PUnit.unit := rfl
      subst hy0
      exact hy
    · intro p q ab hab
      let a₁ : (rowComplex B₁ q).obj ((Int.ofNat p) + 1) := ab.1
      let b₁ : (rowComplex B₂ q).obj (Int.ofNat p) := ab.2
      have h1 : (rowComplex B₁ q).d ((Int.ofNat p) + 1) a₁ = 0 := congrArg Prod.fst hab
      have h2 : (Φ.rowMap q).f ((Int.ofNat p) + 1) a₁ - (rowComplex B₂ q).d (Int.ofNat p) b₁ = 0 :=
        congrArg Prod.snd hab
      have hbd : (Φ.rowMap q).f ((Int.ofNat p) + 1) a₁ ∈
          (rowComplex B₂ q).boundaries ((Int.ofNat p) + 1) := by
        rw [KComplex.mem_boundaries_succ_iff]
        exact ⟨b₁, (sub_eq_zero.mp h2).symm⟩
      have h0 : (Φ.rowMap q).mapH ((Int.ofNat p) + 1)
          ((rowComplex B₁ q).mkH ((Int.ofNat p) + 1) a₁ h1) = 0 := by
        rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        exact hbd
      have hinj : (rowComplex B₁ q).mkH ((Int.ofNat p) + 1) a₁ h1 = 0 :=
        (hrow q ((Int.ofNat p) + 1)).1 (h0.trans (map_zero _).symm)
      rw [KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_succ_iff] at hinj
      obtain ⟨a0, ha0⟩ := hinj
      have hcy : (rowComplex B₂ q).d (Int.ofNat p) ((Φ.rowMap q).f (Int.ofNat p) a0 - b₁) = 0 := by
        rw [map_sub, (Φ.rowMap q).comm_apply, ha0, (sub_eq_zero.mp h2).symm, sub_self]
      obtain ⟨c, hc⟩ := (hrow q (Int.ofNat p)).2 ((rowComplex B₂ q).mkH (Int.ofNat p) _ hcy)
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a1, ha1⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hc
      rw [Submodule.Quotient.eq] at hc
      change (Φ.rowMap q).f (Int.ofNat p) a1 - ((Φ.rowMap q).f (Int.ofNat p) a0 - b₁) ∈
          (rowComplex B₂ q).boundaries (Int.ofNat p) at hc
      cases p with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hy0 : y = PUnit.unit := rfl
        subst hy0
        let a0' : B₁.obj 0 q := a0
        let a1' : B₁.obj 0 q := a1
        let a₁' : B₁.obj 1 q := a₁
        let b₁' : B₂.obj 0 q := b₁
        have ha0' : B₁.dH 0 q a0' = a₁' := ha0
        have ha1' : B₁.dH 0 q a1' = 0 := ha1
        have hzero : Φ.f 0 q a1' - (Φ.f 0 q a0' - b₁') = 0 := hy.symm
        refine ⟨a0' - a1', Prod.ext ?_ ?_⟩
        · change B₁.dH 0 q (a0' - a1') = a₁'
          rw [map_sub, ha0', ha1', sub_zero]
        · change Φ.f 0 q (a0' - a1') = b₁'
          have h1 : Φ.f 0 q a1' = Φ.f 0 q a0' - b₁' := sub_eq_zero.mp hzero
          rw [map_sub, h1, sub_sub_cancel]
      | succ p' =>
        have hc' : (Φ.rowMap q).f (Int.ofNat (p' + 1)) a1 -
            ((Φ.rowMap q).f (Int.ofNat (p' + 1)) a0 - b₁) ∈
            (rowComplex B₂ q).boundaries (Int.ofNat p' + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨b2, hb2⟩ := hc'
        let a0' : B₁.obj (p' + 1) q := a0
        let a1' : B₁.obj (p' + 1) q := a1
        let a₁' : B₁.obj (p' + 2) q := a₁
        let b₁' : B₂.obj (p' + 1) q := b₁
        let b2' : B₂.obj p' q := b2
        have ha0' : B₁.dH (p' + 1) q a0' = a₁' := ha0
        have ha1' : B₁.dH (p' + 1) q a1' = 0 := ha1
        have hb2' : B₂.dH p' q b2' = Φ.f (p' + 1) q a1' - (Φ.f (p' + 1) q a0' - b₁') := hb2
        refine ⟨(a0' - a1', -b2'), Prod.ext ?_ ?_⟩
        · change B₁.dH (p' + 1) q (a0' - a1') = a₁'
          rw [map_sub, ha0', ha1', sub_zero]
        · change Φ.f (p' + 1) q (a0' - a1') - B₂.dH p' q (-b2') = b₁'
          rw [map_sub, map_neg, sub_neg_eq_add, hb2']
          abel
  have htot_sub : ∀ n : ℤ, Subsingleton ((rowFibBicomplex Φ).tot.H n) := fun n => by
    have h0 : Subsingleton ((KComplex.ofNat (K := K) (fun _ => PUnit) (fun _ => 0) (fun _ => rfl)).H n) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (by cases n <;> rfl)
      rw [this]
    exact ⟨fun x y => (haug.equiv n).symm.injective (h0.elim _ _)⟩
  -- Acyclicity of `(rowFibBicomplex Φ).tot` in degree 0 and degree `k + 1`:
  have hacyc0 : ∀ z : (rowFibBicomplex Φ).totObj 0, (rowFibBicomplex Φ).totD 0 z = 0 → z = 0 := by
    intro z hz
    let z' : (rowFibBicomplex Φ).tot.obj 0 := z
    have hz' : (rowFibBicomplex Φ).tot.d 0 z' = 0 := hz
    have hq : (rowFibBicomplex Φ).tot.mkH 0 z' hz' = 0 := Subsingleton.elim _ _
    rw [KComplex.mkH_eq_zero_iff] at hq
    obtain ⟨y, hy⟩ := hq
    have hy0 : y = PUnit.unit := rfl
    subst hy0
    exact hy.symm
  have hacycSucc : ∀ (k : ℕ) (z : (rowFibBicomplex Φ).totObj (k + 1)),
      (rowFibBicomplex Φ).totD (k + 1) z = 0 →
      ∃ w : (rowFibBicomplex Φ).totObj k, (rowFibBicomplex Φ).totD k w = z := by
    intro k z hz
    let z' : (rowFibBicomplex Φ).tot.obj (Int.ofNat k + 1) := z
    have hz' : (rowFibBicomplex Φ).tot.d (Int.ofNat k + 1) z' = 0 := hz
    have hq : (rowFibBicomplex Φ).tot.mkH (Int.ofNat k + 1) z' hz' = 0 := Subsingleton.elim _ _
    rw [KComplex.mkH_eq_zero_iff, KComplex.mem_boundaries_succ_iff] at hq
    exact hq
  -- 2. Prove bijectivity of `Φ.totMap.mapH n` directly from `hacyc0` and `hacycSucc`!
  intro n
  cases n with
  | negSucc k =>
    have : Subsingleton (B₁.tot.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext rfl; rw [this]⟩
    have : Subsingleton (B₂.tot.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext rfl; rw [this]⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat m =>
    refine ⟨?_, ?_⟩
    · -- Injectivity on `H^m`: show `ker (Φ.totMap.mapH m) = ⊥`
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a, ha⟩
      have hda : B₁.tot.d (Int.ofNat m) a = 0 := ha
      change Φ.totMap.mapH (Int.ofNat m) (B₁.tot.mkH (Int.ofNat m) a hda) = 0 at hc
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hc
      change B₁.tot.mkH (Int.ofNat m) a hda = 0
      rw [KComplex.mkH_eq_zero_iff]
      cases m with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hy0 : y = PUnit.unit := rfl
        subst hy0
        let a0 : B₁.totObj 0 := a
        have hda0 : B₁.totD 0 a0 = 0 := hda
        have hΦa : Φ.totMapFun 0 a0 = 0 := hy.symm
        have hz : (rowFibBicomplex Φ).totD 0 (mkRowFibTot0 Φ a0) = 0 := by
          rw [totD_mkRowFibTot0, hda0, hΦa]
          funext p q h; cases p <;> rfl
        have ha0 : mkRowFibTot0 Φ a0 = 0 := hacyc0 _ hz
        refine ⟨PUnit.unit, ?_⟩
        symm; funext p q h
        have hd : p + q = 0 := h.down
        cases p with
        | succ _ => omega
        | zero =>
          cases q with
          | succ _ => omega
          | zero => exact congrFun (congrFun (congrFun ha0 0) 0) h
      | succ k =>
        have hc' : Φ.totMap.f (Int.ofNat (k + 1)) a ∈ B₂.tot.boundaries (Int.ofNat k + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨b, hb⟩ := hc'
        let a1 : B₁.totObj (k + 1) := a
        let b0 : B₂.totObj k := b
        have hda1 : B₁.totD (k + 1) a1 = 0 := hda
        have hb0 : B₂.totD k b0 = Φ.totMapFun (k + 1) a1 := hb
        have hz : (rowFibBicomplex Φ).totD (k + 1) (mkRowFibTot Φ k a1 b0) = 0 := by
          rw [totD_mkRowFibTot, hda1, sub_eq_zero.mpr hb0.symm]
          funext p q h; cases p <;> rfl
        obtain ⟨w, hw⟩ := hacycSucc k _ hz
        let a1' : B₁.tot.obj (Int.ofNat k + 1) := a
        change a1' ∈ B₁.tot.boundaries (Int.ofNat k + 1)
        rw [KComplex.mem_boundaries_succ_iff]
        cases k with
        | zero =>
          let a' : B₁.totObj 0 := fun p q h =>
            match p, q with
            | 0, 0 => w 0 0 h
            | _ + 1, _ => (by have := h.down; omega)
            | 0, _ + 1 => (by have := h.down; omega)
          have hw' : w = mkRowFibTot0 Φ a' := by
            funext p q h; have hd : p + q = 0 := h.down
            cases p with
            | succ _ => omega
            | zero => cases q with | succ _ => omega | zero => rfl
          rw [hw', totD_mkRowFibTot0] at hw
          refine ⟨a', ?_⟩
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        | succ k' =>
          let a' : B₁.totObj (k' + 1) := fun p q h =>
            match p with | 0 => w 0 q h | p' + 1 => (w (p' + 1) q h).1
          let b' : B₂.totObj k' := fun p q h => (w (p + 1) q ⟨by have := h.down; omega⟩).2
          have hw' : w = mkRowFibTot Φ k' a' b' := by
            funext p q h; cases p <;> rfl
          rw [hw', totD_mkRowFibTot] at hw
          refine ⟨a', ?_⟩
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
    · -- Surjectivity on `H^m`: pack `(0, b)` in degree `m + 1` and apply `hacycSucc m`!
      intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨b, hb⟩
      let b0 : B₂.totObj m := b
      have hdb0 : B₂.totD m b0 = 0 := hb
      have hz : (rowFibBicomplex Φ).totD (m + 1) (mkRowFibTot Φ m 0 b0) = 0 := by
        rw [totD_mkRowFibTot, map_zero, map_zero, hdb0, sub_zero]
        funext p q h; cases p <;> rfl
      obtain ⟨w, hw⟩ := hacycSucc m _ hz
      cases m with
      | zero =>
        let a : B₁.tot.obj (Int.ofNat 0) := fun p q h =>
          match p, q with
          | 0, 0 => w 0 0 h
          | _ + 1, _ => (by have := h.down; omega)
          | 0, _ + 1 => (by have := h.down; omega)
        have hw' : w = mkRowFibTot0 Φ a := by
          funext p q h; have hd : p + q = 0 := h.down
          cases p with
          | succ _ => omega
          | zero => cases q with | succ _ => omega | zero => rfl
        rw [hw', totD_mkRowFibTot0] at hw
        have ha : B₁.tot.d (Int.ofNat 0) a = 0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        have hΦa : Φ.totMapFun 0 a = b0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw (p + 1)) q) ⟨by have := h.down; omega⟩
          exact congrArg Prod.snd h1
        refine ⟨B₁.tot.mkH (Int.ofNat 0) a ha, ?_⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk (⟨Φ.totMapFun 0 a, _⟩ : B₂.tot.cycles (Int.ofNat 0)) =
          Submodule.Quotient.mk ⟨b, hb⟩
        congr 1; exact Subtype.ext hΦa
      | succ k =>
        let a : B₁.tot.obj (Int.ofNat (k + 1)) := fun p q h =>
          match p with | 0 => w 0 q h | p' + 1 => (w (p' + 1) q h).1
        let b' : B₂.totObj k := fun p q h => (w (p + 1) q ⟨by have := h.down; omega⟩).2
        have hw' : w = mkRowFibTot Φ k a b' := by
          funext p q h; cases p <;> rfl
        rw [hw', totD_mkRowFibTot] at hw
        have ha : B₁.tot.d (Int.ofNat (k + 1)) a = 0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw p) q) h
          cases p with
          | zero => exact h1
          | succ p' => exact congrArg Prod.fst h1
        have hΦa : Φ.totMapFun (k + 1) a - B₂.totD k b' = b0 := by
          funext p q h
          have h1 := congrFun (congrFun (congrFun hw (p + 1)) q) ⟨by have := h.down; omega⟩
          exact congrArg Prod.snd h1
        refine ⟨B₁.tot.mkH (Int.ofNat (k + 1)) a ha, ?_⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change Φ.totMap.f (Int.ofNat (k + 1)) a - b ∈ B₂.tot.boundaries (Int.ofNat k + 1)
        rw [KComplex.mem_boundaries_succ_iff]
        refine ⟨b', ?_⟩
        change B₂.totD k b' = Φ.totMapFun (k + 1) a - b0
        exact eq_sub_of_add_eq (by rw [← hΦa, add_sub_cancel])

end KBicomplexMap

end HodgeComputer.CechDeRham
end
end

section
set_option autoImplicit false
noncomputable section
namespace HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K]

lemma kChainMap_isQuasiIso_of_bijective {C D : KComplex.{u, v} K}
    (φ : KChainMap C D) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (φ.f n) (hbij n)
  let ψ : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => (e (n + 1)).injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 : (e (n + 1)) (C.d n ((e n).symm y)) = D.d n ((e n) ((e n).symm y)) :=
          (LinearMap.congr_fun (φ.comm n) ((e n).symm y)).symm
        rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) }
  have hba : ψ.comp φ = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  have hab : φ.comp ψ = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨ψ.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (ψ.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

def piKComplex {ι : Type} (C : ι → KComplex.{u, v} K) : KComplex.{u, v} K where
  obj n := ∀ i, (C i).obj n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d n :=
    { toFun := fun c i => (C i).d n (c i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  d_comp_d n := LinearMap.ext fun c => funext fun i => (C i).d_d n (c i)

lemma piKComplex_dEq {ι : Type} (C : ι → KComplex.{u, v} K) {m n : ℤ} (h : m + 1 = n)
    (w : (piKComplex C).obj m) (i : ι) :
    (piKComplex C).dEq h w i = (C i).dEq h (w i) := by
  subst h; rfl

def piKChainMap {ι : Type} {C D : ι → KComplex.{u, v} K}
    (φ : ∀ i, KChainMap (C i) (D i)) : KChainMap (piKComplex C) (piKComplex D) where
  f n :=
    { toFun := fun c i => (φ i).f n (c i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  comm n := LinearMap.ext fun c => funext fun i => (φ i).comm_apply n (c i)

lemma piKChainMap_isQuasiIso {ι : Type} {C D : ι → KComplex.{u, v} K}
    (φ : ∀ i, KChainMap (C i) (D i)) (hφ : ∀ i, (φ i).IsQuasiIso) :
    (piKChainMap φ).IsQuasiIso := by
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨⟨cx, hcx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨cy, hcy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcx' : (piKComplex C).d n cx = 0 := LinearMap.mem_ker.mp hcx
    have hcy' : (piKComplex C).d n cy = 0 := LinearMap.mem_ker.mp hcy
    change (piKComplex C).mkH n cx hcx' = (piKComplex C).mkH n cy hcy'
    rw [KComplex.mkH_eq_mkH_iff]
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx') =
      (piKChainMap φ).mapH n ((piKComplex C).mkH n cy hcy') at hxy
    rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hxy
    obtain ⟨w, hw⟩ := hxy
    have hα : ∀ i, ∃ wi : (C i).obj (n - 1), (C i).dEq (sub_add_cancel n 1) wi = cx i - cy i := fun i => by
      have hcx_i : (C i).d n (cx i) = 0 := congrFun hcx' i
      have hcy_i : (C i).d n (cy i) = 0 := congrFun hcy' i
      have hmap_eq : (φ i).mapH n ((C i).mkH n (cx i) hcx_i) = (φ i).mapH n ((C i).mkH n (cy i) hcy_i) := by
        rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
        exact ⟨w i, (piKComplex_dEq D (sub_add_cancel n 1) w i).symm.trans (congrFun hw i)⟩
      exact (KComplex.mkH_eq_mkH_iff (C i) n (cx i) (cy i) hcx_i hcy_i).mp ((hφ i n).1 hmap_eq)
    exact ⟨fun i => (hα i).choose, funext fun i => (piKComplex_dEq C (sub_add_cancel n 1) _ i).trans (hα i).choose_spec⟩
  · obtain ⟨⟨cz, hcz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hcz' : (piKComplex D).d n cz = 0 := LinearMap.mem_ker.mp hcz
    have hα : ∀ i, ∃ (xi : (C i).obj n), (C i).d n xi = 0 ∧
        ∃ (wi : (D i).obj (n - 1)), (D i).dEq (sub_add_cancel n 1) wi = (φ i).f n xi - cz i := fun i => by
      have hcz_i : (D i).d n (cz i) = 0 := congrFun hcz' i
      obtain ⟨cls, hcls⟩ := (hφ i n).2 ((D i).mkH n (cz i) hcz_i)
      obtain ⟨⟨xi, hxi⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ cls
      have hxi' : (C i).d n xi = 0 := LinearMap.mem_ker.mp hxi
      change (φ i).mapH n ((C i).mkH n xi hxi') = (D i).mkH n (cz i) hcz_i at hcls
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hcls
      obtain ⟨wi, hwi⟩ := hcls
      exact ⟨xi, hxi', wi, hwi⟩
    let cx : (piKComplex C).obj n := fun i => (hα i).choose
    have hcx : (piKComplex C).d n cx = 0 := funext fun i => (hα i).choose_spec.1
    refine ⟨(piKComplex C).mkH n cx hcx, ?_⟩
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx) = (piKComplex D).mkH n cz hcz'
    rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
    exact ⟨fun i => (hα i).choose_spec.2.choose,
      funext fun i => (piKComplex_dEq D (sub_add_cancel n 1) _ i).trans (hα i).choose_spec.2.choose_spec⟩

end HodgeComputer.CechDeRham
end
end
