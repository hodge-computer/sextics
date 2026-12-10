import Proposal.QcrGysinBTTheorem

/-!
# Bicomplex comparison and brutal Hodge truncation

For any first-quadrant bicomplex `B`, shifting the horizontal degree by `k` yields the brutal
Hodge truncation `shiftRow B k` whose total complex maps into `shiftComplex B.tot k`.
A bicomplex morphism that is a quasi-isomorphism on every column (fixed horizontal degree `p`)
induces a quasi-isomorphism on total complexes and on every truncation `shiftRow k`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham

namespace QcrGysinBTHodge

universe u v

/-! ## Section 1: Bicomplex Morphisms, Column-Wise Quasi-Isomorphisms, and `shiftRow` -/

section BicomplexTools

variable {K : Type u} [CommRing K]

private theorem ofNat_succ_sub_one (m : ℕ) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ)
  omega

private theorem tot_dEq_ofNat_succ (B : KBicomplex.{u, v} K) (m : ℕ)
    (y : B.tot.obj (Int.ofNat (m + 1) - 1)) :
    B.tot.dEq (sub_add_cancel (Int.ofNat (m + 1)) 1) y =
      B.totD m (B.tot.objEq (ofNat_succ_sub_one m) y) := by
  have h2 := KComplex.dEq_objEq_apply (C := B.tot) (ofNat_succ_sub_one m).symm
    (sub_add_cancel (Int.ofNat (m + 1)) 1) (B.tot.objEq (ofNat_succ_sub_one m) y)
  rw [KComplex.objEq_objEq_apply] at h2
  have h3 : B.tot.objEq ((ofNat_succ_sub_one m).trans (ofNat_succ_sub_one m).symm) y = y := rfl
  rw [h3] at h2
  exact h2

/-- A morphism of first-quadrant bicomplexes commuting with both differentials. -/
structure KBicomplexHom (B₁ B₂ : KBicomplex.{u, v} K) where
  map : ∀ p q : ℕ, B₁.obj p q →ₗ[K] B₂.obj p q
  commH : ∀ p q (x : B₁.obj p q), map (p + 1) q (B₁.dH p q x) = B₂.dH p q (map p q x)
  commV : ∀ p q (x : B₁.obj p q), map p (q + 1) (B₁.dV p q x) = B₂.dV p q (map p q x)

namespace KBicomplexHom

/-- The `p`-th vertical column complex of a bicomplex. -/
def colComplex (B : KBicomplex.{u, v} K) (p : ℕ) : KComplex.{u, v} K :=
  KComplex.ofNat (fun q ↦ B.obj p q) (fun q ↦ B.dV p q) (fun q ↦ B.dV_dV p q)

/-- The chain map induced on the `p`-th column. -/
def colMap {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) (p : ℕ) :
    KChainMap (colComplex B₁ p) (colComplex B₂ p) where
  f n := match n with
    | Int.ofNat q => f.map p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦ (f.commV p q x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The total chain map induced by a morphism of bicomplexes. -/
def totMap {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KChainMap B₁.tot B₂.tot where
  f n := match n with
    | Int.ofNat m =>
      { toFun := fun x p q h ↦ f.map p q (x p q h)
        map_add' := fun x y ↦ by funext p q h; exact map_add _ _ _
        map_smul' := fun k x ↦ by funext p q h; exact map_smul _ _ _ }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun x ↦ by
      funext p q h
      have hpq : p + q = m + 1 := h.down
      change B₂.totD m (fun p' q' h' ↦ f.map p' q' (x p' q' h')) p q h =
        f.map p q (B₁.totD m x p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          change 0 + (-1 : ℤ) ^ 0 • B₂.dV 0 q (f.map 0 q (x 0 q ⟨by omega⟩)) =
            f.map 0 (q + 1) (0 + (-1 : ℤ) ^ 0 • B₁.dV 0 q (x 0 q ⟨by omega⟩))
          simp only [pow_zero, one_zsmul, zero_add, f.commV]
      | succ p =>
        cases q with
        | zero =>
          change B₂.dH p 0 (f.map p 0 (x p 0 ⟨by omega⟩)) + 0 =
            f.map (p + 1) 0 (B₁.dH p 0 (x p 0 ⟨by omega⟩) + 0)
          simp only [add_zero, f.commH]
        | succ q =>
          change B₂.dH p (q + 1) (f.map p (q + 1) (x p (q + 1) ⟨by omega⟩)) +
              (-1 : ℤ) ^ (p + 1) • B₂.dV (p + 1) q (f.map (p + 1) q (x (p + 1) q ⟨by omega⟩)) =
            f.map (p + 1) (q + 1)
              (B₁.dH p (q + 1) (x p (q + 1) ⟨by omega⟩) +
                (-1 : ℤ) ^ (p + 1) • B₁.dV (p + 1) q (x (p + 1) q ⟨by omega⟩))
          rw [map_add, map_zsmul, f.commH, f.commV]
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      funext p q h
      change (0 : B₂.obj p q) = f.map p q 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The mapping-fiber bicomplex of a morphism of bicomplexes, whose total complex is degreewise
bijective with `KComplex.fib f.totMap`. -/
def fibBicomplex {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KBicomplex.{u, v} K where
  obj p q := match q with
    | 0 => B₁.obj p 0
    | q + 1 => B₁.obj p (q + 1) × B₂.obj p q
  addCommGroup p q := match q with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  module p q := match q with
    | 0 => inferInstance
    | _ + 1 => inferInstance
  dH p q := match q with
    | 0 => B₁.dH p 0
    | q + 1 =>
      { toFun := fun xy ↦ (B₁.dH p (q + 1) xy.1, -(B₂.dH p q xy.2))
        map_add' := fun a b ↦ by apply Prod.ext <;> simp [add_comm]
        map_smul' := fun k a ↦ by apply Prod.ext <;> simp }
  dV p q := match q with
    | 0 =>
      { toFun := fun x ↦ (B₁.dV p 0 x, (-1 : ℤ) ^ p • f.map p 0 x)
        map_add' := fun a b ↦ by apply Prod.ext <;> simp [smul_add]
        map_smul' := fun k a ↦ by
          apply Prod.ext
          · exact map_smul _ _ _
          · exact (congrArg (((-1 : ℤ) ^ p) • ·) (map_smul (f.map p 0) k a)).trans
              (smul_comm _ _ _) }
    | q + 1 =>
      { toFun := fun xy ↦ (B₁.dV p (q + 1) xy.1, (-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2)
        map_add' := fun a b ↦ by
          apply Prod.ext
          · exact map_add _ _ _
          · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
        map_smul' := fun k a ↦ by
          apply Prod.ext
          · exact map_smul _ _ _
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]
            rw [smul_comm ((-1 : ℤ) ^ p) k] }
  dH_dH p q := match q with
    | 0 => B₁.dH_dH p 0
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.dH_dH_apply p (q + 1) xy.1
      · change -(B₂.dH (p + 1) q (-(B₂.dH p q xy.2))) = 0
        rw [map_neg, neg_neg, B₂.dH_dH_apply]
  dV_dV p q := match q with
    | 0 => LinearMap.ext fun x ↦ by
      apply Prod.ext
      · exact B₁.dV_dV_apply p 0 x
      · change (-1 : ℤ) ^ p • f.map p 1 (B₁.dV p 0 x) - B₂.dV p 0 ((-1 : ℤ) ^ p • f.map p 0 x) = 0
        rw [f.commV, map_zsmul, sub_self]
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.dV_dV_apply p (q + 1) xy.1
      · change (-1 : ℤ) ^ p • f.map p (q + 2) (B₁.dV p (q + 1) xy.1) -
            B₂.dV p (q + 1) ((-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2) = 0
        rw [f.commV, map_sub, map_zsmul, B₂.dV_dV_apply, sub_zero, sub_self]
  comm p q := match q with
    | 0 => LinearMap.ext fun x ↦ by
      apply Prod.ext
      · exact B₁.comm_apply p 0 x
      · change (-1 : ℤ) ^ (p + 1) • f.map (p + 1) 0 (B₁.dH p 0 x) =
          -(B₂.dH p 0 ((-1 : ℤ) ^ p • f.map p 0 x))
        rw [f.commH, map_zsmul, pow_succ, mul_neg_one, neg_smul]
    | q + 1 => LinearMap.ext fun xy ↦ by
      apply Prod.ext
      · exact B₁.comm_apply p (q + 1) xy.1
      · change (-1 : ℤ) ^ (p + 1) • f.map (p + 1) (q + 1) (B₁.dH p (q + 1) xy.1) -
            B₂.dV (p + 1) q (-(B₂.dH p q xy.2)) =
          -(B₂.dH p (q + 1) ((-1 : ℤ) ^ p • f.map p (q + 1) xy.1 - B₂.dV p q xy.2))
        rw [f.commH, map_neg, sub_neg_eq_add, map_sub, map_zsmul, B₂.comm_apply,
          pow_succ, mul_neg_one, neg_smul, neg_sub]
        abel

/-- Degreewise linear map from `(fibBicomplex f).tot` to `KComplex.fib f.totMap`. -/
def fibBicomplexToFibFun {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    ∀ n : ℤ, (fibBicomplex f).tot.obj n →ₗ[K] (KComplex.fib f.totMap).obj n
  | Int.ofNat 0 =>
    { toFun := fun z ↦ (fun p q h ↦
        match q, h with
        | 0, h => z p 0 h
        | _ + 1, h => absurd h.down (by omega),
        (B₂.tot.objEq (show (Int.negSucc 0) = Int.ofNat 0 - 1 from rfl)) PUnit.unit)
      map_add' := fun a b ↦ by
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · exact @Subsingleton.elim PUnit inferInstance _ _
      map_smul' := fun k a ↦ by
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · exact @Subsingleton.elim PUnit inferInstance _ _ }
  | Int.ofNat (m + 1) =>
    { toFun := fun z ↦
        (fun p q h ↦ match q, h with
          | 0, h => z p 0 h
          | q + 1, h => (z p (q + 1) h).1,
         (B₂.tot.objEq (ofNat_succ_sub_one m).symm)
           (fun p q h ↦ (z p (q + 1) ⟨by have := h.down; omega⟩).2))
      map_add' := fun a b ↦ by
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · exact map_add (B₂.tot.objEq (ofNat_succ_sub_one m).symm) _ _
      map_smul' := fun k a ↦ by
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · exact map_smul (B₂.tot.objEq (ofNat_succ_sub_one m).symm) _ _ }
  | Int.negSucc _ => 0

/-- Degreewise bijection from `(fibBicomplex f).tot` to `KComplex.fib f.totMap`. -/
def fibBicomplexToFib {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    KChainMap (fibBicomplex f).tot (KComplex.fib f.totMap) where
  f := fibBicomplexToFibFun f
  comm n := match n with
    | Int.ofNat 0 => LinearMap.ext fun z ↦ by
      apply Prod.ext
      · funext p q h
        have hpq : p + q = 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q =>
            have hq : q = 0 := by omega
            subst q
            change (0 : B₁.obj 0 1) + (-1 : ℤ) ^ 0 • B₁.dV 0 0 (z 0 0 ⟨rfl⟩) =
              ((0 : B₁.obj 0 1 × B₂.obj 0 0) +
                (-1 : ℤ) ^ 0 • (B₁.dV 0 0 (z 0 0 ⟨rfl⟩), (-1 : ℤ) ^ 0 • f.map 0 0 (z 0 0 ⟨rfl⟩))).1
            simp
        | succ p =>
          cases q with
          | zero =>
            have hp : p = 0 := by omega
            subst p
            rfl
          | succ q => omega
      · apply (B₂.tot.objEq (ofNat_succ_sub_one 0)).injective
        change B₂.tot.objEq (ofNat_succ_sub_one 0)
            (B₂.tot.objEq (sub_add_cancel (0 : ℤ) 1).symm
              (f.totMap.f 0 ((fibBicomplexToFibFun f 0 z).1) -
                B₂.tot.dEq (sub_add_cancel (0 : ℤ) 1) ((fibBicomplexToFibFun f 0 z).2))) =
          B₂.tot.objEq (ofNat_succ_sub_one 0)
            (B₂.tot.objEq (ofNat_succ_sub_one 0).symm
              (fun p q h ↦ ((fibBicomplex f).totD 0 z p (q + 1) ⟨by have := h.down; omega⟩).2))
        erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply]
        have h0 : B₂.tot.dEq (sub_add_cancel (0 : ℤ) 1) ((fibBicomplexToFibFun f 0 z).2) = 0 := rfl
        rw [h0, sub_zero]
        funext p q h
        have hp : p = 0 := by have := h.down; omega
        have hq : q = 0 := by have := h.down; omega
        subst p; subst q
        change f.map 0 0 (z 0 0 ⟨rfl⟩) =
          ((0 : B₁.obj 0 1 × B₂.obj 0 0) +
            (-1 : ℤ) ^ 0 • (B₁.dV 0 0 (z 0 0 ⟨rfl⟩), (-1 : ℤ) ^ 0 • f.map 0 0 (z 0 0 ⟨rfl⟩))).2
        simp
    | Int.ofNat (m + 1) => LinearMap.ext fun z ↦ by
      apply Prod.ext
      · funext p q h
        have hpq : p + q = m + 2 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q => cases q <;> rfl
        | succ p =>
          cases q with
          | zero => rfl
          | succ q => cases q <;> rfl
      · apply (B₂.tot.objEq (ofNat_succ_sub_one (m + 1))).injective
        change B₂.tot.objEq (ofNat_succ_sub_one (m + 1))
            (B₂.tot.objEq (by change ((m + 1 : ℕ) : ℤ) = ((m + 1 + 1 : ℕ) : ℤ) - 1; omega)
              (f.totMap.f (Int.ofNat (m + 1)) ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).1) -
                B₂.tot.dEq (sub_add_cancel (Int.ofNat (m + 1)) 1)
                  ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).2))) =
          B₂.tot.objEq (ofNat_succ_sub_one (m + 1))
            (B₂.tot.objEq (ofNat_succ_sub_one (m + 1)).symm
              (fun p q h ↦ ((fibBicomplex f).totD (m + 1) z p (q + 1) ⟨by have := h.down; omega⟩).2))
        erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply, tot_dEq_ofNat_succ]
        change (show B₂.totObj (m + 1) from
            f.totMap.f (Int.ofNat (m + 1)) ((fibBicomplexToFibFun f (Int.ofNat (m + 1)) z).1)) -
            B₂.totD m (B₂.tot.objEq (ofNat_succ_sub_one m)
              (B₂.tot.objEq (ofNat_succ_sub_one m).symm
                (fun p q h ↦ (z p (q + 1) ⟨by have := h.down; omega⟩).2))) = _
        erw [KComplex.objEq_objEq_apply]
        funext p q h
        have hpq : p + q = m + 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q =>
            change f.map 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1 -
                (0 + (-1 : ℤ) ^ 0 • B₂.dV 0 q (z 0 (q + 1) ⟨by omega⟩).2) =
              ((0 : B₁.obj 0 (q + 2) × B₂.obj 0 (q + 1)) +
                (-1 : ℤ) ^ 0 • (B₁.dV 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1,
                  (-1 : ℤ) ^ 0 • f.map 0 (q + 1) (z 0 (q + 1) ⟨by omega⟩).1 -
                    B₂.dV 0 q (z 0 (q + 1) ⟨by omega⟩).2)).2
            simp
        | succ p =>
          cases q with
          | zero =>
            change f.map (p + 1) 0 (z (p + 1) 0 ⟨by omega⟩) -
                (B₂.dH p 0 (z p 1 ⟨by omega⟩).2 + 0) =
              (-(B₂.dH p 0 (z p 1 ⟨by omega⟩).2) +
                (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ (p + 1) •
                  f.map (p + 1) 0 (z (p + 1) 0 ⟨by omega⟩)))
            rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
            simp only [add_zero]
            abel
          | succ q =>
            change f.map (p + 1) (q + 1) (z (p + 1) (q + 1) ⟨by omega⟩).1 -
                (B₂.dH p (q + 1) (z p (q + 2) ⟨by omega⟩).2 +
                  (-1 : ℤ) ^ (p + 1) • B₂.dV (p + 1) q (z (p + 1) (q + 1) ⟨by omega⟩).2) =
              (-(B₂.dH p (q + 1) (z p (q + 2) ⟨by omega⟩).2) +
                (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ (p + 1) •
                  f.map (p + 1) (q + 1) (z (p + 1) (q + 1) ⟨by omega⟩).1 -
                    B₂.dV (p + 1) q (z (p + 1) (q + 1) ⟨by omega⟩).2))
            rw [smul_sub, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
            abel
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change (KComplex.fib f.totMap).d (Int.negSucc 0) 0 = _
      rw [map_zero]
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ by
      change (KComplex.fib f.totMap).d _ 0 = 0
      exact map_zero _

theorem fibBicomplexToFib_bijective {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂)
    (n : ℤ) : Function.Bijective ((fibBicomplexToFib f).f n) := by
  cases n with
  | negSucc _ =>
    exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
  | ofNat m =>
    cases m with
    | zero =>
      constructor
      · intro z₁ z₂ h
        funext p q hpq
        have hq : q = 0 := by have := hpq.down; omega
        subst q
        exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) 0) hpq
      · intro ⟨x, y⟩
        refine ⟨fun p q h ↦ match q, h with
          | 0, h => x p 0 h
          | _ + 1, h => absurd h.down (by omega), ?_⟩
        apply Prod.ext
        · funext p q h
          cases q with
          | zero => rfl
          | succ q => exact absurd h.down (by omega)
        · apply (B₂.tot.objEq (show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl)).injective
          rfl
    | succ m =>
      constructor
      · intro z₁ z₂ h
        funext p q hpq
        cases q with
        | zero => exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) 0) hpq
        | succ q =>
          apply Prod.ext
          · exact congrFun (congrFun (congrFun (congrArg Prod.fst h) p) (q + 1)) hpq
          · have h2 := congrArg (B₂.tot.objEq (ofNat_succ_sub_one m)) (congrArg Prod.snd h)
            change B₂.tot.objEq (ofNat_succ_sub_one m)
                (B₂.tot.objEq (ofNat_succ_sub_one m).symm _) =
              B₂.tot.objEq (ofNat_succ_sub_one m)
                (B₂.tot.objEq (ofNat_succ_sub_one m).symm _) at h2
            erw [KComplex.objEq_objEq_apply, KComplex.objEq_objEq_apply] at h2
            exact congrFun (congrFun (congrFun h2 p) q) ⟨by have := hpq.down; omega⟩
      · intro ⟨x, y⟩
        let y' : B₂.totObj m := B₂.tot.objEq (ofNat_succ_sub_one m) y
        refine ⟨fun p q h ↦ match q, h with
          | 0, h => x p 0 h
          | q + 1, h => (x p (q + 1) h, y' p q ⟨by have := h.down; omega⟩), ?_⟩
        apply Prod.ext
        · funext p q h; cases q <;> rfl
        · change B₂.tot.objEq (ofNat_succ_sub_one m).symm (B₂.tot.objEq (ofNat_succ_sub_one m) y) = y
          rw [KComplex.objEq_objEq_apply]; rfl

theorem fibBicomplexToFib_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) :
    (fibBicomplexToFib f).IsQuasiIso :=
  KChainMap.isQuasiIso_of_bijective (fibBicomplexToFib f) (fibBicomplexToFib_bijective f)

/-- A bicomplex morphism inducing a quasi-isomorphism on every column induces a
quasi-isomorphism on total complexes. -/
theorem totMap_isQuasiIso_of_col {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂)
    (hcol : ∀ p : ℕ, (f.colMap p).IsQuasiIso) : f.totMap.IsQuasiIso := by
  have hcol_acyclic (p : ℕ) :
      (∀ y : (fibBicomplex f).obj p 0, (fibBicomplex f).dV p 0 y = 0 → y = 0) ∧
      (∀ q (y : (fibBicomplex f).obj p (q + 1)), (fibBicomplex f).dV p (q + 1) y = 0 →
        ∃ z : (fibBicomplex f).obj p q, (fibBicomplex f).dV p q z = y) := by
    have hq := hcol p
    constructor
    · intro x hx
      have hx1 : B₁.dV p 0 x = 0 := congrArg Prod.fst hx
      have hx2 : (-1 : ℤ) ^ p • f.map p 0 x = 0 := congrArg Prod.snd hx
      have hfx : f.map p 0 x = 0 := by
        have := congrArg ((-1 : ℤ) ^ p • ·) hx2
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul, smul_zero] at this
        exact this
      have hmk : (f.colMap p).mapH 0 ((colComplex B₁ p).mkH 0 x hx1) = 0 := by
        erw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        change f.map p 0 x ∈ (colComplex B₂ p).boundaries 0
        erw [hfx]
        exact Submodule.zero_mem _
      have hzero : (colComplex B₁ p).mkH 0 x hx1 = 0 :=
        (hq 0).1 (hmk.trans (map_zero _).symm)
      obtain ⟨w, hw⟩ := ((colComplex B₁ p).mkH_eq_zero_iff 0 x hx1).mp hzero
      have hw0 : (colComplex B₁ p).dEq (sub_add_cancel (0 : ℤ) 1) w = 0 := by
        have : w = PUnit.unit := rfl
        subst this; rfl
      exact hw.symm.trans hw0
    · intro q ⟨x, y⟩ hxy
      have hx1 : B₁.dV p (q + 1) x = 0 := congrArg Prod.fst hxy
      have hy1 : (-1 : ℤ) ^ p • f.map p (q + 1) x - B₂.dV p q y = 0 := congrArg Prod.snd hxy
      have hfx : f.map p (q + 1) x = B₂.dV p q ((-1 : ℤ) ^ p • y) := by
        erw [map_zsmul]
        have := congrArg ((-1 : ℤ) ^ p • ·) (sub_eq_zero.mp hy1)
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul] at this
        exact this
      have hmk : (f.colMap p).mapH (Int.ofNat (q + 1))
          ((colComplex B₁ p).mkH (Int.ofNat (q + 1)) x hx1) = 0 := by
        erw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff]
        exact ((colComplex B₂ p).mem_boundaries_succ_iff (Int.ofNat q) _).mpr
          ⟨(-1 : ℤ) ^ p • y, hfx.symm⟩
      have hzero : (colComplex B₁ p).mkH (Int.ofNat (q + 1)) x hx1 = 0 :=
        (hq (Int.ofNat (q + 1))).1 (hmk.trans (map_zero _).symm)
      obtain ⟨x₀, hx₀⟩ := ((colComplex B₁ p).mem_boundaries_succ_iff (Int.ofNat q) x).mp
        (((colComplex B₁ p).mkH_eq_zero_iff (Int.ofNat (q + 1)) x hx1).mp hzero)
      let y' : B₂.obj p q := y - (-1 : ℤ) ^ p • f.map p q x₀
      have hy' : B₂.dV p q y' = 0 := by
        dsimp only [y']
        erw [map_sub, map_zsmul, ← f.commV, hx₀, ← sub_eq_zero.mp hy1, sub_self]
      obtain ⟨c, hc⟩ := (hq (Int.ofNat q)).2 ((colComplex B₂ p).mkH (Int.ofNat q) y' hy')
      induction c using Submodule.Quotient.induction_on with
      | H c =>
        have hc' : f.map p q c.1 - y' ∈ (colComplex B₂ p).boundaries (Int.ofNat q) := by
          have := ((colComplex B₂ p).mkH_eq_mkH_iff (Int.ofNat q) (f.map p q c.1) y'
            (by erw [← f.commV]; exact (congrArg (f.map p (q + 1)) c.2).trans (map_zero _))
            hy').mp hc
          exact this
        cases q with
        | zero =>
          obtain ⟨w, hw⟩ := hc'
          have hw0 : (colComplex B₂ p).dEq (sub_add_cancel (0 : ℤ) 1) w = 0 := by
            have : w = PUnit.unit := rfl
            subst this; rfl
          have heq : f.map p 0 c.1 = y' := sub_eq_zero.mp (hw.symm.trans hw0)
          refine ⟨x₀ + (-1 : ℤ) ^ p • c.1, ?_⟩
          apply Prod.ext
          · change B₁.dV p 0 (x₀ + (-1 : ℤ) ^ p • c.1) = x
            erw [map_add, map_zsmul, hx₀, c.2]
            change x + (-1 : ℤ) ^ p • (0 : B₁.obj p 1) = x
            simp only [smul_zero, add_zero]
          · change (-1 : ℤ) ^ p • f.map p 0 (x₀ + (-1 : ℤ) ^ p • c.1) = y
            erw [map_add, map_zsmul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_zsmul, heq]
            dsimp only [y']; abel
        | succ q =>
          obtain ⟨w, hw⟩ := ((colComplex B₂ p).mem_boundaries_succ_iff (Int.ofNat q) _).mp hc'
          refine ⟨(x₀ + (-1 : ℤ) ^ p • c.1, w), ?_⟩
          apply Prod.ext
          · change B₁.dV p (q + 1) (x₀ + (-1 : ℤ) ^ p • c.1) = x
            erw [map_add, map_zsmul, hx₀, c.2]
            change x + (-1 : ℤ) ^ p • (0 : B₁.obj p (q + 2)) = x
            simp only [smul_zero, add_zero]
          · change (-1 : ℤ) ^ p • f.map p (q + 1) (x₀ + (-1 : ℤ) ^ p • c.1) -
                B₂.dV p q w = y
            erw [map_add, map_zsmul, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_zsmul]
            have hwy : B₂.dV p q w = f.map p (q + 1) c.1 - y' := hw
            erw [hwy]
            dsimp only [y']; abel
  let A : ℕ → Type v := fun _ ↦ PUnit
  have haug : ((fibBicomplex f).augToTot A (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 0)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero])
      (fun _ ↦ LinearMap.ext fun _ ↦ map_zero _)).IsQuasiIso :=
    (fibBicomplex f).augToTot_isQuasiIso A (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ 0)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero])
      (fun _ ↦ LinearMap.ext fun _ ↦ map_zero _)
      (fun _ _ _ _ ↦ rfl)
      (fun p y hy ↦ ⟨PUnit.unit, ((hcol_acyclic p).1 y hy).symm⟩)
      (fun p q y hy ↦ (hcol_acyclic p).2 q y hy)
  have hfib_sub (n : ℤ) : Subsingleton ((KComplex.fib f.totMap).H n) := by
    have h0 : Subsingleton ((KComplex.ofNat (K := K) A (fun _ ↦ 0) (fun _ ↦ rfl)).H n) := by
      cases n with
      | ofNat m =>
        refine ⟨fun x y ↦ ?_⟩
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction y using Submodule.Quotient.induction_on with | H y =>
        congr 1
        exact Subtype.ext (@Subsingleton.elim PUnit inferInstance x.1 y.1)
      | negSucc k =>
        refine ⟨fun x y ↦ ?_⟩
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction y using Submodule.Quotient.induction_on with | H y =>
        congr 1
        exact Subtype.ext (@Subsingleton.elim PUnit inferInstance x.1 y.1)
    have h1 : Subsingleton ((fibBicomplex f).tot.H n) := ((haug n).2).subsingleton
    exact ((fibBicomplexToFib_isQuasiIso f n).2).subsingleton
  intro n
  constructor
  · intro x y hxy
    have hsub : f.totMap.mapH n (x - y) = 0 := by erw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (KComplex.fib_exact_at_A f.totMap n (x - y)).mp hsub
    have hz0 : z = 0 := (hfib_sub n).elim z 0
    erw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · have hs (m : ℤ) : Function.Surjective (f.totMap.mapH (m - 1)) := by
      intro y
      exact (KComplex.fib_exact_at_B f.totMap m y).mp ((hfib_sub m).elim _ _)
    exact Eq.mp (congrArg (fun j : ℤ ↦ Function.Surjective (f.totMap.mapH j))
      (show n + 1 - 1 = n by omega)) (hs (n + 1))

end KBicomplexHom

/-- Brutal horizontal truncation `F^k` of a bicomplex, reindexed so horizontal degree `p`
corresponds to original horizontal degree `k + p`. -/
def shiftRow (B : KBicomplex.{u, v} K) (k : ℕ) : KBicomplex.{u, v} K where
  obj p q := B.obj (k + p) q
  addCommGroup p q := B.addCommGroup (k + p) q
  module p q := B.module (k + p) q
  dH p q := B.dH (k + p) q
  dV p q := (-1 : ℤ) ^ k • B.dV (k + p) q
  dH_dH p q := B.dH_dH (k + p) q
  dV_dV p q := by
    ext x
    change (-1 : ℤ) ^ k • B.dV (k + p) (q + 1) ((-1 : ℤ) ^ k • B.dV (k + p) q x) = 0
    rw [map_zsmul, B.dV_dV_apply, smul_zero, smul_zero]
  comm p q := by
    ext x
    change (-1 : ℤ) ^ k • B.dV (k + p + 1) q (B.dH (k + p) q x) =
      B.dH (k + p) (q + 1) ((-1 : ℤ) ^ k • B.dV (k + p) q x)
    rw [map_zsmul, B.comm_apply]

/-- Restriction of a bicomplex morphism to the brutal truncation `shiftRow k`. -/
def KBicomplexHom.shiftRow {B₁ B₂ : KBicomplex.{u, v} K} (f : KBicomplexHom B₁ B₂) (k : ℕ) :
    KBicomplexHom (QcrGysinBTHodge.shiftRow B₁ k) (QcrGysinBTHodge.shiftRow B₂ k) where
  map p q := f.map (k + p) q
  commH p q x := f.commH (k + p) q x
  commV p q x := by
    change f.map (k + p) (q + 1) ((-1 : ℤ) ^ k • B₁.dV (k + p) q x) =
      (-1 : ℤ) ^ k • B₂.dV (k + p) q (f.map (k + p) q x)
    erw [map_zsmul, f.commV]

/-- If every column `p ≥ k` of `f` is a quasi-isomorphism, then `(f.shiftRow k).totMap` is a
quasi-isomorphism. -/
theorem KBicomplexHom.shiftRow_totMap_isQuasiIso {B₁ B₂ : KBicomplex.{u, v} K}
    (f : KBicomplexHom B₁ B₂) (k : ℕ) (hcol : ∀ p : ℕ, (f.colMap (k + p)).IsQuasiIso) :
    (f.shiftRow k).totMap.IsQuasiIso := by
  apply KBicomplexHom.totMap_isQuasiIso_of_col
  intro p
  let e (B : KBicomplex.{u, v} K) :
      KChainMap (KBicomplexHom.colComplex (QcrGysinBTHodge.shiftRow B k) p)
        (KBicomplexHom.colComplex B (k + p)) :=
    { f := fun n ↦ match n with
        | Int.ofNat q => ((-1 : ℤ) ^ (k * q)) • LinearMap.id
        | Int.negSucc _ => 0
      comm := fun n ↦ match n with
        | Int.ofNat q => LinearMap.ext fun x ↦ by
          change B.dV (k + p) q (((-1 : ℤ) ^ (k * q)) • x) =
            ((-1 : ℤ) ^ (k * (q + 1))) • ((-1 : ℤ) ^ k • B.dV (k + p) q x)
          erw [map_zsmul, smul_smul, ← pow_add, show k * (q + 1) + k = k * q + 2 * k by ring,
            pow_add, pow_mul (-1 : ℤ) 2 k, neg_one_sq, one_pow, mul_one]
        | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl }
  have he_qi (B : KBicomplex.{u, v} K) : (e B).IsQuasiIso := by
    apply KChainMap.isQuasiIso_of_bijective
    intro n
    cases n with
    | negSucc _ => exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
    | ofNat q =>
      have inv (x : B.obj (k + p) q) :
          ((-1 : ℤ) ^ (k * q)) • (((-1 : ℤ) ^ (k * q)) • x) = x := by
        erw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
      exact ⟨fun x y h ↦ by
        change ((-1 : ℤ) ^ (k * q)) • x = ((-1 : ℤ) ^ (k * q)) • y at h
        exact (inv x).symm.trans ((congrArg (((-1 : ℤ) ^ (k * q)) • ·) h).trans (inv y)),
        fun y ↦ ⟨((-1 : ℤ) ^ (k * q)) • y, inv y⟩⟩
  have hsq : (e B₂).comp ((f.shiftRow k).colMap p) = (f.colMap (k + p)).comp (e B₁) := by
    apply KChainMap.ext; intro n
    cases n with
    | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
    | ofNat q =>
      exact LinearMap.ext fun x ↦ by
        change ((-1 : ℤ) ^ (k * q)) • f.map (k + p) q x =
          f.map (k + p) q (((-1 : ℤ) ^ (k * q)) • x)
        erw [map_zsmul]
  exact KChainMap.isQuasiIso_of_comp_left (g := e B₂)
    (hsq ▸ (hcol p).comp (he_qi B₁)) (he_qi B₂)

/-- Shift a `KComplex` down by `k : ℕ`, so degree `n` of `shiftComplex C k` is degree `n + k` of `C`. -/
def shiftComplex (C : KComplex.{u, v} K) (k : ℕ) : KComplex.{u, v} K where
  obj n := C.obj (n + k)
  addCommGroup n := C.addCommGroup (n + k)
  module n := C.module (n + k)
  d n := (C.objEq (by omega : (n + k) + 1 = (n + 1) + k)).toLinearMap.comp (C.d (n + k))
  d_comp_d n := by
    ext x
    change C.objEq _ (C.d ((n + 1) + k) (C.objEq _ (C.d (n + k) x))) = 0
    rw [C.objEq_d, C.dEq_objEq_apply, C.d_d, map_zero]

/-- Transport the horizontal index of a bicomplex component. -/
def rowObjEq (B : KBicomplex.{u, v} K) {p p' : ℕ} (h : p = p') (q : ℕ) :
    B.obj p q ≃ₗ[K] B.obj p' q := h ▸ LinearEquiv.refl K _

/-- Extend a truncated total cochain by zero in horizontal degrees below `k`. -/
def shiftRowInclFun (B : KBicomplex.{u, v} K) (k m : ℕ) :
    (shiftRow B k).totObj m →ₗ[K] B.totObj (m + k) where
  toFun x p q h := if hp : k ≤ p then
    rowObjEq B (Nat.add_sub_of_le hp) q (x (p - k) q ⟨by have := h.down; omega⟩)
    else 0
  map_add' x y := by
    funext p q h
    simp only [Pi.add_apply]
    split_ifs with hp
    · exact map_add (rowObjEq B (Nat.add_sub_of_le hp) q) _ _
    · exact (zero_add _).symm
  map_smul' a x := by
    funext p q h
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hp
    · exact map_smul (rowObjEq B (Nat.add_sub_of_le hp) q) _ _
    · exact (smul_zero _).symm

theorem shiftRowInclFun_add (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (k + p + q = m + k)) :
    shiftRowInclFun B k m x (k + p) q h = x p q ⟨by have := h.down; omega⟩ := by
  have aux (r : ℕ) (hr : r = p) (he : k + r = k + p) (hq : PLift (r + q = m)) :
      rowObjEq B he q (x r q hq) = x p q ⟨by have := h.down; omega⟩ := by
    subst r
    rfl
  exact (dite_eq_left (Nat.le_add_right k p)).trans (aux _ (by omega) _ _)

theorem shiftRowInclFun_of_lt (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (p + q = m + k))
    (hp : ¬ k ≤ p) : shiftRowInclFun B k m x p q h = 0 := dite_eq_right hp

theorem shiftRowInclFun_comm (B : KBicomplex.{u, v} K) (k m : ℕ)
    (x : (shiftRow B k).totObj m) (p q : ℕ) (h : PLift (p + q = m + 1 + k)) :
    B.totD (m + k) (shiftRowInclFun B k m x) p q ⟨by have := h.down; omega⟩ =
      shiftRowInclFun B k (m + 1) ((shiftRow B k).totD m x) p q h := by
  have hpq := h.down
  by_cases hp : k ≤ p
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    erw [shiftRowInclFun_add]
    cases r with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hl : B.totD (m + k) (shiftRowInclFun B k m x) k (q + 1)
            ⟨by omega⟩ = (-1 : ℤ) ^ k • B.dV k q (x 0 q ⟨by omega⟩) := by
          cases k with
          | zero =>
            rw [B.totD_zero_succ, shiftRowInclFun_add B 0 m x 0 q]
            simp only [pow_zero, one_zsmul]
          | succ k =>
            rw [B.totD_succ_succ,
              shiftRowInclFun_of_lt B (k + 1) m x k (q + 1) _ (by omega),
              shiftRowInclFun_add B (k + 1) m x 0 q, map_zero, zero_add]
        erw [KBicomplex.totD_zero_succ]
        exact hl
    | succ r =>
      cases q with
      | zero =>
        erw [B.totD_succ_zero, shiftRowInclFun_add, KBicomplex.totD_succ_zero]
        rfl
      | succ q =>
        erw [B.totD_succ_succ, shiftRowInclFun_add B k m x r (q + 1),
          shiftRowInclFun_add B k m x (r + 1) q,
          KBicomplex.totD_succ_succ]
        simp only [shiftRow]
        erw [smul_smul, ← pow_add, Nat.add_comm (r + 1) k]
        rfl
  · rw [shiftRowInclFun_of_lt B k (m + 1) _ p q h hp]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        rw [B.totD_zero_succ, shiftRowInclFun_of_lt B k m x 0 q _ hp, map_zero]
    | succ p =>
      have hp' : ¬ k ≤ p := by omega
      cases q with
      | zero =>
        rw [B.totD_succ_zero, shiftRowInclFun_of_lt B k m x p 0 _ hp', map_zero]
      | succ q =>
        rw [B.totD_succ_succ, shiftRowInclFun_of_lt B k m x p (q + 1) _ hp',
          shiftRowInclFun_of_lt B k m x (p + 1) q _ hp, map_zero, map_zero,
          smul_zero, add_zero]

private theorem tot_objEq_ofNat (B : KBicomplex.{u, v} K) {a b : ℕ} (h : a = b)
    (x : B.totObj a) :
    (show B.totObj b from B.tot.objEq (congrArg Int.ofNat h) x) =
      fun p q hpq ↦ x p q ⟨hpq.down.trans h.symm⟩ := by
  subst b
  rfl

/-- Degree-shifting inclusion `(shiftRow B k).tot → shiftComplex B.tot k`. -/
def shiftRowIncl (B : KBicomplex.{u, v} K) (k : ℕ) :
    KChainMap (shiftRow B k).tot (shiftComplex B.tot k) where
  f n := match n with
    | Int.ofNat m => shiftRowInclFun B k m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun x ↦ by
      change (show B.totObj ((m + 1) + k) from
        B.tot.objEq (congrArg Int.ofNat (by omega : (m + k) + 1 = (m + 1) + k))
          (B.totD (m + k) (shiftRowInclFun B k m x))) =
        shiftRowInclFun B k (m + 1) ((shiftRow B k).totD m x)
      erw [tot_objEq_ofNat B (by omega : (m + k) + 1 = (m + 1) + k)]
      funext p q h
      exact shiftRowInclFun_comm B k m x p q h
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change (shiftComplex B.tot k).d (Int.negSucc 0) 0 = _
      rw [map_zero]
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ by
      change (shiftComplex B.tot k).d _ 0 = 0
      exact map_zero _

end BicomplexTools

section CorrespondenceEvaluation

open QcrSymbols QcrGysinBT
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] H_dR_cup kunnethPushforward

/-- Evaluation of the frozen correspondence map on a class. -/
theorem correspondenceTrace_apply
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (alpha : H_dR sX hX 4) :
    correspondenceTrace gammaSupp alpha =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8 QcrHypersurfaceBridge.traceX
        (H_dR_cup sAmbientXL hAmbient 6 4
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupp)
          (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)) := by
  unfold correspondenceTrace
  simp only [LinearMap.comp_apply]

end CorrespondenceEvaluation

end QcrGysinBTHodge
