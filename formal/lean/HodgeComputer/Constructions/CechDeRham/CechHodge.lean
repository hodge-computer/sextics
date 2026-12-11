import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Fixed-degree Čech cohomology and closed Čech cocycles

The coherent Čech complex reuses `Local`'s differential and zero padding. Refinements
act on cochains, cohomology, and cocycles closed for both differentials.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of R))

/-- The fixed-form-degree Čech complex of a finite affine cover. -/
abbrev cechFormComplex (V : FinAffineCover X) (r : ℕ) : KComplex.{u, u} R :=
  cechCohomComplex sX V.open_ r

/-- Coherent Čech cohomology in form degree `r` and Čech degree `q`. -/
abbrev H_cech (V : FinAffineCover X) (r q : ℕ) : Type u :=
  (cechFormComplex sX V r).H (Int.ofNat q)

/-- A Čech cocycle whose components are closed differential forms. -/
structure ClosedCech (V : FinAffineCover X) (r q : ℕ) where
  val : cechObj sX V.open_ r q
  cech_closed : cechDiff sX V.open_ r q val = 0
  deRham_closed : cechDeRhamDH sX V r q val = 0

/-- A degree-one Čech cocycle of closed `r`-forms. -/
abbrev ClosedCechOne (V : FinAffineCover X) (r : ℕ) := ClosedCech sX V r 1

namespace ClosedCech

variable {sX} {V : FinAffineCover X} {r q : ℕ}

@[ext]
lemma ext {a b : ClosedCech sX V r q} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Forget de Rham closedness and take the coherent Čech class. -/
def toH_cech (c : ClosedCech sX V r q) : H_cech sX V r q :=
  (cechFormComplex sX V r).mkH (Int.ofNat q) c.val c.cech_closed

end ClosedCech

/-- Forget de Rham closedness for a degree-one Čech cocycle. -/
abbrev ClosedCechOne.toH_cech {V : FinAffineCover X} {r : ℕ}
    (c : ClosedCechOne sX V r) : H_cech sX V r 1 := ClosedCech.toH_cech c

/-- A refinement `U → V` chooses an open of `U` containing each open of `V`. -/
structure Refinement (U V : FinAffineCover X) where
  index : Fin V.m → Fin U.m
  le_open : ∀ j, V.open_ j ≤ U.open_ (index j)

namespace Refinement

variable {sX} {U V W : FinAffineCover X}

/-- Identity refinement. -/
def id (U : FinAffineCover X) : Refinement U U := ⟨_root_.id, fun _ ↦ le_rfl⟩

/-- Composition of refinements. -/
def comp (σ : Refinement V W) (ρ : Refinement U V) : Refinement U W :=
  ⟨ρ.index ∘ σ.index, fun k ↦ (σ.le_open k).trans (ρ.le_open (σ.index k))⟩

/-- Containment of intersections under refinement. -/
lemma inter_le (ρ : Refinement U V) {q : ℕ} (α : Fin (q + 1) → Fin V.m) :
    V.inter α ≤ U.inter (ρ.index ∘ α) :=
  le_iInf fun k ↦ (opensInter_le V.open_ α k).trans (ρ.le_open (α k))

/-- Pullback of Čech cochains in a fixed bidegree. -/
def cochainMap (ρ : Refinement U V) (r q : ℕ) :
    cechObj sX U.open_ r q →ₗ[R] cechObj sX V.open_ r q where
  toFun c α := deRhamSecRes sX (ρ.inter_le α) r (c (ρ.index ∘ α))
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' k c := by funext α; exact map_smul _ k (c (ρ.index ∘ α))

lemma cochainMap_diff (ρ : Refinement U V) (r q : ℕ)
    (c : cechObj sX U.open_ r q) :
    cechDiff sX V.open_ r q (ρ.cochainMap r q c) =
      ρ.cochainMap r (q + 1) (cechDiff sX U.open_ r q c) := by
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX _ r (deRhamSecRes sX _ r (c _))) =
    deRhamSecRes sX _ r (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX _ r (c _))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

lemma cochainMap_deRham (ρ : Refinement U V) (r q : ℕ)
    (c : cechObj sX U.open_ r q) :
    cechDeRhamDH sX V r q (ρ.cochainMap r q c) =
      ρ.cochainMap (r + 1) q (cechDeRhamDH sX U r q c) := by
  funext α
  exact (deRhamMap_diff (secRes sX (ρ.inter_le α)) r (c (ρ.index ∘ α))).symm

/-- The induced map of fixed-form-degree Čech complexes. -/
def formComplexMap (ρ : Refinement U V) (r : ℕ) :
    KChainMap (cechFormComplex sX U r) (cechFormComplex sX V r) where
  f n := match n with
    | Int.ofNat q => ρ.cochainMap r q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (ρ.cochainMap_diff r q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change 0 = ρ.cochainMap r 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Pullback on coherent Čech cohomology. -/
def mapH (ρ : Refinement U V) (r q : ℕ) : H_cech sX U r q →ₗ[R] H_cech sX V r q :=
  (ρ.formComplexMap r).mapH (Int.ofNat q)

/-- Pullback of a cocycle closed for both differentials. -/
def mapClosed (ρ : Refinement U V) {r q : ℕ} (c : ClosedCech sX U r q) :
    ClosedCech sX V r q where
  val := ρ.cochainMap r q c.val
  cech_closed := by rw [ρ.cochainMap_diff, c.cech_closed, map_zero]
  deRham_closed := by rw [ρ.cochainMap_deRham, c.deRham_closed, map_zero]

@[simp]
lemma toH_cech_mapClosed (ρ : Refinement U V) {r q : ℕ} (c : ClosedCech sX U r q) :
    (ρ.mapClosed c).toH_cech = ρ.mapH r q c.toH_cech := rfl

lemma cochainMap_id (U : FinAffineCover X) (r q : ℕ) :
    (id U).cochainMap (sX := sX) r q = LinearMap.id := by
  apply LinearMap.ext
  intro c
  funext α
  exact LinearMap.congr_fun (deRhamSecRes_id sX (U.inter α) r) (c α)

lemma cochainMap_comp (σ : Refinement V W) (ρ : Refinement U V) (r q : ℕ) :
    (σ.comp ρ).cochainMap (sX := sX) r q =
      (σ.cochainMap r q).comp (ρ.cochainMap r q) := by
  apply LinearMap.ext
  intro c
  funext α
  exact (deRhamSecRes_comp_apply sX _ _ r _).symm

lemma formComplexMap_id (U : FinAffineCover X) (r : ℕ) :
    (id U).formComplexMap (sX := sX) r = KChainMap.id (cechFormComplex sX U r) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat q => exact cochainMap_id U r q
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

lemma formComplexMap_comp (σ : Refinement V W) (ρ : Refinement U V) (r : ℕ) :
    (σ.comp ρ).formComplexMap (sX := sX) r =
      (σ.formComplexMap r).comp (ρ.formComplexMap r) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat q => exact cochainMap_comp σ ρ r q
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

@[simp]
lemma mapH_id (U : FinAffineCover X) (r q : ℕ) :
    (id U).mapH (sX := sX) r q = LinearMap.id := by
  simp [mapH, formComplexMap_id]

lemma mapH_comp (σ : Refinement V W) (ρ : Refinement U V) (r q : ℕ) :
    (σ.comp ρ).mapH (sX := sX) r q = (σ.mapH r q).comp (ρ.mapH r q) := by
  rw [mapH, formComplexMap_comp, KChainMap.mapH_comp]
  rfl

@[simp]
lemma mapClosed_id (U : FinAffineCover X) {r q : ℕ} (c : ClosedCech sX U r q) :
    (id U).mapClosed c = c := by
  apply ClosedCech.ext
  exact LinearMap.congr_fun (cochainMap_id U r q) c.val

lemma mapClosed_comp (σ : Refinement V W) (ρ : Refinement U V) {r q : ℕ}
    (c : ClosedCech sX U r q) : (σ.comp ρ).mapClosed c = σ.mapClosed (ρ.mapClosed c) := by
  apply ClosedCech.ext
  exact LinearMap.congr_fun (cochainMap_comp σ ρ r q) c.val

end Refinement

/-- A coboundary shift and the same shift of the primitive cancel exactly. -/
lemma cech_coboundary_shift (V : FinAffineCover X) (r : ℕ)
    (γ γ' : cechObj sX V.open_ r 1) (ξ h : cechObj sX V.open_ r 0)
    (hγ : γ' = γ + cechDiff sX V.open_ r 0 h) :
    γ - cechDiff sX V.open_ r 0 ξ = γ' - cechDiff sX V.open_ r 0 (ξ + h) := by
  rw [hγ, map_add]
  abel

namespace KBicomplex

variable {K : Type u} [CommRing K] (B : KBicomplex.{u, u} K)

/-- The two-component total cochain `(γ, (-1)^r • φ)` in degree `r + 1`. -/
def twoStep (r : ℕ) (γ : B.obj r 1) (φ : B.obj (r + 1) 0) : B.totObj (r + 1)
  | p, 0, h => (by have := h.down; omega : r + 1 = p) ▸ ((-1 : ℤ) ^ r • φ)
  | p, 1, h => (by have := h.down; omega : r = p) ▸ γ
  | _, _ + 2, _ => 0

@[simp]
lemma twoStep_top (r : ℕ) (γ : B.obj r 1) (φ : B.obj (r + 1) 0) :
    B.twoStep r γ φ (r + 1) 0 ⟨by omega⟩ = (-1 : ℤ) ^ r • φ := rfl

@[simp]
lemma twoStep_one (r : ℕ) (γ : B.obj r 1) (φ : B.obj (r + 1) 0) :
    B.twoStep r γ φ r 1 ⟨by omega⟩ = γ := rfl

@[simp]
lemma twoStep_higher (r p q : ℕ) (γ : B.obj r 1) (φ : B.obj (r + 1) 0)
    (h : PLift (p + (q + 2) = r + 1)) : B.twoStep r γ φ p (q + 2) h = 0 := rfl

/-- The two-component cochain is closed with the total-complex sign convention. -/
lemma twoStep_closed (r : ℕ) (γ : B.obj r 1) (φ : B.obj (r + 1) 0)
    (hγ : B.dV r 1 γ = 0) (hγφ : B.dH r 1 γ = B.dV (r + 1) 0 φ)
    (hφ : B.dH (r + 1) 0 φ = 0) : B.totD (r + 1) (B.twoStep r γ φ) = 0 := by
  funext p q h
  have hd := h.down
  change B.totD (r + 1) (B.twoStep r γ φ) p q h = 0
  cases q with
  | zero =>
    have hp : p = (r + 1) + 1 := by omega
    subst p
    rw [totD_succ_zero, twoStep_top, map_zsmul, hφ, smul_zero]
  | succ q =>
    cases q with
    | zero =>
      have hp : p = r + 1 := by omega
      subst p
      rw [totD_succ_succ, twoStep_one, twoStep_top, hγφ, map_zsmul, smul_smul]
      have hs : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ r = -1 := by
        rw [pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hs, neg_one_smul, add_neg_cancel]
    | succ q =>
      cases q with
      | zero =>
        have hp : p = r := by omega
        subst p
        cases r with
        | zero => rw [totD_zero_succ, twoStep_one, hγ]
        | succ r =>
          rw [totD_succ_succ, twoStep_higher, map_zero, twoStep_one, hγ, smul_zero,
            add_zero]
      | succ q =>
        cases p with
        | zero => rw [totD_zero_succ, twoStep_higher, map_zero]
        | succ p =>
          rw [totD_succ_succ, twoStep_higher, twoStep_higher, map_zero, map_zero,
            smul_zero, add_zero]

end KBicomplex

/-- The total Čech–de Rham cocycle lifting a Čech class with a chosen top primitive. -/
def cechDeRhamLift (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hφ : cechDeRhamDH sX V (r + 1) 0 φ = 0) :
    (cechDeRhamComplex sX V).cycles (Int.ofNat (r + 1)) :=
  ⟨(cechDeRhamBicomplex sX V).twoStep r γ φ,
    (cechDeRhamBicomplex sX V).twoStep_closed r γ φ hγ hγφ hφ⟩

/-- The associated class in total Čech–de Rham cohomology. -/
def cechDeRhamLiftClass (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hφ : cechDeRhamDH sX V (r + 1) 0 φ = 0) :
    (cechDeRhamComplex sX V).H (Int.ofNat (r + 1)) :=
  Submodule.Quotient.mk (cechDeRhamLift sX V r γ φ hγ hγφ hφ)

/-- Correcting a Čech cocycle by local primitives gives a cocycle of closed forms. -/
def ClosedCechOne.ofPrimitive (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (ξ : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ) : ClosedCechOne sX V r where
  val := γ - cechDiff sX V.open_ r 0 ξ
  cech_closed := by
    rw [map_sub, hγ]
    have hdd := (cechDeRhamBicomplex sX V).dV_dV_apply r 0 ξ
    change cechDiff sX V.open_ r 1 (cechDiff sX V.open_ r 0 ξ) = 0 at hdd
    rw [hdd, sub_self]
  deRham_closed := by
    rw [map_sub, hγφ]
    have hcomm := (cechDeRhamBicomplex sX V).comm_apply r 0 ξ
    change cechDiff sX V.open_ (r + 1) 0 (cechDeRhamDH sX V r 0 ξ) =
      cechDeRhamDH sX V r 1 (cechDiff sX V.open_ r 0 ξ) at hcomm
    rw [← hcomm, hξ, sub_self]

/-- The shifted primitive differentiates to the shifted top cochain. -/
lemma cech_primitive_shift (V : FinAffineCover X) (r : ℕ)
    (φ φ' : cechObj sX V.open_ (r + 1) 0) (ξ h : cechObj sX V.open_ r 0)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ)
    (hh : cechDeRhamDH sX V r 0 h = φ' - φ) :
    cechDeRhamDH sX V r 0 (ξ + h) = φ' := by
  rw [map_add, hξ, hh]
  abel

/-- Correcting by local primitives preserves the coherent Čech cohomology class. -/
lemma ClosedCechOne.ofPrimitive_toH_cech (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (ξ : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ) :
    ClosedCech.toH_cech (ClosedCechOne.ofPrimitive sX V r γ φ ξ hγ hγφ hξ) =
      (cechFormComplex sX V r).mkH 1 γ hγ := by
  apply ((cechFormComplex sX V r).mkH_eq_mkH_iff 1 _ _ _ _).mpr
  apply ((cechFormComplex sX V r).mem_boundaries_succ_iff 0 _).mpr
  refine ⟨-ξ, ?_⟩
  change cechDiff sX V.open_ r 0 (-ξ) = (γ - cechDiff sX V.open_ r 0 ξ) - γ
  rw [map_neg]
  abel

/-- Refining a signed two-component cochain refines each of its components. -/
lemma Refinement.totalMap_twoStep {U V : FinAffineCover X} (ρ : Refinement U V)
    (r : ℕ) (γ : cechObj sX U.open_ r 1) (φ : cechObj sX U.open_ (r + 1) 0) :
    (refinementMap sX U V ρ.index ρ.le_open).f (Int.ofNat (r + 1))
      ((cechDeRhamBicomplex sX U).twoStep r γ φ) =
    (cechDeRhamBicomplex sX V).twoStep r (ρ.cochainMap r 1 γ)
      (ρ.cochainMap (r + 1) 0 φ) := by
  funext a q h α
  rw [refinementMap_apply]
  have hd := h.down
  cases q with
  | zero =>
    have ha : a = r + 1 := by omega
    subst a
    change deRhamSecRes sX _ (r + 1) (((-1 : ℤ) ^ r • φ) (ρ.index ∘ α)) =
      ((-1 : ℤ) ^ r • (ρ.cochainMap (r + 1) 0 φ)) α
    exact map_zsmul _ _ _
  | succ q =>
    cases q with
    | zero =>
      have ha : a = r := by omega
      subst a
      rfl
    | succ q =>
      change deRhamSecRes sX _ a 0 = 0
      exact map_zero _

end HodgeComputer.CechDeRham
