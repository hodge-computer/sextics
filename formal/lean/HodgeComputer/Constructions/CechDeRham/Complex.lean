import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local

/-!
# Concrete Finite-Cover Čech–de Rham Cohomology & Cover Independence

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Finite affine covers `FinAffineCover X`** on separated `K`-schemes, intersections,
   compactness, affine single-open cover, and refinement of preimages under any morphism.
2. **Čech–de Rham bicomplex `cechDeRhamBicomplex sX U`** and total complex
   `cechDeRhamComplex sX U`, plus `cechDeRhamAug_isQuasiIso` for affine schemes.
3. **Refinement maps `refinementMap` & pullback chain maps `pullbackChainMap`.**
4. **Double-Čech bicomplex `doubleCechBicomplex sX U V` & Cover Independence:**
   - `doubleCechIncl_isQuasiIso` (columns exact by `cechAugExact_of_affine` + `augToTot_isQuasiIso`).
   - `doubleCechSwap` involution (`(-1)^{a*b}`), yielding `coverIso sX U V n`.
   - Explicit prism homotopy proving `(refinementMap ρ).mapH n = coverIso sX U V n`.
   - Transitive cocycle laws `coverIso_self`, `coverIso_symm`, `coverIso_trans`.
5. **Canonical algebraic de Rham cohomology `H_dR sX hX n`** with canonical cover identification
   `H_dR_equiv` and functorial pullback `H_dR_pullback` (`id`, `comp`, compatible with
   `pullbackChainMap`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

/-! ## Part 1: Finite Affine Covers of Separated Schemes -/

/-- A finite affine open cover of a scheme `X`. -/
structure FinAffineCover (X : Scheme.{u}) where
  m : ℕ
  open_ : Fin m → X.Opens
  isAffine : ∀ i : Fin m, IsAffineOpen (open_ i)
  covers : ⨆ i : Fin m, open_ i = ⊤

namespace FinAffineCover

/-- Finite intersection `U_{α 0} ∩ … ∩ U_{α q}` of opens in a cover `U`. -/
abbrev inter {X : Scheme.{u}} (U : FinAffineCover X) {q : ℕ}
    (α : Fin (q + 1) → Fin U.m) : X.Opens :=
  opensInter U.open_ α

lemma inter_isAffine {X : Scheme.{u}} [X.IsSeparated] (U : FinAffineCover X)
    {q : ℕ} (α : Fin (q + 1) → Fin U.m) : IsAffineOpen (U.inter α) :=
  IsAffineOpen.iInf fun k => U.isAffine (α k)

/-- The trivial 1-open cover of an affine scheme `X`. -/
def ofAffine (X : Scheme.{u}) [IsAffine X] : FinAffineCover X where
  m := 1
  open_ := fun _ => ⊤
  isAffine := fun _ => isAffineOpen_top X
  covers := by
    refine le_antisymm le_top ?_
    exact le_iSup (fun _ : Fin 1 => (⊤ : X.Opens)) 0

/-- Common refinement `U ∩ V` of two finite affine covers on a separated scheme. -/
def interCover {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) : FinAffineCover X where
  m := U.m * V.m
  open_ := fun k =>
    let ij := finProdFinEquiv.symm k
    U.open_ ij.1 ⊓ V.open_ ij.2
  isAffine := fun k =>
    let ij := finProdFinEquiv.symm k
    (U.isAffine ij.1).inf (V.isAffine ij.2)
  covers := by
    refine le_antisymm le_top ?_
    intro x _
    have hxU : x ∈ ⨆ i : Fin U.m, U.open_ i := by rw [U.covers]; trivial
    have hxV : x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
    rw [Opens.mem_iSup] at hxU hxV ⊢
    obtain ⟨i, hi⟩ := hxU
    obtain ⟨j, hj⟩ := hxV
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simpa [Equiv.symm_apply_apply] using And.intro hi hj

/-- First refinement projection `U ∩ V → U`. -/
def interCoverLeft {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) :
    Fin (U.interCover V).m → Fin U.m :=
  fun k => (finProdFinEquiv.symm k).1

lemma interCoverLeft_le {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X)
    (k : Fin (U.interCover V).m) :
    (U.interCover V).open_ k ≤ U.open_ (U.interCoverLeft V k) :=
  inf_le_left

/-- Second refinement projection `U ∩ V → V`. -/
def interCoverRight {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) :
    Fin (U.interCover V).m → Fin V.m :=
  fun k => (finProdFinEquiv.symm k).2

lemma interCoverRight_le {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X)
    (k : Fin (U.interCover V).m) :
    (U.interCover V).open_ k ≤ V.open_ (U.interCoverRight V k) :=
  inf_le_right

/-- Any scheme admitting a finite affine open cover is compact (quasi-compact). -/
lemma compactSpace {X : Scheme.{u}} (U : FinAffineCover X) : CompactSpace X := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set X) = ⋃ i : Fin U.m, (U.open_ i : Set X) := by
    have h := congrArg (fun W : X.Opens => (W : Set X)) U.covers.symm
    simpa [Opens.coe_iSup] using h
  rw [huniv]
  exact isCompact_iUnion fun i => (U.isAffine i).isCompact

/-- Any morphism `f : X ⟶ Y` from a scheme admitting a finite affine cover admits a finite affine
cover `U` of `X` refining the preimage `f ⁻¹ᵁ V` of any finite affine cover `V` of `Y`. -/
lemma exists_refining_preimage {X Y : Scheme.{u}} (hX : Nonempty (FinAffineCover X))
    (f : X ⟶ Y) (V : FinAffineCover Y) :
    ∃ (U : FinAffineCover X) (ρ : Fin U.m → Fin V.m),
      ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i) := by
  have : CompactSpace X := (Classical.choice hX).compactSpace
  have hpt : ∀ x : X, ∃ (j : Fin V.m) (W : X.Opens),
      IsAffineOpen W ∧ x ∈ W ∧ W ≤ f ⁻¹ᵁ V.open_ j := by
    intro x
    have hfx : f x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
    rw [Opens.mem_iSup] at hfx
    obtain ⟨j, hj⟩ := hfx
    obtain ⟨W, hWaff, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V.open_ j) hj
    exact ⟨j, W, hWaff, hxW, hWsub⟩
  choose idx op haff hmem hle using hpt
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover
    (fun x : X => (op x : Set X)) (fun x => (op x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  let e : Fin t.card ≃ t := (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
  refine ⟨{
    m := t.card
    open_ := fun i => op (e i).1
    isAffine := fun i => haff (e i).1
    covers := by
      refine le_antisymm le_top ?_
      intro x _
      have hx := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨y, hyt, hxy⟩ := hx
      rw [Opens.mem_iSup]
      exact ⟨e.symm ⟨y, hyt⟩, by simpa using hxy⟩
  }, fun i => idx (e i).1, fun i => hle (e i).1⟩

end FinAffineCover

/-! ## Part 2: Čech–de Rham Bicomplex & Total Complex -/

section CechDeRham

variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Pointwise exterior derivative on degree-`(p, q)` Čech cochains. -/
def cechDeRhamDH (U : FinAffineCover X) (p q : ℕ) :
    cechObj sX U.open_ p q →ₗ[K] cechObj sX U.open_ (p + 1) q where
  toFun c α := deRhamDiff K (Sec sX (U.inter α)) p (c α)
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' r c := by funext α; exact map_smul (deRhamDiff K (Sec sX (U.inter α)) p) r (c α)

/-- The Čech–de Rham bicomplex `B^{p, q} = C^q(U, Ω^p)` of a finite affine cover `U`. -/
def cechDeRhamBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := cechObj sX U.open_ p q
  dH p q := cechDeRhamDH sX U p q
  dV p q := cechDiff sX U.open_ p q
  dH_dH p q := by
    refine LinearMap.ext fun c => ?_
    funext α
    exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (Sec sX (U.inter α)) p) (c α)
  dV_dV p q := cechDiff_comp_cechDiff sX U.open_ p q
  comm p q := by
    refine LinearMap.ext fun c => ?_
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p + 1)
          (deRhamDiff K (Sec sX (U.inter (α ∘ k.succAbove))) p (c (α ∘ k.succAbove))) =
      deRhamDiff K (Sec sX (U.inter α)) p
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamSecRes sX (opensInter_le_face U.open_ α k) p (c (α ∘ k.succAbove)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, deRhamMap_diff]

/-- The total Čech–de Rham cochain complex `Tot(C•(U, Ω•))`. -/
def cechDeRhamComplex (U : FinAffineCover X) : KComplex.{u, u} K :=
  (cechDeRhamBicomplex sX U).tot

/-- For an affine scheme `X`, augmentation `Ω•(X) → Tot(C•(U, Ω•))` is a chain map. -/
def cechDeRhamAug (U : FinAffineCover X) :
    KChainMap (deRhamComplex K (Sec sX ⊤)) (cechDeRhamComplex sX U) :=
  (cechDeRhamBicomplex sX U).augToTot
    (fun p => deRhamModule K (Sec sX ⊤) p)
    (fun p => deRhamDiff K (Sec sX ⊤) p)
    (fun p => deRhamDiff_comp_eq_zero K (Sec sX ⊤) p)
    (fun p => cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => by
      refine LinearMap.ext fun ω => ?_
      funext α
      exact (deRhamMap_diff (secRes sX (opensInter_le_of_le (fun _ => le_top) α)) p ω).symm)
    (fun p => cechDiff_comp_cechAug sX U.open_ ⊤ (fun _ => le_top) p)

/-- **Affine Acyclicity:** For any affine `K`-scheme `X` and any finite affine cover `U` of `X`,
`Ω•(X) → Tot(C•(U, Ω•))` is a quasi-isomorphism! -/
theorem cechDeRhamAug_isQuasiIso [IsAffine X] (U : FinAffineCover X) :
    (cechDeRhamAug sX U).IsQuasiIso := by
  have hex : ∀ p, CechAugExact sX U.open_ ⊤ (fun _ => le_top) p := fun p => by
    have h := cechAugExact_of_affine sX (isAffineOpen_top X) U.open_ U.isAffine U.covers p
    exact h
  exact (cechDeRhamBicomplex sX U).augToTot_isQuasiIso
    (fun p => deRhamModule K (Sec sX ⊤) p)
    (fun p => deRhamDiff K (Sec sX ⊤) p)
    (fun p => deRhamDiff_comp_eq_zero K (Sec sX ⊤) p)
    (fun p => cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => by
      refine LinearMap.ext fun ω => ?_
      funext α
      exact (deRhamMap_diff (secRes sX (opensInter_le_of_le (fun _ => le_top) α)) p ω).symm)
    (fun p => cechDiff_comp_cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => (hex p).inj)
    (fun p => (hex p).exact0)
    (fun p q => (hex p).exactSucc q)

end CechDeRham

/-! ## Part 3: Refinement Maps & Pullback Chain Maps -/

section Maps

/-- Pullback of Čech–de Rham cochains along a `K`-morphism `f : X ⟶ Y` and a cover refinement
`ρ : Fin U.m → Fin V.m` with `U_i ≤ f ⁻¹ᵁ V_{ρ i}`. -/
def pullbackChainMap {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) :
    KChainMap (cechDeRhamComplex sY V) (cechDeRhamComplex sX U) := by
  have hinter : ∀ {q : ℕ} (α : Fin (q + 1) → Fin U.m), U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
    intro q α x hx
    rw [Scheme.Hom.mem_preimage]
    simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
    intro k
    exact hρ (α k) (hx k)
  let mapB : ∀ (n : ℕ), (cechDeRhamBicomplex sY V).totObj n →ₗ[K]
      (cechDeRhamBicomplex sX U).totObj n := fun n =>
    { toFun := fun c p q h α =>
        deRhamMap (secPullback hf (hinter α)) p (c p q h (ρ ∘ α))
      map_add' := fun _ _ => by funext p q h α; exact map_add _ _ _
      map_smul' := fun r c => by
        funext p q h α
        exact map_smul (deRhamMap (secPullback hf (hinter α)) p) r (c p q h (ρ ∘ α)) }
  refine {
    f := fun n => match n with
      | Int.ofNat m => mapB m
      | Int.negSucc _ => 0
    comm := fun n => match n with
      | Int.ofNat m => by
        refine LinearMap.ext fun (c : (cechDeRhamBicomplex sY V).totObj m) => ?_
        funext p q h α
        have hdp : p + q = m + 1 := h.down
        have hcomp_face : ∀ {q' : ℕ} (β : Fin (q' + 2) → Fin U.m) (k : Fin (q' + 2)),
            (secRes sX (opensInter_le_face U.open_ β k)).comp
              (secPullback hf (hinter (β ∘ k.succAbove))) =
            (secPullback hf (hinter β)).comp
              (secRes sY (opensInter_le_face V.open_ (ρ ∘ β) k)) := by
          intro q' β k
          ext a
          change (f.appLE _ _ _ ≫ X.presheaf.map _).hom a =
            (Y.presheaf.map _ ≫ f.appLE _ _ _).hom a
          rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
          rfl
        change (cechDeRhamBicomplex sX U).totD m (mapB m c) p q h α =
          deRhamMap (secPullback hf (hinter α)) p
            ((cechDeRhamBicomplex sY V).totD m c p q h (ρ ∘ α))
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
            change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                deRhamSecRes sX (opensInter_le_face U.open_ α k) 0
                  (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) 0
                    (c 0 q' ⟨by omega⟩ (ρ ∘ α ∘ k.succAbove))) =
              deRhamMap (secPullback hf (hinter α)) 0
                (∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                  deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) 0
                    (c 0 q' ⟨by omega⟩ ((ρ ∘ α) ∘ k.succAbove)))
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_zsmul]
            congr 1
            change ((deRhamSecRes sX (opensInter_le_face U.open_ α k) 0).comp
                (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) 0)) _ =
              ((deRhamMap (secPullback hf (hinter α)) 0).comp
                (deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) 0)) _
            rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, ← deRhamMap_comp, hcomp_face α k]
            rfl
        | succ p' =>
          cases q with
          | zero =>
            rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
            change deRhamDiff K _ p'
                (deRhamMap (secPullback hf (hinter α)) p' (c p' 0 ⟨by omega⟩ (ρ ∘ α))) =
              deRhamMap (secPullback hf (hinter α)) (p' + 1)
                (deRhamDiff K _ p' (c p' 0 ⟨by omega⟩ (ρ ∘ α)))
            exact (deRhamMap_diff _ p' _).symm
          | succ q' =>
            rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
            change deRhamDiff K _ p'
                (deRhamMap (secPullback hf (hinter α)) p' (c p' (q' + 1) ⟨by omega⟩ (ρ ∘ α))) +
              (-1 : ℤ) ^ (p' + 1) •
                ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                  deRhamSecRes sX (opensInter_le_face U.open_ α k) (p' + 1)
                    (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) (p' + 1)
                      (c (p' + 1) q' ⟨by omega⟩ (ρ ∘ α ∘ k.succAbove))) =
              deRhamMap (secPullback hf (hinter α)) (p' + 1)
                (deRhamDiff K _ p' (c p' (q' + 1) ⟨by omega⟩ (ρ ∘ α)) +
                  (-1 : ℤ) ^ (p' + 1) •
                    ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                      deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) (p' + 1)
                        (c (p' + 1) q' ⟨by omega⟩ ((ρ ∘ α) ∘ k.succAbove)))
            rw [map_add, map_zsmul, map_sum, ← deRhamMap_diff]
            congr 2
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_zsmul]
            congr 1
            change ((deRhamSecRes sX (opensInter_le_face U.open_ α k) (p' + 1)).comp
                (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) (p' + 1))) _ =
              ((deRhamMap (secPullback hf (hinter α)) (p' + 1)).comp
                (deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) (p' + 1))) _
            rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, ← deRhamMap_comp, hcomp_face α k]
            rfl
      | Int.negSucc 0 => LinearMap.ext fun _ => by
        funext p q h α
        change (0 : deRhamSec sX (U.inter α) p) =
          deRhamMap (secPullback hf (hinter α)) p 0
        exact (map_zero _).symm
      | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }

/-- Refinement chain map `C(U) → C(V)` when `V` refines `U` (`V_j ≤ U_{ρ j}`). -/
def refinementMap {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX V) :=
  pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) V U ρ (fun j => hρ j)

lemma refinementMap_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m p q : ℕ) (h : PLift (p + q = m))
    (c : (cechDeRhamBicomplex sX U).totObj m) (β : Fin (q + 1) → Fin V.m) :
    (refinementMap sX U V ρ hρ).f (Int.ofNat m) c p q h β =
      deRhamSecRes sX
        ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
          V.inter β ≤ opensInter U.open_ (ρ ∘ β)) p
        (c p q h (ρ ∘ β)) := by
  have heq : secPullback (f := 𝟙 X) (Category.id_comp sX)
      ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
        V.inter β ≤ 𝟙 X ⁻¹ᵁ opensInter U.open_ (ρ ∘ β)) =
      secRes sX
        ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
          V.inter β ≤ opensInter U.open_ (ρ ∘ β)) := by
    ext a
    change (Scheme.Hom.appLE (𝟙 X) _ _ _).hom a = (X.presheaf.map _).hom a
    simp only [Scheme.Hom.appLE]
    change (𝟙 _ ≫ X.presheaf.map _).hom a = (X.presheaf.map _).hom a
    rw [Category.id_comp]
    rfl
  exact congrArg (fun φ => deRhamMap φ p (c p q h (ρ ∘ β))) heq

lemma refinementMap_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) :
    refinementMap sX U U id (fun _ => le_refl _) = KChainMap.id (cechDeRhamComplex sX U) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX U).totObj m) => ?_
    funext p q h α
    change (refinementMap sX U U id (fun _ => le_refl _)).f (Int.ofNat m) c p q h α = c p q h α
    rw [refinementMap_apply]
    exact LinearMap.congr_fun (deRhamSecRes_id sX (U.inter α) p) (c p q h α)
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma pullbackChainMap_comp {X Y Z : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (U : FinAffineCover X) (V : FinAffineCover Y) (W : FinAffineCover Z)
    (ρ₁ : Fin U.m → Fin V.m) (hρ₁ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ₁ i))
    (ρ₂ : Fin V.m → Fin W.m) (hρ₂ : ∀ j, V.open_ j ≤ g ⁻¹ᵁ W.open_ (ρ₂ j)) :
    (pullbackChainMap hf U V ρ₁ hρ₁).comp (pullbackChainMap hg V W ρ₂ hρ₂) =
      pullbackChainMap (f := f ≫ g) (by rw [Category.assoc, hg, hf]) U W (ρ₂ ∘ ρ₁)
        (fun i => (hρ₁ i).trans (by intro x hx; exact hρ₂ (ρ₁ i) hx)) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    change ((deRhamMap (secPullback hf _) p).comp (deRhamMap (secPullback hg _) p))
        (c p q h (ρ₂ ∘ ρ₁ ∘ α)) =
      deRhamMap (secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) _) p
        (c p q h ((ρ₂ ∘ ρ₁) ∘ α))
    rw [← deRhamMap_comp]
    refine congrArg (fun φ => deRhamMap φ p (c p q h ((ρ₂ ∘ ρ₁) ∘ α))) ?_
    ext a
    change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom a = ((f ≫ g).appLE _ _ _).hom a
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
        ← Category.assoc, ← Scheme.Hom.comp_app]
    rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma refinementMap_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V W : FinAffineCover X)
    (ρ₁ : Fin V.m → Fin U.m) (hρ₁ : ∀ j, V.open_ j ≤ U.open_ (ρ₁ j))
    (ρ₂ : Fin W.m → Fin V.m) (hρ₂ : ∀ k, W.open_ k ≤ V.open_ (ρ₂ k)) :
    (refinementMap sX V W ρ₂ hρ₂).comp (refinementMap sX U V ρ₁ hρ₁) =
      refinementMap sX U W (ρ₁ ∘ ρ₂) (fun k => (hρ₂ k).trans (hρ₁ (ρ₂ k))) := by
  have h := pullbackChainMap_comp (f := 𝟙 X) (g := 𝟙 X) (Category.id_comp sX) (Category.id_comp sX)
    W V U ρ₂ hρ₂ ρ₁ hρ₁
  simpa [refinementMap] using h

end Maps

/-! ## Part 4: Double-Čech Bicomplex, Cover Independence & Canonical `H_dR` -/

section CoverIndependence

variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Degree-`(r, b)` object of the double-Čech–de Rham bicomplex `E(U, V)`:
`p + a = r` is the Čech–de Rham degree along `U`, and `b` is the Čech degree along `V`. -/
abbrev doubleCechObj (U V : FinAffineCover X) (r b : ℕ) : Type u :=
  ∀ (p a : ℕ), PLift (p + a = r) →
    (α : Fin (a + 1) → Fin U.m) → (β : Fin (b + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p

instance doubleCechObj.addCommGroup (U V : FinAffineCover X) (r b : ℕ) :
    AddCommGroup (doubleCechObj sX U V r b) :=
  Pi.addCommGroup

instance doubleCechObj.module (U V : FinAffineCover X) (r b : ℕ) :
    Module K (doubleCechObj sX U V r b) :=
  Pi.module _ _ K

/-- Horizontal differential `dH : E(U, V)^{r, b} → E(U, V)^{r+1, b}` (total differential along `U`
on each fixed `V_β`). -/
def doubleCechDH (U V : FinAffineCover X) (r b : ℕ) :
    doubleCechObj sX U V r b →ₗ[K] doubleCechObj sX U V (r + 1) b where
  toFun x p a h α β :=
    have hd : p + a = r + 1 := h.down
    match p, a with
    | 0, 0 => 0
    | 0, a' + 1 =>
      ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
          (x 0 a' ⟨by omega⟩ (α ∘ i.succAbove) β)
    | p' + 1, 0 =>
      deRhamDiff K (Sec sX (U.inter α ⊓ V.inter β)) p' (x p' 0 ⟨by omega⟩ α β)
    | p' + 1, a' + 1 =>
      deRhamDiff K (Sec sX (U.inter α ⊓ V.inter β)) p' (x p' (a' + 1) ⟨by omega⟩ α β) +
        (-1 : ℤ) ^ (p' + 1) •
          ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
              (p' + 1) (x (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) β)
  map_add' x y := by
    funext p a h α β
    cases p with
    | zero =>
      cases a with
      | zero => exact (add_zero 0).symm
      | succ a' =>
        have h' : 0 + a' = r := by have := h.down; omega
        change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β + y 0 a' ⟨h'⟩ (α ∘ i.succAbove) β) =
          (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β)) +
          (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (y 0 a' ⟨h'⟩ (α ∘ i.succAbove) β))
        simp_rw [map_add, smul_add, Finset.sum_add_distrib]
    | succ p' =>
      cases a with
      | zero => exact map_add _ _ _
      | succ a' =>
        have h1 : p' + (a' + 1) = r := by have := h.down; omega
        have h2 : (p' + 1) + a' = r := by have := h.down; omega
        change deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β + y p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β + y (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β) =
          (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β)) +
          (deRhamDiff K _ p' (y p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (y (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β))
        simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
        abel
  map_smul' k x := by
    funext p a h α β
    cases p with
    | zero =>
      cases a with
      | zero => exact (smul_zero k).symm
      | succ a' =>
        have h' : 0 + a' = r := by have := h.down; omega
        change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (k • x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β) =
          k • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]
    | succ p' =>
      cases a with
      | zero => exact map_smul (deRhamDiff K _ p') k _
      | succ a' =>
        have h1 : p' + (a' + 1) = r := by have := h.down; omega
        have h2 : (p' + 1) + a' = r := by have := h.down; omega
        change deRhamDiff K _ p' (k • x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (k • x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β) =
          k • (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β))
        rw [smul_add, map_smul, smul_comm k ((-1 : ℤ) ^ (p' + 1))]
        congr 2
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

/-- Vertical differential `dV : E(U, V)^{r, b} → E(U, V)^{r, b+1}` (Čech differential along `V`). -/
def doubleCechDV (U V : FinAffineCover X) (r b : ℕ) :
    doubleCechObj sX U V r b →ₗ[K] doubleCechObj sX U V r (b + 1) where
  toFun x p a h α β :=
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
        (x p a h α (β ∘ j.succAbove))
  map_add' x y := by
    funext p a h α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove) + y p a h α (β ∘ j.succAbove)) =
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove))) +
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (y p a h α (β ∘ j.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext p a h α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (k • x p a h α (β ∘ j.succAbove)) =
      k • ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Helper: `opensInter (fun i => U_i ⊓ W) α = U.inter α ⊓ W`. -/
lemma opensInter_inf_right {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens)
    {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter (fun i => U i ⊓ W) α = opensInter U α ⊓ W :=
  opensInter_inf_right_fam U W α

/-- Helper: `opensInter (fun j => W ⊓ V_j) β = W ⊓ V.inter β`. -/
lemma opensInter_inf_left {m : ℕ} (W : X.Opens) (V : Fin m → X.Opens)
    {q : ℕ} (β : Fin (q + 1) → Fin m) :
    opensInter (fun j => W ⊓ V j) β = W ⊓ opensInter V β :=
  opensInter_inf_left_fam W V β

/-- The double-Čech–de Rham bicomplex `E(U, V) : KBicomplex K`. -/
def doubleCechBicomplex (U V : FinAffineCover X) : KBicomplex.{u, u} K where
  obj r b := doubleCechObj sX U V r b
  dH r b := doubleCechDH sX U V r b
  dV r b := doubleCechDV sX U V r b
  dH_dH r b := by
    refine LinearMap.ext fun x => ?_
    funext p a h α β
    -- For each fixed `β`, `doubleCechDH` is literally `totD` of the Čech–de Rham bicomplex
    -- of the open family `i ↦ U.open_ i ⊓ V.inter β`!
    let fam : Fin U.m → X.Opens := fun i => U.open_ i ⊓ V.inter β
    let Bβ : KBicomplex.{u, u} K :=
      { obj := fun p' a' => cechObj sX fam p' a'
        dH := fun p' a' =>
          { toFun := fun c γ => deRhamDiff K (Sec sX (opensInter fam γ)) p' (c γ)
            map_add' := fun _ _ => by funext γ; exact map_add _ _ _
            map_smul' := fun r c => by
              funext γ; exact map_smul (deRhamDiff K (Sec sX (opensInter fam γ)) p') r (c γ) }
        dV := fun p' a' => cechDiff sX fam p' a'
        dH_dH := fun p' a' => LinearMap.ext fun c => by
          funext γ; exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ p') (c γ)
        dV_dV := fun p' a' => cechDiff_comp_cechDiff sX fam p' a'
        comm := fun p' a' => LinearMap.ext fun c => by
          funext γ
          change ∑ k : Fin (a' + 2), (-1 : ℤ) ^ k.1 •
              deRhamSecRes sX (opensInter_le_face fam γ k) (p' + 1)
                (deRhamDiff K _ p' (c (γ ∘ k.succAbove))) =
            deRhamDiff K _ p' (∑ k : Fin (a' + 2), (-1 : ℤ) ^ k.1 •
              deRhamSecRes sX (opensInter_le_face fam γ k) p' (c (γ ∘ k.succAbove)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [map_zsmul, deRhamMap_diff] }
    let xβ : Bβ.totObj r := fun p' a' h' γ =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
        (x p' a' h' γ β)
    have hstep : ∀ (n : ℕ) (y : doubleCechObj sX U V n b)
        (p' a' : ℕ) (h' : PLift (p' + a' = n + 1)) (γ : Fin (a' + 1) → Fin U.m),
        deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
          (doubleCechDH sX U V n b y p' a' h' γ β) =
        Bβ.totD n (show Bβ.totObj n from fun p'' a'' h'' δ =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p''
            (y p'' a'' h'' δ β)) p' a' h' γ := by
      intro n y p' a' h' γ
      let yβ : Bβ.totObj n := fun p'' a'' h'' δ =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p'' (y p'' a'' h'' δ β)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
          (doubleCechDH sX U V n b y p' a' h' γ β) = Bβ.totD n yβ p' a' h' γ
      cases p' with
      | zero =>
        cases a' with
        | zero =>
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) 0 0 =
            (0 : deRhamSec sX (opensInter fam γ) 0) + (0 : deRhamSec sX (opensInter fam γ) 0)
          rw [map_zero, add_zero]
        | succ a'' =>
          have h'' : 0 + a'' = n := by have := h'.down; omega
          rw [congrFun (Bβ.totD_zero_succ n a'' h' yβ) γ]
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) 0
              (∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ γ i)) 0
                  (y 0 a'' ⟨h''⟩ (γ ∘ i.succAbove) β)) =
            ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face fam γ i) 0
                (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) (γ ∘ i.succAbove))) 0
                  (y 0 a'' ⟨h''⟩ (γ ∘ i.succAbove) β))
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      | succ p'' =>
        cases a' with
        | zero =>
          have h'' : p'' + 0 = n := by have := h'.down; omega
          rw [congrFun (Bβ.totD_succ_zero n p'' h' yβ) γ]
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) (p'' + 1)
              (deRhamDiff K _ p'' (y p'' 0 ⟨h''⟩ γ β)) =
            deRhamDiff K _ p''
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p''
                (y p'' 0 ⟨h''⟩ γ β))
          exact deRhamMap_diff _ p'' _
        | succ a'' =>
          have h1 : p'' + (a'' + 1) = n := by have := h'.down; omega
          have h2 : (p'' + 1) + a'' = n := by have := h'.down; omega
          rw [congrFun (Bβ.totD_succ_succ n p'' a'' h' yβ) γ]
          change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) (p'' + 1)
              (deRhamDiff K _ p'' (y p'' (a'' + 1) ⟨h1⟩ γ β) +
                (-1 : ℤ) ^ (p'' + 1) • ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ γ i))
                    (p'' + 1) (y (p'' + 1) a'' ⟨h2⟩ (γ ∘ i.succAbove) β)) =
            deRhamDiff K _ p''
                (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p''
                  (y p'' (a'' + 1) ⟨h1⟩ γ β)) +
              (-1 : ℤ) ^ (p'' + 1) • ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (opensInter_le_face fam γ i) (p'' + 1)
                  (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) (γ ∘ i.succAbove)))
                    (p'' + 1) (y (p'' + 1) a'' ⟨h2⟩ (γ ∘ i.succAbove) β))
          rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    have hdd : Bβ.totD (r + 1) (Bβ.totD r xβ) p a h α = 0 := by
      have := LinearMap.congr_fun (Bβ.totD_comp_totD r) xβ
      exact congrFun (congrFun (congrFun (congrFun this p) a) h) α
    have h1 : deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) α)) p
        (doubleCechDH sX U V (r + 1) b (doubleCechDH sX U V r b x) p a h α β) = 0 := by
      rw [hstep (r + 1) (doubleCechDH sX U V r b x) p a h α]
      have heq : (fun p'' a'' h'' δ =>
          deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p''
            (doubleCechDH sX U V r b x p'' a'' h'' δ β)) = Bβ.totD r xβ := by
        funext p'' a'' h'' δ
        exact hstep r x p'' a'' h'' δ
      rw [heq, hdd]
    have h2 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) α).symm) p) h1
    change _ = (0 : deRhamSec sX (U.inter α ⊓ V.inter β) p)
    simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h2
  dV_dV r b := by
    refine LinearMap.ext fun x => ?_
    funext p a h α β
    let fam : Fin V.m → X.Opens := fun j => U.inter α ⊓ V.open_ j
    let xα : cechObj sX fam p b := fun β' =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β')) p (x p a h α β')
    have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX fam p b) xα) β
    have htr := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p) hdd
    change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p 0 at htr
    rw [map_zero] at htr
    change _ = (0 : deRhamSec sX (U.inter α ⊓ V.inter β) p)
    rw [← htr]
    change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ (β ∘ j.succAbove) i)) p
              (x p a h α ((β ∘ j.succAbove) ∘ i.succAbove))) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
        (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (opensInter_le_face fam β j) p
            (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face fam (β ∘ j.succAbove) i) p
                (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_
                  ((β ∘ j.succAbove) ∘ i.succAbove))) p
                    (x p a h α ((β ∘ j.succAbove) ∘ i.succAbove)))))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  comm r b := by
    refine LinearMap.ext fun x => ?_
    funext p a h α β
    cases p with
    | zero =>
      cases a with
      | zero =>
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0 0 =
          (0 : deRhamSec sX (U.inter α ⊓ V.inter β) 0)
        exact Finset.sum_eq_zero fun j _ => by rw [map_zero, smul_zero]
      | succ a' =>
        have h' : 0 + a' = r := by have := h.down; omega
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0
              (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter (β ∘ j.succAbove))
                  (opensInter_le_face U.open_ α i)) 0
                    (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) (β ∘ j.succAbove))) =
          ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ i.succAbove))
                  (opensInter_le_face V.open_ β j)) 0
                    (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, Finset.smul_sum, deRhamSecRes_comp_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_comm]
    | succ p' =>
      cases a with
      | zero =>
        have h' : p' + 0 = r := by have := h.down; omega
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) (p' + 1)
              (deRhamDiff K _ p' (x p' 0 ⟨h'⟩ α (β ∘ j.succAbove))) =
          deRhamDiff K _ p' (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p'
              (x p' 0 ⟨h'⟩ α (β ∘ j.succAbove)))
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_zsmul, deRhamMap_diff]
      | succ a' =>
        have h1 : p' + (a' + 1) = r := by have := h.down; omega
        have h2 : (p' + 1) + a' = r := by have := h.down; omega
        change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) (p' + 1)
              (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α (β ∘ j.succAbove)) +
                (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX (inf_le_inf_right (V.inter (β ∘ j.succAbove))
                    (opensInter_le_face U.open_ α i)) (p' + 1)
                      (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) (β ∘ j.succAbove))) =
          deRhamDiff K _ p' (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p'
                (x p' (a' + 1) ⟨h1⟩ α (β ∘ j.succAbove))) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
                  deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ i.succAbove))
                    (opensInter_le_face V.open_ β j)) (p' + 1)
                      (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) (β ∘ j.succAbove)))
        simp_rw [map_add, smul_add, Finset.sum_add_distrib, map_sum, map_zsmul, deRhamMap_diff]
        congr 1
        simp_rw [Finset.smul_sum, map_sum, map_zsmul, deRhamSecRes_comp_apply]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ (p' + 1)),
            smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ i.1)]

/-- Augmentation `C(U) → Tot(E(U, V))` placing `C(U)` in column `b = 0`. -/
def doubleCechAugLin (U V : FinAffineCover X) (r : ℕ) :
    (cechDeRhamBicomplex sX U).totObj r →ₗ[K] (doubleCechBicomplex sX U V).obj r 0 where
  toFun c p a h α _ := deRhamSecRes sX inf_le_left p (c p a h α)
  map_add' _ _ := by funext p a h α β; exact map_add _ _ _
  map_smul' k c := by
    funext p a h α β; exact map_smul (deRhamSecRes sX inf_le_left p) k (c p a h α)

/-- Canonical chain map `C(U) → Tot(E(U, V))`. -/
def doubleCechIncl (U V : FinAffineCover X) :
    KChainMap (cechDeRhamComplex sX U) (doubleCechBicomplex sX U V).tot :=
  (doubleCechBicomplex sX U V).augToTot
    (fun r => (cechDeRhamBicomplex sX U).totObj r)
    (fun r => (cechDeRhamBicomplex sX U).totD r)
    (fun r => (cechDeRhamBicomplex sX U).totD_comp_totD r)
    (doubleCechAugLin sX U V)
    (fun r => by
      refine LinearMap.ext fun c => ?_
      funext p a h α β
      cases p with
      | zero =>
        cases a with
        | zero =>
          change (0 : deRhamSec sX (U.inter α ⊓ V.inter β) 0) =
            deRhamSecRes sX inf_le_left 0 ((0 : deRhamSec sX (U.inter α) 0) + 0)
          rw [add_zero, map_zero]
        | succ a' =>
          have h' : 0 + a' = r := by have := h.down; omega
          change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (deRhamSecRes sX inf_le_left 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left 0
              ((cechDeRhamBicomplex sX U).totD r c 0 (a' + 1) h α)
          rw [KBicomplex.totD_zero_succ]
          change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (deRhamSecRes sX inf_le_left 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left 0 (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face U.open_ α i) 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      | succ p' =>
        cases a with
        | zero =>
          have h' : p' + 0 = r := by have := h.down; omega
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' 0 ⟨h'⟩ α)) =
            deRhamSecRes sX inf_le_left (p' + 1)
              ((cechDeRhamBicomplex sX U).totD r c (p' + 1) 0 h α)
          rw [KBicomplex.totD_succ_zero]
          exact (deRhamMap_diff _ p' _).symm
        | succ a' =>
          have h1 : p' + (a' + 1) = r := by have := h.down; omega
          have h2 : (p' + 1) + a' = r := by have := h.down; omega
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' (a' + 1) ⟨h1⟩ α)) +
              (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
                  (p' + 1) (deRhamSecRes sX inf_le_left (p' + 1) (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left (p' + 1)
              ((cechDeRhamBicomplex sX U).totD r c (p' + 1) (a' + 1) h α)
          rw [KBicomplex.totD_succ_succ]
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' (a' + 1) ⟨h1⟩ α)) +
              (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
                  (p' + 1) (deRhamSecRes sX inf_le_left (p' + 1) (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left (p' + 1)
              (deRhamDiff K _ p' (c p' (a' + 1) ⟨h1⟩ α) +
                (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX (opensInter_le_face U.open_ α i) (p' + 1)
                    (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove)))
          rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply])
    (fun r => by
      refine LinearMap.ext fun c => ?_
      funext p a h α β
      change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (deRhamSecRes sX inf_le_left p (c p a h α)) = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
        deRhamSecRes_comp_apply, add_neg_cancel])

/-- **Double-Čech Quasi-Isomorphism:** On a separated `K`-scheme, `C(U) → Tot(E(U, V))` is a
quasi-isomorphism (every column is exact by `cechAugExact_of_affine` on each affine `U_α`). -/
theorem doubleCechIncl_isQuasiIso [X.IsSeparated] (U V : FinAffineCover X) :
    (doubleCechIncl sX U V).IsQuasiIso := by
  have hcolExact : ∀ {p a : ℕ} (α : Fin (a + 1) → Fin U.m),
      CechAugExact sX (fun j => U.inter α ⊓ V.open_ j) (U.inter α) (fun _ => inf_le_left) p := by
    intro p a α
    have hcov : ⨆ j : Fin V.m, (U.inter α ⊓ V.open_ j) = U.inter α := by
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin V.m, U.inter α ⊓ V.open_ j) ↔ x ∈ U.inter α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      refine ⟨fun ⟨_, h1, _⟩ => h1, fun hx => ?_⟩
      have hxV : x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
      rw [Opens.mem_iSup] at hxV
      obtain ⟨j, hj⟩ := hxV
      exact ⟨j, hx, hj⟩
    have haff : ∀ j, IsAffineOpen (U.inter α ⊓ V.open_ j) := fun j =>
      (U.inter_isAffine α).inf (V.isAffine j)
    exact cechAugExact_of_affine sX (U.inter_isAffine α) (fun j => U.inter α ⊓ V.open_ j)
      haff hcov p
  refine (doubleCechBicomplex sX U V).augToTot_isQuasiIso
    (fun r => (cechDeRhamBicomplex sX U).totObj r)
    (fun r => (cechDeRhamBicomplex sX U).totD r)
    (fun r => (cechDeRhamBicomplex sX U).totD_comp_totD r)
    (doubleCechAugLin sX U V) _ _ ?_ ?_ ?_
  · -- Column augmentation injective
    intro r c₁ c₂ hEq
    funext p a h α
    refine (hcolExact α).inj ?_
    funext β
    have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hEq p) a) h) α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
    change deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₁ p a h α)) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₂ p a h α)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  · -- Exactness at `b = 0`
    intro r y hy
    have hpt : ∀ (p a : ℕ) (h : PLift (p + a = r)) (α : Fin (a + 1) → Fin U.m),
        ∃ x : deRhamSec sX (U.inter α) p,
          ∀ β : Fin 1 → Fin V.m, deRhamSecRes sX inf_le_left p x = y p a h α β := by
      intro p a h α
      let fam := fun j => U.inter α ⊓ V.open_ j
      let yα : cechObj sX fam p 0 := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p (y p a h α β)
      have hyα : cechDiff sX fam p 0 yα = 0 := by
        funext β
        have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hy p) a) h) α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter fam β) p)
        rw [← h1]
        change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove))) p
                (y p a h α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (y p a h α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨x, hx⟩ := (hcolExact α).exact0 yα hyα
      refine ⟨x, fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p)
        (congrFun hx β)
      change deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (deRhamSecRes sX _ p x) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (y p a h α β)) at hβ
      simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
    choose c hc using hpt
    exact ⟨c, by funext p a h α β; exact hc p a h α β⟩
  · -- Exactness at `b + 1`
    intro r b y hy
    have hpt : ∀ (p a : ℕ) (h : PLift (p + a = r)) (α : Fin (a + 1) → Fin U.m),
        ∃ zα : (β : Fin (b + 1) → Fin V.m) → deRhamSec sX (U.inter α ⊓ V.inter β) p,
          ∀ β : Fin (b + 2) → Fin V.m,
            ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (zα (β ∘ j.succAbove)) = y p a h α β := by
      intro p a h α
      let fam := fun j => U.inter α ⊓ V.open_ j
      let yα : cechObj sX fam p (b + 1) := fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p (y p a h α β)
      have hyα : cechDiff sX fam p (b + 1) yα = 0 := by
        funext β
        have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hy p) a) h) α) β
        have h1 := congrArg
          (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p) h0
        change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p 0 at h1
        rw [map_zero] at h1
        change _ = (0 : deRhamSec sX (opensInter fam β) p)
        rw [← h1]
        change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove))) p
                (y p a h α (β ∘ j.succAbove))) =
          deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β)) p
            (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                (y p a h α (β ∘ j.succAbove)))
        simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
      obtain ⟨z', hz'⟩ := (hcolExact α).exactSucc b yα hyα
      refine ⟨fun β =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p (z' β),
        fun β => ?_⟩
      have hβ := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p)
        (congrFun hz' β)
      have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (cechDiff sX fam p b z' β) = y p a h α β := by
        simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
      rw [← hβ']
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ (β ∘ j.succAbove)).symm) p
              (z' (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face fam β j) p (z' (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    choose z hz using hpt
    exact ⟨z, by funext p a h α β; exact hz p a h α β⟩

/-- Sign-twisted swap involution `Tot(E(U, V)) → Tot(E(V, U))` sending `(p, a, b)` to
`(-1)^{a*b} • (p, b, a)`. -/
def doubleCechSwapLin (U V : FinAffineCover X) (n : ℕ) :
    (doubleCechBicomplex sX U V).totObj n →ₗ[K] (doubleCechBicomplex sX V U).totObj n where
  toFun x r' b' hrb' p a' hpa' β α :=
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β)
  map_add' x y := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    change (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β + y (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) =
      (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) +
      (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (y (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β)
    rw [map_add, smul_add]
  map_smul' k x := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    change (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (k • x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) =
      k • ((-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β))
    rw [map_smul, smul_comm]

/-- Helper for sign cancellations in `doubleCechSwap`. -/
private lemma neg_one_pow_swap_V (p b' a'' : ℕ) :
    (-1 : ℤ) ^ (b' * (a'' + 1)) * (-1 : ℤ) ^ (p + b') = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (b' * a'') := by
  rw [← pow_add, ← pow_add]
  have h1 : b' * (a'' + 1) + (p + b') = (p + b' * a'') + 2 * b' := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_swap_U (p b'' a' : ℕ) :
    (-1 : ℤ) ^ ((b'' + 1) * a') * (-1 : ℤ) ^ p =
      (-1 : ℤ) ^ (p + a') * (-1 : ℤ) ^ (b'' * a') := by
  rw [← pow_add, ← pow_add]
  congr 1; ring

private def swapTDR (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | 0, _, _, _, _, _ => 0
  | p' + 1, a', b', htot, β, α => (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
        (deRhamDiff K _ p' (x (p' + b') a' ⟨by omega⟩ p' b' ⟨rfl⟩ α β))

private def swapTV (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | _, 0, _, _, _, _ => 0
  | p, a'' + 1, b', htot, β, α => (-1 : ℤ) ^ p • (-1 : ℤ) ^ (b' * a'') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (x (p + b') a'' ⟨by omega⟩ p b' ⟨rfl⟩ α (β ∘ j.succAbove)))

private def swapTU (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (β : Fin (a' + 1) → Fin V.m) → (α : Fin (b' + 1) → Fin U.m) →
      deRhamSec sX (V.inter β ⊓ U.inter α) p
  | _, _, 0, _, _, _ => 0
  | p, a', b'' + 1, htot, β, α => (-1 : ℤ) ^ (p + a') • (-1 : ℤ) ^ (b'' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
            (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β))

private def swapSDR (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (α : Fin (b' + 1) → Fin U.m) → (β : Fin (a' + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p
  | 0, _, _, _, _, _ => 0
  | p' + 1, a', b', htot, α, β => deRhamDiff K _ p' (x (p' + b') a' ⟨by omega⟩ p' b' ⟨rfl⟩ α β)

private def swapSU (U V : FinAffineCover X) (m : ℕ) (x : (doubleCechBicomplex sX U V).totObj m) :
    ∀ (p a' b' : ℕ), p + a' + b' = m + 1 →
      (α : Fin (b' + 1) → Fin U.m) → (β : Fin (a' + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p
  | _, _, 0, _, _, _ => 0
  | p, a', b'' + 1, htot, α, β => (-1 : ℤ) ^ p •
      ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
          (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β)

/-- Helper decomposing the LHS of `doubleCechSwap.comm` into `(d_dR, δ_V, δ_U)`. -/
private lemma doubleCechSwap_comm_lhs (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (r' b' : ℕ) (hrb' : PLift (r' + b' = m + 1)) (p a' : ℕ) (hpa' : PLift (p + a' = r'))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (doubleCechBicomplex sX V U).totD m (doubleCechSwapLin sX U V m x) r' b' hrb' p a' hpa' β α =
      swapTDR sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTV sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTU sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α := by
  have hrb'd : r' + b' = m + 1 := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  have htot : p + a' + b' = m + 1 := by omega
  have hLHS_dH : ∀ (r0 : ℕ) (hr0 : r0 + 1 = r'),
      (doubleCechBicomplex sX V U).dH r0 b'
        (doubleCechSwapLin sX U V m x r0 b' ⟨by omega⟩) p a' ⟨by omega⟩ β α =
      swapTDR sX U V m x p a' b' htot β α + swapTV sX U V m x p a' b' htot β α := by
    intro r0 hr0
    cases p with
    | zero =>
      cases a' with
      | zero => omega
      | succ a'' =>
        dsimp only [swapTDR, swapTV]
        conv_rhs => rw [zero_add, pow_zero, one_zsmul]
        change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
              ((-1 : ℤ) ^ (b' * a'') •
                deRhamSecRes sX
                  (le_of_eq (inf_comm (a := V.inter (β ∘ j.succAbove)) (b := U.inter α))) 0
                  (x (0 + b') a'' ⟨by omega⟩ 0 b' ⟨rfl⟩ α (β ∘ j.succAbove))) =
          (-1 : ℤ) ^ (b' * a'') •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) 0
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0
                  (x (0 + b') a'' ⟨by omega⟩ 0 b' ⟨rfl⟩ α (β ∘ j.succAbove)))
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, smul_comm]
    | succ p' =>
      cases a' with
      | zero =>
        dsimp only [swapTDR, swapTV]
        conv_rhs => rw [add_zero]
        change deRhamDiff K _ p' ((-1 : ℤ) ^ (b' * 0) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p'
              (x (p' + b') 0 ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) =
          (-1 : ℤ) ^ (b' * 0) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
              (deRhamDiff K _ p' (x (p' + b') 0 ⟨by omega⟩ p' b' ⟨rfl⟩ α β))
        rw [map_zsmul, deRhamMap_diff]
      | succ a'' =>
        dsimp only [swapTDR, swapTV]
        change deRhamDiff K _ p' ((-1 : ℤ) ^ (b' * (a'' + 1)) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p'
              (x (p' + b') (a'' + 1) ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) +
            (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
                (p' + 1)
                ((-1 : ℤ) ^ (b' * a'') •
                  deRhamSecRes sX
                    (le_of_eq (inf_comm (a := V.inter (β ∘ j.succAbove)) (b := U.inter α)))
                    (p' + 1)
                    (x (p' + 1 + b') a'' ⟨by omega⟩ (p' + 1) b' ⟨rfl⟩ α (β ∘ j.succAbove))) =
          (-1 : ℤ) ^ (b' * (a'' + 1)) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
              (deRhamDiff K _ p' (x (p' + b') (a'' + 1) ⟨by omega⟩ p' b' ⟨rfl⟩ α β)) +
          (-1 : ℤ) ^ (p' + 1) • (-1 : ℤ) ^ (b' * a'') •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) (p' + 1)
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j))
                  (p' + 1) (x (p' + 1 + b') a'' ⟨by omega⟩ (p' + 1) b' ⟨rfl⟩ α (β ∘ j.succAbove)))
        congr 1
        · rw [map_zsmul, deRhamMap_diff]
        · rw [map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
                smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ (b' * a''))]
  cases r' with
  | zero =>
    have hp0 : p = 0 := by omega
    have ha0 : a' = 0 := by omega
    subst hp0; subst ha0
    cases b' with
    | zero => omega
    | succ b'' =>
      rw [KBicomplex.totD_zero_succ]
      dsimp only [swapTDR, swapTV, swapTU]
      conv_rhs => simp only [zero_add, pow_zero, one_zsmul]
      change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) 0
            ((-1 : ℤ) ^ (b'' * 0) •
              deRhamSecRes sX
                (le_of_eq (inf_comm (a := V.inter β) (b := U.inter (α ∘ i.succAbove)))) 0
                (x (0 + b'') 0 ⟨by omega⟩ 0 b'' ⟨rfl⟩ (α ∘ i.succAbove) β)) =
        (-1 : ℤ) ^ (b'' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) 0
            (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (x (0 + b'') 0 ⟨by omega⟩ 0 b'' ⟨rfl⟩ (α ∘ i.succAbove) β))
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, smul_comm]
  | succ r0 =>
    cases b' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      dsimp only [swapTU]
      conv_rhs => rw [add_zero]
      exact hLHS_dH r0 rfl
    | succ b'' =>
      rw [KBicomplex.totD_succ_succ]
      change (doubleCechBicomplex sX V U).dH r0 (b'' + 1)
          (doubleCechSwapLin sX U V m x r0 (b'' + 1) ⟨by omega⟩) p a' hpa' β α +
        (-1 : ℤ) ^ (r0 + 1) • (doubleCechBicomplex sX V U).dV (r0 + 1) b''
          (doubleCechSwapLin sX U V m x (r0 + 1) b'' ⟨by omega⟩) p a' hpa' β α =
        (swapTDR sX U V m x p a' (b'' + 1) htot β α + swapTV sX U V m x p a' (b'' + 1) htot β α) +
          swapTU sX U V m x p a' (b'' + 1) htot β α
      rw [hLHS_dH r0 rfl]
      congr 1
      have hr0eq : r0 + 1 = p + a' := hpa'd.symm
      dsimp only [swapTU]
      change (-1 : ℤ) ^ (r0 + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
            ((-1 : ℤ) ^ (b'' * a') •
              deRhamSecRes sX
                (le_of_eq (inf_comm (a := V.inter β) (b := U.inter (α ∘ i.succAbove)))) p
                (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β)) =
        (-1 : ℤ) ^ (p + a') • (-1 : ℤ) ^ (b'' * a') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            (∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) p
                (x (p + b'') a' ⟨by omega⟩ p b'' ⟨rfl⟩ (α ∘ i.succAbove) β))
      rw [hr0eq, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
            smul_comm ((-1 : ℤ) ^ i.1) ((-1 : ℤ) ^ (b'' * a'))]

/-- Helper decomposing the RHS of `doubleCechSwap.comm` into `(d_dR, δ_V, δ_U)`. -/
private lemma doubleCechSwap_comm_rhs (U V : FinAffineCover X) (m : ℕ)
    (x : (doubleCechBicomplex sX U V).totObj m)
    (r' b' : ℕ) (hrb' : PLift (r' + b' = m + 1)) (p a' : ℕ) (hpa' : PLift (p + a' = r'))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    doubleCechSwapLin sX U V (m + 1) ((doubleCechBicomplex sX U V).totD m x) r' b' hrb' p a' hpa' β α =
      swapTDR sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTV sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α +
      swapTU sX U V m x p a' b' (by have := hrb'.down; have := hpa'.down; omega) β α := by
  have hrb'd : r' + b' = m + 1 := hrb'.down
  have hpa'd : p + a' = r' := hpa'.down
  have htot : p + a' + b' = m + 1 := by omega
  have htr_x : ∀ {r₁ r₂ a₁ p₁ b₁ : ℕ} (hr : r₁ = r₂)
      (h1 : r₁ + a₁ = m) (h2 : r₂ + a₁ = m) (hp1 : p₁ + b₁ = r₁) (hp2 : p₁ + b₁ = r₂)
      (α₁ : Fin (b₁ + 1) → Fin U.m) (β₁ : Fin (a₁ + 1) → Fin V.m),
      x r₁ a₁ ⟨h1⟩ p₁ b₁ ⟨hp1⟩ α₁ β₁ = x r₂ a₁ ⟨h2⟩ p₁ b₁ ⟨hp2⟩ α₁ β₁ := by
    intro r₁ r₂ a₁ p₁ b₁ hr _ _ _ _ _ _; subst hr; rfl
  have hRHS_dH : ∀ (r0 : ℕ) (hr0 : r0 + 1 = p + b'),
      (doubleCechBicomplex sX U V).dH r0 a' (x r0 a' ⟨by omega⟩) p b' ⟨hr0.symm⟩ α β =
      swapSDR sX U V m x p a' b' htot α β + swapSU sX U V m x p a' b' htot α β := by
    intro r0 hr0
    cases p with
    | zero =>
      cases b' with
      | zero => omega
      | succ b'' =>
        dsimp only [swapSDR, swapSU]
        conv_rhs => rw [zero_add, pow_zero, one_zsmul]
        change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x r0 a' ⟨by omega⟩ 0 b'' ⟨by omega⟩ (α ∘ i.succAbove) β) = _
        refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _
          (htr_x (by omega : r0 = 0 + b'') _ _ _ _ _ _))
    | succ p' =>
      cases b' with
      | zero =>
        dsimp only [swapSDR, swapSU]
        conv_rhs => rw [add_zero]
        change deRhamDiff K _ p' (x r0 a' ⟨by omega⟩ p' 0 ⟨by omega⟩ α β) = _
        exact congrArg _ (htr_x (by omega : r0 = p' + 0) _ _ _ _ _ _)
      | succ b'' =>
        dsimp only [swapSDR, swapSU]
        change deRhamDiff K _ p' (x r0 a' ⟨by omega⟩ p' (b'' + 1) ⟨by omega⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
                (p' + 1) (x r0 a' ⟨by omega⟩ (p' + 1) b'' ⟨by omega⟩ (α ∘ i.succAbove) β) = _
        congr 1
        · exact congrArg _ (htr_x (by omega : r0 = p' + (b'' + 1)) _ _ _ _ _ _)
        · congr 1
          refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _
            (htr_x (by omega : r0 = (p' + 1) + b'') _ _ _ _ _ _))
  change (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        ((doubleCechBicomplex sX U V).totD m x (p + b') a' ⟨by omega⟩ p b' ⟨rfl⟩ α β) = _
  rcases Nat.eq_zero_or_pos (p + b') with hpb0 | hpbpos
  · have hp0 : p = 0 := by omega
    have hb0 : b' = 0 := by omega
    subst hp0; subst hb0
    cases a' with
    | zero => omega
    | succ a'' =>
      rw [KBicomplex.totD_zero_succ]
      dsimp only [swapTDR, swapTV, swapTU]
      conv_rhs => simp only [zero_add, add_zero, zero_mul, pow_zero, one_zsmul]
      simp only [zero_mul, pow_zero, one_zsmul]
      rfl
  · obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p + b' ≠ 0)
    have hpb' : r0 + 1 = p + b' := hr0.symm
    have htr_totD : ∀ (r : ℕ) (hr : r = p + b') (hr1 : r + a' = m + 1) (hr2 : p + b' = r),
        (doubleCechBicomplex sX U V).totD m x r a' ⟨hr1⟩ p b' ⟨hr2⟩ α β =
        (doubleCechBicomplex sX U V).totD m x (p + b') a' ⟨by omega⟩ p b' ⟨rfl⟩ α β := by
      intro r hr _ _; subst hr; rfl
    rw [← htr_totD (r0 + 1) hpb' (by omega) hpb'.symm]
    cases a' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      have hh := hRHS_dH r0 hpb'
      change (-1 : ℤ) ^ (b' * 0) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            ((doubleCechBicomplex sX U V).dH r0 0 (x r0 0 ⟨by omega⟩) p b' ⟨hpb'.symm⟩ α β) = _
      rw [hh, map_add, smul_add]
      dsimp only [swapTV]
      conv_rhs => rw [add_zero]
      congr 1
      · cases p with
        | zero => dsimp only [swapSDR, swapTDR]; rw [map_zero, smul_zero]
        | succ p' => rfl
      · cases b' with
        | zero => dsimp only [swapSU, swapTU]; rw [map_zero, smul_zero]
        | succ b'' =>
          dsimp only [swapSU, swapTU]
          simp only [mul_zero, add_zero, pow_zero, one_zsmul, map_zsmul]
    | succ a'' =>
      rw [KBicomplex.totD_succ_succ]
      have hh := hRHS_dH r0 hpb'
      change (-1 : ℤ) ^ (b' * (a'' + 1)) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
            ((doubleCechBicomplex sX U V).dH r0 (a'' + 1) (x r0 (a'' + 1) ⟨by omega⟩) p b'
                ⟨hpb'.symm⟩ α β +
              (-1 : ℤ) ^ (r0 + 1) • (doubleCechBicomplex sX U V).dV (r0 + 1) a''
                (x (r0 + 1) a'' ⟨by omega⟩) p b' ⟨hpb'.symm⟩ α β) = _
      rw [hh, map_add, map_add, smul_add, smul_add, add_right_comm]
      congr 1
      · congr 1
        · cases p with
          | zero => dsimp only [swapSDR, swapTDR]; rw [map_zero, smul_zero]
          | succ p' => rfl
        · dsimp only [swapTV]
          change (-1 : ℤ) ^ (b' * (a'' + 1)) •
              deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
                ((-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                  deRhamSecRes sX
                    (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                    (x (r0 + 1) a'' ⟨by omega⟩ p b' ⟨hpb'.symm⟩ α (β ∘ j.succAbove))) = _
          have hsum_eq :
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                  (x (r0 + 1) a'' ⟨by omega⟩ p b' ⟨hpb'.symm⟩ α (β ∘ j.succAbove))) =
              (∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
                  (x (p + b') a'' ⟨by omega⟩ p b' ⟨rfl⟩ α (β ∘ j.succAbove))) :=
            Finset.sum_congr rfl fun j _ => congrArg _ (congrArg _
              (htr_x hpb' _ _ _ _ _ _))
          rw [hsum_eq, hpb', map_zsmul, smul_smul, smul_smul, neg_one_pow_swap_V]
      · cases b' with
        | zero => dsimp only [swapSU, swapTU]; rw [map_zero, smul_zero]
        | succ b'' =>
          dsimp only [swapSU, swapTU]
          rw [map_zsmul, smul_smul, smul_smul, neg_one_pow_swap_U]

/-- The swap chain map `Tot(E(U, V)) → Tot(E(V, U))`. -/
def doubleCechSwap (U V : FinAffineCover X) :
    KChainMap (doubleCechBicomplex sX U V).tot (doubleCechBicomplex sX V U).tot where
  f := fun n => match n with
    | Int.ofNat m => doubleCechSwapLin sX U V m
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => LinearMap.ext fun (x : (doubleCechBicomplex sX U V).totObj m) => by
        funext r' b' hrb' p a' hpa' β α
        exact (doubleCechSwap_comm_lhs sX U V m x r' b' hrb' p a' hpa' β α).trans
          (doubleCechSwap_comm_rhs sX U V m x r' b' hrb' p a' hpa' β α).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext r' b' hrb' p a' hpa' β α
      change (0 : deRhamSec sX (V.inter β ⊓ U.inter α) p) =
        (-1 : ℤ) ^ (b' * a') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p 0
      rw [map_zero, smul_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma doubleCechSwap_comp_self (U V : FinAffineCover X) :
    (doubleCechSwap sX V U).comp (doubleCechSwap sX U V) =
      KChainMap.id (doubleCechBicomplex sX U V).tot := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun x => ?_
    funext r b hrb p a hpa α β
    have hrbd : r + b = m := hrb.down
    have hr : p + a = r := hpa.down
    change (-1 : ℤ) ^ (b * a) •
        deRhamSecRes sX (le_of_eq (inf_comm (a := U.inter α) (b := V.inter β))) p
          ((-1 : ℤ) ^ (a * b) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
              (x (p + a) b ⟨by omega⟩ p a ⟨rfl⟩ α β)) = x r b hrb p a hpa α β
    rw [map_zsmul, smul_smul, mul_comm b a, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
    subst hr
    rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma doubleCechSwap_isQuasiIso (U V : FinAffineCover X) :
    (doubleCechSwap sX U V).IsQuasiIso := fun n => by
  have hL : ∀ x, (doubleCechSwap sX V U).mapH n ((doubleCechSwap sX U V).mapH n x) = x := by
    intro x
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX V U) (doubleCechSwap sX U V) n).symm x
    have h2 : (((doubleCechSwap sX V U).comp (doubleCechSwap sX U V)).mapH n) x = x := by
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id]; rfl
    exact h1.trans h2
  have hR : ∀ y, (doubleCechSwap sX U V).mapH n ((doubleCechSwap sX V U).mapH n y) = y := by
    intro y
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX U V) (doubleCechSwap sX V U) n).symm y
    have h2 : (((doubleCechSwap sX U V).comp (doubleCechSwap sX V U)).mapH n) y = y := by
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id]; rfl
    exact h1.trans h2
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

/-- **Canonical Cover-Independence Isomorphism**
`H^n(Tot(C•(U, Ω•))) ≃ₗ[K] H^n(Tot(C•(V, Ω•)))` for any two finite affine covers `U, V`
of a separated `K`-scheme `X`. -/
def coverIso [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (cechDeRhamComplex sX U).H n ≃ₗ[K] (cechDeRhamComplex sX V).H n :=
  ((doubleCechIncl_isQuasiIso sX U V).equiv n).trans
    (((doubleCechSwap_isQuasiIso sX U V).equiv n).trans
      ((doubleCechIncl_isQuasiIso sX V U).equiv n).symm)

/-- Concatenation of `(α : Fin (b+1) → Fin U.m)` and `(ρ ∘ β : Fin (a+1) → Fin U.m)` into
`Fin ((b + a + 1) + 1) → Fin U.m`. -/
private def concatTuple {m a b : ℕ} (α : Fin (b + 1) → Fin m) (γ : Fin (a + 1) → Fin m) :
    Fin ((b + a + 1) + 1) → Fin m :=
  fun k => if h : k.1 < b + 1 then α ⟨k.1, h⟩ else γ ⟨k.1 - (b + 1), by omega⟩

private lemma concatTuple_le {U V : FinAffineCover X} (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j, V.open_ j ≤ U.open_ (ρ j)) {a b : ℕ}
    (β : Fin (a + 1) → Fin V.m) (α : Fin (b + 1) → Fin U.m) :
    V.inter β ⊓ U.inter α ≤ U.inter (concatTuple α (ρ ∘ β)) := by
  refine le_iInf fun k => ?_
  dsimp only [concatTuple]
  split_ifs with hk
  · exact inf_le_right.trans (opensInter_le U.open_ α ⟨k.1, hk⟩)
  · exact inf_le_left.trans ((opensInter_le V.open_ β ⟨k.1 - (b + 1), by omega⟩).trans (hρ _))

private lemma concatTuple_face_left {m a b : ℕ} (α : Fin (b + 2) → Fin m)
    (γ : Fin (a + 1) → Fin m) (i : Fin (b + 2)) :
    concatTuple α γ ∘ (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)).succAbove =
      concatTuple (α ∘ i.succAbove) γ ∘ finCongr (by omega) := by
  funext k
  dsimp only [Function.comp_apply, concatTuple, finCongr, Equiv.coe_fn_mk]
  by_cases hki : k.1 < i.1
  · have hlt_cast : k.castSucc < (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)) := hki
    have hlt_b : k.1 < b + 1 := by omega
    have hlt_b2 : k.1 < b + 1 + 1 := by omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_cast]
    simp only [Fin.val_castSucc, Fin.val_cast, hlt_b2, hlt_b, ↓reduceDIte]
    have hlt_i : (⟨k.1, hlt_b⟩ : Fin (b + 1)).castSucc < i := hki
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_i]
    rfl
  · have hge_cast : (Fin.castLE (by omega) i : Fin ((b + 1 + a + 1) + 1)) ≤ k.castSucc :=
      Nat.le_of_not_lt hki
    rw [Fin.succAbove_of_le_castSucc _ _ hge_cast]
    by_cases hkb : k.1 < b + 1
    · have hkb2 : k.1 + 1 < b + 1 + 1 := by omega
      simp only [Fin.val_succ, Fin.val_cast, hkb2, hkb, ↓reduceDIte]
      have hge_i : i ≤ (⟨k.1, hkb⟩ : Fin (b + 1)).castSucc := Nat.le_of_not_lt hki
      rw [Fin.succAbove_of_le_castSucc _ _ hge_i]
      rfl
    · have hkb2 : ¬ (k.1 + 1 < b + 1 + 1) := by omega
      simp only [Fin.val_succ, Fin.val_cast, hkb2, hkb, ↓reduceDIte]
      congr 1; apply Fin.ext; change k.1 + 1 - (b + 1 + 1) = k.1 - (b + 1); omega

private lemma concatTuple_face_right {m a b : ℕ} (α : Fin (b + 1) → Fin m)
    (γ : Fin (a + 2) → Fin m) (j : Fin (a + 2)) :
    concatTuple α γ ∘
      (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)).succAbove =
      concatTuple α (γ ∘ j.succAbove) := by
  funext k
  dsimp only [Function.comp_apply, concatTuple]
  by_cases hkb : k.1 < b + 1
  · have hlt : k.castSucc < (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) := by
      change k.1 < (b + 1) + j.1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp only [Fin.val_castSucc, hkb, ↓reduceDIte]
  · by_cases hkj : k.1 - (b + 1) < j.1
    · have hlt : k.castSucc < (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) := by
        change k.1 < (b + 1) + j.1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      simp only [Fin.val_castSucc, hkb, ↓reduceDIte]
      have hlt_j : (⟨k.1 - (b + 1), by omega⟩ : Fin (a + 1)).castSucc < j := hkj
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt_j]
      rfl
    · have hge : (⟨(b + 1) + j.1, by omega⟩ : Fin ((b + (a + 1) + 1) + 1)) ≤ k.castSucc := by
        change (b + 1) + j.1 ≤ k.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hkb2 : ¬ (k.1 + 1 < b + 1) := by omega
      simp only [Fin.val_succ, hkb2, hkb, ↓reduceDIte]
      have hge_j : j ≤ (⟨k.1 - (b + 1), by omega⟩ : Fin (a + 1)).castSucc := Nat.le_of_not_lt hkj
      rw [Fin.succAbove_of_le_castSucc _ _ hge_j]
      congr 1; ext; simp only [Fin.val_succ]; omega

private lemma concatTuple_face_zero_left {m a : ℕ} (α : Fin 1 → Fin m)
    (γ : Fin (a + 1) → Fin m) :
    concatTuple α γ ∘ (0 : Fin ((0 + a + 1) + 1)).succAbove = γ ∘ finCongr (by omega) := by
  funext k
  simp only [Function.comp_apply, concatTuple, Fin.succAbove_zero, Fin.val_succ, finCongr,
    Equiv.coe_fn_mk]
  have h : ¬ (k.1 + 1 < 0 + 1) := by omega
  simp only [h, ↓reduceDIte]
  congr 1

private lemma concatTuple_face_zero_right {m b : ℕ} (α : Fin (b + 1) → Fin m)
    (γ : Fin 1 → Fin m) :
    concatTuple α γ ∘ (Fin.last (b + 1) : Fin ((b + 0 + 1) + 1)).succAbove = α := by
  funext k
  simp only [Function.comp_apply, concatTuple, Fin.succAbove_last, Fin.val_castSucc, k.2,
    ↓reduceDIte]

/-- Dependent Čech restriction congruence across an equality of degrees `hq : q₁ = q₂`. -/
private lemma deRhamSecRes_cech_congr_eq {U : FinAffineCover X} {m p q₁ q₂ : ℕ}
    (c : (cechDeRhamBicomplex sX U).totObj m) (h₁ : PLift (p + q₁ = m)) (h₂ : PLift (p + q₂ = m))
    (hq : q₁ = q₂) {α₁ : Fin (q₁ + 1) → Fin U.m} {α₂ : Fin (q₂ + 1) → Fin U.m}
    (hα : α₁ = α₂ ∘ finCongr (by omega))
    {W : X.Opens} (hle₁ : W ≤ U.inter α₁) (hle₂ : W ≤ U.inter α₂) :
    deRhamSecRes sX hle₁ p (c p q₁ h₁ α₁) = deRhamSecRes sX hle₂ p (c p q₂ h₂ α₂) := by
  subst hq
  have hh : h₁ = h₂ := by cases h₁; cases h₂; rfl
  subst hh
  have hα' : α₁ = α₂ := by funext k; simpa using congrFun hα k
  exact deRhamSecRes_cech_congr sX U.open_ (c p q₁ h₁) hα' hle₁ hle₂

/-- Degree-`m + 1 → m` prism homotopy linear map `H : C(U)^{m+1} →ₗ[K] Tot(E(V, U))^m`. -/
def refinementHomotopyLin (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (m : ℕ) :
    (cechDeRhamBicomplex sX U).totObj (m + 1) →ₗ[K] (doubleCechBicomplex sX V U).totObj m where
  toFun c r' b' hrb' p a' hpa' β α :=
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    (-1 : ℤ) ^ (p + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) p
        (c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)))
  map_add' c₁ c₂ := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    change (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₁ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)) +
            c₂ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) =
      (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₁ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) +
      (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c₂ p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β)))
    rw [map_add, smul_add]
  map_smul' k c := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = m := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have htot : p + (b' + a' + 1) = m + 1 := by omega
    change (-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (k • c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))) =
      k • ((-1 : ℤ) ^ (p + b' * a' + b') •
        deRhamSecRes sX (concatTuple_le ρ hρ β α) p
          (c p (b' + a' + 1) ⟨htot⟩ (concatTuple α (ρ ∘ β))))
    rw [map_smul, smul_comm]

/-- Sign helpers for the prism homotopy `refinementHomotopy`. -/
private lemma prism_sgn_dH (p b' a' : ℕ) :
    (-1 : ℤ) ^ (p + b' * a' + b') * (-1 : ℤ) ^ p = (-1 : ℤ) ^ (b' * a' + b') := by
  rw [← pow_add]
  have h1 : p + b' * a' + b' + p = (b' * a' + b') + 2 * p := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma prism_sgn_V (p b' a'' : ℕ) :
    (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p + b' * a'' + b') = (-1 : ℤ) ^ (b' * (a'' + 1)) := by
  rw [← pow_add]
  have h1 : p + (p + b' * a'' + b') = b' * (a'' + 1) + 2 * p := by ring
  rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private lemma prism_sgn_U (p a' b'' : ℕ) :
    (-1 : ℤ) ^ (p + a') * (-1 : ℤ) ^ (p + b'' * a' + b'') =
      -(-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) := by
  rw [← pow_add]
  have h1 : p + a' + (p + b'' * a' + b'') + 1 = ((b'' + 1) * a' + (b'' + 1)) + 2 * p := by ring
  have h2 : (-1 : ℤ) ^ (p + a' + (p + b'' * a' + b'')) * (-1 : ℤ) =
      (-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) := by
    rw [← pow_succ, h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
  linarith

/-- Degree-`n → n - 1` prism homotopy map for `refinementHomotopy`. -/
private def refinementHomotopyMap (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    ∀ n : ℤ, (cechDeRhamComplex sX U).obj n →ₗ[K] (doubleCechBicomplex sX V U).tot.obj (n - 1)
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
      ((doubleCechBicomplex sX V U).tot.objEq
        (Int.add_sub_cancel (Int.ofNat m) 1).symm).toLinearMap.comp
        (refinementHomotopyLin sX U V ρ hρ m)
  | Int.negSucc _ => 0

/-- Top-level helper for the `d_dR` term in `refinementHomotopy` (avoids stuck inline dependent match). -/
private def prismTDR {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m b' a' : ℕ} (c : (cechDeRhamBicomplex sX U).totObj m)
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (p : ℕ) → p + a' + b' = m → deRhamSec sX (V.inter β ⊓ U.inter α) p
  | 0, _ => 0
  | p' + 1, h => (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
        (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β))))

private lemma prism_hDR_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r0 p' a' b' : ℕ} (hr0 : p' + a' = r0) (h : (p' + 1) + a' + b' = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c
        r0 b' ⟨by omega⟩ p' a' ⟨hr0⟩ β α) =
      -prismTDR sX U V ρ hρ c β α (p' + 1) h := by
  subst hr0
  change deRhamDiff K _ p' ((-1 : ℤ) ^ (p' + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) p'
        (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β)))) =
    -((-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
      deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
        (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β)))))
  rw [map_zsmul, ← deRhamMap_diff]
  have h1 : (p' + 1) + b' * a' + b' = (p' + b' * a' + b') + 1 := by ring
  rw [h1, pow_succ, mul_neg_one, neg_smul, neg_neg]

private lemma prism_hV_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r0 p a'' b' : ℕ} (hr0 : p + a'' = r0) (h : p + (a'' + 1) + b' = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a'' + 2) → Fin V.m) (α : Fin (b' + 1) → Fin U.m) :
    (-1 : ℤ) ^ p •
      ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) p
          (refinementHomotopyLin sX U V ρ hρ m' c r0 b' ⟨by omega⟩
            p a'' ⟨hr0⟩ (β ∘ j.succAbove) α) =
      -((-1 : ℤ) ^ (b' * (a'' + 1) + 1) •
        ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
              (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                ⟨(b' + 1) + j.1, by omega⟩)) p
            (c p (b' + (a'' + 1)) ⟨by omega⟩
              (concatTuple α (ρ ∘ β) ∘ (⟨(b' + 1) + j.1, by omega⟩ :
                Fin ((b' + (a'' + 1) + 1) + 1)).succAbove))) := by
  subst hr0
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (-1 : ℤ) ^ p • ((-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) p
        ((-1 : ℤ) ^ (p + b' * a'' + b') •
          deRhamSecRes sX (concatTuple_le ρ hρ (β ∘ j.succAbove) α) p
            (c p (b' + a'' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β ∘ j.succAbove))))) = _
  rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ j.1), smul_smul, prism_sgn_V]
  congr 2
  exact deRhamSecRes_cech_congr sX U.open_ (c p (b' + a'' + 1) ⟨by omega⟩)
    (concatTuple_face_right α (ρ ∘ β) j).symm _ _

private lemma prism_hU_neg {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    {m' r' p a' b'' : ℕ} (hr' : p + a' = r') (h : p + a' + (b'' + 1) = m' + 1)
    (c : (cechDeRhamBicomplex sX U).totObj (m' + 1))
    (β : Fin (a' + 1) → Fin V.m) (α : Fin (b'' + 2) → Fin U.m) :
    (-1 : ℤ) ^ r' •
      ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
          (refinementHomotopyLin sX U V ρ hρ m' c r' b'' ⟨by omega⟩
            p a' ⟨hr'⟩ β (α ∘ i.succAbove)) =
      -((-1 : ℤ) ^ ((b'' + 1) * a' + (b'' + 1)) •
        ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
              (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                (Fin.castLE (by omega) i))) p
            (c p ((b'' + 1) + a') ⟨by omega⟩
              (concatTuple α (ρ ∘ β) ∘ (Fin.castLE (by omega) i).succAbove))) := by
  subst hr'
  rw [← neg_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℤ) ^ (p + a') • ((-1 : ℤ) ^ i.1 •
      deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
        ((-1 : ℤ) ^ (p + b'' * a' + b'') •
          deRhamSecRes sX (concatTuple_le ρ hρ β (α ∘ i.succAbove)) p
            (c p (b'' + a' + 1) ⟨by omega⟩ (concatTuple (α ∘ i.succAbove) (ρ ∘ β))))) = _
  rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ i.1), smul_smul, prism_sgn_U]
  congr 2
  exact (deRhamSecRes_cech_congr_eq sX (p := p) (q₁ := (b'' + 1) + a') (q₂ := b'' + a' + 1)
    c ⟨by omega⟩ ⟨by omega⟩ (by omega) (concatTuple_face_left α (ρ ∘ β) i) _ _).symm

/-- **Prism Homotopy for Refinements:** If `ρ : Fin V.m → Fin U.m` refines `U` (`V_j ≤ U_{ρ j}`),
then `doubleCechIncl V U ∘ refinementMap ρ` and `doubleCechSwap U V ∘ doubleCechIncl U V`
are chain homotopic! -/
def refinementHomotopy (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    KHomotopy
      ((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ))
      ((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)) where
  h := refinementHomotopyMap sX U V ρ hρ
  eq := fun n => match n with
    | Int.negSucc _ => fun _ => rfl
    | Int.ofNat m => fun (c : (cechDeRhamBicomplex sX U).totObj m) => by
      funext r' b' hrb' p a' hpa' β α
      have hrb'd : r' + b' = m := hrb'.down
      have hpa'd : p + a' = r' := hpa'.down
      have htot : p + a' + b' = m := by omega
      have hobjEq_cancel : ∀ {i j : ℤ} (h1 : i = j) (h2 : j = i)
          (x : (doubleCechBicomplex sX V U).tot.obj i),
          (doubleCechBicomplex sX V U).tot.objEq h2
            ((doubleCechBicomplex sX V U).tot.objEq h1 x) = x := by
        intro i j h1 h2 x; subst h1; rfl
      have hdEq_objEq : ∀ {i j k : ℤ} (h1 : i = j) (h2 : j + 1 = k) (h3 : i + 1 = k)
          (x : (doubleCechBicomplex sX V U).tot.obj i),
          (doubleCechBicomplex sX V U).tot.dEq h2
            ((doubleCechBicomplex sX V U).tot.objEq h1 x) =
          (doubleCechBicomplex sX V U).tot.dEq h3 x := by
        intro i j k h1 h2 h3 x; subst h1; subst h2; rfl
      -- Helper splitting `∑_{k : Fin (b' + a' + 2)}` into `i : Fin (b' + 1)` and `j : Fin (a' + 1)`
      have hsum_split :
          ∀ (g : Fin ((b' + a' + 1) + 1) → deRhamSec sX (V.inter β ⊓ U.inter α) p),
            ∑ k : Fin ((b' + a' + 1) + 1), g k =
              (∑ i : Fin (b' + 1), g (Fin.castLE (by omega) i)) +
              (∑ j : Fin (a' + 1), g ⟨(b' + 1) + j.1, by omega⟩) := by
        intro g
        let e : Fin (b' + 1) ⊕ Fin (a' + 1) ≃ Fin ((b' + a' + 1) + 1) :=
          finSumFinEquiv.trans (finCongr (by omega))
        rw [← Fintype.sum_equiv e (fun z => g (e z)) g (fun _ => rfl), Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (by simp [e]))
        · refine Finset.sum_congr rfl fun j _ => congrArg g (Fin.ext (by simp [e]))
      -- 1. Evaluate `H(d c)` at `(p, a', b')`:
      let tDR : deRhamSec sX (V.inter β ⊓ U.inter α) p :=
        prismTDR sX U V ρ hρ c β α p htot
      let tLeft : deRhamSec sX (V.inter β ⊓ U.inter α) p :=
        (-1 : ℤ) ^ (b' * a' + b') •
          ∑ i : Fin (b' + 1), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
                (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                  (Fin.castLE (by omega) i))) p
              (c p (b' + a') ⟨by omega⟩
                (concatTuple α (ρ ∘ β) ∘ (Fin.castLE (by omega) i).succAbove))
      let tRight : deRhamSec sX (V.inter β ⊓ U.inter α) p :=
        (-1 : ℤ) ^ (b' * a' + 1) •
          ∑ j : Fin (a' + 1), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX ((concatTuple_le ρ hρ β α).trans
                (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β))
                  ⟨(b' + 1) + j.1, by omega⟩)) p
              (c p (b' + a') ⟨by omega⟩
                (concatTuple α (ρ ∘ β) ∘ (⟨(b' + 1) + j.1, by omega⟩ :
                  Fin ((b' + a' + 1) + 1)).succAbove))
      have hHd :
          ((doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
              ((cechDeRhamComplex sX U).d (Int.ofNat m) c))) r' b' hrb' p a' hpa' β α =
          tDR + tLeft + tRight := by
        have hcancel :
            (doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
              (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
                ((cechDeRhamComplex sX U).d (Int.ofNat m) c)) =
            refinementHomotopyLin sX U V ρ hρ m ((cechDeRhamBicomplex sX U).totD m c) :=
          hobjEq_cancel (Int.add_sub_cancel (Int.ofNat m) 1).symm
            (add_sub_cancel_right (Int.ofNat m) 1) _
        rw [hcancel]
        have hcech_split :
            (-1 : ℤ) ^ (p + b' * a' + b') • (-1 : ℤ) ^ p •
              deRhamSecRes sX (concatTuple_le ρ hρ β α) p
                (cechDiff sX U.open_ p (b' + a') (c p (b' + a') ⟨by omega⟩)
                  (concatTuple α (ρ ∘ β))) = tLeft + tRight := by
          rw [smul_smul, prism_sgn_dH]
          change (-1 : ℤ) ^ (b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) p
              (∑ k : Fin ((b' + a' + 1) + 1), (-1 : ℤ) ^ k.1 •
                deRhamSecRes sX (opensInter_le_face U.open_ (concatTuple α (ρ ∘ β)) k) p
                  (c p (b' + a') ⟨by omega⟩ (concatTuple α (ρ ∘ β) ∘ k.succAbove))) = _
          rw [map_sum]
          simp_rw [map_zsmul, deRhamSecRes_comp_apply]
          rw [hsum_split, smul_add]
          congr 1
          dsimp only [tRight]
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
          have h2 : b' * a' + b' + (b' + 1 + j.1) = (b' * a' + 1 + j.1) + 2 * b' := by ring
          rw [h2, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
        dsimp only [refinementHomotopyLin, LinearMap.coe_mk, AddHom.coe_mk]
        cases p with
        | zero =>
          change (-1 : ℤ) ^ (0 + b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) 0
              ((cechDeRhamBicomplex sX U).totD m c 0 (b' + a' + 1) ⟨by omega⟩
                (concatTuple α (ρ ∘ β))) =
            0 + tLeft + tRight
          conv_rhs => rw [zero_add]
          rw [KBicomplex.totD_zero_succ]
          change (-1 : ℤ) ^ (0 + b' * a' + b') • deRhamSecRes sX (concatTuple_le ρ hρ β α) 0
              (cechDiff sX U.open_ 0 (b' + a') (c 0 (b' + a') ⟨by omega⟩)
                (concatTuple α (ρ ∘ β))) = tLeft + tRight
          simpa using hcech_split
        | succ p' =>
          change (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
              deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
                ((cechDeRhamBicomplex sX U).totD m c (p' + 1) (b' + a' + 1) ⟨by omega⟩
                  (concatTuple α (ρ ∘ β))) = _
          rw [KBicomplex.totD_succ_succ]
          change (-1 : ℤ) ^ ((p' + 1) + b' * a' + b') •
              deRhamSecRes sX (concatTuple_le ρ hρ β α) (p' + 1)
                (deRhamDiff K _ p' (c p' (b' + a' + 1) ⟨by omega⟩ (concatTuple α (ρ ∘ β))) +
                  (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) (b' + a')
                    (c (p' + 1) (b' + a') ⟨by omega⟩) (concatTuple α (ρ ∘ β))) = _
          rw [map_add, map_zsmul, smul_add, add_assoc tDR tLeft tRight]
          exact congrArg (tDR + ·) hcech_split
      -- 2. Evaluate `d'(H c)` at `(p, a', b')` — it equals `-tDR + (-tRight if a'>0) + (-tLeft if b'>0)`!
      have hdH :
          ((doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m) c)) r' b' hrb' p a' hpa' β α =
          (-tDR) +
          (if a' = 0 then 0 else -tRight) +
          (if b' = 0 then 0 else -tLeft) := by
        cases m with
        | zero =>
          have hp0 : p = 0 := by omega
          have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst hp0; subst ha0; subst hb0
          change (0 : deRhamSec sX (V.inter β ⊓ U.inter α) 0) = (-0) + 0 + 0
          simp
        | succ m' =>
          have hstep :
              (doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1)
                (refinementHomotopyMap sX U V ρ hρ (Int.ofNat (m' + 1)) c) =
              (doubleCechBicomplex sX V U).totD m' (refinementHomotopyLin sX U V ρ hρ m' c) :=
            hdEq_objEq (Int.add_sub_cancel (Int.ofNat m') 1).symm
              (sub_add_cancel (Int.ofNat (m' + 1)) 1) rfl _
          rw [hstep]
          -- Combine `dH` (`d_dR` + `δ_V`) and `dV` (`δ_U`) across cases of `(r', b')`:
          cases r' with
          | zero =>
            have hp0 : p = 0 := by omega
            have ha0 : a' = 0 := by omega
            subst hp0; subst ha0
            cases b' with
            | zero => omega
            | succ b'' =>
              rw [KBicomplex.totD_zero_succ]
              have hU := prism_hU_neg sX U V ρ hρ (r' := 0) rfl htot c β α
              change ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) 0
                    (refinementHomotopyLin sX U V ρ hρ m' c 0 b'' ⟨by omega⟩ 0 0 hpa' β
                      (α ∘ i.succAbove)) = _
              simpa [tDR, prismTDR, tLeft, tRight] using hU
          | succ r0 =>
            have hr0eq : p + a' = r0 + 1 := hpa'd
            cases b' with
            | zero =>
              rw [KBicomplex.totD_succ_zero]
              simp only [↓reduceIte, add_zero]
              cases p with
              | zero =>
                cases a' with
                | zero => omega
                | succ a'' =>
                  have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  rw [pow_zero, one_zsmul] at hV
                  change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                      deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
                        (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩ 0 a'' ⟨by omega⟩
                          (β ∘ j.succAbove) α) = -tDR + -tRight
                  dsimp only [tDR, prismTDR, tRight]
                  conv_rhs => rw [neg_zero, zero_add]
                  exact hV
              | succ p' =>
                cases a' with
                | zero =>
                  have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                      p' 0 ⟨by omega⟩ β α) = -tDR + 0
                  conv_rhs => rw [add_zero]
                  exact hDR
                | succ a'' =>
                  have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                  change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                        p' (a'' + 1) ⟨by omega⟩ β α) +
                      (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                        deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
                          (p' + 1) (refinementHomotopyLin sX U V ρ hρ m' c r0 0 ⟨by omega⟩
                            (p' + 1) a'' ⟨by omega⟩ (β ∘ j.succAbove) α) =
                    -tDR + -tRight
                  rw [hDR, hV]
            | succ b'' =>
              rw [KBicomplex.totD_succ_succ]
              have hU := prism_hU_neg sX U V ρ hρ (r' := r0 + 1) hr0eq htot c β α
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              change (doubleCechBicomplex sX V U).dH r0 (b'' + 1)
                    (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩) p a' hpa' β α +
                  (-1 : ℤ) ^ (r0 + 1) • ∑ i : Fin (b'' + 2), (-1 : ℤ) ^ i.1 •
                    deRhamSecRes sX (inf_le_inf_left (V.inter β) (opensInter_le_face U.open_ α i)) p
                      (refinementHomotopyLin sX U V ρ hρ m' c (r0 + 1) b'' ⟨by omega⟩
                        p a' hpa' β (α ∘ i.succAbove)) =
                (-tDR + if a' = 0 then 0 else -tRight) + -tLeft
              rw [hU]
              congr 1
              cases p with
              | zero =>
                cases a' with
                | zero => omega
                | succ a'' =>
                  have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  change ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                      deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j)) 0
                        (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩ 0 a''
                          ⟨by omega⟩ (β ∘ j.succAbove) α) = _
                  simpa [tDR, prismTDR, tRight] using hV
              | succ p' =>
                cases a' with
                | zero =>
                  have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1)
                      ⟨by omega⟩ p' 0 ⟨by omega⟩ β α) = -tDR + 0
                  conv_rhs => rw [add_zero]
                  exact hDR
                | succ a'' =>
                  have hDR := prism_hDR_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  have hV := prism_hV_neg sX U V ρ hρ (r0 := r0) (by omega) htot c β α
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                  change deRhamDiff K _ p' (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1)
                        ⟨by omega⟩ p' (a'' + 1) ⟨by omega⟩ β α) +
                      (-1 : ℤ) ^ (p' + 1) • ∑ j : Fin (a'' + 2), (-1 : ℤ) ^ j.1 •
                        deRhamSecRes sX (inf_le_inf_right (U.inter α) (opensInter_le_face V.open_ β j))
                          (p' + 1) (refinementHomotopyLin sX U V ρ hρ m' c r0 (b'' + 1) ⟨by omega⟩
                            (p' + 1) a'' ⟨by omega⟩ (β ∘ j.succAbove) α) =
                    -tDR + -tRight
                  rw [hDR, hV]
      -- 3. Combine `hdH + hHd` and match `f₁ - f₂`!
      have hsum_rhs :
          (((doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m) c)) +
          ((doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
              ((cechDeRhamComplex sX U).d (Int.ofNat m) c)))) r' b' hrb' p a' hpa' β α =
          (if b' = 0 then tLeft else 0) + (if a' = 0 then tRight else 0) := by
        change ((doubleCechBicomplex sX V U).tot.dEq (sub_add_cancel (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m) c)) r' b' hrb' p a' hpa' β α +
          ((doubleCechBicomplex sX V U).tot.objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (refinementHomotopyMap sX U V ρ hρ (Int.ofNat m + 1)
              ((cechDeRhamComplex sX U).d (Int.ofNat m) c))) r' b' hrb' p a' hpa' β α = _
        rw [hdH, hHd]
        cases a' <;> cases b' <;> simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false] <;> abel
      -- 4. Identify `f₁` (`b' = 0` gives `tLeft`) and `f₂` (`a' = 0` gives `-tRight`)!
      have hf1 :
          (((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ)).f (Int.ofNat m) c)
            r' b' hrb' p a' hpa' β α =
          if b' = 0 then tLeft else 0 := by
        cases b' with
        | succ b'' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
        | zero =>
          simp only [↓reduceIte]
          have hr'm : r' = m := by omega
          subst hr'm
          change deRhamSecRes sX inf_le_left p
              ((refinementMap sX U V ρ hρ).f (Int.ofNat r') c p a' hpa' β) = tLeft
          rw [refinementMap_apply]
          have hcomp := deRhamSecRes_comp_apply sX
            (inf_le_left (a := V.inter β) (b := U.inter α))
            ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
              V.inter β ≤ opensInter U.open_ (ρ ∘ β))
            p (c p a' hpa' (ρ ∘ β))
          refine hcomp.trans ?_
          dsimp only [tLeft]
          rw [Fin.sum_univ_one]
          simp only [zero_mul, add_zero, pow_zero, one_zsmul, Fin.val_zero]
          exact (deRhamSecRes_cech_congr_eq sX c ⟨by omega⟩ ⟨by omega⟩ (by omega)
            (concatTuple_face_zero_left α (ρ ∘ β)) _ _).symm
      have hf2 :
          (((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)).f (Int.ofNat m) c)
            r' b' hrb' p a' hpa' β α =
          if a' = 0 then -tRight else 0 := by
        cases a' with
        | succ a'' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          change (-1 : ℤ) ^ (b' * (a'' + 1)) •
              deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p 0 = 0
          rw [map_zero, smul_zero]
        | zero =>
          simp only [↓reduceIte]
          have hpr' : p = r' := by omega
          subst hpr'
          have hm : p + b' = m := by omega
          subst hm
          change (-1 : ℤ) ^ (b' * 0) •
              deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
                (deRhamSecRes sX inf_le_left p (c p b' ⟨rfl⟩ α)) = -tRight
          rw [mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
          dsimp only [tRight]
          rw [Fin.sum_univ_one]
          simp only [mul_zero, zero_add, pow_one, Fin.val_zero, pow_zero, one_zsmul, neg_smul,
            neg_neg]
          have hlast : (⟨b' + 1 + 0, by omega⟩ : Fin ((b' + 0 + 1) + 1)) = Fin.last (b' + 1) :=
            Fin.ext (by simp)
          have hface : concatTuple α (ρ ∘ β) ∘ (⟨b' + 1 + 0, by omega⟩ :
              Fin ((b' + 0 + 1) + 1)).succAbove = α := by
            rw [hlast]; exact concatTuple_face_zero_right α (ρ ∘ β)
          exact (deRhamSecRes_cech_congr sX U.open_ (c p b' ⟨rfl⟩) hface _ _).symm
      change (((doubleCechIncl sX V U).comp (refinementMap sX U V ρ hρ)).f (Int.ofNat m) c)
          r' b' hrb' p a' hpa' β α -
        (((doubleCechSwap sX U V).comp (doubleCechIncl sX U V)).f (Int.ofNat m) c)
          r' b' hrb' p a' hpa' β α = _
      rw [hf1, hf2, hsum_rhs]
      cases a' <;> cases b' <;> simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false] <;> abel

/-- **Refinement-Cover Consistency:** Any refinement map `ρ : V → U` induces the canonical
cover-independence isomorphism `coverIso sX U V` on cohomology! -/
theorem refinementMap_mapH_eq_coverIso [X.IsSeparated] (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (n : ℤ) :
    (refinementMap sX U V ρ hρ).mapH n = (coverIso sX U V n).toLinearMap := by
  have hH := (refinementHomotopy sX U V ρ hρ).mapH_eq n
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hH
  refine LinearMap.ext fun x => ?_
  apply (doubleCechIncl_isQuasiIso sX V U n).1
  have hx := LinearMap.congr_fun hH x
  simp only [LinearMap.comp_apply] at hx
  rw [hx]
  change (doubleCechSwap sX U V).mapH n ((doubleCechIncl sX U V).mapH n x) =
    (doubleCechIncl_isQuasiIso sX V U).equiv n
      (((doubleCechIncl_isQuasiIso sX V U).equiv n).symm
        ((doubleCechSwap sX U V).mapH n ((doubleCechIncl sX U V).mapH n x)))
  exact ((doubleCechIncl_isQuasiIso sX V U).equiv n).apply_symm_apply _ |>.symm

lemma coverIso_self [X.IsSeparated] (U : FinAffineCover X) (n : ℤ) :
    coverIso sX U U n = LinearEquiv.refl K _ := by
  ext x
  have h := LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sX U U id (fun _ => le_refl _) n) x
  rw [refinementMap_id, KChainMap.mapH_id] at h
  exact h.symm

lemma coverIso_symm [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).symm = coverIso sX V U n := by
  ext y
  apply (coverIso sX U V n).injective
  rw [LinearEquiv.apply_symm_apply]
  -- Unfold both `coverIso`s via `doubleCechSwap_comp_self`!
  simp only [coverIso, LinearEquiv.trans_apply]
  have hL : (doubleCechSwap sX U V).mapH n ((doubleCechSwap sX V U).mapH n
      ((doubleCechIncl sX V U).mapH n y)) = (doubleCechIncl sX V U).mapH n y := by
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX U V) (doubleCechSwap sX V U) n).symm
      ((doubleCechIncl sX V U).mapH n y)
    rw [doubleCechSwap_comp_self, KChainMap.mapH_id] at h1
    exact h1
  change y = ((doubleCechIncl_isQuasiIso sX V U).equiv n).symm
      ((doubleCechSwap sX U V).mapH n
        (((doubleCechIncl_isQuasiIso sX U V).equiv n)
          (((doubleCechIncl_isQuasiIso sX U V).equiv n).symm
            ((doubleCechSwap sX V U).mapH n ((doubleCechIncl sX V U).mapH n y)))))
  rw [LinearEquiv.apply_symm_apply, hL]
  exact (((doubleCechIncl_isQuasiIso sX V U).equiv n).symm_apply_apply y).symm

/-- Right-cover refinement chain map `Tot(E(A, B)) → Tot(E(A, R))` for a refinement `ρ : R → B`. -/
private def doubleCechMapRightLin {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) (m : ℕ) :
    (doubleCechBicomplex sX A B).totObj m →ₗ[K] (doubleCechBicomplex sX A R).totObj m where
  toFun x r b hrb p a hpa α γ :=
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p (x r b hrb p a hpa α (ρ ∘ γ))
  map_add' _ _ := by funext r b hrb p a hpa α γ; exact map_add _ _ _
  map_smul' k _ := by
    funext r b hrb p a hpa α γ
    exact map_smul (deRhamSecRes sX (inf_le_inf_left (A.inter α)
      (le_iInf fun j => (opensInter_le R.open_ γ j).trans (hρ (γ j)))) p) k _

private def doubleCechMapRight {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    KChainMap (doubleCechBicomplex sX A B).tot (doubleCechBicomplex sX A R).tot where
  f := fun d => match d with
    | Int.ofNat m => doubleCechMapRightLin sX A B R ρ hρ m
    | Int.negSucc _ => 0
  comm := fun d => match d with
    | Int.ofNat m => LinearMap.ext fun (x : (doubleCechBicomplex sX A B).totObj m) => by
      funext r b hrb p a hpa α γ
      have hrbd : r + b = m + 1 := hrb.down
      have hpad : p + a = r := hpa.down
      have hinterR : ∀ {b' : ℕ} (γ' : Fin (b' + 1) → Fin R.m), R.inter γ' ≤ B.inter (ρ ∘ γ') :=
        fun γ' => le_iInf fun k => (opensInter_le R.open_ γ' k).trans (hρ (γ' k))
      change (doubleCechBicomplex sX A R).totD m (doubleCechMapRightLin sX A B R ρ hρ m x)
          r b hrb p a hpa α γ =
        deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
          ((doubleCechBicomplex sX A B).totD m x r b hrb p a hpa α (ρ ∘ γ))
      cases r with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          change ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (A.inter α) (opensInter_le_face R.open_ γ j)) p
                (deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR (γ ∘ j.succAbove))) p
                  (x 0 b' ⟨by omega⟩ p a hpa α (ρ ∘ γ ∘ j.succAbove))) =
            deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
              (∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face B.open_ (ρ ∘ γ) j)) p
                  (x 0 b' ⟨by omega⟩ p a hpa α ((ρ ∘ γ) ∘ j.succAbove)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]; rfl
      | succ r0 =>
        have hcommDH :
            (doubleCechBicomplex sX A R).dH r0 b (doubleCechMapRightLin sX A B R ρ hρ m x r0 b ⟨by omega⟩)
                p a hpa α γ =
            deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
              ((doubleCechBicomplex sX A B).dH r0 b (x r0 b ⟨by omega⟩) p a hpa α (ρ ∘ γ)) := by
          cases p with
          | zero =>
            cases a with
            | zero =>
              change (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) 0) =
                deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) 0 0
              exact (map_zero _).symm
            | succ a' =>
              change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX
                    (inf_le_inf_right (R.inter γ) (opensInter_le_face A.open_ α i)) 0
                    (deRhamSecRes sX
                      (inf_le_inf_left (A.inter (α ∘ i.succAbove)) (hinterR γ)) 0
                      (x r0 b ⟨by omega⟩ 0 a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ))) =
                deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) 0
                  (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                    deRhamSecRes sX
                      (inf_le_inf_right (B.inter (ρ ∘ γ)) (opensInter_le_face A.open_ α i)) 0
                      (x r0 b ⟨by omega⟩ 0 a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ)))
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => by
                rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
          | succ p' =>
            cases a with
            | zero => exact (deRhamMap_diff _ p' _).symm
            | succ a' =>
              change deRhamDiff K _ p'
                  (deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p'
                    (x r0 b ⟨by omega⟩ p' (a' + 1) ⟨by omega⟩ α (ρ ∘ γ))) +
                  (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                    deRhamSecRes sX
                      (inf_le_inf_right (R.inter γ) (opensInter_le_face A.open_ α i)) (p' + 1)
                      (deRhamSecRes sX
                        (inf_le_inf_left (A.inter (α ∘ i.succAbove)) (hinterR γ)) (p' + 1)
                        (x r0 b ⟨by omega⟩ (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ))) =
                deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) (p' + 1)
                  (deRhamDiff K _ p' (x r0 b ⟨by omega⟩ p' (a' + 1) ⟨by omega⟩ α (ρ ∘ γ)) +
                  (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                    deRhamSecRes sX
                      (inf_le_inf_right (B.inter (ρ ∘ γ)) (opensInter_le_face A.open_ α i))
                      (p' + 1)
                      (x r0 b ⟨by omega⟩ (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ)))
              rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
              congr 2
              refine Finset.sum_congr rfl fun i _ => by
                rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
        cases b with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          exact hcommDH
        | succ b' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
          change (doubleCechBicomplex sX A R).dH r0 (b' + 1)
                (doubleCechMapRightLin sX A B R ρ hρ m x r0 (b' + 1) ⟨by omega⟩) p a hpa α γ +
              (-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face R.open_ γ j)) p
                  (deRhamSecRes sX
                    (inf_le_inf_left (A.inter α) (hinterR (γ ∘ j.succAbove))) p
                    (x (r0 + 1) b' ⟨by omega⟩ p a hpa α (ρ ∘ γ ∘ j.succAbove))) =
            deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
              ((doubleCechBicomplex sX A B).dH r0 (b' + 1) (x r0 (b' + 1) ⟨by omega⟩) p a hpa α
                  (ρ ∘ γ) +
              (-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face B.open_ (ρ ∘ γ) j)) p
                  (x (r0 + 1) b' ⟨by omega⟩ p a hpa α ((ρ ∘ γ) ∘ j.succAbove)))
          rw [map_add, hcommDH, map_zsmul, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]; rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext r b hrb p a hpa α γ
      change (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) p) =
        deRhamSecRes sX (inf_le_inf_left (A.inter α)
          (le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k)))) p 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma doubleCechMapRight_comp_incl {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    (doubleCechMapRight sX A B R ρ hρ).comp (doubleCechIncl sX A B) = doubleCechIncl sX A R := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX A).totObj m) => ?_
    funext r b hrb p a hpa α γ
    have hrbd : r + b = m := hrb.down
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    cases b with
    | succ b' =>
      change deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p 0 =
        (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) p)
      exact map_zero _
    | zero =>
      have hrm : r = m := by omega
      subst hrm
      change deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
          (deRhamSecRes sX (inf_le_left (a := A.inter α) (b := B.inter (ρ ∘ γ))) p
            (c p a hpa α)) =
        deRhamSecRes sX (inf_le_left (a := A.inter α) (b := R.inter γ)) p
          (c p a hpa α)
      rw [deRhamSecRes_comp_apply]

private lemma doubleCechMapLeft_comp_incl {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    (((doubleCechSwap sX A R).comp (doubleCechMapRight sX A B R ρ hρ)).comp
        (doubleCechSwap sX B A)).comp (doubleCechIncl sX B A) =
      (doubleCechIncl sX R A).comp (refinementMap sX B R ρ hρ) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX B).totObj m) => ?_
    funext r b hrb p a hpa γ α
    have hrbd : r + b = m := hrb.down
    have hpad : p + a = r := hpa.down
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    cases b with
    | succ b' =>
      change (-1 : ℤ) ^ ((b' + 1) * a) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := R.inter γ) (b := A.inter α))) p
            (deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
              ((-1 : ℤ) ^ (a * (b' + 1)) •
                deRhamSecRes sX (le_of_eq (inf_comm (a := A.inter α) (b := B.inter (ρ ∘ γ)))) p
                  (0 : deRhamSec sX (B.inter (ρ ∘ γ) ⊓ A.inter α) p))) = 0
      simp only [map_zero, smul_zero]
    | zero =>
      have hrm : r = m := by omega
      subst hrm
      have hm_pa : p + a = r := hpad
      -- In `doubleCechSwap B A`, `doubleCechIncl B A` is evaluated at `(p + a, 0)` where `p + a = r`!
      subst hm_pa
      change (-1 : ℤ) ^ (0 * a) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := R.inter γ) (b := A.inter α))) p
            (deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
              ((-1 : ℤ) ^ (a * 0) •
                deRhamSecRes sX (le_of_eq (inf_comm (a := A.inter α) (b := B.inter (ρ ∘ γ)))) p
                  (deRhamSecRes sX (inf_le_left (a := B.inter (ρ ∘ γ)) (b := A.inter α)) p
                    (c p a ⟨rfl⟩ (ρ ∘ γ))))) =
        deRhamSecRes sX (inf_le_left (a := R.inter γ) (b := A.inter α)) p
          ((refinementMap sX B R ρ hρ).f (Int.ofNat (p + a)) c p a ⟨rfl⟩ γ)
      rw [refinementMap_apply]
      have hRcomp := deRhamSecRes_comp_apply sX
        (inf_le_left (a := R.inter γ) (b := A.inter α))
        ((le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))) :
          R.inter γ ≤ opensInter B.open_ (ρ ∘ γ))
        p (c p a ⟨rfl⟩ (ρ ∘ γ))
      refine Eq.trans ?_ hRcomp.symm
      simp only [zero_mul, mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
      rfl

/-- **Transitive Cocycle Law for Cover Independence:**
`(coverIso U V).trans (coverIso V W) = coverIso U W`. -/
theorem coverIso_trans [X.IsSeparated] (U V W : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (coverIso sX V W n) = coverIso sX U W n := by
  let R : FinAffineCover X := (U.interCover V).interCover W
  let pU : Fin R.m → Fin U.m := fun k => U.interCoverLeft V ((U.interCover V).interCoverLeft W k)
  let pV : Fin R.m → Fin V.m := fun k => U.interCoverRight V ((U.interCover V).interCoverLeft W k)
  let pW : Fin R.m → Fin W.m := fun k => (U.interCover V).interCoverRight W k
  have hpU : ∀ k, R.open_ k ≤ U.open_ (pU k) := fun k =>
    ((U.interCover V).interCoverLeft_le W k).trans (U.interCoverLeft_le V _)
  have hpV : ∀ k, R.open_ k ≤ V.open_ (pV k) := fun k =>
    ((U.interCover V).interCoverLeft_le W k).trans (U.interCoverRight_le V _)
  have hpW : ∀ k, R.open_ k ≤ W.open_ (pW k) := fun k =>
    (U.interCover V).interCoverRight_le W k
  have hpost : ∀ (A B : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
      (hρ : ∀ k, R.open_ k ≤ B.open_ (ρ k)),
      (refinementMap sX B R ρ hρ).mapH n ∘ₗ (coverIso sX A B n).toLinearMap =
        (coverIso sX A R n).toLinearMap := by
    intro A B ρ hρ
    let mapR1 := doubleCechMapRight sX A B R ρ hρ
    let mapR2 := ((doubleCechSwap sX A R).comp mapR1).comp (doubleCechSwap sX B A)
    have hsq1 := doubleCechMapRight_comp_incl sX A B R ρ hρ
    have hsq2 := doubleCechMapLeft_comp_incl sX A B R ρ hρ
    refine LinearMap.ext fun x => ?_
    apply (doubleCechIncl_isQuasiIso sX R A n).1
    have h2 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hsq2)
      ((coverIso sX A B n) x)
    rw [KChainMap.mapH_comp (ψ := mapR2) (φ := doubleCechIncl sX B A),
        KChainMap.mapH_comp (ψ := doubleCechIncl sX R A) (φ := refinementMap sX B R ρ hρ)] at h2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 ⊢
    rw [← h2]
    have hcov : (doubleCechIncl sX B A).mapH n (coverIso sX A B n x) =
        (doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x) :=
      ((doubleCechIncl_isQuasiIso sX B A).equiv n).apply_symm_apply _
    rw [hcov]
    have hm2 : mapR2.mapH n ((doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x)) =
        (doubleCechSwap sX A R).mapH n (mapR1.mapH n ((doubleCechIncl sX A B).mapH n x)) := by
      have hc := KChainMap.mapH_comp (doubleCechSwap sX A R) mapR1 n
      have hc2 := KChainMap.mapH_comp ((doubleCechSwap sX A R).comp mapR1) (doubleCechSwap sX B A) n
      change (((doubleCechSwap sX A R).comp mapR1).comp (doubleCechSwap sX B A)).mapH n
          ((doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x)) = _
      rw [hc2, hc]
      simp only [LinearMap.comp_apply]
      have hid := LinearMap.congr_fun
        (KChainMap.mapH_comp (doubleCechSwap sX B A) (doubleCechSwap sX A B) n).symm
        ((doubleCechIncl sX A B).mapH n x)
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id] at hid
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
      rw [hid]
    have h1 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hsq1) x
    rw [KChainMap.mapH_comp] at h1
    simp only [LinearMap.comp_apply] at h1
    rw [hm2, h1]
    exact (((doubleCechIncl_isQuasiIso sX R A).equiv n).apply_symm_apply _).symm
  -- Now cancel the bijection `(refinementMap W R pW).mapH n`!
  ext x
  apply (coverIso sX W R n).injective
  have hW_eq := refinementMap_mapH_eq_coverIso sX W R pW hpW n
  have hV_eq := refinementMap_mapH_eq_coverIso sX V R pV hpV n
  have h1 := LinearMap.congr_fun (hpost V W pW hpW) (coverIso sX U V n x)
  have h2 := LinearMap.congr_fun (hpost U V pV hpV) x
  have h3 := LinearMap.congr_fun (hpost U W pW hpW) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h1 h2 h3 ⊢
  rw [hW_eq] at h1 h3
  rw [hV_eq] at h2
  exact h1.trans (h2.trans h3.symm)

/-! ## Part 5: Canonical `H_dR` and Functorial Pullback -/

/-- Canonical algebraic de Rham cohomology `H^n_{dR}(X/K)` of a separated `K`-scheme admitting
a finite affine cover (cover-independent via `coverIso`). -/
def H_dR {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : Type u :=
  (cechDeRhamComplex sX (Classical.choice hX)).H n

instance H_dR.addCommGroup {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : AddCommGroup (H_dR sX hX n) :=
  inferInstanceAs (AddCommGroup ((cechDeRhamComplex sX (Classical.choice hX)).H n))

instance H_dR.module {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : Module K (H_dR sX hX n) :=
  inferInstanceAs (Module K ((cechDeRhamComplex sX (Classical.choice hX)).H n))

/-- Canonical identification of `H^n(Tot(C•(U, Ω•)))` with `H_dR sX hX n` for any finite affine
cover `U`. -/
def H_dR_equiv {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (U : FinAffineCover X) (n : ℤ) :
    (cechDeRhamComplex sX U).H n ≃ₗ[K] H_dR sX hX n :=
  coverIso sX U (Classical.choice hX) n

lemma H_dR_equiv_comp_coverIso {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (H_dR_equiv sX hX V n) = H_dR_equiv sX hX U n :=
  coverIso_trans sX U V (Classical.choice hX) n

/-- Any two pairs of compatible covers `(U₁, V₁, ρ₁)` and `(U₂, V₂, ρ₂)` for a `K`-morphism
`f : X ⟶ Y` induce the exact same pullback map `H_dR sY hY n →ₗ[K] H_dR sX hX n`! -/
theorem pullbackChainMap_wellDefined {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y)
    (ρ₁ : Fin U₁.m → Fin V₁.m) (hρ₁ : ∀ i, U₁.open_ i ≤ f ⁻¹ᵁ V₁.open_ (ρ₁ i))
    (ρ₂ : Fin U₂.m → Fin V₂.m) (hρ₂ : ∀ i, U₂.open_ i ≤ f ⁻¹ᵁ V₂.open_ (ρ₂ i)) (n : ℤ) :
    (H_dR_equiv sX hX U₁ n).toLinearMap ∘ₗ (pullbackChainMap hf U₁ V₁ ρ₁ hρ₁).mapH n ∘ₗ
        (H_dR_equiv sY hY V₁ n).symm.toLinearMap =
      (H_dR_equiv sX hX U₂ n).toLinearMap ∘ₗ (pullbackChainMap hf U₂ V₂ ρ₂ hρ₂).mapH n ∘ₗ
        (H_dR_equiv sY hY V₂ n).symm.toLinearMap := by
  -- Pass to common refinements `U := U₁ ∩ U₂` and `V := V₁ ∩ V₂`!
  let U : FinAffineCover X := U₁.interCover U₂
  let V : FinAffineCover Y := V₁.interCover V₂
  let ρ : Fin U.m → Fin V.m := fun k =>
    finProdFinEquiv (ρ₁ (U₁.interCoverLeft U₂ k), ρ₂ (U₁.interCoverRight U₂ k))
  have hρ : ∀ k, U.open_ k ≤ f ⁻¹ᵁ V.open_ (ρ k) := by
    intro k x hx
    change f x ∈ V₁.open_ (finProdFinEquiv.symm (ρ k)).1 ⊓ V₂.open_ (finProdFinEquiv.symm (ρ k)).2
    have hsymm : finProdFinEquiv.symm (ρ k) =
        (ρ₁ (U₁.interCoverLeft U₂ k), ρ₂ (U₁.interCoverRight U₂ k)) :=
      Equiv.symm_apply_apply _ _
    rw [hsymm]
    exact ⟨hρ₁ _ (U₁.interCoverLeft_le U₂ k hx), hρ₂ _ (U₁.interCoverRight_le U₂ k hx)⟩
  have hside : ∀ (U₀ : FinAffineCover X) (V₀ : FinAffineCover Y)
      (ρ₀ : Fin U₀.m → Fin V₀.m) (hρ₀ : ∀ i, U₀.open_ i ≤ f ⁻¹ᵁ V₀.open_ (ρ₀ i))
      (πU : Fin U.m → Fin U₀.m) (hπU : ∀ k, U.open_ k ≤ U₀.open_ (πU k))
      (πV : Fin V.m → Fin V₀.m) (hπV : ∀ l, V.open_ l ≤ V₀.open_ (πV l))
      (hcomm : ∀ k, ρ₀ (πU k) = πV (ρ k)),
      (H_dR_equiv sX hX U₀ n).toLinearMap ∘ₗ (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ∘ₗ
          (H_dR_equiv sY hY V₀ n).symm.toLinearMap =
        (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
          (H_dR_equiv sY hY V n).symm.toLinearMap := by
    intro U₀ V₀ ρ₀ hρ₀ πU hπU πV hπV hcomm
    have hchain : (refinementMap sX U₀ U πU hπU).comp (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀) =
        (pullbackChainMap hf U V ρ hρ).comp (refinementMap sY V₀ V πV hπV) := by
      have hL := pullbackChainMap_comp (f := 𝟙 X) (g := f) (Category.id_comp sX) hf
        U U₀ V₀ πU hπU ρ₀ hρ₀
      have hR := pullbackChainMap_comp (f := f) (g := 𝟙 Y) hf (Category.id_comp sY)
        U V V₀ ρ hρ πV hπV
      have hfun : ρ₀ ∘ πU = πV ∘ ρ := funext hcomm
      apply KChainMap.ext; intro d; cases d with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat m =>
        refine LinearMap.ext fun (c : (cechDeRhamBicomplex sY V₀).totObj m) => ?_
        have h1 := LinearMap.congr_fun (congrArg (fun φ => φ.f (Int.ofNat m)) hL) c
        have h2 := LinearMap.congr_fun (congrArg (fun φ => φ.f (Int.ofNat m)) hR) c
        funext p q h α
        have h1' := congrFun (congrFun (congrFun (congrFun h1 p) q) h) α
        have h2' := congrFun (congrFun (congrFun (congrFun h2 p) q) h) α
        change ((pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) U U₀ πU hπU).comp
              (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀)).f (Int.ofNat m) c p q h α =
          ((pullbackChainMap hf U V ρ hρ).comp
              (pullbackChainMap (f := 𝟙 Y) (Category.id_comp sY) V V₀ πV hπV)).f
            (Int.ofNat m) c p q h α
        have hsec : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin V₀.m) (_ : γ₁ = γ₂)
            (h₁ : U.inter α ≤ (𝟙 X ≫ f) ⁻¹ᵁ V₀.inter γ₁)
            (h₂ : U.inter α ≤ (f ≫ 𝟙 Y) ⁻¹ᵁ V₀.inter γ₂),
            deRhamMap (secPullback (sX := sX) (f := 𝟙 X ≫ f) (by rw [Category.id_comp]; exact hf) h₁) p
              (c p q h γ₁) =
            deRhamMap (secPullback (sX := sX) (f := f ≫ 𝟙 Y) (by rw [Category.assoc, Category.id_comp]; exact hf) h₂) p
              (c p q h γ₂) := by
          intro γ₁ γ₂ hγ h₁ h₂
          subst hγ
          refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
          ext a
          change ((𝟙 X ≫ f).appLE _ _ h₁).hom a = ((f ≫ 𝟙 Y).appLE _ _ h₂).hom a
          simp [Scheme.Hom.appLE]
          rfl
        exact h1'.trans ((hsec ((ρ₀ ∘ πU) ∘ α) ((πV ∘ ρ) ∘ α) (by rw [hfun]) _ _).trans h2'.symm)
    refine LinearMap.ext fun y => ?_
    have hH := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hchain)
      ((H_dR_equiv sY hY V₀ n).symm y)
    rw [KChainMap.mapH_comp, KChainMap.mapH_comp,
        refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso] at hH
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hH ⊢
    have hL_eq : H_dR_equiv sX hX U n (coverIso sX U₀ U n
        ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y))) =
        H_dR_equiv sX hX U₀ n
          ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y)) := by
      have := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hX U₀ U n)
        ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y))
      simpa [LinearEquiv.trans_apply] using this
    have hR_eq : coverIso sY V₀ V n ((H_dR_equiv sY hY V₀ n).symm y) =
        (H_dR_equiv sY hY V n).symm y := by
      apply (H_dR_equiv sY hY V n).injective
      rw [LinearEquiv.apply_symm_apply]
      have := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sY hY V₀ V n)
        ((H_dR_equiv sY hY V₀ n).symm y)
      simpa [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using this
    rw [← hL_eq, hH, hR_eq]
  have h1 := hside U₁ V₁ ρ₁ hρ₁ (U₁.interCoverLeft U₂) (U₁.interCoverLeft_le U₂)
    (V₁.interCoverLeft V₂) (V₁.interCoverLeft_le V₂)
    (fun k => by simp [ρ, FinAffineCover.interCoverLeft])
  have h2 := hside U₂ V₂ ρ₂ hρ₂ (U₁.interCoverRight U₂) (U₁.interCoverRight_le U₂)
    (V₁.interCoverRight V₂) (V₁.interCoverRight_le V₂)
    (fun k => by simp [ρ, FinAffineCover.interCoverRight])
  exact h1.trans h2.symm

/-- **Functorial Pullback `f^* : H^n_{dR}(Y/K) →ₗ[K] H^n_{dR}(X/K)`** for any `K`-morphism
`f : X ⟶ Y` between separated `K`-schemes admitting finite affine covers! -/
def H_dR_pullback {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR sY hY n →ₗ[K] H_dR sX hX n :=
  let V := Classical.choice hY
  let hcov := FinAffineCover.exists_refining_preimage hX f V
  let U := hcov.choose
  let ρ := hcov.choose_spec.choose
  let hρ := hcov.choose_spec.choose_spec
  (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
    (H_dR_equiv sY hY V n).symm.toLinearMap

/-- `H_dR_pullback` agrees with `pullbackChainMap` for ANY compatible pair of covers `(U, V, ρ)`! -/
lemma H_dR_pullback_eq_pullbackChainMap {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n : ℤ) :
    H_dR_pullback hf hX hY n =
      (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
        (H_dR_equiv sY hY V n).symm.toLinearMap :=
  pullbackChainMap_wellDefined hf hX hY _ U _ V _ _ ρ hρ n

lemma H_dR_pullback_id {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    H_dR_pullback (f := 𝟙 X) (Category.id_comp sX) hX hX n = LinearMap.id := by
  let U := Classical.choice hX
  rw [H_dR_pullback_eq_pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) hX hX U U id
      (fun _ => le_refl _) n]
  change (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (refinementMap sX U U id (fun _ => le_refl _)).mapH n ∘ₗ
      (H_dR_equiv sX hX U n).symm.toLinearMap = LinearMap.id
  rw [refinementMap_id, KChainMap.mapH_id]
  ext x
  exact (H_dR_equiv sX hX U n).apply_symm_apply x

lemma H_dR_pullback_comp {X Y Z : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ n =
      (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) := by
  let W := Classical.choice hZ
  obtain ⟨V, ρ₂, hρ₂⟩ := FinAffineCover.exists_refining_preimage hY g W
  obtain ⟨U, ρ₁, hρ₁⟩ := FinAffineCover.exists_refining_preimage hX f V
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ₁ hρ₁ n,
      H_dR_pullback_eq_pullbackChainMap hg hY hZ V W ρ₂ hρ₂ n,
      H_dR_pullback_eq_pullbackChainMap (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ U W
        (ρ₂ ∘ ρ₁) (fun i => (hρ₁ i).trans (fun _ hx => hρ₂ (ρ₁ i) hx)) n,
      ← pullbackChainMap_comp hf hg U V W ρ₁ hρ₁ ρ₂ hρ₂,
      KChainMap.mapH_comp]
  ext z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end CoverIndependence

end HodgeComputer.CechDeRham
