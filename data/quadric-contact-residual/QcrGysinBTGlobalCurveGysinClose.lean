import Proposal.QcrGysinBTGlobalCurveGysin

/-!
# Coefficient descent for the fixed coherent rows

The algebraic augmented column is concentrated in degree three under the
regular-sequence and finite cotangent-basis hypotheses. Its degree-three
cohomology is identified with generalized fractions without a sign change.

The common-cover comparison commutes with natural coefficient operations,
including the exterior derivative and right wedge, and with simultaneous
refinements and open restrictions. `principalToCoherentTwo` supplies the
geometric principal-cover half of the comparison. `positiveLocalNormalGysin_one`
checks the positive local normalization against the frozen geometric class.

## Remaining interfaces before the source seal

This module is not a completion of either requested deliverable. In particular,
the two coefficient comparisons below have not yet been connected:

* `fractionToAlgebraicColumn t p` targets degree-three cohomology of the ordered
  algebraic augmented column.
* `principalToCoherentTwo s V ... t ... p` starts in degree-two cohomology of the
  ordinary geometric principal-cover column.

The missing bridge must compare these coefficient columns, including degree
zero and the augmentation, and commute with differentiation, wedge and open
restriction. A total de Rham equivalence does not supply that bridge. It is
needed to export `augFixedColumn_concentrated_of_regular`,
`genFracToCoherentTwo` and its three naturality laws. Equation independence
additionally requires identifying the determinant union-cover class through
this comparison, and descent for generating lists not globally related by an
invertible matrix. `positiveCoherentNormalMap` is therefore not defined here.

After those coefficient obligations, the remaining global module
`QcrGysinBTGlobalCurveGysinSeal` must construct the shifted outer normal chain
map and its coherent overlap representative, the restriction-natural roof to
the actual support fiber on every ambient open, the unit comparison and module
projection formula, and finally `globalCurveGysinX` and `hsource_X`. No global
Gysin or incidence-source equality is claimed here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTHodge QcrGysinBTGlobalCurveGysin QcrGysinBTMonicFractions
open QcrGysinBTGlobalSupportEnlarge
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal
open scoped BigOperators

namespace QcrGysinBTGlobalCurveGysinClose

section AlgebraicColumn

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

private instance fractionGroup (t : Fin 3 → A) (p : ℕ) :
    AddCommGroup (GenFrac (deRhamModule K A p) t) := genFracAddCommGroup t

private instance fractionModule (t : Fin 3 → A) (p : ℕ) :
    Module K (GenFrac (deRhamModule K A p) t) := inferInstance

/-- The regular-sequence exactness theorem applies in each fixed form degree.
Only the ordered algebraic column, rather than its de Rham total, occurs here. -/
theorem algebraicColumn_concentrated_of_regular {d : ℕ}
    (b : Module.Basis (Fin d) A (KaehlerDifferential K A))
    (t : Fin 3 → A) (hreg : IsPermRegular A t) (p : ℕ)
    (q : ℕ) (hq : q ≠ 3) :
    Subsingleton ((KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).H q) := by
  apply (KComplex.H_subsingleton_iff _ _).mpr
  intro x hx
  cases q with
  | zero =>
    have hz := algCechDeRhamDV_exact_zero hreg b (by decide : 0 < 3) p x hx
    rw [hz]
    exact Submodule.zero_mem _
  | succ q =>
    apply (KComplex.mem_boundaries_succ_iff _ (q : ℤ) x).mpr
    by_cases hlt : q + 1 < 3
    · exact algCechDeRhamDV_exact_succ hreg b p q hlt x hx
    · have hz : x = 0 := by
        funext α
        exact (isEmpty_ordEmb_of_lt (by omega : 3 < q + 1)).elim α
      exact ⟨0, by rw [map_zero, hz]⟩

/-- Top-slot fractions vanish exactly on algebraic Čech boundaries. -/
theorem topRowProjection_eq_zero_iff (t : Fin 3 → A) (p : ℕ)
    (x : algCechDeRhamObj K t p 3) :
    topRowProjection t p x = 0 ↔ ∃ y, algCechDeRhamDV t p 2 y = x := by
  constructor
  · intro hx
    have hz := congrArg (coherentFractionEquiv t p) hx
    change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
      ((localDeRhamSub K A t p).mkQ (algCechDeRhamTopEval t p x))) =
        coherentFractionEquiv t p 0 at hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hz
    exact (algCechDeRhamTopEval_mem_localDeRhamSub_iff t p x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz)
  · rintro ⟨y, rfl⟩
    exact topRowProjection_dV t p y

private theorem topRowProjection_surjective (t : Fin 3 → A) (p : ℕ) :
    Function.Surjective (topRowProjection (K := K) t p) := by
  intro x
  obtain ⟨ω, hω⟩ := (localDeRhamSub K A t p).mkQ_surjective (coherentFractionEquiv t p x)
  let z : algCechDeRhamObj K t p 3 := fun α ↦
    deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
      rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω
  have hz : algCechDeRhamTopEval t p z = ω := by
    change (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p ∘ₗ
      deRhamMap (locSubMapK (K := K) t _) p) ω = ω
    rw [← deRhamMap_comp]
    have h : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
        (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
          rw [ordFinset_refl])) = AlgHom.id K (LocFull A t) := by
      apply AlgHom.ext
      intro a
      change locSubMap t (Finset.subset_univ (ordFinset (ordRefl 3)))
        (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl 3) by
          rw [ordFinset_refl]) a) = a
      rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
      rfl
    rw [h, deRhamMap_id, LinearMap.id_apply]
  refine ⟨z, (coherentFractionEquiv t p).injective ?_⟩
  change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
    ((localDeRhamSub K A t p).mkQ (algCechDeRhamTopEval t p z))) = _
  rw [LinearEquiv.apply_symm_apply, hz, hω]

/-- The top algebraic column class maps to its unsigned coherent fraction. -/
def algebraicColumnToFraction (t : Fin 3 → A) (p : ℕ) :
    (KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).H 3 →ₗ[K]
      GenFrac (deRhamModule K A p) t :=
  let C := KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p
  (C.boundariesInCycles 3).liftQ ((topRowProjection t p).comp (C.cycles 3).subtype)
    (by
      intro x hx
      obtain ⟨y, hy⟩ := (C.mem_boundaries_succ_iff 2 x.val).mp hx
      change topRowProjection t p x.val = 0
      exact (topRowProjection_eq_zero_iff t p x.val).mpr ⟨y, hy⟩)

theorem algebraicColumnToFraction_mkH (t : Fin 3 → A) (p : ℕ)
    (x : algCechDeRhamObj K t p 3) (hx : algCechDeRhamDV t p 3 x = 0) :
    algebraicColumnToFraction t p
      ((KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).mkH 3 x hx) =
        topRowProjection t p x := rfl

/-- Generalized fractions are top algebraic augmented-column cohomology.
This equivalence needs no regularity hypothesis. -/
def fractionToAlgebraicColumn (t : Fin 3 → A) (p : ℕ) :
    GenFrac (deRhamModule K A p) t ≃ₗ[K]
      (KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).H 3 := by
  apply LinearEquiv.symm
  apply LinearEquiv.ofBijective (algebraicColumnToFraction t p)
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
      exact (KComplex.mem_boundaries_succ_iff _ 2 _).mpr
        ((topRowProjection_eq_zero_iff t p x.val).mp hz)
  · intro z
    obtain ⟨x, hx⟩ := topRowProjection_surjective t p z
    have hc : algCechDeRhamDV t p 3 x = 0 := by
      funext α
      exact (isEmpty_ordEmb_of_lt (by decide : 3 < 4)).elim α
    exact ⟨_, (algebraicColumnToFraction_mkH t p x hc).trans hx⟩

theorem algebraicColumnToFraction_d_row (t : Fin 3 → A) (p : ℕ)
    (x : (KBicomplexHom.colComplex (algCechDeRhamBicomplex K A t) p).H 3) :
    algebraicColumnToFraction t (p + 1)
        (rowD (algCechDeRhamBicomplex K A t) 3 p x) =
      d_row t p (algebraicColumnToFraction t p x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact topRowProjection_dH t p x.val

end AlgebraicColumn

section CoefficientOperators

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

/-- An operation on forms on the opens below `W`, natural under restriction.
The exterior derivative and right wedge with a form on `W` are examples. -/
structure SectionOperator (W : X.Opens) (p r : ℕ) where
  map : ∀ T : X.Opens, T ≤ W → deRhamSec s T p →ₗ[K] deRhamSec s T r
  natural : ∀ (T U : X.Opens) (hT : T ≤ W) (h : U ≤ T) (x : deRhamSec s T p),
    map U (h.trans hT) (deRhamSecRes s h p x) = deRhamSecRes s h r (map T hT x)

variable {s} {W : X.Opens} {p r : ℕ}

/-- Apply a natural coefficient operation to a Čech cochain. -/
def familyOperator {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, V i ≤ W)
    (τ : SectionOperator s W p r) (q : ℕ) :
    cechObj s V p q →ₗ[K] cechObj s V r q where
  toFun x α := τ.map (opensInter V α) (opensInter_le_of_le hV α) (x α)
  map_add' x y := funext fun α ↦ map_add _ (x α) (y α)
  map_smul' k x := funext fun α ↦ map_smul _ k (x α)

theorem familyOperator_diff {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, V i ≤ W)
    (τ : SectionOperator s W p r) (q : ℕ) (x : cechObj s V p q) :
    familyOperator V hV τ (q + 1) (cechDiff s V p q x) =
      cechDiff s V r q (familyOperator V hV τ q x) := by
  funext α
  change τ.map _ _ (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    deRhamSecRes s _ p (x (α ∘ k.succAbove))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul, τ.natural]; rfl

/-- Natural operations act on the fixed-form-degree Čech complex. -/
def familyOperatorMap {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, V i ≤ W)
    (τ : SectionOperator s W p r) :
    KChainMap (cechCohomComplex s V p) (cechCohomComplex s V r) where
  f n := match n with
    | Int.ofNat q => familyOperator V hV τ q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext fun x ↦ (familyOperator_diff V hV τ q x).symm
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The same operation on the common double Čech resolution. -/
def doubleOperator {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, V i ≤ W) (τ : SectionOperator s W p r) :
    KBicomplexHom (pureDoubleCech s V D p) (pureDoubleCech s V D r) where
  map a b :=
    { toFun x α β := τ.map _ (inf_le_left.trans (opensInter_le_of_le hV α)) (x α β)
      map_add' x y := funext fun α ↦ funext fun β ↦ map_add _ (x α β) (y α β)
      map_smul' c x := funext fun α ↦ funext fun β ↦ map_smul _ c (x α β) }
  commH a b x := by
    funext α β
    change τ.map _ _ (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (x (α ∘ i.succAbove) β)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, τ.natural]; rfl
  commV a b x := by
    funext α β
    change τ.map _ _ (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.val •
      deRhamSecRes s _ p (x α (β ∘ j.succAbove))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, τ.natural]; rfl

theorem doubleOperator_col {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, V i ≤ W) (τ : SectionOperator s W p r) :
    (doubleOperator V D hV τ).totMap.comp (pureDoubleCechColMap s V D p) =
      (pureDoubleCechColMap s V D r).comp (familyOperatorMap V hV τ) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases b with
    | zero =>
      have ha : q = a := by have := h.down; omega
      subst ha
      funext α β
      exact τ.natural _ _ _ inf_le_left (x α)
    | succ b =>
      funext α β
      exact map_zero (τ.map _ _)

theorem doubleOperator_row {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, V i ≤ W) (hD : ∀ j, D j ≤ W) (τ : SectionOperator s W p r) :
    (doubleOperator V D hV τ).totMap.comp (pureDoubleCechRowMap s V D p) =
      (pureDoubleCechRowMap s V D r).comp (familyOperatorMap D hD τ) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases a with
    | zero =>
      have hb : q = b := by have := h.down; omega
      subst q
      funext α β
      change τ.map _ _ ((-1 : ℤ) ^ (0 * b) • deRhamSecRes s inf_le_right p (x β)) =
        (-1 : ℤ) ^ (0 * b) • deRhamSecRes s inf_le_right r (τ.map _ _ (x β))
      rw [map_zsmul, τ.natural]
    | succ a =>
      funext α β
      change τ.map _ _ ((-1 : ℤ) ^ ((a + 1) * b) • 0) =
        (-1 : ℤ) ^ ((a + 1) * b) • 0
      simp only [smul_zero, map_zero]

/-- Common-cover comparison commutes with every natural coefficient operation. -/
theorem coefficientCoverEquiv_operator [X.IsSeparated] {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (hVW : ∀ i, V i ≤ W) (hDW : ∀ j, D j ≤ W)
    (τ : SectionOperator s W p r) (n : ℤ) (x : (cechCohomComplex s V p).H n) :
    coefficientCoverEquiv s V D hV hD hcov r n ((familyOperatorMap V hVW τ).mapH n x) =
      (familyOperatorMap D hDW τ).mapH n (coefficientCoverEquiv s V D hV hD hcov p n x) := by
  apply (commonCoverRow_isQuasiIso s V D hV hD hcov r n).injective
  rw [coefficientCoverEquiv_common]
  have hc := congrArg (fun f ↦ f.mapH n) (doubleOperator_col V D hVW τ)
  have hr := congrArg (fun f ↦ f.mapH n) (doubleOperator_row V D hVW hDW τ)
  simp only [KChainMap.mapH_comp] at hc hr
  calc
    _ = (doubleOperator V D hVW τ).totMap.mapH n
        ((pureDoubleCechColMap s V D p).mapH n x) := (LinearMap.congr_fun hc x).symm
    _ = (doubleOperator V D hVW τ).totMap.mapH n
        ((pureDoubleCechRowMap s V D p).mapH n
          (coefficientCoverEquiv s V D hV hD hcov p n x)) :=
      congrArg _ (coefficientCoverEquiv_common s V D hV hD hcov p n x).symm
    _ = _ := LinearMap.congr_fun hr _

/-- Exterior differentiation is a natural coefficient operation. -/
def derivativeOperator (s : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (p : ℕ) :
    SectionOperator s W p (p + 1) where
  map T _ := deRhamDiff K (Sec s T) p
  natural _ _ _ h x := (deRhamMap_diff (secRes s h) p x).symm

theorem derivativeOperatorMap {m : ℕ} (V : Fin m → X.Opens) (hV : ∀ i, V i ≤ W) :
    familyOperatorMap V hV (derivativeOperator s W p) = columnDerivative (familyBicomplex s V) p := by
  apply KChainMap.ext
  intro n
  cases n <;> rfl

/-- In particular the coefficient-cover equivalence commutes with the row derivative. -/
theorem coefficientCoverEquiv_d [X.IsSeparated] {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (p : ℕ) (n : ℤ)
    (x : (cechCohomComplex s V p).H n) :
    coefficientCoverEquiv s V D hV hD hcov (p + 1) n (rowD (familyBicomplex s V) n p x) =
      rowD (familyBicomplex s D) n p (coefficientCoverEquiv s V D hV hD hcov p n x) := by
  convert coefficientCoverEquiv_operator V D hV hD hcov
    (fun _ ↦ le_top) (fun _ ↦ le_top) (derivativeOperator s ⊤ p) n x using 1
  simp only [derivativeOperatorMap, rowD]
  rfl

/-- Right wedge with an ambient form, before taking any de Rham quotient. -/
def rightWedgeOperator (s : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens)
    (p a : ℕ) (ω : deRhamSec s W a) : SectionOperator s W p (p + a) where
  map T h := ((deRhamWedge K (Sec s T) p a).flip (deRhamSecRes s h a ω)).restrictScalars K
  natural T U hT h x := by
    change deRhamWedge K (Sec s U) p a (deRhamSecRes s h p x)
      (deRhamSecRes s (h.trans hT) a ω) =
        deRhamSecRes s h (p + a) (deRhamWedge K (Sec s T) p a x (deRhamSecRes s hT a ω))
    rw [deRhamMap_wedge, deRhamSecRes_comp_apply]

/-- Wedge naturality at the coherent Čech level, without a closedness assumption on `ω`. -/
theorem coefficientCoverEquiv_rightWedge [X.IsSeparated] {m k : ℕ}
    (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ j, IsAffineOpen (D j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (hVW : ∀ i, V i ≤ W) (hDW : ∀ j, D j ≤ W)
    (p a : ℕ) (ω : deRhamSec s W a) (n : ℤ) (x : (cechCohomComplex s V p).H n) :
    coefficientCoverEquiv s V D hV hD hcov (p + a) n
        ((familyOperatorMap V hVW (rightWedgeOperator s W p a ω)).mapH n x) =
      (familyOperatorMap D hDW (rightWedgeOperator s W p a ω)).mapH n
        (coefficientCoverEquiv s V D hV hD hcov p n x) :=
  coefficientCoverEquiv_operator V D hV hD hcov hVW hDW (rightWedgeOperator s W p a ω) n x

end CoefficientOperators

section CoverNaturality

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))
variable {m k m' k' : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
variable (V' : Fin m' → X.Opens) (D' : Fin k' → X.Opens)
variable (ρ : Fin m' → Fin m) (σ : Fin k' → Fin k)
variable (hV : ∀ i, V' i ≤ V (ρ i)) (hD : ∀ j, D' j ≤ D (σ j))

private theorem inter_le {l l' : ℕ} (E : Fin l → X.Opens) (E' : Fin l' → X.Opens)
    (τ : Fin l' → Fin l) (hE : ∀ i, E' i ≤ E (τ i))
    {q : ℕ} (α : Fin (q + 1) → Fin l') : opensInter E' α ≤ opensInter E (τ ∘ α) :=
  le_iInf fun i ↦ (opensInter_le E' α i).trans (hE (α i))

/-- Simultaneous restriction/refinement of both families in the common resolution. -/
def doubleFamilyMap (p : ℕ) :
    KBicomplexHom (pureDoubleCech s V D p) (pureDoubleCech s V' D' p) where
  map a b :=
    { toFun x α β := deRhamSecRes s
        (inf_le_inf (inter_le V V' ρ hV α) (inter_le D D' σ hD β)) p (x (ρ ∘ α) (σ ∘ β))
      map_add' x y := funext fun α ↦ funext fun β ↦ map_add _ _ _
      map_smul' c x := funext fun α ↦ funext fun β ↦ map_smul _ c _ }
  commH a b x := by
    funext α β
    change deRhamSecRes s _ p
      (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p _) =
        ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p (deRhamSecRes s _ p _)
    simp only [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    rfl
  commV a b x := by
    funext α β
    change deRhamSecRes s _ p
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.val • deRhamSecRes s _ p _) =
        ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.val • deRhamSecRes s _ p (deRhamSecRes s _ p _)
    simp only [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    rfl

theorem doubleFamilyMap_col (p : ℕ) :
    (doubleFamilyMap s V D V' D' ρ σ hV hD p).totMap.comp (pureDoubleCechColMap s V D p) =
      (pureDoubleCechColMap s V' D' p).comp (familyCechRestrictionMap s V V' ρ hV p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases b with
    | zero =>
      have ha : q = a := by have := h.down; omega
      subst q
      funext α β
      exact (deRhamSecRes_comp_apply s _ _ p _).trans
        (deRhamSecRes_comp_apply s _ _ p _).symm
    | succ b =>
      funext α β
      exact map_zero (deRhamSecRes s _ p)

theorem doubleFamilyMap_row (p : ℕ) :
    (doubleFamilyMap s V D V' D' ρ σ hV hD p).totMap.comp (pureDoubleCechRowMap s V D p) =
      (pureDoubleCechRowMap s V' D' p).comp (familyCechRestrictionMap s D D' σ hD p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl
  | ofNat q =>
    apply LinearMap.ext
    intro x
    funext a b h
    cases a with
    | zero =>
      have hb : q = b := by have := h.down; omega
      subst q
      funext α β
      change deRhamSecRes s _ p ((-1 : ℤ) ^ (0 * b) • deRhamSecRes s _ p (x (σ ∘ β))) =
        (-1 : ℤ) ^ (0 * b) • deRhamSecRes s _ p (deRhamSecRes s _ p (x (σ ∘ β)))
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    | succ a =>
      funext α β
      change deRhamSecRes s _ p ((-1 : ℤ) ^ ((a + 1) * b) • 0) =
        (-1 : ℤ) ^ ((a + 1) * b) • 0
      simp only [smul_zero, map_zero]

/-- Cover comparison is natural under simultaneous refinements and open restrictions.
Each pair must cover the same union; the union may change under restriction. -/
theorem coefficientCoverEquiv_familyMap [X.IsSeparated]
    (hVa : ∀ i, IsAffineOpen (V i)) (hDa : ∀ j, IsAffineOpen (D j))
    (hVa' : ∀ i, IsAffineOpen (V' i)) (hDa' : ∀ j, IsAffineOpen (D' j))
    (hcov : ⨆ i, V i = ⨆ j, D j) (hcov' : ⨆ i, V' i = ⨆ j, D' j)
    (p : ℕ) (n : ℤ) (x : (cechCohomComplex s V p).H n) :
    coefficientCoverEquiv s V' D' hVa' hDa' hcov' p n
        ((familyCechRestrictionMap s V V' ρ hV p).mapH n x) =
      (familyCechRestrictionMap s D D' σ hD p).mapH n
        (coefficientCoverEquiv s V D hVa hDa hcov p n x) := by
  apply (commonCoverRow_isQuasiIso s V' D' hVa' hDa' hcov' p n).injective
  rw [coefficientCoverEquiv_common]
  have hc := congrArg (fun f ↦ f.mapH n) (doubleFamilyMap_col s V D V' D' ρ σ hV hD p)
  have hr := congrArg (fun f ↦ f.mapH n) (doubleFamilyMap_row s V D V' D' ρ σ hV hD p)
  simp only [KChainMap.mapH_comp] at hc hr
  calc
    _ = (doubleFamilyMap s V D V' D' ρ σ hV hD p).totMap.mapH n
        ((pureDoubleCechColMap s V D p).mapH n x) := (LinearMap.congr_fun hc x).symm
    _ = (doubleFamilyMap s V D V' D' ρ σ hV hD p).totMap.mapH n
        ((pureDoubleCechRowMap s V D p).mapH n
          (coefficientCoverEquiv s V D hVa hDa hcov p n x)) :=
      congrArg _ (coefficientCoverEquiv_common s V D hVa hDa hcov p n x).symm
    _ = _ := LinearMap.congr_fun hr _

end CoverNaturality

section PrincipalCover

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {m : ℕ} (V : Fin m → X.Opens)
variable (hV : ∀ i, IsAffineOpen (V i)) {U W : X.Opens}
variable (hW : IsAffineOpen W) (hcov : ⨆ i, V i = U)
variable (t : Fin 3 → Sec s W) (ht : W ⊓ U = ⨆ i, basicOpenFam s t i)

omit [X.IsSeparated] in
/-- The fixed family covers the complement inside the chart even when the chart
is not contained in the complement. -/
theorem fixedFamily_union (hcov : ⨆ i, V i = U) : ⨆ i, fixedFamily V W i = W ⊓ U := by
  change ⨆ i, W ⊓ V i = W ⊓ U
  rw [← inf_iSup_eq, hcov]

/-- The geometric half of the fraction comparison: principal-cover coefficient
cohomology maps canonically to the fixed-cover coherent row, with no sign. -/
def principalToCoherentTwo (p : ℕ) :
    (cechCohomComplex s (basicOpenFam s t) p).H 2 ≃ₗ[K] coherentTwo s V p W :=
  coefficientCoverEquiv s (basicOpenFam s t) (fixedFamily V W)
    (fun i ↦ hW.basicOpen (secToΓ s W (t i))) (fun i ↦ hW.inf (hV i))
    (ht.symm.trans (fixedFamily_union V hcov).symm) p 2

theorem principalToCoherentTwo_d (p : ℕ)
    (x : (cechCohomComplex s (basicOpenFam s t) p).H 2) :
    principalToCoherentTwo s V hV hW hcov t ht (p + 1)
        (rowD (familyBicomplex s (basicOpenFam s t)) 2 p x) =
      coherentD s V p W (principalToCoherentTwo s V hV hW hcov t ht p x) := by
  convert coefficientCoverEquiv_d (basicOpenFam s t) (fixedFamily V W)
    (fun i ↦ hW.basicOpen (secToΓ s W (t i))) (fun i ↦ hW.inf (hV i))
    (ht.symm.trans (fixedFamily_union V hcov).symm) p 2 x using 1
  rfl

/-- Right wedge in the coherent coefficient row, retaining the representative
before taking the de Rham quotient. -/
def coherentRightWedge (s : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens) (p a : ℕ) (ω : deRhamSec s W a) :
    coherentTwo s V p W →ₗ[K] coherentTwo s V (p + a) W :=
  (familyOperatorMap (fixedFamily V W) (fun _ ↦ inf_le_left)
    (rightWedgeOperator s W p a ω)).mapH 2

theorem principalToCoherentTwo_rightWedge (p a : ℕ) (ω : deRhamSec s W a)
    (x : (cechCohomComplex s (basicOpenFam s t) p).H 2) :
    principalToCoherentTwo s V hV hW hcov t ht (p + a)
        ((familyOperatorMap (basicOpenFam s t) (basicOpenFam_le s t)
          (rightWedgeOperator s W p a ω)).mapH 2 x) =
      coherentRightWedge s V W p a ω (principalToCoherentTwo s V hV hW hcov t ht p x) :=
  coefficientCoverEquiv_rightWedge (basicOpenFam s t) (fixedFamily V W)
    (fun i ↦ hW.basicOpen (secToΓ s W (t i))) (fun i ↦ hW.inf (hV i))
    (ht.symm.trans (fixedFamily_union V hcov).symm)
    (basicOpenFam_le s t) (fun _ ↦ inf_le_left) p a ω 2 x

end PrincipalCover

section CurveCharts

open QcrSymbols QcrGysinClass QcrGysinClassClosing

/-- The frozen cotangent chart data imply permutable regularity of the actual
three incidence equations on every affine curve chart. -/
theorem curveChart_generators_regular {W : ambientXL.Opens} (c : CurveDifferentialChart W) :
    IsPermRegular (Sec sAmbientXL W) c.generators := by
  let : IsNoetherianRing (Sec sAmbientXL W) :=
    IsLocallyNoetherian.component_noetherian ⟨W, c.isAffine⟩
  obtain ⟨b, hb⟩ := c.coordinates
  exact isPermRegular_of_differentialBasis c.generators b hb

theorem curveChart_algebraicColumn_concentrated {W : ambientXL.Opens}
    (c : CurveDifferentialChart W) (p q : ℕ) (hq : q ≠ 3) :
    Subsingleton ((KBicomplexHom.colComplex
      (algCechDeRhamBicomplex GenericField (Sec sAmbientXL W) c.generators) p).H q) := by
  obtain ⟨b, _⟩ := c.coordinates
  exact algebraicColumn_concentrated_of_regular
    (b.reindex (finSumFinEquiv (m := 3) (n := 3))) c.generators
    (curveChart_generators_regular c) p q hq

/-- The geometric principal-cover comparison instantiated on any frozen curve
chart. The complement cover is the fixed ambient family `CW.toAmbient`. -/
def curveChartPrincipalToCoherentTwo {W : ambientXL.Opens}
    (c : CurveDifferentialChart W) (p : ℕ) :
    (cechCohomComplex sAmbientXL (basicOpenFam sAmbientXL c.generators) p).H 2 ≃ₗ[GenericField]
      coherentTwo sAmbientXL CW.toAmbient p W :=
  principalToCoherentTwo sAmbientXL CW.toAmbient CW.toAmbient_isAffine c.isAffine
    CW.toAmbient_iSup c.generators
    ((inf_comm W U_C).trans (curveComplement_eq_basicOpenSup_of_span W c.isAffine
      c.generators c.ideal_eq)) p

end CurveCharts

section PositiveLocalNormalization

open QcrGysinBTCoherentRowCompat

variable {K : Type} [Field K] [CharZero K]
variable {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated] [IsAffine Z]
variable (sX : X ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens)) {d : ℕ}
variable (b : Module.Basis (Fin d) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
variable (t : Fin 3 → Sec sX ⊤) (hreg : IsPermRegular (Sec sX ⊤) t)
variable (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec sX ⊤ ⧸ Ideal.span (Set.range t)))
variable (hX : Nonempty (FinAffineCover X))
variable (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
variable (hZ : Nonempty (FinAffineCover Z))

/-- The positive geometric normalization is the negative of the frozen local
normal map. The coefficient-cover and fraction equivalences stay unsigned. -/
def positiveLocalNormalGysin (q : ℕ) : H_dR sZ hZ q →ₗ[K]
    H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff ((q : ℤ) + 6) :=
  -localNormalGysin sX sZ hTop b t hreg eZ hX hOff hZ q

theorem positiveLocalNormalGysin_one :
    positiveLocalNormalGysin sX sZ hTop b t hreg eZ hX hOff hZ 0
        ((affineDeRhamEquiv sZ hZ 0).symm deRhamOneClass) =
      ((zero_add (6 : ℤ)).symm ▸ localRegularImmersionClass sX hTop t hX hOff) := by
  change -localNormalGysin sX sZ hTop b t hreg eZ hX hOff hZ 0 _ = _
  rw [localNormalGysin_one sX sZ hTop b t hreg eZ hX hOff hZ]
  simp only [gysinUnit_eq_neg_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]

omit [CharZero K] in
/-- The frozen unit at codimension three is exactly `-1`. -/
theorem codimensionThree_gysinUnit : gysinUnit (K := K) 2 = -1 := gysinUnit_eq_neg_one 2

end PositiveLocalNormalization

end QcrGysinBTGlobalCurveGysinClose
