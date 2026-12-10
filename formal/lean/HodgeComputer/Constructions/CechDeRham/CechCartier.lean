import HodgeComputer.Constructions.CechDeRham.CartierEtale
import HodgeComputer.Constructions.CechDeRham.CechHodge

/-!
# Čech cohomology of closed forms and independence of local primitives

Closed forms form a Čech subcomplex. Intrinsic Cartier on polynomial Frobenius squares
supplies concrete natural operators, with independence of local primitives and compatibility
with refinement. The all-open family and the cover-intersection interface state explicitly
which section rings carry Frobenius-square data.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of R))

/-- Čech cochains whose components are de Rham closed. -/
abbrev closedFormCechObj (V : FinAffineCover X) (r q : ℕ) :=
  LinearMap.ker (cechDeRhamDH sX V r q)

/-- The Čech differential restricts to closed forms. -/
def closedFormCechDiff (V : FinAffineCover X) (r q : ℕ) :
    closedFormCechObj sX V r q →ₗ[R] closedFormCechObj sX V r (q + 1) where
  toFun c := ⟨cechDiff sX V.open_ r q c.val, by
    change cechDeRhamDH sX V r (q + 1) (cechDiff sX V.open_ r q c.val) = 0
    have hcomm := (cechDeRhamBicomplex sX V).comm_apply r q c.val
    change cechDiff sX V.open_ (r + 1) q (cechDeRhamDH sX V r q c.val) =
      cechDeRhamDH sX V r (q + 1) (cechDiff sX V.open_ r q c.val) at hcomm
    rw [← hcomm, c.property, map_zero]⟩
  map_add' c d := Subtype.ext (map_add _ c.val d.val)
  map_smul' a c := Subtype.ext (map_smul _ a c.val)

/-- The actual Čech complex of closed differential forms. -/
def closedFormCechComplex (V : FinAffineCover X) (r : ℕ) : KComplex.{u, u} R :=
  KComplex.ofNat (fun q ↦ ↥(closedFormCechObj sX V r q)) (closedFormCechDiff sX V r)
    (fun q ↦ LinearMap.ext fun c ↦ Subtype.ext
      (LinearMap.congr_fun (cechDiff_comp_cechDiff sX V.open_ r q) c.val))

/-- Cohomology of the Čech complex of closed forms. -/
abbrev H_closedCech (V : FinAffineCover X) (r q : ℕ) :=
  (closedFormCechComplex sX V r).H (Int.ofNat q)

/-- A cocycle closed for both differentials defines a class in the closed-form complex. -/
def ClosedCech.toClosedH {V : FinAffineCover X} {r q : ℕ} (c : ClosedCech sX V r q) :
    H_closedCech sX V r q :=
  (closedFormCechComplex sX V r).mkH (Int.ofNat q) ⟨c.val, c.deRham_closed⟩
    (Subtype.ext c.cech_closed)

/-- Forget closedness as a map of Čech complexes. -/
def closedFormCechForget (V : FinAffineCover X) (r : ℕ) :
    KChainMap (closedFormCechComplex sX V r) (cechFormComplex sX V r) where
  f k := match k with
    | .ofNat q => (closedFormCechObj sX V r q).subtype
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat _ => LinearMap.ext fun _ ↦ rfl
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

@[simp]
lemma ClosedCech.forget_toClosedH {V : FinAffineCover X} {r q : ℕ}
    (c : ClosedCech sX V r q) :
    (closedFormCechForget sX V r).mapH (Int.ofNat q) (c.toClosedH sX) = c.toH_cech := rfl

/-- Closed cochains differing by a closed coboundary give the same closed-form class. -/
lemma ClosedCech.toClosedH_eq_of_coboundary {V : FinAffineCover X} {r q : ℕ}
    (c c' : ClosedCech sX V r (q + 1)) (ζ : closedFormCechObj sX V r q)
    (hζ : c.val - c'.val = cechDiff sX V.open_ r q ζ.val) :
    c.toClosedH sX = c'.toClosedH sX := by
  apply ((closedFormCechComplex sX V r).mkH_eq_mkH_iff (Int.ofNat (q + 1)) _ _ _ _).mpr
  apply ((closedFormCechComplex sX V r).mem_boundaries_succ_iff (Int.ofNat q) _).mpr
  refine ⟨ζ, ?_⟩
  exact Subtype.ext hζ.symm

/-- The difference of two local primitives of the same form is closed. -/
def closedPrimitiveDifference (V : FinAffineCover X) (r : ℕ)
    (φ : cechObj sX V.open_ (r + 1) 0) (ξ ξ' : cechObj sX V.open_ r 0)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ) (hξ' : cechDeRhamDH sX V r 0 ξ' = φ) :
    closedFormCechObj sX V r 0 :=
  ⟨ξ' - ξ, by
    change cechDeRhamDH sX V r 0 (ξ' - ξ) = 0
    rw [map_sub, hξ', hξ, sub_self]⟩

/-- Changing local primitives preserves the class already in Čech cohomology of closed forms. -/
lemma ClosedCechOne.ofPrimitive_toClosedH_independent (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (ξ ξ' : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ) (hξ' : cechDeRhamDH sX V r 0 ξ' = φ) :
    (ClosedCechOne.ofPrimitive sX V r γ φ ξ hγ hγφ hξ).toClosedH sX =
      (ClosedCechOne.ofPrimitive sX V r γ φ ξ' hγ hγφ hξ').toClosedH sX := by
  apply ClosedCech.toClosedH_eq_of_coboundary sX _ _
    (closedPrimitiveDifference sX V r φ ξ ξ' hξ hξ')
  change (γ - cechDiff sX V.open_ r 0 ξ) - (γ - cechDiff sX V.open_ r 0 ξ') =
    cechDiff sX V.open_ r 0 (ξ' - ξ)
  rw [map_sub]
  abel

/-- An arbitrary closed change of local primitive changes the lift by its negative coboundary. -/
lemma closedLift_change (V : FinAffineCover X) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (ξ ξ' : cechObj sX V.open_ r 0) :
    (γ - cechDiff sX V.open_ r 0 ξ') - (γ - cechDiff sX V.open_ r 0 ξ) =
      -cechDiff sX V.open_ r 0 (ξ' - ξ) := by
  rw [map_sub]
  abel

/-- Simultaneous coboundary shifts of the input and primitive leave the closed lift unchanged. -/
lemma ClosedCechOne.ofPrimitive_shift {V : FinAffineCover X} {r : ℕ}
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (ξ h : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ)
    (hγ' : cechDiff sX V.open_ r 1 (γ + cechDiff sX V.open_ r 0 h) = 0)
    (hγφ' : cechDeRhamDH sX V r 1 (γ + cechDiff sX V.open_ r 0 h) =
      cechDiff sX V.open_ (r + 1) 0 (φ + cechDeRhamDH sX V r 0 h)) :
    ClosedCechOne.ofPrimitive sX V r γ φ ξ hγ hγφ hξ =
      ClosedCechOne.ofPrimitive sX V r (γ + cechDiff sX V.open_ r 0 h)
        (φ + cechDeRhamDH sX V r 0 h) (ξ + h) hγ' hγφ'
        (by rw [map_add, hξ]) := by
  apply ClosedCech.ext
  exact cech_coboundary_shift sX V r γ _ ξ h rfl

namespace Refinement

variable {sX} {U V W : FinAffineCover X}

/-- Refinement restricts to Čech cochains of closed forms. -/
def closedCochainMap (ρ : Refinement U V) (r q : ℕ) :
    closedFormCechObj sX U r q →ₗ[R] closedFormCechObj sX V r q where
  toFun c := ⟨ρ.cochainMap r q c.val, by
    change cechDeRhamDH sX V r q (ρ.cochainMap r q c.val) = 0
    rw [ρ.cochainMap_deRham, c.property, map_zero]⟩
  map_add' c d := Subtype.ext (map_add _ c.val d.val)
  map_smul' a c := Subtype.ext (map_smul _ a c.val)

/-- Refinement acts on the Čech complex of closed forms. -/
def closedComplexMap (ρ : Refinement U V) (r : ℕ) :
    KChainMap (closedFormCechComplex sX U r) (closedFormCechComplex sX V r) where
  f k := match k with
    | .ofNat q => ρ.closedCochainMap r q
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat q => LinearMap.ext fun c ↦ Subtype.ext (ρ.cochainMap_diff r q c.val)
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Refinement on closed-form Čech cohomology. -/
def mapClosedH (ρ : Refinement U V) (r q : ℕ) :
    H_closedCech sX U r q →ₗ[R] H_closedCech sX V r q :=
  (ρ.closedComplexMap r).mapH (Int.ofNat q)

@[simp]
lemma toClosedH_mapClosed (ρ : Refinement U V) {r q : ℕ} (c : ClosedCech sX U r q) :
    (ρ.mapClosed c).toClosedH sX = ρ.mapClosedH r q (c.toClosedH sX) := rfl

@[simp]
lemma closedComplexMap_id (U : FinAffineCover X) (r : ℕ) :
    (id U).closedComplexMap (sX := sX) r = KChainMap.id (closedFormCechComplex sX U r) := by
  apply KChainMap.ext
  intro k
  cases k with
  | ofNat q =>
    apply LinearMap.ext
    intro c
    exact Subtype.ext (LinearMap.congr_fun (cochainMap_id U r q) c.val)
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

lemma closedComplexMap_comp (σ : Refinement V W) (ρ : Refinement U V) (r : ℕ) :
    (σ.comp ρ).closedComplexMap (sX := sX) r =
      (σ.closedComplexMap r).comp (ρ.closedComplexMap r) := by
  apply KChainMap.ext
  intro k
  cases k with
  | ofNat q =>
    apply LinearMap.ext
    intro c
    exact Subtype.ext (LinearMap.congr_fun (cochainMap_comp σ ρ r q) c.val)
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

@[simp]
lemma mapClosedH_id (U : FinAffineCover X) (r q : ℕ) :
    (id U).mapClosedH (sX := sX) r q = LinearMap.id := by
  simp [mapClosedH]

lemma mapClosedH_comp (σ : Refinement V W) (ρ : Refinement U V) (r q : ℕ) :
    (σ.comp ρ).mapClosedH (sX := sX) r q =
      (σ.mapClosedH r q).comp (ρ.mapClosedH r q) := by
  rw [mapClosedH, closedComplexMap_comp, KChainMap.mapH_comp]
  rfl

/-- Restriction of a corrected cocycle equals the correction of its restrictions. -/
lemma mapClosed_ofPrimitive (ρ : Refinement U V) (r : ℕ)
    (γ : cechObj sX U.open_ r 1) (φ : cechObj sX U.open_ (r + 1) 0)
    (ξ : cechObj sX U.open_ r 0)
    (hγ : cechDiff sX U.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX U r 1 γ = cechDiff sX U.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX U r 0 ξ = φ) :
    ρ.mapClosed (ClosedCechOne.ofPrimitive sX U r γ φ ξ hγ hγφ hξ) =
      ClosedCechOne.ofPrimitive sX V r (ρ.cochainMap r 1 γ)
        (ρ.cochainMap (r + 1) 0 φ) (ρ.cochainMap r 0 ξ)
        (by rw [ρ.cochainMap_diff, hγ, map_zero])
        (by rw [ρ.cochainMap_deRham, hγφ, ρ.cochainMap_diff])
        (by rw [ρ.cochainMap_deRham, hξ]) := by
  apply ClosedCech.ext
  change ρ.cochainMap r 1 (γ - cechDiff sX U.open_ r 0 ξ) =
    ρ.cochainMap r 1 γ - cechDiff sX V.open_ r 0 (ρ.cochainMap r 0 ξ)
  rw [map_sub, ρ.cochainMap_diff]

end Refinement

section TwistedCoefficients

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Differential forms on the relative Frobenius twist of a section ring. -/
abbrev frobDeRhamSec (U : X.Opens) (r : ℕ) :=
  deRhamModule R (FrobTwist R p (Sec sX U)) r

/-- Restriction of differential forms on twisted section rings. -/
def frobDeRhamSecRes {U W : X.Opens} (h : W ≤ U) (r : ℕ) :
    frobDeRhamSec sX p U r →ₗ[R] frobDeRhamSec sX p W r :=
  deRhamMap (FrobTwist.map (p := p) (secRes sX h)) r

lemma frobDeRhamSecRes_id (U : X.Opens) (r : ℕ) :
    frobDeRhamSecRes sX p (le_refl U) r = LinearMap.id := by
  unfold frobDeRhamSecRes
  rw [secRes_id, FrobTwist.map_id, deRhamMap_id]

lemma frobDeRhamSecRes_comp_apply {U W Z : X.Opens} (h₁ : W ≤ U) (h₂ : Z ≤ W)
    (r : ℕ) (ω : frobDeRhamSec sX p U r) :
    frobDeRhamSecRes sX p h₂ r (frobDeRhamSecRes sX p h₁ r ω) =
      frobDeRhamSecRes sX p (h₂.trans h₁) r ω := by
  unfold frobDeRhamSecRes
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← FrobTwist.map_comp, secRes_comp]

/-- Čech cochains with coefficients in forms on the twisted section rings. -/
abbrev frobCechObj (V : FinAffineCover X) (r q : ℕ) : Type u :=
  (α : Fin (q + 1) → Fin V.m) → frobDeRhamSec sX p (V.inter α) r

/-- The Čech differential for the relative Frobenius-twisted coefficient system. -/
def frobCechDiff (V : FinAffineCover X) (r q : ℕ) :
    frobCechObj sX p V r q →ₗ[R] frobCechObj sX p V r (q + 1) where
  toFun c α := ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    frobDeRhamSecRes sX p (opensInter_le_face V.open_ α k) r (c (α ∘ k.succAbove))
  map_add' c d := by
    funext α
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext α
    change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      frobDeRhamSecRes sX p _ r (a • c (α ∘ k.succAbove))) =
        a • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
          frobDeRhamSecRes sX p _ r (c (α ∘ k.succAbove))
    simp only [map_smul, Finset.smul_sum, smul_comm a]

/-- Closed forms on one open, viewed as an `R`-module. -/
abbrev closedDeRhamSec (U : X.Opens) (r : ℕ) :=
  LinearMap.ker (deRhamDiff R (Sec sX U) r)

/-- Restriction of closed forms. -/
def closedDeRhamSecRes {U W : X.Opens} (h : W ≤ U) (r : ℕ) :
    closedDeRhamSec sX U r →ₗ[R] closedDeRhamSec sX W r where
  toFun ω := ⟨deRhamSecRes sX h r ω.val, by
    change deRhamDiff R (Sec sX W) r (deRhamSecRes sX h r ω.val) = 0
    rw [← deRhamMap_diff, ω.property, map_zero]⟩
  map_add' ω η := Subtype.ext (map_add _ ω.val η.val)
  map_smul' a ω := Subtype.ext (map_smul _ a ω.val)

/-- The local input for componentwise Čech descent. Naturality is required only for
restrictions between opens of the given scheme. This structure supplies local maps;
it does not assert or construct the local Cartier isomorphism. -/
structure ClosedCartierFamily (r : ℕ) where
  onClosed : ∀ U : X.Opens, closedDeRhamSec sX U r →ₗ[R] frobDeRhamSec sX p U r
  natural : ∀ {U W : X.Opens} (h : W ≤ U) (ω : closedDeRhamSec sX U r),
    onClosed W (closedDeRhamSecRes sX h r ω) =
      frobDeRhamSecRes sX p h r (onClosed U ω)

/-- The closed form in one component of a closed Čech cochain. -/
def closedCechComponent {V : FinAffineCover X} {r q : ℕ}
    (c : closedFormCechObj sX V r q) (α : Fin (q + 1) → Fin V.m) :
    closedDeRhamSec sX (V.inter α) r :=
  ⟨c.val α, congrFun c.property α⟩

/-- Apply a natural local Cartier family to each overlap component. -/
def cechCartierCochain {r : ℕ} (C : ClosedCartierFamily sX p r)
    (V : FinAffineCover X) (q : ℕ) :
    closedFormCechObj sX V r q →ₗ[R] frobCechObj sX p V r q where
  toFun c α := C.onClosed (V.inter α) (closedCechComponent sX c α)
  map_add' c d := by
    funext α
    exact map_add _ (closedCechComponent sX c α) (closedCechComponent sX d α)
  map_smul' a c := by
    funext α
    exact map_smul _ a (closedCechComponent sX c α)

/-- Naturality on opens makes componentwise Cartier commute with the Čech differential. -/
lemma cechCartierCochain_diff {r : ℕ} (C : ClosedCartierFamily sX p r)
    (V : FinAffineCover X) (q : ℕ) (c : closedFormCechObj sX V r q) :
    frobCechDiff sX p V r q (cechCartierCochain sX p C V q c) =
      cechCartierCochain sX p C V (q + 1) (closedFormCechDiff sX V r q c) := by
  funext α
  have hsum : closedCechComponent sX (closedFormCechDiff sX V r q c) α =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        closedDeRhamSecRes sX (opensInter_le_face V.open_ α k) r
          (closedCechComponent sX c (α ∘ k.succAbove)) := by
    apply Subtype.ext
    change (cechDiff sX V.open_ r q c.val) α =
      (closedDeRhamSec sX (V.inter α) r).subtype (∑ k : Fin (q + 2),
        (-1 : ℤ) ^ k.val • closedDeRhamSecRes sX _ r
          (closedCechComponent sX c (α ∘ k.succAbove)))
    rw [map_sum]
    change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      deRhamSecRes sX _ r (c.val (α ∘ k.succAbove))) = _
    apply Finset.sum_congr rfl
    intro k _
    exact (map_zsmul (closedDeRhamSec sX (V.inter α) r).subtype
      ((-1 : ℤ) ^ k.val)
      (closedDeRhamSecRes sX _ r (closedCechComponent sX c (α ∘ k.succAbove)))).symm
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    frobDeRhamSecRes sX p _ r
      (C.onClosed _ (closedCechComponent sX c (α ∘ k.succAbove)))) =
    C.onClosed _ (closedCechComponent sX (closedFormCechDiff sX V r q c) α)
  rw [hsum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact ((map_zsmul (C.onClosed (V.inter α)) ((-1 : ℤ) ^ k.val)
    (closedDeRhamSecRes sX _ r (closedCechComponent sX c (α ∘ k.succAbove)))).trans (congrArg (((-1 : ℤ) ^ k.val) • ·)
      (C.natural _ _))).symm

/-- Componentwise Cartier carries cocycles of closed forms to twisted Čech cocycles. -/
lemma cechCartier_closed {V : FinAffineCover X} {r q : ℕ}
    (C : ClosedCartierFamily sX p r) (c : ClosedCech sX V r q) :
    frobCechDiff sX p V r q
      (cechCartierCochain sX p C V q ⟨c.val, c.deRham_closed⟩) = 0 := by
  rw [cechCartierCochain_diff]
  have hc : closedFormCechDiff sX V r q ⟨c.val, c.deRham_closed⟩ = 0 :=
    Subtype.ext c.cech_closed
  rw [hc, map_zero]

/-- A change of closed lift changes its Cartier image by the negative Čech coboundary. -/
lemma cechCartier_change_lift {V : FinAffineCover X} {r : ℕ}
    (C : ClosedCartierFamily sX p r) (c c' : ClosedCechOne sX V r)
    (ζ : closedFormCechObj sX V r 0)
    (hζ : c'.val - c.val = -cechDiff sX V.open_ r 0 ζ.val) :
    cechCartierCochain sX p C V 1 ⟨c'.val, c'.deRham_closed⟩ -
      cechCartierCochain sX p C V 1 ⟨c.val, c.deRham_closed⟩ =
        -frobCechDiff sX p V r 0 (cechCartierCochain sX p C V 0 ζ) := by
  rw [← map_sub, cechCartierCochain_diff, ← map_neg]
  apply congrArg (cechCartierCochain sX p C V 1)
  exact Subtype.ext hζ

/-- Restriction respects equal overlap-index functions in the twisted coefficient system. -/
lemma frobDeRhamSecRes_cech_congr (V : FinAffineCover X) {r q : ℕ}
    (c : frobCechObj sX p V r q) {U : X.Opens}
    {α₁ α₂ : Fin (q + 1) → Fin V.m} (hα : α₁ = α₂)
    (h₁ : U ≤ V.inter α₁) (h₂ : U ≤ V.inter α₂) :
    frobDeRhamSecRes sX p h₁ r (c α₁) = frobDeRhamSecRes sX p h₂ r (c α₂) := by
  subst hα
  rfl

private lemma frob_predAbove_succAbove_swap {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (i.predAbove j).predAbove (j.succAbove i) = i := by
  ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private lemma frob_parity_swap_succAbove_predAbove {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ ((j.succAbove i).1 + (i.predAbove j).1) = -(-1 : ℤ) ^ (j.1 + i.1) := by
  by_cases h : i.castSucc < j
  · have h1 : (j.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
    have h2 : (i.predAbove j).1 = j.1 - 1 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ h]; rfl
    have hlt : i.1 < j.1 := h
    rw [h1, h2]
    have hsum : j.1 + i.1 = (i.1 + (j.1 - 1)) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one, neg_neg]
  · have hle : j ≤ i.castSucc := not_lt.mp h
    have h1 : (j.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
    have h2 : (i.predAbove j).1 = j.1 := by rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
    rw [h1, h2]
    have hsum : i.1 + 1 + j.1 = (j.1 + i.1) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one]

/-- The twisted Čech differential squares to zero. -/
lemma frobCechDiff_comp (V : FinAffineCover X) (r q : ℕ) :
    (frobCechDiff sX p V r (q + 1)).comp (frobCechDiff sX p V r q) = 0 := by
  refine LinearMap.ext fun c => ?_
  funext α
  change ∑ j : Fin (q + 3), (-1 : ℤ) ^ j.1 •
      frobDeRhamSecRes sX p (opensInter_le_face V.open_ α j) r
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
          frobDeRhamSecRes sX p (opensInter_le_face V.open_ (α ∘ j.succAbove) i) r
            (c ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  have hterm : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ j.1 • frobDeRhamSecRes sX p (opensInter_le_face V.open_ α j) r
        ((-1 : ℤ) ^ i.1 • frobDeRhamSecRes sX p (opensInter_le_face V.open_ (α ∘ j.succAbove) i) r
          (c ((α ∘ j.succAbove) ∘ i.succAbove))) =
      (-1 : ℤ) ^ (j.1 + i.1) •
        frobDeRhamSecRes sX p
          ((opensInter_le_face V.open_ α j).trans (opensInter_le_face V.open_ (α ∘ j.succAbove) i)) r
          (c (α ∘ j.succAbove ∘ i.succAbove)) := by
    intro j i
    rw [map_zsmul, smul_smul, ← pow_add, frobDeRhamSecRes_comp_apply]
    rfl
  simp_rw [map_sum, Finset.smul_sum, hterm]
  rw [← Fintype.sum_prod_type']
  let f : Fin (q + 3) × Fin (q + 2) → frobDeRhamSec sX p (opensInter V.open_ α) r := fun ji =>
    (-1 : ℤ) ^ (ji.1.1 + ji.2.1) •
      frobDeRhamSecRes sX p
        ((opensInter_le_face V.open_ α ji.1).trans (opensInter_le_face V.open_ (α ∘ ji.1.succAbove) ji.2)) r
        (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove))
  change ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = 0
  let sA : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ji.2.castSucc < ji.1
  let sB : Finset (Fin (q + 3) × Fin (q + 2)) :=
    Finset.univ.filter fun ji => ¬ (ji.2.castSucc < ji.1)
  have hsplit : ∑ ji : Fin (q + 3) × Fin (q + 2), f ji = (∑ ji ∈ sA, f ji) + (∑ ji ∈ sB, f ji) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ji => ji.2.castSucc < ji.1) f).symm
  rw [hsplit]
  have hbij : ∑ ji ∈ sB, f ji = ∑ ji ∈ sA, f (ji.1.succAbove ji.2, ji.2.predAbove ji.1) := by
    refine (Finset.sum_bij (fun ji _ => (ji.1.succAbove ji.2, ji.2.predAbove ji.1)) ?_ ?_ ?_ ?_).symm
    · intro ji hji
      simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
      have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hji]; rfl
      have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 - 1 := by
        rw [Fin.predAbove_of_castSucc_lt _ _ hji]; rfl
      have hlt : ji.2.1 < ji.1.1 := hji
      change ¬ ((ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1)
      omega
    · intro ji₁ _ ji₂ _ heq
      have h1 : ji₁.1.succAbove ji₁.2 = ji₂.1.succAbove ji₂.2 := congrArg Prod.fst heq
      have h2 : ji₁.2.predAbove ji₁.1 = ji₂.2.predAbove ji₂.1 := congrArg Prod.snd heq
      ext
      · have := congrArg₂ Fin.succAbove h1 h2
        simpa [Fin.succAbove_succAbove_predAbove] using congrArg Fin.val this
      · have := congrArg₂ Fin.predAbove h2 h1
        simpa [frob_predAbove_succAbove_swap] using congrArg Fin.val this
    · intro ji hji
      refine ⟨(ji.1.succAbove ji.2, ji.2.predAbove ji.1), ?_, ?_⟩
      · simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hji ⊢
        have hle : ji.1 ≤ ji.2.castSucc := not_lt.mp hji
        have h1 : (ji.1.succAbove ji.2).1 = ji.2.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
        have h2 : (ji.2.predAbove ji.1).1 = ji.1.1 := by
          rw [Fin.predAbove_of_le_castSucc _ _ hle]; rfl
        change (ji.2.predAbove ji.1).1 < (ji.1.succAbove ji.2).1
        have hle' : ji.1.1 ≤ ji.2.1 := hle
        omega
      · exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (frob_predAbove_succAbove_swap _ _)
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ji _ => ?_
  dsimp only [f]
  have hcomp : α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove =
      α ∘ ji.1.succAbove ∘ ji.2.succAbove := by
    funext k
    exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove ji.1 ji.2 k)
  have hres :
      frobDeRhamSecRes sX p
          ((opensInter_le_face V.open_ α (ji.1.succAbove ji.2)).trans
            (opensInter_le_face V.open_ (α ∘ (ji.1.succAbove ji.2).succAbove) (ji.2.predAbove ji.1))) r
          (c (α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove)) =
      frobDeRhamSecRes sX p
          ((opensInter_le_face V.open_ α ji.1).trans (opensInter_le_face V.open_ (α ∘ ji.1.succAbove) ji.2)) r
          (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove)) :=
    frobDeRhamSecRes_cech_congr sX p V c hcomp _ _
  rw [hres, frob_parity_swap_succAbove_predAbove, neg_smul, add_neg_cancel]

/-- Čech complex of forms on the Frobenius-twisted section rings. -/
def frobCechComplex (V : FinAffineCover X) (r : ℕ) : KComplex.{u, u} R :=
  KComplex.ofNat (frobCechObj sX p V r) (frobCechDiff sX p V r)
    (frobCechDiff_comp sX p V r)

/-- Čech cohomology of the twisted differential-form coefficient system. -/
abbrev H_frobCech (V : FinAffineCover X) (r q : ℕ) :=
  (frobCechComplex sX p V r).H (Int.ofNat q)

/-- The componentwise operator as a map of Čech complexes. -/
def cechCartierComplexMap {r : ℕ} (C : ClosedCartierFamily sX p r)
    (V : FinAffineCover X) :
    KChainMap (closedFormCechComplex sX V r) (frobCechComplex sX p V r) where
  f k := match k with
    | .ofNat q => cechCartierCochain sX p C V q
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat q => LinearMap.ext (cechCartierCochain_diff sX p C V q)
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The twisted Čech class of the componentwise Cartier image. -/
def ClosedCech.cartierH {V : FinAffineCover X} {r q : ℕ}
    (C : ClosedCartierFamily sX p r) (c : ClosedCech sX V r q) :
    H_frobCech sX p V r q :=
  (cechCartierComplexMap sX p C V).mapH (Int.ofNat q) (c.toClosedH sX)

/-- A closed coboundary change preserves the twisted Čech class of Cartier. -/
lemma ClosedCech.cartierH_eq_of_coboundary {V : FinAffineCover X} {r q : ℕ}
    (C : ClosedCartierFamily sX p r) (c c' : ClosedCech sX V r (q + 1))
    (ζ : closedFormCechObj sX V r q)
    (hζ : c.val - c'.val = cechDiff sX V.open_ r q ζ.val) :
    c.cartierH sX p C = c'.cartierH sX p C :=
  congrArg ((cechCartierComplexMap sX p C V).mapH (Int.ofNat (q + 1)))
    (ClosedCech.toClosedH_eq_of_coboundary sX c c' ζ hζ)

/-- The Cartier class is independent of the chosen local primitives. -/
lemma ClosedCechOne.ofPrimitive_cartierH_independent (V : FinAffineCover X) (r : ℕ)
    (C : ClosedCartierFamily sX p r)
    (γ : cechObj sX V.open_ r 1) (φ : cechObj sX V.open_ (r + 1) 0)
    (ξ ξ' : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγφ : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 φ)
    (hξ : cechDeRhamDH sX V r 0 ξ = φ) (hξ' : cechDeRhamDH sX V r 0 ξ' = φ) :
    (ClosedCechOne.ofPrimitive sX V r γ φ ξ hγ hγφ hξ).cartierH sX p C =
      (ClosedCechOne.ofPrimitive sX V r γ φ ξ' hγ hγφ hξ').cartierH sX p C :=
  congrArg ((cechCartierComplexMap sX p C V).mapH 1)
    (ClosedCechOne.ofPrimitive_toClosedH_independent sX V r γ φ ξ ξ' hγ hγφ hξ hξ')

namespace Refinement

variable {sX p} {U V : FinAffineCover X}

/-- Pull back twisted Čech cochains along a refinement. -/
def frobCochainMap (ρ : Refinement U V) (r q : ℕ) :
    frobCechObj sX p U r q →ₗ[R] frobCechObj sX p V r q where
  toFun c α := frobDeRhamSecRes sX p (ρ.inter_le α) r (c (ρ.index ∘ α))
  map_add' c d := by funext α; exact map_add _ _ _
  map_smul' a c := by funext α; exact map_smul _ a _

lemma frobCochainMap_diff (ρ : Refinement U V) (r q : ℕ)
    (c : frobCechObj sX p U r q) :
    frobCechDiff sX p V r q (ρ.frobCochainMap r q c) =
      ρ.frobCochainMap r (q + 1) (frobCechDiff sX p U r q c) := by
  funext α
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    frobDeRhamSecRes sX p _ r (frobDeRhamSecRes sX p _ r (c _))) =
      frobDeRhamSecRes sX p _ r (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        frobDeRhamSecRes sX p _ r (c _))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, frobDeRhamSecRes_comp_apply, frobDeRhamSecRes_comp_apply]
  rfl

/-- Refinement acts on the twisted Čech complex. -/
def frobComplexMap (ρ : Refinement U V) (r : ℕ) :
    KChainMap (frobCechComplex sX p U r) (frobCechComplex sX p V r) where
  f k := match k with
    | .ofNat q => ρ.frobCochainMap r q
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat q => LinearMap.ext (ρ.frobCochainMap_diff r q)
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- Refinement on twisted Čech cohomology. -/
def mapFrobH (ρ : Refinement U V) (r q : ℕ) :
    H_frobCech sX p U r q →ₗ[R] H_frobCech sX p V r q :=
  (ρ.frobComplexMap r).mapH (Int.ofNat q)

/-- The componentwise Cartier operator is compatible with refinement on cochains. -/
lemma cechCartierCochain_natural (ρ : Refinement U V) {r : ℕ}
    (C : ClosedCartierFamily sX p r) (q : ℕ) (c : closedFormCechObj sX U r q) :
    cechCartierCochain sX p C V q (ρ.closedCochainMap r q c) =
      ρ.frobCochainMap r q (cechCartierCochain sX p C U q c) := by
  funext α
  exact C.natural (ρ.inter_le α) (closedCechComponent sX c (ρ.index ∘ α))

/-- The square of Čech-complex maps commutes before passing to cohomology. -/
lemma cechCartierComplexMap_natural (ρ : Refinement U V) {r : ℕ}
    (C : ClosedCartierFamily sX p r) :
    (cechCartierComplexMap sX p C V).comp (ρ.closedComplexMap r) =
      (ρ.frobComplexMap r).comp (cechCartierComplexMap sX p C U) := by
  apply KChainMap.ext
  intro k
  cases k with
  | ofNat q => exact LinearMap.ext (ρ.cechCartierCochain_natural C q)
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

/-- Cartier on closed Čech classes commutes with refinement. -/
lemma cartierH_mapClosed (ρ : Refinement U V) {r q : ℕ}
    (C : ClosedCartierFamily sX p r) (c : ClosedCech sX U r q) :
    (ρ.mapClosed c).cartierH sX p C = ρ.mapFrobH r q (c.cartierH sX p C) := by
  have h := congrArg (fun f ↦ f.mapH (Int.ofNat q)) (ρ.cechCartierComplexMap_natural C)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
  exact LinearMap.congr_fun h (c.toClosedH sX)

end Refinement

/-- A chosen polynomial Frobenius square on an algebra. -/
structure CartierFrobChart (A : Type u) [CommRing A] [Algebra R A] where
  dimension : ℕ
  coordinates : MvPolynomial (Fin dimension) R →ₐ[R] A
  square : HasEtaleFrobSquare R p coordinates

/-- Closed section forms and cycles of the Frobenius-linear complex have the same elements. -/
def closedDeRhamSecToFrobCycles (U : X.Opens) (r : ℕ) :
    closedDeRhamSec sX U r →ₗ[R]
      (deRhamFrobComplex R p (Sec sX U)).cycles (Int.ofNat r) where
  toFun ω := ⟨ω.val, ω.property⟩
  map_add' _ _ := rfl
  map_smul' a ω := by
    apply Subtype.ext
    exact (deRhamFrobCycles_base_smul_val R p (Sec sX U) r a ⟨ω.val, ω.property⟩).symm

/-- The concrete local Cartier operator on a section ring with a Frobenius chart. -/
def closedDeRhamSecCartier (U : X.Opens) (chart : CartierFrobChart (R := R) p (Sec sX U))
    (r : ℕ) : closedDeRhamSec sX U r →ₗ[R] frobDeRhamSec sX p U r := by
  letI := chart.square
  exact ((etaleCartier R p chart.dimension chart.coordinates r).restrictScalars R).comp
    (closedDeRhamSecToFrobCycles sX p U r)

lemma closedDeRhamSecCartier_natural {U W : X.Opens} (h : W ≤ U)
    (chartU : CartierFrobChart (R := R) p (Sec sX U))
    (chartW : CartierFrobChart (R := R) p (Sec sX W))
    (r : ℕ) (ω : closedDeRhamSec sX U r) :
    closedDeRhamSecCartier sX p W chartW r (closedDeRhamSecRes sX h r ω) =
      frobDeRhamSecRes sX p h r (closedDeRhamSecCartier sX p U chartU r ω) := by
  let := chartU.square
  let := chartW.square
  exact etaleCartier_natural R p chartU.dimension chartU.coordinates
    chartW.dimension chartW.coordinates (secRes sX h) r ⟨ω.val, ω.property⟩

/-- Concrete all-open Cartier families, for a scheme supplied with a Frobenius chart on each section ring. -/
def ClosedCartierFamily.ofEtale
    (charts : ∀ U : X.Opens, CartierFrobChart (R := R) p (Sec sX U)) (r : ℕ) :
    ClosedCartierFamily sX p r where
  onClosed U := closedDeRhamSecCartier sX p U (charts U) r
  natural h ω := closedDeRhamSecCartier_natural sX p h _ _ r ω

/-- Concrete Cartier in one Čech degree needs charts only on the intersections in that degree. -/
def cechCartierCochainOfEtale (V : FinAffineCover X) (r q : ℕ)
    (charts : ∀ α : Fin (q + 1) → Fin V.m,
      CartierFrobChart (R := R) p (Sec sX (V.inter α))) :
    closedFormCechObj sX V r q →ₗ[R] frobCechObj sX p V r q where
  toFun c α := closedDeRhamSecCartier sX p (V.inter α) (charts α) r
    (closedCechComponent sX c α)
  map_add' c d := by
    funext α
    exact map_add _ (closedCechComponent sX c α) (closedCechComponent sX d α)
  map_smul' a c := by
    funext α
    exact map_smul _ a (closedCechComponent sX c α)

/-- The concrete operators in two consecutive Čech degrees commute with the Čech differential. -/
lemma cechCartierCochainOfEtale_diff (V : FinAffineCover X) (r q : ℕ)
    (charts : ∀ α : Fin (q + 1) → Fin V.m,
      CartierFrobChart (R := R) p (Sec sX (V.inter α)))
    (nextCharts : ∀ α : Fin (q + 2) → Fin V.m,
      CartierFrobChart (R := R) p (Sec sX (V.inter α)))
    (c : closedFormCechObj sX V r q) :
    frobCechDiff sX p V r q (cechCartierCochainOfEtale sX p V r q charts c) =
      cechCartierCochainOfEtale sX p V r (q + 1) nextCharts
        (closedFormCechDiff sX V r q c) := by
  funext α
  have hsum : closedCechComponent sX (closedFormCechDiff sX V r q c) α =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        closedDeRhamSecRes sX (opensInter_le_face V.open_ α k) r
          (closedCechComponent sX c (α ∘ k.succAbove)) := by
    apply Subtype.ext
    change (cechDiff sX V.open_ r q c.val) α =
      (closedDeRhamSec sX (V.inter α) r).subtype (∑ k : Fin (q + 2),
        (-1 : ℤ) ^ k.val • closedDeRhamSecRes sX _ r
          (closedCechComponent sX c (α ∘ k.succAbove)))
    rw [map_sum]
    change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      deRhamSecRes sX _ r (c.val (α ∘ k.succAbove))) = _
    apply Finset.sum_congr rfl
    intro k _
    exact (map_zsmul (closedDeRhamSec sX (V.inter α) r).subtype
      ((-1 : ℤ) ^ k.val)
      (closedDeRhamSecRes sX _ r (closedCechComponent sX c (α ∘ k.succAbove)))).symm
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    frobDeRhamSecRes sX p _ r
      (closedDeRhamSecCartier sX p _ (charts _) r
        (closedCechComponent sX c (α ∘ k.succAbove)))) =
      closedDeRhamSecCartier sX p _ (nextCharts α) r
        (closedCechComponent sX (closedFormCechDiff sX V r q c) α)
  rw [hsum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact ((map_zsmul (closedDeRhamSecCartier sX p _ (nextCharts α) r)
    ((-1 : ℤ) ^ k.val)
    (closedDeRhamSecRes sX _ r (closedCechComponent sX c (α ∘ k.succAbove)))).trans
      (congrArg (((-1 : ℤ) ^ k.val) • ·)
        (closedDeRhamSecCartier_natural sX p _ _ _ r _))).symm

/-- Chart and pairwise-overlap data suffice for the change-of-lift coboundary formula. -/
lemma cechCartier_change_lift_ofEtale (V : FinAffineCover X) (r : ℕ)
    (charts : ∀ α : Fin 1 → Fin V.m,
      CartierFrobChart (R := R) p (Sec sX (V.inter α)))
    (overlaps : ∀ α : Fin 2 → Fin V.m,
      CartierFrobChart (R := R) p (Sec sX (V.inter α)))
    (c c' : ClosedCechOne sX V r) (ζ : closedFormCechObj sX V r 0)
    (hζ : c'.val - c.val = -cechDiff sX V.open_ r 0 ζ.val) :
    cechCartierCochainOfEtale sX p V r 1 overlaps ⟨c'.val, c'.deRham_closed⟩ -
      cechCartierCochainOfEtale sX p V r 1 overlaps ⟨c.val, c.deRham_closed⟩ =
        -frobCechDiff sX p V r 0 (cechCartierCochainOfEtale sX p V r 0 charts ζ) := by
  rw [← map_sub, cechCartierCochainOfEtale_diff, ← map_neg]
  apply congrArg (cechCartierCochainOfEtale sX p V r 1 overlaps)
  exact Subtype.ext hζ

/-- Frobenius-square data on precisely the finite intersections of a cover. -/
structure EtaleCartierCover (V : FinAffineCover X) where
  chart : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
    CartierFrobChart (R := R) p (Sec sX (V.inter α))

/-- The concrete Cartier chain map for a cover with Frobenius charts on its intersections. -/
def EtaleCartierCover.complexMap {V : FinAffineCover X} (C : EtaleCartierCover sX p V) (r : ℕ) :
    KChainMap (closedFormCechComplex sX V r) (frobCechComplex sX p V r) where
  f k := match k with
    | .ofNat q => cechCartierCochainOfEtale sX p V r q (C.chart q)
    | .negSucc _ => 0
  comm k := match k with
    | .ofNat q => LinearMap.ext (cechCartierCochainOfEtale_diff sX p V r q (C.chart q) (C.chart (q + 1)))
    | .negSucc 0 => LinearMap.ext fun _ ↦ (map_zero _).symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

/-- The concrete Cartier image of a closed Čech class. -/
def EtaleCartierCover.mapH {V : FinAffineCover X} (C : EtaleCartierCover sX p V) (r q : ℕ) :
    H_closedCech sX V r q →ₗ[R] H_frobCech sX p V r q :=
  (C.complexMap sX p r).mapH (Int.ofNat q)

/-- A change of local primitives leaves the concrete Cartier Čech class unchanged. -/
lemma EtaleCartierCover.ofPrimitive_independent {V : FinAffineCover X}
    (C : EtaleCartierCover sX p V) (r : ℕ)
    (γ : cechObj sX V.open_ r 1) (η : cechObj sX V.open_ (r + 1) 0)
    (ξ ξ' : cechObj sX V.open_ r 0)
    (hγ : cechDiff sX V.open_ r 1 γ = 0)
    (hγη : cechDeRhamDH sX V r 1 γ = cechDiff sX V.open_ (r + 1) 0 η)
    (hξ : cechDeRhamDH sX V r 0 ξ = η) (hξ' : cechDeRhamDH sX V r 0 ξ' = η) :
    C.mapH sX p r 1 ((ClosedCechOne.ofPrimitive sX V r γ η ξ hγ hγη hξ).toClosedH sX) =
      C.mapH sX p r 1 ((ClosedCechOne.ofPrimitive sX V r γ η ξ' hγ hγη hξ').toClosedH sX) :=
  congrArg (C.mapH sX p r 1)
    (ClosedCechOne.ofPrimitive_toClosedH_independent sX V r γ η ξ ξ' hγ hγη hξ hξ')

namespace Refinement

variable {sX p} {U V : FinAffineCover X}

/-- The concrete operators commute with refinement, even with independently chosen coordinate charts. -/
lemma cechCartierCochainOfEtale_natural (ρ : Refinement U V)
    (C : EtaleCartierCover sX p U) (D : EtaleCartierCover sX p V)
    (r q : ℕ) (c : closedFormCechObj sX U r q) :
    cechCartierCochainOfEtale sX p V r q (D.chart q) (ρ.closedCochainMap r q c) =
      ρ.frobCochainMap r q (cechCartierCochainOfEtale sX p U r q (C.chart q) c) := by
  funext α
  exact closedDeRhamSecCartier_natural sX p (ρ.inter_le α)
    (C.chart q (ρ.index ∘ α)) (D.chart q α) r
      (closedCechComponent sX c (ρ.index ∘ α))

lemma etaleCartierComplexMap_natural (ρ : Refinement U V)
    (C : EtaleCartierCover sX p U) (D : EtaleCartierCover sX p V) (r : ℕ) :
    (D.complexMap sX p r).comp (ρ.closedComplexMap r) =
      (ρ.frobComplexMap r).comp (C.complexMap sX p r) := by
  apply KChainMap.ext
  intro k
  cases k with
  | ofNat q => exact LinearMap.ext (ρ.cechCartierCochainOfEtale_natural C D r q)
  | negSucc _ => exact LinearMap.ext fun _ ↦ rfl

/-- Concrete Cartier on closed Čech cohomology commutes with refinement. -/
lemma etaleCartier_mapClosed (ρ : Refinement U V)
    (C : EtaleCartierCover sX p U) (D : EtaleCartierCover sX p V)
    {r q : ℕ} (c : ClosedCech sX U r q) :
    D.mapH sX p r q ((ρ.mapClosed c).toClosedH sX) =
      ρ.mapFrobH r q (C.mapH sX p r q (c.toClosedH sX)) := by
  have h := congrArg (fun f ↦ f.mapH (Int.ofNat q)) (ρ.etaleCartierComplexMap_natural C D r)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
  exact LinearMap.congr_fun h (c.toClosedH sX)

end Refinement

end TwistedCoefficients

end HodgeComputer.CechDeRham
