import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.KunnethMayerVietoris

/-!
# Refinement isomorphism at fixed form degree

For two finite affine covers of a separated scheme the comparison with the pure
double Čech complex is a quasi-isomorphism in either direction. Refining the first
cover fixes the other augmentation, so it induces an isomorphism even before one
introduces the differential of forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham.Refinement
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (s : X ⟶ Spec (CommRingCat.of R)) {U V : FinAffineCover X}
  (ρ : Refinement U V) (W : FinAffineCover X) (p : ℕ)

local notation "B" => pureDoubleCech s U.open_ W.open_ p
local notation "C" => pureDoubleCech s V.open_ W.open_ p

private def refineFirst (a b : ℕ) : (B).obj a b →ₗ[R] (C).obj a b where
  toFun c α β := deRhamSecRes s (inf_le_inf_right (W.inter β) (ρ.inter_le α)) p
    (c (ρ.index ∘ α) β)
  map_add' _ _ := by funext α β; exact map_add _ _ _
  map_smul' k c := by
    funext α β
    exact map_smul (deRhamSecRes s (inf_le_inf_right (W.inter β) (ρ.inter_le α)) p)
      k (c (ρ.index ∘ α) β)

private lemma refineFirst_dH (a b : ℕ) (x : (B).obj a b) :
    (C).dH a b (refineFirst s ρ W p a b x) = refineFirst s ρ W p (a+1) b ((B).dH a b x) := by
  funext α β
  change (∑ i : Fin (a+2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (deRhamSecRes s _ p (x _ β))) =
    deRhamSecRes s _ p (∑ i : Fin (a+2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p (x _ β))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

private lemma refineFirst_dV (a b : ℕ) (x : (B).obj a b) :
    (C).dV a b (refineFirst s ρ W p a b x) = refineFirst s ρ W p a (b+1) ((B).dV a b x) := by
  funext α β
  change (∑ i : Fin (b+2), (-1 : ℤ) ^ i.val •
      deRhamSecRes s _ p (deRhamSecRes s _ p (x _ _))) =
    deRhamSecRes s _ p (∑ i : Fin (b+2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p (x _ _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private def refineTot (n : ℕ) : (B).totObj n →ₗ[R] (C).totObj n where
  toFun x a b h := refineFirst s ρ W p a b (x a b h)
  map_add' _ _ := by funext a b h; exact map_add _ _ _
  map_smul' k x := by funext a b h; exact map_smul (refineFirst s ρ W p a b) k (x a b h)

private def refineDouble : KChainMap (B).tot (C).tot where
  f n := match n with
    | Int.ofNat m => refineTot s ρ W p m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => by
      refine LinearMap.ext fun (x : (B).totObj m) => ?_
      funext a b h
      have hh : a + b = m + 1 := h.down
      change (C).totD m (refineTot s ρ W p m x) a b h =
        refineFirst s ρ W p a b ((B).totD m x a b h)
      cases a <;> cases b
      · omega
      · rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
        exact refineFirst_dV s ρ W p _ _ _
      · rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
        exact refineFirst_dH s ρ W p _ _ _
      · rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul,
          ← refineFirst_dH, ← refineFirst_dV]
        rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      change 0 = refineTot s ρ W p 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma refine_col :
    (refineDouble s ρ W p).comp (pureDoubleCechColMap s U.open_ W.open_ p) =
      (pureDoubleCechColMap s V.open_ W.open_ p).comp (ρ.formComplexMap p) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : cechObj s U.open_ p m) => ?_
    funext a b h
    cases b with
    | succ b => exact map_zero (refineFirst s ρ W p a (b+1))
    | zero =>
      have ha : m = a := by have := h.down; omega
      subst m
      funext α β
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x _)) =
        deRhamSecRes s _ p (deRhamSecRes s _ p (x _))
      rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private lemma refine_row :
    (refineDouble s ρ W p).comp (pureDoubleCechRowMap s U.open_ W.open_ p) =
      pureDoubleCechRowMap s V.open_ W.open_ p := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : cechObj s W.open_ p m) => ?_
    funext a b h
    cases a with
    | succ a =>
      change refineFirst s ρ W p (a+1) b ((-1 : ℤ)^((a+1)*b) • 0) =
        (-1 : ℤ)^((a+1)*b) • 0
      rw [smul_zero, map_zero, smul_zero]
    | zero =>
      have hb : m = b := by have := h.down; omega
      subst m
      change refineFirst s ρ W p 0 b
        ((-1 : ℤ)^(0*b) • pureDoubleCechAugD s U.open_ W.open_ p b x) =
        (-1 : ℤ)^(0*b) • pureDoubleCechAugD s V.open_ W.open_ p b x
      rw [map_zsmul]
      congr 1
      funext α β
      change deRhamSecRes s _ p (deRhamSecRes s _ p (x β)) = deRhamSecRes s _ p (x β)
      rw [deRhamSecRes_comp_apply]

variable [X.IsSeparated]

private theorem col_iso (A : FinAffineCover X) :
    (pureDoubleCechColMap s A.open_ W.open_ p).IsQuasiIso := by
  apply pureDoubleCechColMap_isQuasiIso
  intro a α
  exact cechAugExact_of_affine s (A.inter_isAffine α) _
    (fun i => (A.inter_isAffine α).inf (W.isAffine i))
    (by rw [← inf_iSup_eq, W.covers, inf_top_eq]) p

private theorem row_iso (A : FinAffineCover X) :
    (pureDoubleCechRowMap s A.open_ W.open_ p).IsQuasiIso := by
  apply pureDoubleCechRowMap_isQuasiIso
  intro b β
  exact cechAugExact_of_affine s (W.inter_isAffine β) _
    (fun i => (A.isAffine i).inf (W.inter_isAffine β))
    (by rw [← iSup_inf_eq, A.covers, top_inf_eq]) p

/-- Coherent cohomology is unchanged by any refinement of finite affine covers. -/
theorem formComplexMap_isQuasiIso : (ρ.formComplexMap (sX := s) p).IsQuasiIso := by
  have h : (refineDouble s ρ U p).IsQuasiIso := by
    refine KChainMap.isQuasiIso_of_comp_right ?_ (row_iso s U p U)
    rw [refine_row]
    exact row_iso s U p V
  refine KChainMap.isQuasiIso_of_comp_left ?_ (col_iso s U p V)
  rw [← refine_col]
  exact h.comp (col_iso s U p U)

/-- The comparison on coherent cohomology does not depend on which containing
chart was selected for each member of the refinement. -/
theorem mapH_eq (σ : Refinement U V) (q : ℕ) :
    ρ.mapH (sX := s) p q = σ.mapH p q := by
  have aux (τ : Refinement U V) :
      (refineDouble s τ U p).mapH (Int.ofNat q) =
        (refineDouble s σ U p).mapH (Int.ofNat q) := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := (row_iso s U p U (Int.ofNat q)).surjective z
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← KChainMap.mapH_comp,
      ← KChainMap.mapH_comp, refine_row, refine_row]
  refine LinearMap.ext fun z => (col_iso s U p V (Int.ofNat q)).injective ?_
  change _ = (pureDoubleCechColMap s V.open_ U.open_ p).mapH (Int.ofNat q)
    ((σ.formComplexMap p).mapH (Int.ofNat q) z)
  unfold mapH
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← KChainMap.mapH_comp,
    ← KChainMap.mapH_comp, ← refine_col, ← refine_col, KChainMap.mapH_comp,
    KChainMap.mapH_comp, aux ρ]

/-- Change of affine cover in a single Čech row. -/
def formEquiv (q : ℕ) : H_cech s U p q ≃ₗ[R] H_cech s V p q :=
  LinearEquiv.ofBijective (ρ.mapH p q) (formComplexMap_isQuasiIso s ρ p (Int.ofNat q))

/-- Each positive-degree cocycle upstairs has a representative downstairs, with
a witness for the difference on the finer cover. -/
theorem exists_descent (q : ℕ) (z : cechObj s V.open_ p (q + 1))
    (hz : cechDiff s V.open_ p (q + 1) z = 0) :
    ∃ y : cechObj s U.open_ p (q + 1), cechDiff s U.open_ p (q + 1) y = 0 ∧
      ∃ b : cechObj s V.open_ p q,
        ρ.cochainMap p (q + 1) y - z = cechDiff s V.open_ p q b := by
  let D := cechFormComplex s V p
  obtain ⟨y, hy⟩ := (formEquiv s ρ p (q + 1)).surjective (D.mkH (Int.ofNat (q + 1)) z hz)
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  obtain ⟨y, hy₀⟩ := y
  change cechObj s U.open_ p (q + 1) at y
  change cechDiff s U.open_ p (q + 1) y = 0 at hy₀
  change D.mkH (Int.ofNat (q + 1)) (ρ.cochainMap p (q + 1) y)
    (by
      change cechDiff s V.open_ p (q + 1) (ρ.cochainMap p (q + 1) y) = 0
      rw [cochainMap_diff]
      exact (congrArg (ρ.cochainMap p (q + 2)) hy₀).trans (map_zero _)) = D.mkH (Int.ofNat (q + 1)) z hz at hy
  obtain ⟨b, hb⟩ := (D.mem_boundaries_succ_iff (Int.ofNat q) _).mp
    ((D.mkH_eq_mkH_iff _ _ _ _ _).mp hy)
  exact ⟨y, hy₀, b, hb.symm⟩

end HodgeComputer.CechDeRham.Refinement
