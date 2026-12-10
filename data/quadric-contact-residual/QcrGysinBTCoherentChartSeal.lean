import Proposal.QcrGysinBTCoherentDivisorRepSeal
import Proposal.QcrGysinBTGluedOverlapClose

/-!
# Fixed-degree fraction comparisons and coherent chart laws

This consolidated module establishes the fixed-degree principal fraction
comparisons and coherent chart restriction laws on the affine overlap:
1. Identification of fixed-degree principal Čech cohomology with the full
   principal fraction module, coherent support enlargement, and naturality of
   the fixed-degree residue boundary (`QcrGysinBTCoherentChartLaws`).
2. Localization-back comparison from principal localizations of fraction
   modules and coherent chart enlargement (`QcrGysinBTCoherentChartLawsClose`).
3. First-power determinant transition for principal coherent enlargement and
   scalar linearity of the localization-back comparison
   (`QcrGysinBTCoherentChartLawsEnd`).
4. First-power chart fraction identification with its determinant numerator on
   every smooth incidence chart (`QcrGysinBTCoherentChartSeal`).
-/

set_option autoImplicit false

noncomputable section

section CoherentChartLaws

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTCoherentEnlargeFinal QcrGysinBTCoherentEnlargeClose

namespace QcrGysinBTCoherentChartLaws

section PrincipalFractions

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin (c + 2) → Sec s W) (p : ℕ)

private theorem topProjection_exact (x : algCechDeRhamObj K t p (c + 2)) :
    topRowProjection t p x = 0 ↔ ∃ y, algCechDeRhamDV t p (c + 1) y = x := by
  constructor
  · intro hx
    have hz := congrArg (coherentFractionEquiv t p) hx
    change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
      ((localDeRhamSub K (Sec s W) t p).mkQ (algCechDeRhamTopEval t p x))) =
        coherentFractionEquiv t p 0 at hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hz
    exact (algCechDeRhamTopEval_mem_localDeRhamSub_iff t p x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz)
  · rintro ⟨y, rfl⟩
    exact topRowProjection_dV t p y

private def orderedColumnToFraction :
    (orderedCechColumn s t p).H (c + 1) →ₗ[K] GenFrac (deRhamSec s W p) t :=
  let C := orderedCechColumn s t p
  (C.boundariesInCycles (c + 1)).liftQ
    ((topRowProjection t p).comp (C.cycles (c + 1)).subtype)
    (by
      intro x hx
      obtain ⟨y, hy⟩ := (C.mem_boundaries_succ_iff (c : ℤ) x.val).mp hx
      exact (topProjection_exact s t p x.val).mpr ⟨y, hy⟩)

private theorem topProjection_surjective : Function.Surjective (topRowProjection (K := K) t p) := by
  intro x
  obtain ⟨ω, hω⟩ := (localDeRhamSub K (Sec s W) t p).mkQ_surjective
    (coherentFractionEquiv t p x)
  let z : algCechDeRhamObj K t p (c + 2) := fun α ↦
    deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
      rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω
  have hz : algCechDeRhamTopEval t p z = ω := by
    change (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p ∘ₗ
      deRhamMap (locSubMapK (K := K) t _) p) ω = ω
    rw [← deRhamMap_comp]
    have h : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
        (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl (c + 2)) by
          rw [ordFinset_refl])) = AlgHom.id K (LocFull (Sec s W) t) := by
      apply AlgHom.ext
      intro a
      change locSubMap t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))
        (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl (c + 2)) by
          rw [ordFinset_refl]) a) = a
      rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
      rfl
    rw [h, deRhamMap_id, LinearMap.id_apply]
  refine ⟨z, (coherentFractionEquiv t p).injective ?_⟩
  change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
    ((localDeRhamSub K (Sec s W) t p).mkQ (algCechDeRhamTopEval t p z))) = _
  rw [LinearEquiv.apply_symm_apply, hz, hω]

private theorem orderedColumnToFraction_bijective :
    Function.Bijective (orderedColumnToFraction s t p) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
      exact (KComplex.mem_boundaries_succ_iff _ (c : ℤ) _).mpr
        ((topProjection_exact s t p x.val).mp hz)
  · intro z
    obtain ⟨x, hx⟩ := topProjection_surjective s t p z
    have hc : algCechDeRhamDV t p (c + 2) x = 0 := by
      funext α
      exact (isEmpty_ordEmb_of_lt (by omega : c + 2 < c + 2 + 1)).elim α
    exact ⟨(orderedCechColumn s t p).mkH (c + 1) x hc, hx⟩

private theorem principalCechToFraction_eq :
    principalCechToFraction s hW t p =
      (orderedColumnToFraction s t p).comp ((principalCechToOrdered s hW t p).mapH (c + 1)) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

/-- Fixed-degree principal Čech cohomology is the full fraction module.
This comparison includes four-generator charts and fractions of every pole order. -/
def principalFractionEquiv [CharZero K] [X.IsSeparated] :
    (cechCohomComplex s (basicOpenFam s t) p).H (c + 1) ≃ₗ[K]
      GenFrac (deRhamSec s W p) t :=
  LinearEquiv.ofBijective (principalCechToFraction s hW t p)
    (by
      rw [principalCechToFraction_eq]
      exact (orderedColumnToFraction_bijective s t p).comp
        (principalCechToOrdered_isQuasiIso s hW t p (c + 1)))

/-- Coherent support enlargement on full principal fraction modules, induced
by restriction between their principal complements at fixed form degree. -/
def principalCoherentEnlarge [CharZero K] [X.IsSeparated]
    (u : Fin (c + 2) → Sec s W)
    (hle : (⨆ i, basicOpenFam s u i) ≤ ⨆ i, basicOpenFam s t i) :
    GenFrac (deRhamSec s W p) t →ₗ[K] GenFrac (deRhamSec s W p) u :=
  (principalFractionEquiv s hW u p).toLinearMap.comp
    ((coherentOpenRestriction s (basicOpenFam s t) (basicOpenFam s u)
      (fun _ ↦ hW.basicOpen _) (fun _ ↦ hW.basicOpen _) hle p (c + 1)).comp
        (principalFractionEquiv s hW t p).symm.toLinearMap)

end PrincipalFractions

section BoundaryNaturality

attribute [local irreducible] KChainMap.mapH coherentResidueBoundaryOfExact

variable {K : Type} [Field K] {A B C A' B' C' : KComplex K}
variable (i : KChainMap A B) (r : KChainMap B C)
variable (hi : ∀ n, Function.Injective (i.f n))
variable (hr : ∀ n, Function.Surjective (r.f n))
variable (hex : ∀ n, LinearMap.range (i.f n) = LinearMap.ker (r.f n))
variable (i' : KChainMap A' B') (r' : KChainMap B' C')
variable (hi' : ∀ n, Function.Injective (i'.f n))
variable (hr' : ∀ n, Function.Surjective (r'.f n))
variable (hex' : ∀ n, LinearMap.range (i'.f n) = LinearMap.ker (r'.f n))

/-- Naturality of the frozen fixed-degree residue boundary under a map of
short exact coefficient complexes. No total de Rham realization is involved. -/
theorem coherentBoundary_natural
    (fA : KChainMap A A') (fB : KChainMap B B') (fC : KChainMap C C')
    (si : i'.comp fA = fB.comp i) (sr : r'.comp fB = fC.comp r) (x : C.H 2) :
    fA.mapH 3 (coherentResidueBoundaryOfExact i r hi hr hex x) =
      coherentResidueBoundaryOfExact i' r' hi' hr' hex' (fC.mapH 2 x) := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    obtain ⟨l, hl⟩ := hr 2 z.val
    have hmem : B.d 2 l ∈ LinearMap.range (i.f 3) := by
      rw [hex]
      change r.f 3 (B.d 2 l) = 0
      exact (r.comm_apply 2 l).symm.trans ((congrArg (C.d 2) hl).trans z.property)
    obtain ⟨a, ha⟩ := hmem
    have hac : A.d 3 a = 0 := hi 4
      ((i.comm_apply 3 a).symm.trans ((congrArg (B.d 3) ha).trans
        ((B.d_d 2 l).trans (map_zero _).symm)))
    have hsrc := coherentResidueBoundaryOfExact_mkH i r hi hr hex
      z.val z.property l ⟨a, hac⟩ hl ha
    have hzc : C'.d 2 (fC.f 2 z.val) = 0 :=
      (fC.comm_apply 2 z.val).trans ((congrArg (fC.f 3) z.property).trans (map_zero _))
    have hac' : A'.d 3 (fA.f 3 a) = 0 :=
      (fA.comm_apply 3 a).trans ((congrArg (fA.f 4) hac).trans (map_zero _))
    have hl' : r'.f 2 (fB.f 2 l) = fC.f 2 z.val := by
      have h := LinearMap.congr_fun (congrArg (fun F : KChainMap B C' ↦ F.f 2) sr) l
      exact h.trans (congrArg (fC.f 2) hl)
    have ha' : i'.f 3 (fA.f 3 a) = B'.d 2 (fB.f 2 l) := by
      have h := LinearMap.congr_fun (congrArg (fun F : KChainMap A B' ↦ F.f 3) si) a
      exact h.trans ((congrArg (fB.f 3) ha).trans (fB.comm_apply 2 l).symm)
    change fA.mapH 3 (coherentResidueBoundaryOfExact i r hi hr hex
      (C.mkH 2 z.val z.property)) =
        coherentResidueBoundaryOfExact i' r' hi' hr' hex'
          (fC.mapH 2 (C.mkH 2 z.val z.property))
    rw [hsrc]
    erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
    exact (coherentResidueBoundaryOfExact_mkH i' r' hi' hr' hex'
      (fC.f 2 z.val) hzc (fB.f 2 l) ⟨fA.f 3 a, hac'⟩ hl' ha').symm

end BoundaryNaturality

end QcrGysinBTCoherentChartLaws

end CoherentChartLaws

section CoherentChartLawsClose

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTGlobalCurveGysinBridge QcrGysinBTGlobalCurveGysinQuasiIso
open QcrGysinBTCoherentChartLaws QcrGysinBTCoherentEnlargeFinal

namespace QcrGysinBTCoherentChartLawsClose

section Localization

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}
variable (t : Fin r → A) (p : ℕ)

private def fractionQuotientA :
    deRhamModule K (LocFull A t) p →ₗ[A] GenFrac (deRhamModule K A p) t :=
  (fractionBoundaries (deRhamModule K A p) t).mkQ.comp
    ((deRhamModuleBaseChange K A (LocFull A t) p).symm.restrictScalars A).toLinearMap

private theorem fractionQuotientA_eq (ω : deRhamModule K (LocFull A t) p) :
    fractionQuotientA (K := K) t p ω = coherentQuotient (K := K) t p ω := by
  rfl

private def equationLocMap {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (J : Finset (Fin r)) :
    LocSub A t J →ₐ[K] LocSub B (φ ∘ t) J := by
  apply IsLocalization.Away.liftAlgHom (prodSub t J)
    (f := (IsScalarTower.toAlgHom K B (LocSub B (φ ∘ t) J)).comp φ)
  change IsUnit (algebraMap B (LocSub B (φ ∘ t) J) (φ (prodSub t J)))
  have he : φ (prodSub t J) = prodSub (φ ∘ t) J := by
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  rw [he]
  exact IsLocalization.Away.algebraMap_isUnit _

private theorem equationLocMap_base {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (J : Finset (Fin r)) (a : A) :
    equationLocMap t φ J (algebraMap A (LocSub A t J) a) =
      algebraMap B (LocSub B (φ ∘ t) J) (φ a) := by
  simp only [equationLocMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.comp_apply]
  rfl

private theorem equationForms_localized {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (g : A) [IsLocalization.Away g B]
    (J : Finset (Fin r)) :
    let φ := IsScalarTower.toAlgHom K A B
    let L := LocSub A t J
    let T := LocSub B (φ ∘ t) J
    letI : Algebra L T := (equationLocMap t φ J).toRingHom.toAlgebra
    let : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq
      (fun a ↦ (equationLocMap_base t φ J a).symm)
    let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq
      (fun a ↦ ((equationLocMap t φ J).commutes a).symm)
    IsLocalizedModule (Submonoid.powers g)
      ((deRhamMapA K L T p).restrictScalars A) := by
  dsimp only
  let φ := IsScalarTower.toAlgHom K A B
  let L := LocSub A t J
  let T := LocSub B (φ ∘ t) J
  let : Algebra L T := (equationLocMap t φ J).toRingHom.toAlgebra
  let : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (equationLocMap_base t φ J a).symm)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ ((equationLocMap t φ J).commutes a).symm)
  have he : algebraMap A B (prodSub t J) = prodSub (φ ∘ t) J := by
    change φ (prodSub t J) = prodSub (φ ∘ t) J
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  have : IsLocalization.Away (algebraMap A B (prodSub t J)) T := by
    rw [he]
    infer_instance
  have := IsLocalization.Away.commutes L B T (prodSub t J) g
  have := isLocalizedModule_deRhamModule K L T
    (Submonoid.powers (algebraMap A L g)) p
  exact IsLocalizedModule.restrictScalars_powers g (deRhamMapA K L T p)

private def equationFormsA {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (J : Finset (Fin r)) :
    deRhamModule K (LocSub A t J) p →ₗ[A]
      deRhamModule K (LocSub B ((IsScalarTower.toAlgHom K A B) ∘ t) J) p :=
  let φ := IsScalarTower.toAlgHom K A B
  let L := LocSub A t J
  let T := LocSub B (φ ∘ t) J
  letI : Algebra L T := (equationLocMap t φ J).toRingHom.toAlgebra
  letI : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (equationLocMap_base t φ J a).symm)
  letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq
    (fun a ↦ ((equationLocMap t φ J).commutes a).symm)
  (deRhamMapA K L T p).restrictScalars A

private theorem equationFormsA_localized {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (g : A) [IsLocalization.Away g B]
    (J : Finset (Fin r)) :
    IsLocalizedModule (Submonoid.powers g) (equationFormsA (K := K) (B := B) t p J) :=
  equationForms_localized (K := K) (B := B) t p g J

private theorem equationFormsA_face {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (i : Fin r)
    (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    equationFormsA (K := K) (B := B) t p Finset.univ
        (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω) =
      deRhamMap (K := K) (locSubMapK (K := K) ((IsScalarTower.toAlgHom K A B) ∘ t)
        (Finset.subset_univ (Finset.univ.erase i))) p
        (equationFormsA (K := K) (B := B) t p (Finset.univ.erase i) ω) := by
  let φ := IsScalarTower.toAlgHom K A B
  change deRhamMap (K := K) (equationLocMap t φ Finset.univ) p
    (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω) =
    deRhamMap (K := K) (locSubMapK (K := K) (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i))) p
      (deRhamMap (K := K) (equationLocMap t φ (Finset.univ.erase i)) p ω)
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  apply congrArg (fun ψ : LocSub A t (Finset.univ.erase i) →ₐ[K] LocFull B (φ ∘ t) ↦
    deRhamMap (K := K) ψ p ω)
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (Finset.univ.erase i)))
  ext a
  change equationLocMap t φ Finset.univ
    (locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (algebraMap A _ a)) =
    locSubMap (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i)) (equationLocMap t φ _ (algebraMap A _ a))
  rw [(locSubMap t (Finset.subset_univ (Finset.univ.erase i))).commutes, equationLocMap_base, equationLocMap_base,
    (locSubMap (φ ∘ t) (Finset.subset_univ (Finset.univ.erase i))).commutes]

private theorem equationFormsA_quotient {B : Type} [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B]
    (ω : deRhamModule K (LocFull A t) p) :
    genFracMap (IsScalarTower.toAlgHom K A B) t p (coherentQuotient (K := K) t p ω) =
      coherentQuotient (K := K) ((IsScalarTower.toAlgHom K A B) ∘ t) p
        (equationFormsA (K := K) (B := B) t p Finset.univ ω) := by
  apply (coherentFractionEquiv _ p).injective
  simp only [QcrGysinBTCoherentRowSeal.genFracMap, QcrGysinBTCoherentRow.coherentQuotient, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

private theorem fractionQuotientA_face (i : Fin r)
    (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    fractionQuotientA (K := K) t p
      (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω) = 0 := by
  rw [fractionQuotientA_eq]
  apply (coherentFractionEquiv (K := K) t p).injective
  simp only [QcrGysinBTCoherentRow.coherentQuotient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (le_iSup (fun j : Fin r ↦ LinearMap.range
      (deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase j))) p)) i ⟨ω, rfl⟩)

private theorem faceForms_smul (i : Fin r) (a : A)
    (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p) :
    deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p (a • ω) =
      a • deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p ω := by
  rw [← algebraMap_smul (LocSub A t (Finset.univ.erase i)) a ω, deRhamMap_smul]
  change locSubMap t (Finset.subset_univ (Finset.univ.erase i))
    (algebraMap A _ a) • _ = _
  rw [(locSubMap t (Finset.subset_univ (Finset.univ.erase i))).commutes,
    algebraMap_smul]

private theorem coherentQuotient_surjective : Function.Surjective (coherentQuotient (K := K) t p) :=
  (coherentFractionEquiv (K := K) t p).symm.surjective.comp (localDeRhamSub K A t p).mkQ_surjective

private def faceFormsA (i : Fin r) :
    deRhamModule K (LocSub A t (Finset.univ.erase i)) p →ₗ[A]
      deRhamModule K (LocFull A t) p where
  toFun := deRhamMap (K := K) (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p
  map_add' := map_add _
  map_smul' a ω := faceForms_smul t p i a ω

private theorem coherentQuotient_eq_zero_iff (ω : deRhamModule K (LocFull A t) p) :
    coherentQuotient (K := K) t p ω = 0 ↔ ω ∈ localDeRhamSub K A t p := by
  change (coherentFractionEquiv (K := K) t p).symm ((localDeRhamSub K A t p).mkQ ω) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero (localDeRhamSub K A t p)

private theorem localSub_le_ker {E : Type*} [AddCommGroup E] [Module K E]
    (F : deRhamModule K (LocFull A t) p →ₗ[K] E)
    (hF : ∀ (i : Fin r) (ω : deRhamModule K (LocSub A t (Finset.univ.erase i)) p),
      F (deRhamMap (K := K) (locSubMapK (K := K) t
        (Finset.subset_univ (Finset.univ.erase i))) p ω) = 0) :
    localDeRhamSub K A t p ≤ LinearMap.ker F := by
  apply iSup_le
  rintro i _ ⟨ω, rfl⟩
  exact hF i ω

variable {B : Type} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
variable (g : A) [IsLocalization.Away g B]

private def localizedFormLift :
    deRhamModule K (LocFull B ((IsScalarTower.toAlgHom K A B) ∘ t)) p →ₗ[A]
      LocalizedModule (Submonoid.powers g) (GenFrac (deRhamModule K A p) t) :=
  let F := equationFormsA (K := K) (B := B) t p Finset.univ
  letI := equationFormsA_localized (K := K) (B := B) t p g Finset.univ
  IsLocalizedModule.lift (Submonoid.powers g) F
    ((LocalizedModule.mkLinearMap (Submonoid.powers g) _).comp
      (fractionQuotientA t p))
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers g) _))

private theorem localizedFormLift_faces :
    localDeRhamSub K B ((IsScalarTower.toAlgHom K A B) ∘ t) p ≤
      LinearMap.ker ((localizedFormLift (B := B) t p g).restrictScalars K) := by
  apply localSub_le_ker
  intro i ω
  let φ := IsScalarTower.toAlgHom K A B
  let F := equationFormsA (K := K) (B := B) t p Finset.univ
  let Fi := equationFormsA (K := K) (B := B) t p (Finset.univ.erase i)
  have : IsLocalizedModule (Submonoid.powers g) F := equationFormsA_localized t p g _
  have : IsLocalizedModule (Submonoid.powers g) Fi := equationFormsA_localized t p g _
  have hz : (localizedFormLift (B := B) t p g).comp
      ((faceFormsA (K := K) (φ ∘ t) p i).restrictScalars A) = 0 := by
    refine IsLocalizedModule.ext (Submonoid.powers g) Fi
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers g) _)) ?_
    apply LinearMap.ext
    intro η
    change localizedFormLift (B := B) t p g
      (deRhamMap (locSubMapK (φ ∘ t)
        (Finset.subset_univ (Finset.univ.erase i))) p (Fi η)) = 0
    rw [← equationFormsA_face]
    change IsLocalizedModule.lift (Submonoid.powers g) F _ _ (F _) = 0
    rw [IsLocalizedModule.lift_apply]
    change LocalizedModule.mkLinearMap (Submonoid.powers g) _
      (fractionQuotientA (K := K) t p _) = 0
    rw [fractionQuotientA_face, map_zero]
  exact LinearMap.congr_fun hz ω

/-- Express fractions over a principal localization in the localized source module. -/
def fractionLocalizationBack :
    GenFrac (deRhamModule K B p) ((IsScalarTower.toAlgHom K A B) ∘ t) →ₗ[K]
      LocalizedModule (Submonoid.powers g) (GenFrac (deRhamModule K A p) t) :=
  ((localDeRhamSub K B ((IsScalarTower.toAlgHom K A B) ∘ t) p).liftQ
    ((localizedFormLift (B := B) t p g).restrictScalars K)
    (localizedFormLift_faces t p g)).comp
      (coherentFractionEquiv ((IsScalarTower.toAlgHom K A B) ∘ t) p).toLinearMap

private theorem fractionLocalizationBack_quotient
    (ω : deRhamModule K (LocFull B ((IsScalarTower.toAlgHom K A B) ∘ t)) p) :
    fractionLocalizationBack (B := B) t p g
      (coherentQuotient ((IsScalarTower.toAlgHom K A B) ∘ t) p ω) =
        localizedFormLift (B := B) t p g ω := by
  simp only [fractionLocalizationBack, coherentQuotient, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- The comparison recovers ordinary localization on every pole order. -/
theorem fractionLocalizationBack_map (x : GenFrac (deRhamModule K A p) t) :
    fractionLocalizationBack (B := B) t p g
      (genFracMap (IsScalarTower.toAlgHom K A B) t p x) =
        LocalizedModule.mkLinearMap (Submonoid.powers g) _ x := by
  obtain ⟨ω, rfl⟩ := coherentQuotient_surjective t p x
  rw [equationFormsA_quotient, fractionLocalizationBack_quotient]
  let F := equationFormsA (K := K) (B := B) t p Finset.univ
  have : IsLocalizedModule (Submonoid.powers g) F := equationFormsA_localized t p g _
  change IsLocalizedModule.lift (Submonoid.powers g) F _ _ (F ω) = _
  rw [IsLocalizedModule.lift_apply]
  rfl

end Localization

section AlgebraEquivalence

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] {r : ℕ}

private def fractionCast {t u : Fin r → A} (h : t = u) (p : ℕ) :
    GenFrac (deRhamModule K A p) t →ₗ[K] GenFrac (deRhamModule K A p) u := by
  subst u
  exact LinearMap.id

private theorem fractionCast_genFrac {t u : Fin r → A} (h : t = u) (p : ℕ)
    (ω : deRhamModule K A p) : fractionCast h p (genFrac ω t) = genFrac ω u := by
  subst u
  rfl

private def fractionPullback (e : A ≃ₐ[K] B) (t : Fin r → A) (p : ℕ) :
    GenFrac (deRhamModule K B p) (e ∘ t) →ₗ[K] GenFrac (deRhamModule K A p) t := by
  have h : e.symm.toAlgHom ∘ (e ∘ t) = t := funext fun i ↦ e.symm_apply_apply (t i)
  exact (fractionCast h p).comp (genFracMap e.symm.toAlgHom (e ∘ t) p)

private theorem fractionPullback_genFrac (e : A ≃ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K B p) :
    fractionPullback e t p (genFrac ω (e ∘ t)) =
      genFrac (deRhamMap e.symm.toAlgHom p ω) t := by
  unfold fractionPullback
  rw [LinearMap.comp_apply, genFracMap_genFrac, fractionCast_genFrac]

end AlgebraEquivalence

open QcrSymbols QcrGysinBTRegularNumerator QcrGysinBTOverlapDivisorBridge
open QcrGysinBTOverlapChartInst QcrGysinBTMonicCover

attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] QcrGysinBT.sAmbientP5L QcrGysinBT.ambientToProjective
attribute [local irreducible] chartNormals chartMonics chartDenominator chartMatrix
attribute [local irreducible] principalCoherentEnlarge fractionLocalizationBack fractionPullback

private def chartFractionLocalizationBack (a : SmoothIncidenceChart) :
    GenFrac (deRhamModule GenericField (SmoothIncidenceRing a) 7) (chartMonics a) →ₗ[GenericField]
      LocalizedOverlapFractions (chartDenominator a) := by
  unfold chartMonics
  exact fractionLocalizationBack (K := GenericField) (B := SmoothIncidenceRing a)
    (mPoly m_R) 7 (chartDenominator a)

/-- Coherent enlargement on the complete four-normal fraction module of a chart. -/
def chartEnlarge (a : SmoothIncidenceChart) :
    ChartNormalFractions a →+ LocalizedOverlapFractions (chartDenominator a) :=
  ((chartFractionLocalizationBack a).comp
    ((fractionPullback (coordinatesEquiv a) (chartMonics a) 7).comp
      ((principalCoherentEnlarge (sM a) (hTop a) (normals a) 7 (monics a)
        (monicComplement_le_normalComplement a)).comp
          (genFracMap (coordinatesEquiv a).toAlgHom (chartNormals a) 7)))).toAddMonoidHom

end QcrGysinBTCoherentChartLawsClose

end CoherentChartLawsClose

section CoherentChartLawsEnd

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTMonicFractions QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinBridge
open QcrGysinBTGlobalCurveGysinQuasiIso QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCoherentChartLaws QcrGysinBTCoherentChartLawsClose
open QcrGysinBTCoherentEnlargeFinal QcrGysinBTMatrixUnionDet

namespace QcrGysinBTCoherentChartLawsEnd

section FirstFractions

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens}
variable (hW : IsAffineOpen W) {c : ℕ} (t : Fin (c + 2) → Sec s W)

private theorem firstPower_id (p : ℕ) (ω : deRhamSec s W p) :
    firstPowerCechCochain s t ω (ordRefl (c + 2)) =
      (∏ i, Ring.inverse (secRes s
        (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl (c + 2))) (t i))) •
      deRhamSecRes s
        (opensInter_le_of_le (basicOpenFam_le s t) (ordRefl (c + 2))) p ω := by
  change (secRes s _
      (((1 : Matrix (Fin (c + 2)) (Fin (c + 2)) (Sec s W)).submatrix id id).det) *
      ∏ i, Ring.inverse (secRes s _ (t i))) • deRhamSecRes s _ p ω = _
  rw [Matrix.submatrix_id_id, Matrix.det_one, map_one, one_mul]

private theorem principalFirstFraction (p : ℕ) (ω : deRhamSec s W p) :
    principalCechToFraction s hW t p
      ((cechCohomComplex s (basicOpenFam s t) p).mkH (Int.ofNat (c + 1))
        (firstPowerCechCochain s t ω) (firstPowerCechCochain_closed s t ω)) =
      genFrac ω t := by
  let hI := opensInter_le_of_le (basicOpenFam_le s t) (ordRefl (c + 2))
  let F := (locSubMapK (K := K) t
    (Finset.subset_univ (ordFinset (ordRefl (c + 2))))).comp
      (localizationToIntersection s hW t (ordRefl (c + 2))).symm.toAlgHom
  have hbase (a : Sec s W) : F (secRes s hI a) = algebraMap (Sec s W) _ a := by
    change locSubMap t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))
      ((localizationToIntersection s hW t (ordRefl (c + 2))).symm
      (secRes s hI a)) = _
    rw [← localizationToIntersection_algebraMap s hW t (ordRefl (c + 2)) a,
      AlgEquiv.symm_apply_apply, locSubMap_algebraMap]
  have hu (i : Fin (c + 2)) : IsUnit (secRes s hI (t i)) := by
    have h : IsUnit (secRes s (X.basicOpen_le (secToΓ s W (t i))) (t i)) :=
      X.toRingedSpace.isUnit_res_basicOpen (secToΓ s W (t i))
    have hi : opensInter (basicOpenFam s t) (ordRefl (c + 2)) ≤
        X.basicOpen (secToΓ s W (t i)) :=
      opensInter_le (basicOpenFam s t) (ordRefl (c + 2)) i
    have h' := h.map (secRes s hi).toRingHom
    change IsUnit (secRes s hi (secRes s (X.basicOpen_le (secToΓ s W (t i))) (t i))) at h'
    rw [← AlgHom.comp_apply, secRes_comp] at h'
    exact h'
  have hinv : F (∏ i, Ring.inverse (secRes s hI (t i))) =
      IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull (Sec s W) t) := by
    apply (IsLocalization.Away.algebraMap_isUnit (∏ i, t i)
      (S := LocFull (Sec s W) t)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf, ← hbase, ← map_mul, map_prod,
      ← Finset.prod_mul_distrib]
    simp only [Ring.mul_inverse_cancel _ (hu _), Finset.prod_const_one, map_one]
  change coherentQuotient t p
    (deRhamMap (locSubMapK t (Finset.subset_univ (ordFinset (ordRefl (c + 2))))) p
      (deRhamMap (localizationToIntersection s hW t (ordRefl (c + 2))).symm.toAlgHom p
        (firstPowerCechCochain s t ω (ordRefl (c + 2))))) = _
  rw [← deRhamMap_comp_apply]
  change coherentQuotient t p
    (deRhamMap F p (firstPowerCechCochain s t ω (ordRefl (c + 2)))) = _
  rw [firstPower_id, deRhamMap_smul, hinv]
  have hcomp : F.comp (secRes s hI) =
      IsScalarTower.toAlgHom K (Sec s W) (LocFull (Sec s W) t) := AlgHom.ext hbase
  change coherentQuotient t p (IsLocalization.Away.invSelf (∏ i, t i) •
    deRhamMap F p (deRhamMap (secRes s hI) p ω)) = _
  rw [← deRhamMap_comp_apply, hcomp]
  rw [← deRhamModuleBaseChange_tmul]
  change (coherentFractionEquiv t p).symm ((coherentFractionEquiv t p) (genFrac ω t)) = _
  exact (coherentFractionEquiv t p).symm_apply_apply _

end FirstFractions

attribute [local irreducible] Sec Sec.commRing Sec.algebra

section AbstractBoundary

variable {K : Type} [CommRing K] (B : KBicomplex K)
variable (x : B.obj 2 0) (y : B.obj 1 1) (z : B.obj 0 2)

private def boundaryTwo : B.totObj 2 :=
  -B.totSingle (by decide : 2 + 0 = 2) x +
    B.totSingle (by decide : 1 + 1 = 2) y -
    B.totSingle (by decide : 0 + 2 = 2) z

private theorem boundaryTwo_d
    (A A' : ℕ → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (A' n)] [∀ n, Module K (A' n)]
    (dA : ∀ n, A n →ₗ[K] A (n + 1)) (hdA : ∀ n, (dA (n + 1)).comp (dA n) = 0)
    (ε : ∀ n, A n →ₗ[K] B.obj n 0)
    (hεH : ∀ n, (B.dH n 0).comp (ε n) = (ε (n + 1)).comp (dA n))
    (hεV : ∀ n, (B.dV n 0).comp (ε n) = 0)
    (dA' : ∀ n, A' n →ₗ[K] A' (n + 1)) (hdA' : ∀ n, (dA' (n + 1)).comp (dA' n) = 0)
    (ε' : ∀ n, A' n →ₗ[K] B.obj 0 n)
    (hεV' : ∀ n, (B.dV 0 n).comp (ε' n) = (ε' (n + 1)).comp (dA' n))
    (hεH' : ∀ n, (B.dH 0 n).comp (ε' n) = 0)
    (c : A 3) (c' : A' 3)
    (h30 : B.dH 2 0 x + ε 3 c = 0)
    (h21 : B.dH 1 1 y - B.dV 2 0 x = 0)
    (h12 : B.dH 0 2 z + B.dV 1 1 y = 0)
    (h03 : B.dV 0 2 z - ε' 3 c' = 0) :
    B.totD 2 (boundaryTwo B x y z) =
      (B.augToTot A dA hdA ε hεH hεV).f 3 c -
      (B.augRowToTot A' dA' hdA' ε' hεV' hεH').f 3 c' := by
  funext a b h
  have hab : a + b = 3 := h.down
  have hcases : a = 3 ∧ b = 0 ∨ a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 0 ∧ b = 3 := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [KBicomplex.totD_succ_zero]
    simp [boundaryTwo, KBicomplex.totSingle]
    change -(B.dH 2 0 x) = ε 3 c - (-1 : ℤ) ^ (3 * 0) • 0
    simpa only [smul_zero, sub_zero] using neg_eq_iff_add_eq_zero.mpr h30
  · rw [KBicomplex.totD_succ_succ]
    simp [boundaryTwo, KBicomplex.totSingle]
    change B.dH 1 1 y + -(B.dV 2 0 x) = 0 - (-1 : ℤ) ^ (2 * 1) • 0
    simpa only [smul_zero, sub_zero, sub_eq_add_neg, neg_zero, add_zero] using h21
  · rw [KBicomplex.totD_succ_succ]
    simp [boundaryTwo, KBicomplex.totSingle]
    change -(B.dH 0 2 z) + -(B.dV 1 1 y) = 0 - (-1 : ℤ) ^ (1 * 2) • 0
    simpa only [smul_zero, sub_zero, neg_add, neg_zero] using congrArg Neg.neg h12
  · rw [KBicomplex.totD_zero_succ]
    simp [boundaryTwo, KBicomplex.totSingle]
    change -(B.dV 0 2 z) = 0 - (-1 : ℤ) ^ (0 * 3) • ε' 3 c'
    simpa only [show (-1 : ℤ) ^ (0 * 3) = 1 from rfl, one_smul, zero_sub] using
      congrArg Neg.neg (sub_eq_zero.mp h03)

end AbstractBoundary

section CommonCover

variable {K : Type} [Field K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) {r m k : ℕ}
variable (R : Fin r → X.Opens) (V : Fin m → X.Opens) (D : Fin k → X.Opens)
variable (ρ : Fin m → Fin r) (σ : Fin k → Fin r)
variable (hρ : ∀ i, V i ≤ R (ρ i)) (hσ : ∀ i, D i ≤ R (σ i)) (p : ℕ)

private theorem inter4_le {T : X.Opens} (γ : Fin 4 → Fin r)
    (h : ∀ i, T ≤ R (γ i)) : T ≤ opensInter R γ := by
  intro x hx
  exact (mem_opensInter R γ x).mpr (fun i ↦ h i hx)

private def value (c : cechObj s R p 3) {T : X.Opens}
    (γ : Fin 4 → Fin r) (h : T ≤ opensInter R γ) : deRhamSec s T p :=
  deRhamSecRes s h p (c γ)

private theorem value_res (c : cechObj s R p 3) {T U : X.Opens}
    (γ : Fin 4 → Fin r) (h : T ≤ U) (hU : U ≤ opensInter R γ) :
    deRhamSecRes s h p (value s R p c γ hU) =
      value s R p c γ (h.trans hU) :=
  deRhamSecRes_comp_apply s h hU p (c γ)

private theorem value_congr (c : cechObj s R p 3) {T : X.Opens}
    {γ γ' : Fin 4 → Fin r} (h : γ = γ')
    (hT : T ≤ opensInter R γ) (hT' : T ≤ opensInter R γ') :
    value s R p c γ hT = value s R p c γ' hT' := by
  subst γ'
  rfl

private def mixed20 (c : cechObj s R p 3) : pureDoubleCechObj s V D p 2 0 :=
  fun α β ↦ value s R p c ![ρ (α 0), ρ (α 1), ρ (α 2), σ (β 0)]
    (inter4_le R _ (by
      intro i
      fin_cases i
      · exact inf_le_left.trans ((opensInter_le V α 0).trans (hρ _))
      · exact inf_le_left.trans ((opensInter_le V α 1).trans (hρ _))
      · exact inf_le_left.trans ((opensInter_le V α 2).trans (hρ _))
      · exact inf_le_right.trans ((opensInter_le D β 0).trans (hσ _))))

private def mixed11 (c : cechObj s R p 3) : pureDoubleCechObj s V D p 1 1 :=
  fun α β ↦ value s R p c ![ρ (α 0), ρ (α 1), σ (β 0), σ (β 1)]
    (inter4_le R _ (by
      intro i
      fin_cases i
      · exact inf_le_left.trans ((opensInter_le V α 0).trans (hρ _))
      · exact inf_le_left.trans ((opensInter_le V α 1).trans (hρ _))
      · exact inf_le_right.trans ((opensInter_le D β 0).trans (hσ _))
      · exact inf_le_right.trans ((opensInter_le D β 1).trans (hσ _))))

private def mixed02 (c : cechObj s R p 3) : pureDoubleCechObj s V D p 0 2 :=
  fun α β ↦ value s R p c ![ρ (α 0), σ (β 0), σ (β 1), σ (β 2)]
    (inter4_le R _ (by
      intro i
      fin_cases i
      · exact inf_le_left.trans ((opensInter_le V α 0).trans (hρ _))
      · exact inf_le_right.trans ((opensInter_le D β 0).trans (hσ _))
      · exact inf_le_right.trans ((opensInter_le D β 1).trans (hσ _))
      · exact inf_le_right.trans ((opensInter_le D β 2).trans (hσ _))))

private theorem restrict_cocycle (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0)
    {T : X.Opens} (γ : Fin 5 → Fin r) (hT : T ≤ opensInter R γ) :
    (∑ i : Fin 5, (-1 : ℤ) ^ i.val •
      value s R p c (γ ∘ i.succAbove) (hT.trans (opensInter_le_face R γ i))) = 0 := by
  have h := congrArg (deRhamSecRes s hT p) (congrFun hc γ)
  change deRhamSecRes s hT p (∑ i : Fin 5, (-1 : ℤ) ^ i.val •
    deRhamSecRes s (opensInter_le_face R γ i) p (c (γ ∘ i.succAbove))) =
      deRhamSecRes s hT p 0 at h
  simpa only [map_sum, map_zsmul, deRhamSecRes_comp_apply, map_zero, value] using h

private theorem mixed_d30 (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0)
    (α : Fin 4 → Fin m) (β : Fin 1 → Fin k) :
    pureDoubleCechDH s V D p 2 0 (mixed20 s R V D ρ σ hρ hσ p c) α β +
      pureDoubleCechAugV s V D p 3
        (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R V ρ hρ p 3 c) α β = 0 := by
  let γ : Fin 5 → Fin r := ![ρ (α 0), ρ (α 1), ρ (α 2), ρ (α 3), σ (β 0)]
  have hγ : opensInter V α ⊓ opensInter D β ≤ opensInter R γ := by
    intro x hx
    apply (mem_opensInter R γ x).mpr
    intro i
    fin_cases i
    · exact hρ _ (opensInter_le V α 0 hx.1)
    · exact hρ _ (opensInter_le V α 1 hx.1)
    · exact hρ _ (opensInter_le V α 2 hx.1)
    · exact hρ _ (opensInter_le V α 3 hx.1)
    · exact hσ _ (opensInter_le D β 0 hx.2)
  have hz := restrict_cocycle s R p c hc γ hγ
  have he (i : Fin 4) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ ((α ∘ i.succAbove) 0), ρ ((α ∘ i.succAbove) 1),
        ρ ((α ∘ i.succAbove) 2), σ (β 0)]) :
      value s R p c ![ρ ((α ∘ i.succAbove) 0), ρ ((α ∘ i.succAbove) 1),
        ρ ((α ∘ i.succAbove) 2), σ (β 0)] hL =
      value s R p c (γ ∘ i.castSucc.succAbove)
        (hγ.trans (opensInter_le_face R γ i.castSucc)) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [pureDoubleCechDH, LinearMap.coe_mk, AddHom.coe_mk,
    mixed20, value_res, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, one_zsmul] at hz ⊢
  norm_num only [Fin.sum_univ_zero, add_zero, one_zsmul, neg_one_zsmul] at hz ⊢
  simp_rw [he]
  have hlast : pureDoubleCechAugV s V D p 3
      (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R V ρ hρ p 3 c) α β =
      value s R p c (γ ∘ (4 : Fin 5).succAbove)
        (hγ.trans (opensInter_le_face R γ 4)) := by
    have hρ' : opensInter V α ≤ opensInter R (ρ ∘ α) := by
      intro x hx
      exact (mem_opensInter R (ρ ∘ α) x).mpr
        (fun i ↦ hρ _ (opensInter_le V α i hx))
    change deRhamSecRes s inf_le_left p (deRhamSecRes s hρ' p (c (ρ ∘ α))) = _
    rw [deRhamSecRes_comp_apply]
    apply value_congr
    ext j
    fin_cases j <;> rfl
  rw [hlast]
  have hfour : ((0 : Fin 1).succ.succ.succ.succ : Fin 5) = 4 := rfl
  simpa only [add_assoc, Fin.castSucc_zero, Fin.castSucc_succ, hfour] using hz

private theorem mixed_d21 (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0)
    (α : Fin 3 → Fin m) (β : Fin 2 → Fin k) :
    pureDoubleCechDH s V D p 1 1 (mixed11 s R V D ρ σ hρ hσ p c) α β -
      pureDoubleCechDV s V D p 2 0 (mixed20 s R V D ρ σ hρ hσ p c) α β = 0 := by
  let γ : Fin 5 → Fin r := ![ρ (α 0), ρ (α 1), ρ (α 2), σ (β 0), σ (β 1)]
  have hγ : opensInter V α ⊓ opensInter D β ≤ opensInter R γ := by
    intro x hx
    apply (mem_opensInter R γ x).mpr
    intro i
    fin_cases i
    · exact hρ _ (opensInter_le V α 0 hx.1)
    · exact hρ _ (opensInter_le V α 1 hx.1)
    · exact hρ _ (opensInter_le V α 2 hx.1)
    · exact hσ _ (opensInter_le D β 0 hx.2)
    · exact hσ _ (opensInter_le D β 1 hx.2)
  have heV (i : Fin 3) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ ((α ∘ i.succAbove) 0), ρ ((α ∘ i.succAbove) 1), σ (β 0), σ (β 1)]) :
      value s R p c ![ρ ((α ∘ i.succAbove) 0), ρ ((α ∘ i.succAbove) 1), σ (β 0), σ (β 1)] hL =
      value s R p c (γ ∘ (Fin.castAdd 2 i).succAbove)
        (hγ.trans (opensInter_le_face R γ (Fin.castAdd 2 i))) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have heD (i : Fin 2) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ (α 0), ρ (α 1), ρ (α 2), σ ((β ∘ i.succAbove) 0)]) :
      value s R p c ![ρ (α 0), ρ (α 1), ρ (α 2), σ ((β ∘ i.succAbove) 0)] hL =
      value s R p c (γ ∘ (Fin.natAdd 3 i).succAbove)
        (hγ.trans (opensInter_le_face R γ (Fin.natAdd 3 i))) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have hz := restrict_cocycle s R p c hc γ hγ
  simp only [pureDoubleCechDH, pureDoubleCechDV, LinearMap.coe_mk, AddHom.coe_mk,
    mixed20, mixed11, value_res, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, one_zsmul] at hz ⊢
  norm_num only [Fin.sum_univ_zero, add_zero, one_zsmul, neg_one_zsmul] at hz ⊢
  simp_rw [heV, heD]
  let v (i : Fin 5) := value s R p c (γ ∘ i.succAbove)
    (hγ.trans (opensInter_le_face R γ i))
  change v 0 + (-v 1 + (v 2 + (-v 3 + v 4))) = 0 at hz
  change v 0 + (-v 1 + v 2) - (v 3 + -v 4) = 0
  abel_nf at hz ⊢
  exact hz

private theorem mixed_d12 (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0)
    (α : Fin 2 → Fin m) (β : Fin 3 → Fin k) :
    pureDoubleCechDH s V D p 0 2 (mixed02 s R V D ρ σ hρ hσ p c) α β +
      pureDoubleCechDV s V D p 1 1 (mixed11 s R V D ρ σ hρ hσ p c) α β = 0 := by
  let γ : Fin 5 → Fin r := ![ρ (α 0), ρ (α 1), σ (β 0), σ (β 1), σ (β 2)]
  have hγ : opensInter V α ⊓ opensInter D β ≤ opensInter R γ := by
    intro x hx
    apply (mem_opensInter R γ x).mpr
    intro i
    fin_cases i
    · exact hρ _ (opensInter_le V α 0 hx.1)
    · exact hρ _ (opensInter_le V α 1 hx.1)
    · exact hσ _ (opensInter_le D β 0 hx.2)
    · exact hσ _ (opensInter_le D β 1 hx.2)
    · exact hσ _ (opensInter_le D β 2 hx.2)
  have heV (i : Fin 2) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ ((α ∘ i.succAbove) 0), σ (β 0), σ (β 1), σ (β 2)]) :
      value s R p c ![ρ ((α ∘ i.succAbove) 0), σ (β 0), σ (β 1), σ (β 2)] hL =
      value s R p c (γ ∘ (Fin.castAdd 3 i).succAbove)
        (hγ.trans (opensInter_le_face R γ (Fin.castAdd 3 i))) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have heD (i : Fin 3) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ (α 0), ρ (α 1), σ ((β ∘ i.succAbove) 0), σ ((β ∘ i.succAbove) 1)]) :
      value s R p c ![ρ (α 0), ρ (α 1), σ ((β ∘ i.succAbove) 0), σ ((β ∘ i.succAbove) 1)] hL =
      value s R p c (γ ∘ (Fin.natAdd 2 i).succAbove)
        (hγ.trans (opensInter_le_face R γ (Fin.natAdd 2 i))) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have hz := restrict_cocycle s R p c hc γ hγ
  simp only [pureDoubleCechDH, pureDoubleCechDV, LinearMap.coe_mk, AddHom.coe_mk,
    mixed02, mixed11, value_res, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, one_zsmul] at hz ⊢
  norm_num only [Fin.sum_univ_zero, add_zero, one_zsmul, neg_one_zsmul] at hz ⊢
  simp_rw [heV, heD]
  let v (i : Fin 5) := value s R p c (γ ∘ i.succAbove)
    (hγ.trans (opensInter_le_face R γ i))
  change v 0 + (-v 1 + (v 2 + (-v 3 + v 4))) = 0 at hz
  change v 0 + -v 1 + (v 2 + (-v 3 + v 4)) = 0
  simpa only [add_assoc] using hz

private theorem mixed_d03 (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0)
    (α : Fin 1 → Fin m) (β : Fin 4 → Fin k) :
    pureDoubleCechDV s V D p 0 2 (mixed02 s R V D ρ σ hρ hσ p c) α β -
      pureDoubleCechAugD s V D p 3
        (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R D σ hσ p 3 c) α β = 0 := by
  let γ : Fin 5 → Fin r := ![ρ (α 0), σ (β 0), σ (β 1), σ (β 2), σ (β 3)]
  have hγ : opensInter V α ⊓ opensInter D β ≤ opensInter R γ := by
    intro x hx
    apply (mem_opensInter R γ x).mpr
    intro i
    fin_cases i
    · exact hρ _ (opensInter_le V α 0 hx.1)
    · exact hσ _ (opensInter_le D β 0 hx.2)
    · exact hσ _ (opensInter_le D β 1 hx.2)
    · exact hσ _ (opensInter_le D β 2 hx.2)
    · exact hσ _ (opensInter_le D β 3 hx.2)
  have he (i : Fin 4) (hL : opensInter V α ⊓ opensInter D β ≤
      opensInter R ![ρ (α 0), σ ((β ∘ i.succAbove) 0), σ ((β ∘ i.succAbove) 1),
        σ ((β ∘ i.succAbove) 2)]) :
      value s R p c ![ρ (α 0), σ ((β ∘ i.succAbove) 0), σ ((β ∘ i.succAbove) 1),
        σ ((β ∘ i.succAbove) 2)] hL =
      value s R p c (γ ∘ i.succ.succAbove)
        (hγ.trans (opensInter_le_face R γ i.succ)) := by
    apply value_congr
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have hfirst : pureDoubleCechAugD s V D p 3
      (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R D σ hσ p 3 c) α β =
      value s R p c (γ ∘ (0 : Fin 5).succAbove)
        (hγ.trans (opensInter_le_face R γ 0)) := by
    have hσ' : opensInter D β ≤ opensInter R (σ ∘ β) := by
      intro x hx
      exact (mem_opensInter R (σ ∘ β) x).mpr
        (fun i ↦ hσ _ (opensInter_le D β i hx))
    change deRhamSecRes s inf_le_right p (deRhamSecRes s hσ' p (c (σ ∘ β))) = _
    rw [deRhamSecRes_comp_apply]
    apply value_congr
    ext j
    fin_cases j <;> rfl
  have hz := restrict_cocycle s R p c hc γ hγ
  simp only [pureDoubleCechDV, LinearMap.coe_mk, AddHom.coe_mk,
    mixed02, value_res, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, one_zsmul] at hz ⊢
  norm_num only [Fin.sum_univ_zero, add_zero, one_zsmul, neg_one_zsmul] at hz ⊢
  simp_rw [he]
  rw [hfirst]
  let v (i : Fin 5) := value s R p c (γ ∘ i.succAbove)
    (hγ.trans (opensInter_le_face R γ i))
  change v 0 + (-v 1 + (v 2 + (-v 3 + v 4))) = 0 at hz
  change v 1 + (-v 2 + (v 3 + -v 4)) - v 0 = 0
  convert congrArg Neg.neg hz using 1 <;> abel

private def commonBoundary (c : cechObj s R p 3) : (pureDoubleCech s V D p).totObj 2 :=
  boundaryTwo (pureDoubleCech s V D p)
    (mixed20 s R V D ρ σ hρ hσ p c)
    (mixed11 s R V D ρ σ hρ hσ p c)
    (mixed02 s R V D ρ σ hρ hσ p c)

private theorem commonBoundary_d (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0) :
    (pureDoubleCech s V D p).tot.d 2 (commonBoundary s R V D ρ σ hρ hσ p c) =
      (pureDoubleCechColMap s V D p).f 3
        (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R V ρ hρ p 3 c) -
      (pureDoubleCechRowMap s V D p).f 3
        (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R D σ hσ p 3 c) := by
  apply boundaryTwo_d (pureDoubleCech s V D p)
    (mixed20 s R V D ρ σ hρ hσ p c)
    (mixed11 s R V D ρ σ hρ hσ p c)
    (mixed02 s R V D ρ σ hρ hσ p c)
    (cechObj s V p) (cechObj s D p)
    (cechDiff s V p) (cechDiff_comp_cechDiff s V p)
    (pureDoubleCechAugV s V D p) _ _
    (cechDiff s D p) (cechDiff_comp_cechDiff s D p)
    (pureDoubleCechAugD s V D p) _ _
    (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R V ρ hρ p 3 c)
    (QcrGysinBTGlobalSupportEnlarge.familyCechRestriction s R D σ hσ p 3 c)
  · funext α β
    exact mixed_d30 s R V D ρ σ hρ hσ p c hc α β
  · funext α β
    exact mixed_d21 s R V D ρ σ hρ hσ p c hc α β
  · funext α β
    exact mixed_d12 s R V D ρ σ hρ hσ p c hc α β
  · funext α β
    exact mixed_d03 s R V D ρ σ hρ hσ p c hc α β

attribute [local irreducible] KChainMap.mapH

private theorem cover_union_class [X.IsSeparated]
    (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ i, IsAffineOpen (D i))
    (hcov : ⨆ i, V i = ⨆ i, D i)
    (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0) :
    coefficientCoverEquiv s V D hV hD hcov p 3
      ((QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R V ρ hρ p).mapH 3
        ((cechCohomComplex s R p).mkH 3 c hc)) =
      (QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R D σ hσ p).mapH 3
        ((cechCohomComplex s R p).mkH 3 c hc) := by
  apply (commonCoverRow_isQuasiIso s V D hV hD hcov p 3).injective
  rw [coefficientCoverEquiv_common]
  erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH]
  apply (KComplex.mkH_eq_mkH_iff _ _ _ _ _ _).mpr
  exact (KComplex.mem_boundaries_succ_iff _ 2 _).mpr
    ⟨commonBoundary s R V D ρ σ hρ hσ p c,
      commonBoundary_d s R V D ρ σ hρ hσ p c hc⟩

end CommonCover

section RestrictionCocycles

variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {r m k : ℕ}
variable (R : Fin r → X.Opens) (V : Fin m → X.Opens) (D : Fin k → X.Opens)
variable (ρ : Fin m → Fin r) (σ : Fin k → Fin r)
variable (hρ : ∀ i, V i ≤ R (ρ i)) (hσ : ∀ i, D i ≤ R (σ i))
variable (hV : ∀ i, IsAffineOpen (V i)) (hD : ∀ i, IsAffineOpen (D i))
variable (hle : (⨆ i, D i) ≤ ⨆ i, V i) (p : ℕ)

private theorem restriction_class (c : cechObj s R p 3) (hc : cechDiff s R p 3 c = 0) :
    coherentOpenRestriction s V D hV hD hle p 3
      ((QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R V ρ hρ p).mapH 3
        ((cechCohomComplex s R p).mkH 3 c hc)) =
      (QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R D σ hσ p).mapH 3
        ((cechCohomComplex s R p).mkH 3 c hc) := by
  let I : Fin (m * k) → X.Opens := fun i ↦
    V (finProdFinEquiv.symm i).1 ⊓ D (finProdFinEquiv.symm i).2
  let τ : Fin (m * k) → Fin m := fun i ↦ (finProdFinEquiv.symm i).1
  have hI : ∀ i, IsAffineOpen (I i) := fun i ↦ (hV _).inf (hD _)
  have hcov : (⨆ i, I i) = ⨆ i, D i := by
    apply le_antisymm
    · exact iSup_le fun i ↦ inf_le_right.trans (le_iSup D _)
    · intro x hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hle hx)
      apply TopologicalSpace.Opens.mem_iSup.mpr
      exact ⟨finProdFinEquiv (i, j), by
        change x ∈ V (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊓
          D (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
        simpa only [Equiv.symm_apply_apply] using (show x ∈ V i ⊓ D j from ⟨hi, hj⟩)⟩
  have hτ : ∀ i, I i ≤ V (τ i) := fun _ ↦ inf_le_left
  have hR : ∀ i, I i ≤ R ((ρ ∘ τ) i) := fun i ↦ (hτ i).trans (hρ _)
  have hcomp :
      (QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s V I τ hτ p).comp
        (QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R V ρ hρ p) =
      QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R I (ρ ∘ τ) hR p := by
    apply KChainMap.ext
    intro n
    cases n with
    | negSucc _ => rfl
    | ofNat q =>
      apply LinearMap.ext
      intro z
      funext α
      exact deRhamSecRes_comp_apply s _ _ p (z (ρ ∘ τ ∘ α))
  change coefficientCoverEquiv s I D hI hD hcov p 3
    ((QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s V I τ hτ p).mapH 3
      ((QcrGysinBTGlobalSupportEnlarge.familyCechRestrictionMap s R V ρ hρ p).mapH 3
        ((cechCohomComplex s R p).mkH 3 c hc))) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, hcomp]
  exact cover_union_class s R I D (ρ ∘ τ) σ hR hσ p hI hD hcov c hc

end RestrictionCocycles

section PrincipalDeterminant

open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] QcrGysinBTMatrixUnionDet.determinantCechCochain QcrGysinBTMatrixUnionDet.firstPowerCechCochain
attribute [local irreducible] familyCechRestriction familyCechRestrictionMap
attribute [local irreducible] principalCoherentEnlarge principalFractionEquiv principalCechToFraction
attribute [local irreducible] coherentOpenRestriction
attribute [local irreducible] KChainMap.mapH

variable {K : Type} [Field K] [CharZero K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} (hW : IsAffineOpen W)

omit [CharZero K] [X.IsSeparated] in
private theorem row_le {a b n : ℕ}
    (R : Matrix (Fin a) (Fin n) (Sec s W))
    (P : Matrix (Fin b) (Fin n) (Sec s W)) (t : Fin n → Sec s W)
    (ρ : Fin b → Fin a) (hρ : ∀ i, R (ρ i) = P i) :
    ∀ i, basicOpenFam s (P.mulVec t) i ≤ basicOpenFam s (R.mulVec t) (ρ i) := by
  intro i
  have he : R.mulVec t (ρ i) = P.mulVec t i :=
    congrArg (fun v ↦ v ⬝ᵥ t) (hρ i)
  change X.basicOpen (secToΓ s W (P.mulVec t i)) ≤
    X.basicOpen (secToΓ s W (R.mulVec t (ρ i)))
  rw [he]

/-- Coherent enlargement sends a first-power fraction to its determinant numerator. -/
theorem principalEnlarge_first
    (t u : Fin 4 → Sec s W) (P : Matrix (Fin 4) (Fin 4) (Sec s W))
    (hP : P.mulVec t = u)
    (hle : (⨆ i, basicOpenFam s u i) ≤ ⨆ i, basicOpenFam s t i)
    (p : ℕ) (ω : deRhamSec s W p) :
    principalCoherentEnlarge s hW t p u hle (genFrac ω t) = genFrac (P.det • ω) u := by
  subst u
  let R := matrixUnionRows P
  let V := basicOpenFam s t
  let D := basicOpenFam s (P.mulVec t)
  let E := basicOpenFam s (R.mulVec t)
  let ρ : Fin 4 → Fin (4 + 4) := fun i ↦ finSumFinEquiv (Sum.inl i)
  let σ : Fin 4 → Fin (4 + 4) := fun i ↦ finSumFinEquiv (Sum.inr i)
  have hρ : ∀ i, R (ρ i) = (1 : Matrix (Fin 4) (Fin 4) (Sec s W)) i := by
    intro i
    simp [R, ρ, matrixUnionRows]
    rfl
  have hσ : ∀ i, R (σ i) = P i := by
    intro i
    simp [R, σ, matrixUnionRows]
    rfl
  have hOld : ∀ i, V i ≤ E (ρ i) := by
    simpa only [Matrix.one_mulVec] using row_le s R 1 t ρ hρ
  have hNew : ∀ i, D i ≤ E (σ i) := row_le s R P t σ hσ
  let z := QcrGysinBTMatrixUnionDet.determinantCechCochain s R t ω
  have hz : cechDiff s E p 3 z = 0 := QcrGysinBTMatrixUnionDet.determinantCechCochain_closed s R t ω
  have hold : familyCechRestriction s E V ρ hOld p 3 z =
      QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω := by
    have h : ∀ (u : Fin 4 → Sec s W),
        u = (1 : Matrix (Fin 4) (Fin 4) (Sec s W)).mulVec t →
        ∀ hU : ∀ i, basicOpenFam s u i ≤ E (ρ i),
        familyCechRestriction s E (basicOpenFam s u) ρ hU p 3 z =
          QcrGysinBTMatrixUnionDet.firstPowerCechCochain s u ω := by
      intro u hu
      subst u
      intro hU
      simpa only [Matrix.det_one, one_smul] using
        (QcrGysinBTMatrixUnionDet.determinantCechCochain_restrict s R
          (1 : Matrix (Fin 4) (Fin 4) (Sec s W)) t ρ hρ hU ω).trans
            (QcrGysinBTMatrixUnionDet.determinantCechCochain_square s 1 t ω)
    exact h t (Matrix.one_mulVec t).symm hOld
  have hnew : familyCechRestriction s E D σ hNew p 3 z =
      QcrGysinBTMatrixUnionDet.firstPowerCechCochain s (P.mulVec t) (P.det • ω) :=
    (QcrGysinBTMatrixUnionDet.determinantCechCochain_restrict s R P t σ hσ hNew ω).trans
      (QcrGysinBTMatrixUnionDet.determinantCechCochain_square s P t ω)
  let cf := (cechCohomComplex s V p).mkH 3
    (QcrGysinBTMatrixUnionDet.firstPowerCechCochain s t ω)
      (QcrGysinBTMatrixUnionDet.firstPowerCechCochain_closed s t ω)
  let cg := (cechCohomComplex s D p).mkH 3
    (QcrGysinBTMatrixUnionDet.firstPowerCechCochain s (P.mulVec t) (P.det • ω))
      (QcrGysinBTMatrixUnionDet.firstPowerCechCochain_closed s (P.mulVec t) (P.det • ω))
  have holdH : (familyCechRestrictionMap s E V ρ hOld p).mapH 3
      ((cechCohomComplex s E p).mkH 3 z hz) = cf := by
    erw [KChainMap.mapH_mkH]
    congr 1
    unfold familyCechRestrictionMap
    exact hold
  have hnewH : (familyCechRestrictionMap s E D σ hNew p).mapH 3
      ((cechCohomComplex s E p).mkH 3 z hz) = cg := by
    erw [KChainMap.mapH_mkH]
    congr 1
    unfold familyCechRestrictionMap
    exact hnew
  have hr := restriction_class s E V D ρ σ hOld hNew
    (fun i ↦ hW.basicOpen (secToΓ s W (t i)))
    (fun i ↦ hW.basicOpen (secToΓ s W (P.mulVec t i))) hle p z hz
  rw [holdH, hnewH] at hr
  have hsrc : (principalFractionEquiv s hW t p).symm (genFrac ω t) = cf := by
    apply (principalFractionEquiv s hW t p).injective
    rw [LinearEquiv.apply_symm_apply]
    unfold principalFractionEquiv
    exact (principalFirstFraction s hW t p ω).symm
  unfold principalCoherentEnlarge
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsrc]
  erw [hr]
  unfold principalFractionEquiv
  exact principalFirstFraction s hW (P.mulVec t) p (P.det • ω)

end PrincipalDeterminant

section LocalizationScalars

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] {r : ℕ}

/-- The localization-back comparison respects scalars from the original algebra. -/
theorem fractionBack_smul (t : Fin r → A) (p : ℕ) (g : A) [IsLocalization.Away g B]
    (a : A) (x : GenFrac (deRhamModule K B p) ((IsScalarTower.toAlgHom K A B) ∘ t)) :
    fractionLocalizationBack (B := B) t p g (a • x) =
      a • fractionLocalizationBack (B := B) t p g x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    unfold fractionLocalizationBack
    simp only [LinearMap.comp_apply, coherentFractionEquiv, fractionFormEquiv]
    change localizedFormLift (B := B) t p g
      (((deRhamModuleBaseChange K B (LocFull B ((IsScalarTower.toAlgHom K A B) ∘ t)) p).restrictScalars A) (a • z)) =
        a • localizedFormLift (B := B) t p g
          (((deRhamModuleBaseChange K B (LocFull B ((IsScalarTower.toAlgHom K A B) ∘ t)) p).restrictScalars A) z)
    erw [map_smul, map_smul]

end LocalizationScalars

end QcrGysinBTCoherentChartLawsEnd

end CoherentChartLawsEnd

section CoherentChartSeal

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open QcrGysinBTMonicFractions QcrGysinBTMonicCover
open QcrGysinBTRegularNumerator QcrGysinBTRegularNumeratorSeal
open QcrGysinBTCoherentRow QcrGysinBTCoherentRowSeal
open QcrGysinBTCoherentChartLaws QcrGysinBTCoherentChartLawsClose
open QcrGysinBTCoherentChartLawsEnd QcrGysinBTOverlapChartInst
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlargeFinal
open QcrGysinBTGluedOverlapClose QcrGysinBTMVSource QcrGysinBTMVSourceGlue
open QcrGysinBTGlobalCurveGysin

namespace QcrGysinBTCoherentChartSeal

attribute [local irreducible] Sec Sec.commRing Sec.algebra deRhamMap
attribute [local instance 2000] Field.toCommRing CommRing.toCommSemiring
  CommSemiring.toSemiring CommRing.toRing
attribute [local irreducible] QcrGysinBT.sAmbientP5L QcrGysinBT.ambientToProjective
attribute [local irreducible] chartNormals chartMonics chartDenominator chartMatrix
attribute [local irreducible] principalCoherentEnlarge fractionLocalizationBack

@[instance_reducible] private def formsGroup {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : AddCommGroup (deRhamModule K A p) := inferInstance

@[instance_reducible] private def formsModule {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (p : ℕ) : Module A (deRhamModule K A p) := inferInstance

attribute [local instance 2000] formsGroup formsModule

private theorem determinant_back {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {n : ℕ} (e : A ≃ₐ[K] B)
    (P : Matrix (Fin n) (Fin n) A) :
    e.symm (P.map e).det = P.det :=
  (congrArg e.symm (e.map_det P).symm).trans (e.symm_apply_apply _)

private theorem forms_back {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ)
    (ω : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω) = ω :=
  (QcrGysinBTGlobalCurveGysinBridge.formsEquiv e p).symm_apply_apply ω

private theorem chartEnlarge_eq (a : SmoothIncidenceChart) (x : ChartNormalFractions a) :
    chartEnlarge a x = chartFractionLocalizationBack a (fractionPullback (coordinatesEquiv a) (chartMonics a) 7
    (principalCoherentEnlarge (sM a) (hTop a) (normals a) 7 (monics a)
      (show (⨆ i, basicOpenFam (sM a) (monics a) i) ≤
        ⨆ i, basicOpenFam (sM a) (normals a) i from monicComplement_le_normalComplement a)
      (genFracMap (coordinatesEquiv a).toAlgHom (chartNormals a) 7 x))) :=
  rfl

attribute [local irreducible] chartEnlarge chartFractionLocalizationBack fractionPullback fractionBoundaries

private theorem chartEnlarge_first (a : SmoothIncidenceChart)
    (ω : deRhamModule GenericField (SmoothIncidenceRing a) 7) :
    chartEnlarge a (genFrac ω (chartNormals a)) =
      chartFractionLocalizationBack a (genFrac ((chartMatrix a).det • ω) (chartMonics a)) := by
  refine (chartEnlarge_eq a (genFrac ω (chartNormals a))).trans ?_
  apply congrArg (chartFractionLocalizationBack a)
  refine (congrArg (fun z ↦ fractionPullback (coordinatesEquiv a) (chartMonics a) 7
    (principalCoherentEnlarge (sM a) (hTop a) (normals a) 7 (monics a)
      (monicComplement_le_normalComplement a) z))
    (genFracMap_genFrac (coordinatesEquiv a).toAlgHom (chartNormals a) 7 ω)).trans ?_
  refine (congrArg (fractionPullback (coordinatesEquiv a) (chartMonics a) 7)
    (principalEnlarge_first (sM a) (hTop a) (normals a) (monics a)
      (transitionMatrix a) (transitionMatrix_mulVec a)
      (monicComplement_le_normalComplement a) 7
      (deRhamMap (coordinatesEquiv a).toAlgHom 7 ω))).trans ?_
  refine (fractionPullback_genFrac (coordinatesEquiv a) (chartMonics a) 7
    ((transitionMatrix a).det • deRhamMap (coordinatesEquiv a).toAlgHom 7 ω)).trans ?_
  refine congrArg (fun v ↦ genFrac v (chartMonics a))
    ((deRhamMap_smul (coordinatesEquiv a).symm.toAlgHom 7 (transitionMatrix a).det
      (deRhamMap (coordinatesEquiv a).toAlgHom 7 ω)).trans ?_)
  have hd : (coordinatesEquiv a).symm (transitionMatrix a).det = (chartMatrix a).det :=
    determinant_back (coordinatesEquiv a) (chartMatrix a)
  exact congrArg₂ (fun (r : SmoothIncidenceRing a)
    (v : deRhamModule GenericField (SmoothIncidenceRing a) 7) ↦ r • v)
    hd (forms_back (coordinatesEquiv a) 7 ω)

private def chartBackA (a : SmoothIncidenceChart) :
    GenFrac (deRhamModule GenericField (SmoothIncidenceRing a) 7) (chartMonics a) →ₗ[S]
      LocalizedOverlapFractions (chartDenominator a) where
  toFun := chartFractionLocalizationBack a
  map_add' := map_add (chartFractionLocalizationBack a)
  map_smul' r x := by
    unfold chartFractionLocalizationBack
    unfold chartMonics at x ⊢
    exact fractionBack_smul (K := GenericField) (B := SmoothIncidenceRing a)
      (mPoly m_R) 7 (chartDenominator a) r x

private theorem map_base {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (x : KaehlerDifferential K A) :
    kaehlerMap (IsScalarTower.toAlgHom K A B) x = KaehlerDifferential.map K K A B x := by
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    exact (kaehlerMap_D _ a).trans (KaehlerDifferential.map_D K K A B a).symm
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha =>
    rw [kaehlerMap_smul, map_smul, ha]
    exact IsScalarTower.algebraMap_smul B r _

private theorem volume_reconstruct {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Module.Basis (Fin n) A M) (ω : ⋀[A]^n M) :
    (b.exteriorPower n).coord ⟨Finset.univ, by simp⟩ ω • exteriorPower.ιMulti A n b = ω := by
  have hi (i : Set.powersetCard (Fin n) n) : i = ⟨Finset.univ, by simp⟩ :=
    Subtype.ext (Finset.eq_univ_of_card _ (i.property.trans (Fintype.card_fin n).symm))
  have hs := (b.exteriorPower n).sum_repr ω
  have he : Set.powersetCard.ofFinEmbEquiv.symm (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) = OrderEmbedding.id (Fin n) :=
    (Finset.orderEmbOfFin_unique' (by simp) (fun _ ↦ Finset.mem_univ _)).symm
  have hb : b.exteriorPower n ⟨Finset.univ, by simp⟩ = exteriorPower.ιMulti A n b := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
    rfl
  have hsum : (∑ i, (b.exteriorPower n).repr ω i • b.exteriorPower n i) =
      (b.exteriorPower n).repr ω ⟨Finset.univ, by simp⟩ •
        b.exteriorPower n ⟨Finset.univ, by simp⟩ :=
    Finset.sum_eq_single _ (fun i _ hne ↦ (hne (hi i)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  exact (congrArg (fun v ↦ (b.exteriorPower n).repr ω ⟨Finset.univ, by simp⟩ • v)
    hb.symm).trans (hsum.symm.trans hs)

private theorem chart_volume_map (a : SmoothIncidenceChart) :
    deRhamMap (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) 7
      overlapVolume = exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a) := by
  refine (deRhamMap_ιMulti GenericField S
    (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) 7
    overlapKaehlerBasis).trans ?_
  apply congrArg (exteriorPower.ιMulti (SmoothIncidenceRing a) 7)
  funext i
  simp only [chartKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  exact map_base (overlapKaehlerBasis i)

private theorem chart_form_eq (a : SmoothIncidenceChart)
    (ω : deRhamModule GenericField (SmoothIncidenceRing a) 7) :
    chartTopCoord a ω • exteriorPower.ιMulti (SmoothIncidenceRing a) 7
      (chartKaehlerBasis a) = ω :=
  volume_reconstruct (chartKaehlerBasis a) ω

private def chartVolumeBack (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₗ[S] LocalizedOverlapFractions (chartDenominator a) :=
  (chartBackA a).comp (((genFracLinear (chartMonics a)).comp
    (LinearMap.toSpanSingleton (SmoothIncidenceRing a) _
      (exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a)))).restrictScalars S)

private def chartMonicMapA (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₗ[S] ChartNumeratorRing a where
  toFun := chartMonicLocalizationMap a
  map_add' := map_add (chartMonicLocalizationMap a)
  map_smul' r q := by
    exact (congrArg (chartMonicLocalizationMap a) (Algebra.smul_def r q)).trans
      ((map_mul (chartMonicLocalizationMap a) _ _).trans
        ((congrArg (fun z ↦ z * chartMonicLocalizationMap a q)
          (chartMonicLocalizationMap_algebraMap a r)).trans
          ((Algebra.smul_def (monicQuotient m_R r) (chartMonicLocalizationMap a q)).symm.trans
            (IsScalarTower.algebraMap_smul B r _))))

private def chartFirstCoefficients (a : SmoothIncidenceChart) :
    SmoothIncidenceRing a →ₗ[S] LocalizedOverlapFractions (chartDenominator a) :=
  (chartFirstTopFraction a).comp (chartMonicMapA a)

private theorem overlapFirstTop_mk (r : S) :
    overlapFirstTop (monicQuotient m_R r) = genFrac (r • overlapVolume) (mPoly m_R) := by
  exact congrArg (mapNumerator (mPoly m_R) overlapVolumeMap)
    (regularFirstDenominator_mk (mPoly_isPermRegular m_R m_R_monic) r)

private theorem chartFirstTopFraction_base (a : SmoothIncidenceChart) (b : B) :
    chartFirstTopFraction a (algebraMap B (ChartNumeratorRing a) b) =
      overlapFractionLocalization (chartDenominator a) (overlapFirstTop b) := by
  have : IsLocalizedModule (Submonoid.powers (chartDenominator a))
      ((Algebra.linearMap B (ChartNumeratorRing a)).restrictScalars S) := by
    have : IsLocalizedModule (Submonoid.powers (algebraMap S B (chartDenominator a)))
        (Algebra.linearMap B (ChartNumeratorRing a)) := by
      change IsLocalizedModule (Submonoid.powers (monicQuotient m_R (chartDenominator a)))
        (Algebra.linearMap B (ChartNumeratorRing a))
      infer_instance
    exact IsLocalizedModule.restrictScalars_powers (chartDenominator a)
      (Algebra.linearMap B (ChartNumeratorRing a))
  have : IsLocalizedModule (Submonoid.powers (chartDenominator a))
      (overlapFractionLocalization (chartDenominator a)) :=
    localizedModuleIsLocalizedModule _
  exact IsLocalizedModule.map_apply (Submonoid.powers (chartDenominator a))
    ((Algebra.linearMap B (ChartNumeratorRing a)).restrictScalars S)
    (overlapFractionLocalization (chartDenominator a)) overlapFirstTop b

private theorem chartVolumeBack_base (a : SmoothIncidenceChart) (r : S) :
    chartVolumeBack a (algebraMap S (SmoothIncidenceRing a) r) =
      overlapFractionLocalization (chartDenominator a)
        (genFrac (r • overlapVolume) (mPoly m_R)) := by
  have hf : deRhamMap (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) 7
      (r • overlapVolume) = algebraMap S (SmoothIncidenceRing a) r •
        exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a) :=
    (deRhamMap_smul _ 7 r overlapVolume).trans
      (congrArg (fun v ↦ algebraMap S (SmoothIncidenceRing a) r • v) (chart_volume_map a))
  unfold chartVolumeBack chartBackA chartFractionLocalizationBack
  unfold chartMonics
  change fractionLocalizationBack (K := GenericField) (B := SmoothIncidenceRing a)
    (mPoly m_R) 7 (chartDenominator a)
      (genFrac (algebraMap S (SmoothIncidenceRing a) r •
        exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a))
        ((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) ∘ mPoly m_R)) = _
  exact (congrArg (fractionLocalizationBack (K := GenericField) (B := SmoothIncidenceRing a)
    (mPoly m_R) 7 (chartDenominator a))
    (congrArg (fun v ↦ genFrac v
      ((IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a)) ∘ mPoly m_R))
      hf.symm)).trans
    ((congrArg (fractionLocalizationBack (K := GenericField) (B := SmoothIncidenceRing a)
      (mPoly m_R) 7 (chartDenominator a))
      (genFracMap_genFrac (IsScalarTower.toAlgHom GenericField S (SmoothIncidenceRing a))
        (mPoly m_R) 7 (r • overlapVolume)).symm).trans
      (fractionLocalizationBack_map (K := GenericField) (B := SmoothIncidenceRing a)
        (mPoly m_R) 7 (chartDenominator a) (genFrac (r • overlapVolume) (mPoly m_R))))

private theorem chartFirstCoefficients_base (a : SmoothIncidenceChart) (r : S) :
    chartFirstCoefficients a (algebraMap S (SmoothIncidenceRing a) r) =
      overlapFractionLocalization (chartDenominator a)
        (genFrac (r • overlapVolume) (mPoly m_R)) :=
  (congrArg (chartFirstTopFraction a) (chartMonicLocalizationMap_algebraMap a r)).trans
    ((chartFirstTopFraction_base a (monicQuotient m_R r)).trans
      (congrArg (overlapFractionLocalization (chartDenominator a)) (overlapFirstTop_mk r)))

private theorem chartVolumeBack_eq_first (a : SmoothIncidenceChart) :
    chartVolumeBack a = chartFirstCoefficients a := by
  have : IsLocalizedModule (Submonoid.powers (chartDenominator a))
      (overlapFractionLocalization (chartDenominator a)) :=
    localizedModuleIsLocalizedModule _
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers (chartDenominator a))
    (Algebra.linearMap S (SmoothIncidenceRing a))
    (overlapFractionLocalization (chartDenominator a))
  exact LinearMap.ext fun r ↦
    (chartVolumeBack_base a r).trans (chartFirstCoefficients_base a r).symm

/-- The ordered first-power normal fraction has its determinant numerator. -/
theorem chart_first_fraction (a : SmoothIncidenceChart)
    (η : deRhamModule GenericField (SmoothIncidenceRing a) 3) :
    chartEnlarge a (genFrac
      (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a)))
      (chartNormals a)) =
      chartFirstTopFraction a (chartMonicLocalizationMap a ((chartMatrix a).det * chartTopCoord a
        (deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a))))) := by
  let ω := deRhamWedge GenericField (SmoothIncidenceRing a) 3 4 η (normalWedge (chartNormals a))
  have hω : (chartMatrix a).det • ω = ((chartMatrix a).det * chartTopCoord a ω) •
      exteriorPower.ιMulti (SmoothIncidenceRing a) 7 (chartKaehlerBasis a) :=
    (congrArg (fun (v : deRhamModule GenericField (SmoothIncidenceRing a) 7) ↦
      (chartMatrix a).det • v) (chart_form_eq a ω).symm).trans (smul_smul _ _ _)
  exact (chartEnlarge_first a ω).trans
    ((congrArg (fun v ↦ chartFractionLocalizationBack a (genFrac v (chartMonics a))) hω).trans
      (LinearMap.congr_fun (chartVolumeBack_eq_first a) ((chartMatrix a).det * chartTopCoord a ω)))

end QcrGysinBTCoherentChartSeal

end CoherentChartSeal
