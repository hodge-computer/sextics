import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex
import HodgeComputer.Constructions.CechDeRham.Operations
import HodgeComputer.Constructions.CechDeRham.Support
import HodgeComputer.Constructions.CechDeRham.PermRegular
import HodgeComputer.Constructions.CechDeRham.PurityCech

/-!
# Local Scheme Algebraic de Rham Purity (`H^n_{X \ W}(X) = 0` for `n < 2c`)

Over an arbitrary characteristic-0 field `K`, this module bridges the algebraic Čech–de Rham
purity theorem `algCechDeRhamBicomplex_tot_H_subsingleton`
(`HodgeComputer.Constructions.CechDeRham.PurityCech`) to cover-independent scheme supported cohomology `H_dR_support`
(`HodgeComputer.Constructions.CechDeRham.Support`):

1. **Degreewise-Bijective Chain Maps Are Quasi-Isomorphisms (`KChainMap.isQuasiIso_of_bijective`).**
2. **Affine Local Purity (`H_dR_support_vanish_of_permRegular_affine`):**
   On an affine separated `K`-scheme `X` with permutably regular `t : Fin c → Sec sX ⊤`,
   free `Ω¹_{Sec(⊤)/K}` basis extending `dt₀, …, dt_{c-1}`, and `U = ⨆ i, X.basicOpen (t i)`,
   we construct an explicit quasi-isomorphism chain
   `supportComplex (X, U) ← Fib(pullbackAltSingle) → Tot(algCechDeRhamBicomplex K (Sec sX ⊤) t)`
   via `cechAltIncl_isQuasiIso`, the alternating-to-ordered-embedding isomorphism `cechAltToOrd`,
   and the exact sign twist `(-1)^(p + q')`. Consequently `H^n_{X \ U}(X) = 0` for all `n : ℤ`
   with `n < 2 * c`.
3. **Arbitrary Affine Sub-Open Purity (`H_dR_support_vanish_of_permRegular_open`):**
   Given an affine chart `V : X.Opens` carrying a permutably regular sequence `t : Fin c → Sec sX V`
   cutting out `W ⊓ V = ⨆ i, X.basicOpen (t i)` and a free `Ω¹_{Sec(V)/K}` basis extending `dt_i`,
   EVERY affine open `O ≤ V` satisfies `H^n_{O \ (W ⊓ O)}(O) = 0` for all `n < 2 * c`.
   Proof avoids arbitrary flat open-immersion machinery completely: cover quasi-compact `O` by
   finitely many principal basic opens `X.basicOpen (r j) ≤ O` (`hV.exists_basicOpen_le` +
   `hO.isCompact.elim_finite_subcover`), apply `H_dR_support_vanish_of_cover`, and on each nonempty
   intersection `s.inf (X.basicOpen ∘ r) = X.basicOpen (∏ j ∈ s, r j)` transport regularity via
   `IsPermRegular.localization_away` and the `Ω¹` basis via `Algebra.FormallyEtale.of_isLocalization`
   + `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`.
4. **Global Finite-Chart Purity (`H_dR_support_vanish_of_permRegular_cover`):**
   Combines `H_dR_support_vanish_of_affine_cover` with `H_dR_support_vanish_of_permRegular_open`
   for local-to-global purity arguments.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: General Chain-Map & Scheme-Section Helpers -/

section Helpers

variable {K : Type u} [CommRing K]

/-- Any degreewise-bijective chain map is a quasi-isomorphism. -/
theorem KChainMap.isQuasiIso_of_bijective {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  intro n
  constructor
  · intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set x0 := x₁ - x₂
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (A.boundariesInCycles n) x0
    rw [← hx] at hEq ⊢
    change Submodule.Quotient.mk _ = 0 at hEq
    rw [Submodule.Quotient.mk_eq_zero] at hEq
    obtain ⟨y₂, hy₂⟩ : φ.f n x.1 ∈ B.boundaries n := hEq
    obtain ⟨y₁, hy₁⟩ := (hbij (n - 1)).2 y₂
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨y₁, (hbij n).1 ?_⟩
    exact (φ.comm_dEq (sub_add_cancel n 1) y₁).symm.trans (by rw [hy₁, hy₂]; rfl)
  · intro zcls
    induction zcls using Submodule.Quotient.induction_on with | H z₂ =>
    obtain ⟨z₁, hz₁⟩ := (hbij n).2 z₂.1
    have hcyc : A.d n z₁ = 0 := (hbij (n + 1)).1 (by
      rw [← φ.comm_apply n z₁, hz₁, z₂.2, map_zero])
    refine ⟨A.mkH n z₁ hcyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext hz₁

private lemma deRhamMap_algEquiv_apply_symm {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K B p) :
    deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.comp_symm, deRhamMap_id, LinearMap.id_apply]

private lemma deRhamMap_algEquiv_symm_apply {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.symm_comp, deRhamMap_id, LinearMap.id_apply]

/-- Local copy of `isLocalization_of_algebraMap_eq` (avoiding expensive `whnf` on presheaf maps). -/
private lemma isLocalization_of_algebraMap_eq_local {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y => by simpa [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
          fun z => by
            obtain ⟨⟨x, s⟩, hxs⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
            exact ⟨⟨x, s⟩, by simpa [← h s.1, ← h x] using hxs⟩,
          fun {x y} hxy => by
            have hxy' : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
              simpa [h] using hxy
            exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y hxy'⟩

/-- Pull back a `FinAffineCover Y` along a scheme isomorphism `e : X ≅ Y`. -/
private def pullbackIsoCover {X Y : Scheme.{u}} (Cov : FinAffineCover Y) (e : X ≅ Y) :
    FinAffineCover X where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact Cov.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ Cov.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, Cov.open_ i := by rw [Cov.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-- For an open immersion `U.ι : ↑U ⟶ X` and `W ≤ U`, `secPullback` along `U.ι` from `W` to
`U.ι ⁻¹ᵁ W` is a `K`-algebra isomorphism. -/
private def openImmersionSecEquivLocal {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a; rw [Scheme.Opens.ι_appLE]; rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k => by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

/-- Canonical scheme isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` for `W ≤ V`. -/
private def preimageOpensIsoLocal {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma preimageOpensIsoLocal_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoLocal hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma preimageOpensIsoLocal_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoLocal hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIsoLocal_hom_fac]

private lemma singleOpenCover_covers (X : Scheme.{u}) :
    (⨆ _ : Fin 1, (⊤ : X.Opens)) = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ ⨆ _ : Fin 1, (⊤ : X.Opens) ↔ True
  simp

/-- The 1-open cover `{⊤}` of an affine scheme `X` (tiny `abbrev` so `.m ≡ 1` with no proof bloat). -/
abbrev singleOpenCover {X : Scheme.{u}} (hTop : IsAffineOpen (⊤ : X.Opens)) : FinAffineCover X :=
  ⟨1, fun _ => ⊤, fun _ => hTop, singleOpenCover_covers X⟩

/-- The union of principal basic opens `⨆ i, X.basicOpen (t i)` on an affine scheme `X`. -/
abbrev basicOpenSup {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) : X.Opens :=
  ⨆ i : Fin c, X.basicOpen (secToΓ sX ⊤ (t i))

/-- Family of preimage basic opens inside `basicOpenSup sX t`. -/
private def basicOpenSubFam {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) : Fin c → (basicOpenSup sX t).toScheme.Opens :=
  fun i => (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i))

private lemma basicOpenSubFam_isAffine {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec sX ⊤) (i : Fin c) :
    IsAffineOpen (basicOpenSubFam sX t i) := by
  rw [basicOpenSubFam, ← (basicOpenSup sX t).ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) i)]
  exact hTop.basicOpen (secToΓ sX ⊤ (t i))

private lemma basicOpenSubFam_covers {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) :
    ⨆ i : Fin c, basicOpenSubFam sX t i = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ ⨆ i : Fin c, (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i)) ↔ True
  simp only [Opens.mem_iSup, iff_true]
  have hx : (basicOpenSup sX t).ι x ∈ basicOpenSup sX t := x.2
  rw [Opens.mem_iSup] at hx
  exact hx

/-- Finite basic-open cover `{X.basicOpen (t i)}` of `basicOpenSup sX t` (tiny `abbrev` so `.m ≡ c`). -/
abbrev basicOpenCover {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {c : ℕ} (t : Fin c → Sec sX ⊤) :
    FinAffineCover (basicOpenSup sX t).toScheme :=
  ⟨c, basicOpenSubFam sX t, basicOpenSubFam_isAffine sX hTop t, basicOpenSubFam_covers sX t⟩

/-- Membership in a finite `Finset.inf` of `X.Opens`. -/
private lemma mem_finset_inf_opens {X : Scheme.{u}} {α : Type*} (F : Finset α)
    (f : α → X.Opens) (x : X) :
    x ∈ F.inf f ↔ ∀ i ∈ F, x ∈ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.inf_insert]
    have hinf : x ∈ f a ⊓ s.inf f ↔ x ∈ f a ∧ x ∈ s.inf f := Iff.rfl
    rw [hinf, ih]
    simp [Finset.mem_insert]

/-- For nonempty `S : Finset (Fin c)`, `X.basicOpen (prodSub t S) = S.inf (X.basicOpen ∘ t)`. -/
private lemma basicOpen_prodSub {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {V : X.Opens} {c : ℕ} (t : Fin c → Sec sX V) (S : Finset (Fin c)) (hS : S.Nonempty) :
    X.basicOpen (secToΓ sX V (prodSub t S)) = S.inf (fun i => X.basicOpen (secToΓ sX V (t i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hprod : prodSub t (insert a s) = t a * prodSub t s := by
        rw [prodSub_eq, prodSub_eq, Finset.prod_insert has]
      rw [hprod, map_mul, Scheme.basicOpen_mul, Finset.inf_insert, ih hs]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      have hprod : prodSub t (insert a ∅) = t a := by
        rw [prodSub_eq, Finset.prod_insert has, Finset.prod_empty, mul_one]
      rw [hprod, Finset.inf_insert, Finset.inf_empty, inf_top_eq]

/-- For `α : Fin (q + 1) ↪o Fin c`, `X.basicOpen (prodSub t (ordFinset α)) = opensInter (basicOpen ∘ t) α`. -/
private lemma basicOpen_prodSub_ordFinset {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) =
      opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α := by
  have hne : (ordFinset α).Nonempty := ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [basicOpen_prodSub sX t (ordFinset α) hne]
  apply Opens.ext; ext x
  change x ∈ (ordFinset α).inf (fun i => X.basicOpen (secToΓ sX ⊤ (t i))) ↔
    x ∈ opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α
  rw [mem_finset_inf_opens, mem_opensInter]
  constructor
  · intro h k; exact h (α k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro h i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact h k

/-- For `α : Fin (q + 1) ↪o Fin c`, `opensInter (basicOpenSubFam sX t) α` equals
`(basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (prodSub t (ordFinset α))`. -/
private lemma basicOpenSubFam_inter_eq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    opensInter (basicOpenSubFam sX t) α =
      (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) := by
  apply Opens.ext; ext x
  change x ∈ opensInter (basicOpenSubFam sX t) α ↔
    (basicOpenSup sX t).ι x ∈ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  rw [mem_opensInter, basicOpen_prodSub_ordFinset sX t α, mem_opensInter]
  rfl

/-- `K`-algebra equivalence `A ≃ₐ[K] LocSub A t (ordFinset α)` for `α : Fin 0 ↪o Fin c`. -/
private def locEmptyEquivK {A : Type u} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) : A ≃ₐ[K] LocSub A t (ordFinset α) := by
  have h1 : prodSub t (ordFinset α) = 1 := by
    have hempty : ordFinset α = ∅ := by
      rw [ordEmpty_unique α]; exact ordFinset_ordEmpty c
    rw [hempty, prodSub_eq, Finset.prod_empty]
  refine AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A (LocSub A t (ordFinset α))) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (prodSub t (ordFinset α)) hab
    simpa [h1] using hm
  · intro z
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (prodSub t (ordFinset α)) z
    have h2 : algebraMap A (LocSub A t (ordFinset α)) (prodSub t (ordFinset α)) = 1 :=
      (congrArg (algebraMap A (LocSub A t (ordFinset α))) h1).trans (map_one _)
    rw [h2, one_pow, mul_one] at ha
    exact ⟨a, ha.symm⟩

private lemma locEmptyEquivK_apply {A : Type u} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) (a : A) :
    locEmptyEquivK (K := K) t α a = algebraMap A (LocSub A t (ordFinset α)) a := rfl

end Helpers

/-! ## Part 2: Affine Local Purity (`H_dR_support_vanish_of_permRegular_affine`) -/

section AffinePurityPrep

variable {K : Type u} [Field K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- Canonical `K`-algebra isomorphism `LocSub (Sec sX ⊤) t S ≃ₐ[K] Sec sX (X.basicOpen (prodSub t S))`. -/
private def locSubToBasicOpen (S : Finset (Fin c)) :
    LocSub (Sec sX ⊤) t S ≃ₐ[K] Sec sX (X.basicOpen (secToΓ sX ⊤ (prodSub t S))) := by
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  let eLocA : LocSub (Sec sX ⊤) t S ≃ₐ[Sec sX ⊤] Sec sX W :=
    IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
      (LocSub (Sec sX ⊤) t S) (Sec sX W)
  exact
    { toRingEquiv := eLocA.toRingEquiv
      commutes' := fun k => by
        have h1 : algebraMap K (LocSub (Sec sX ⊤) t S) k =
            algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) (algebraMap K (Sec sX ⊤) k) :=
          IsScalarTower.algebraMap_apply K (Sec sX ⊤) _ k
        rw [h1]
        change eLocA (algebraMap (Sec sX ⊤) _ (algebraMap K (Sec sX ⊤) k)) = _
        rw [eLocA.commutes]
        exact (secRes sX (X.basicOpen_le _)).commutes k }

private lemma locSubToBasicOpen_algebraMap (S : Finset (Fin c)) (a : Sec sX ⊤) :
    locSubToBasicOpen sX hTop t S (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) a) =
      secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S))) a := by
  dsimp only [locSubToBasicOpen]
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  exact (IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
    (LocSub (Sec sX ⊤) t S) (Sec sX W)).commutes a

/-- Transport sections along an equality of open subsets as a `K`-algebra equivalence. -/
private def secEqEquiv {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V := by
  subst h; exact AlgEquiv.refl

private lemma locSubToCovU_hWU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤ basicOpenSup sX t := by
  have hle : X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤
      X.basicOpen (secToΓ sX ⊤ (t (α 0))) := by
    rw [basicOpen_prodSub_ordFinset sX t α]
    exact opensInter_le (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) α 0
  exact hle.trans (le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) (α 0))

/-- Canonical `K`-algebra isomorphism `LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K] Sec (U.ι ≫ sX) (opensInter (basicOpenSubFam sX t) α)`. -/
private def locSubToCovU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K]
      Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) α) :=
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  (locSubToBasicOpen sX hTop t (ordFinset α)).trans
    ((openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)).trans
      (secEqEquiv ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam_inter_eq sX t α).symm))

private lemma locSubToCovU_algebraMap {q : ℕ} (α : Fin (q + 1) ↪o Fin c) (a : Sec sX ⊤) :
    locSubToCovU sX hTop t α (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) a := by
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  have hInt : opensInter (basicOpenSubFam sX t) α = (basicOpenSup sX t).ι ⁻¹ᵁ W :=
    basicOpenSubFam_inter_eq sX t α
  change secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hInt.symm
      (openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)
        (locSubToBasicOpen sX hTop t (ordFinset α)
          (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a))) = _
  rw [locSubToBasicOpen_algebraMap]
  have haux : ∀ (O : (basicOpenSup sX t).toScheme.Opens) (hO : (basicOpenSup sX t).ι ⁻¹ᵁ W = O)
      (hle : O ≤ (basicOpenSup sX t).ι ⁻¹ᵁ (⊤ : X.Opens)),
      secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hO
        (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl (le_refl ((basicOpenSup sX t).ι ⁻¹ᵁ W))
          (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t (ordFinset α)))) a)) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl hle a := by
    intro O hO hle; subst hO
    change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
        (basicOpenSup sX t).ι.appLE W ((basicOpenSup sX t).ι ⁻¹ᵁ W) (le_refl _)).hom a =
      ((basicOpenSup sX t).ι.appLE ⊤ ((basicOpenSup sX t).ι ⁻¹ᵁ W) hle).hom a
    rw [Scheme.Hom.map_appLE]
  exact haux _ hInt.symm _

private lemma locSubToCovU_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c) (k : Fin (q + 2)) :
    (secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)).comp
        (locSubToCovU sX hTop t (ordFace k α)).toAlgHom =
      (locSubToCovU sX hTop t α).toAlgHom.comp
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) := by
  apply AlgHom.ext; intro z
  have hhom : ((secRes ((basicOpenSup sX t).ι ≫ sX)
        (opensInter_le_face (basicOpenSubFam sX t) α k)).toRingHom.comp
      (locSubToCovU sX hTop t (ordFace k α)).toAlgHom.toRingHom) =
    ((locSubToCovU sX hTop t α).toAlgHom.toRingHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (ordFace k α))))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom]
    change secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) (algebraMap (Sec sX ⊤) _ a)) =
      locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset k α) (algebraMap (Sec sX ⊤) _ a))
    rw [locSubToCovU_algebraMap, locSubMap_algebraMap, locSubToCovU_algebraMap]
    have hle1 : opensInter (basicOpenSubFam sX t) (ordFace k α) ≤ (basicOpenSup sX t).ι ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have hle2 : opensInter (basicOpenSubFam sX t) α ≤ (basicOpenSup sX t).ι ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have happ := Scheme.Hom.appLE_map (basicOpenSup sX t).ι hle1
      (homOfLE (opensInter_le_face (basicOpenSubFam sX t) α k)).op
    exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ((basicOpenSup sX t).toScheme,
        opensInter (basicOpenSubFam sX t) α) => f.hom a) happ
  exact congrArg (fun f : LocSub (Sec sX ⊤) t (ordFinset (ordFace k α)) →+* _ => f z) hhom

private lemma locSubToCovU_zero (α : Fin 1 ↪o Fin c) :
    ((locSubToCovU sX hTop t α).toAlgHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α))).comp
        (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) := by
  ext a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, locEmptyEquivK_apply]
  change locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset 0 α) (algebraMap (Sec sX ⊤) _ a)) = _
  rw [locSubMap_algebraMap, locSubToCovU_algebraMap]

/-- Helper: given an injective `γ : Fin (q + 1) → Fin c`, extract its canonical sorted order
embedding `α : Fin (q + 1) ↪o Fin c` and unique permutation `σ` with `α ∘ σ = γ`. -/
private def sortedEmbOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ↪o Fin c :=
  (Finset.univ.image γ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ hγ, Finset.card_fin])

private def sortedInjEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective (fun k => ⟨γ k, Finset.mem_image_of_mem γ (Finset.mem_univ k)⟩)
    ⟨fun _ _ hij => hγ (congrArg Subtype.val hij),
     fun ⟨_, hy⟩ => let ⟨k, _, hk⟩ := Finset.mem_image.mp hy; ⟨k, Subtype.ext hk⟩⟩

private def sortedEmbEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective
    (fun k => ⟨sortedEmbOfInj γ hγ k, Finset.orderEmbOfFin_mem (Finset.univ.image γ) _ k⟩)
    ⟨fun _ _ hij => (sortedEmbOfInj γ hγ).injective (congrArg Subtype.val hij),
     fun ⟨y, hy⟩ => by
       have hy' : y ∈ Finset.univ.image (sortedEmbOfInj γ hγ) := by
         rwa [sortedEmbOfInj, Finset.image_orderEmbOfFin_univ]
       obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy'
       exact ⟨k, Subtype.ext hk⟩⟩

private def sortedPermOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Equiv.Perm (Fin (q + 1)) :=
  (sortedInjEquiv γ hγ).trans (sortedEmbEquiv γ hγ).symm

private lemma sortedEmbOfInj_comp_perm {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    (sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ = γ := by
  funext k
  exact congrArg Subtype.val ((sortedEmbEquiv γ hγ).apply_symm_apply (sortedInjEquiv γ hγ k))

private lemma sortedEmbOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedEmbOfInj (α : Fin (q + 1) → Fin c) α.injective = α := by
  dsimp only [sortedEmbOfInj]
  have hcard : (Finset.univ.image (α : Fin (q + 1) → Fin c)).card = q + 1 := by
    rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
  exact (Finset.orderEmbOfFin_unique' hcard
    (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))).symm

private lemma sortedPermOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedPermOfInj (α : Fin (q + 1) → Fin c) α.injective = 1 :=
  Equiv.ext fun k => α.injective (by
    have h := congrFun (sortedEmbOfInj_comp_perm (α : Fin (q + 1) → Fin c) α.injective) k
    rw [Function.comp_apply, sortedEmbOfInj_of_ordEmb] at h
    exact h)

private lemma sortedEmbOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedEmbOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedEmbOfInj γ hγ := by
  have hS : Finset.univ.image (γ ∘ τ) = Finset.univ.image γ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨τ k, hk⟩, fun ⟨k, hk⟩ => ⟨τ.symm k, by simpa using hk⟩⟩
  apply ordEmb_eq_of_ordFinset_eq
  dsimp only [ordFinset, sortedEmbOfInj]
  rw [Finset.image_orderEmbOfFin_univ, Finset.image_orderEmbOfFin_univ, hS]

private lemma sortedPermOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedPermOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedPermOfInj γ hγ * τ :=
  Equiv.ext fun k => (sortedEmbOfInj γ hγ).injective (by
    have h1 := congrFun (sortedEmbOfInj_comp_perm (γ ∘ τ) (hγ.comp τ.injective)) k
    rw [Function.comp_apply, sortedEmbOfInj_comp_right] at h1
    have h2 := congrFun (sortedEmbOfInj_comp_perm γ hγ) (τ k)
    exact h1.trans h2.symm)

private lemma opensInter_eq_sortedEmb {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    opensInter (basicOpenSubFam sX t) γ =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) := by
  have hcomp := sortedEmbOfInj_comp_perm γ hγ
  have h1 : opensInter (basicOpenSubFam sX t)
      ((sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ) =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) :=
    opensInter_comp_perm (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
  rwa [hcomp] at h1

/-- Extend an ordered-embedding cochain `g : algCechDeRhamObj K t p (q + 1)` to an alternating
Čech cochain on `basicOpenSubFam sX t`. -/
private def cechAltOfOrd (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechObj ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q := fun γ =>
  if hγ : Function.Injective γ then
    (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
      deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (opensInter_eq_sortedEmb sX t γ hγ)) p
        (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p (g (sortedEmbOfInj γ hγ)))
  else 0

private lemma cechAltOfOrd_isAlt (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t)
      (cechAltOfOrd sX hTop t p q g) := by
  refine ⟨fun γ hni => ?_, fun γ τ => ?_⟩
  · dsimp only [cechAltOfOrd]; rw [dite_eq_right hni]
  · by_cases hγ : Function.Injective γ
    · have hγτ : Function.Injective (γ ∘ τ) := hγ.comp τ.injective
      dsimp only [cechAltOfOrd]
      rw [dite_eq_left hγτ, dite_eq_left hγ, map_zsmul, deRhamSecRes_comp_apply, smul_smul]
      have hα := sortedEmbOfInj_comp_right γ hγ τ
      have hσ := sortedPermOfInj_comp_right γ hγ τ
      rw [hσ, map_mul, Units.val_mul, mul_comm (Equiv.Perm.sign _ : ℤ)]
      congr 1
      have haux : ∀ (α₁ α₂ : Fin (q + 1) ↪o Fin c) (h : α₁ = α₂)
          (p1 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₁)
          (p2 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₂),
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p1 p
            (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁)) =
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p2 p
            (deRhamMap (locSubToCovU sX hTop t α₂).toAlgHom p (g α₂)) := by
        intro α₁ α₂ h p1 p2; subst h; rfl
      exact haux _ _ hα _ _
    · have hγτ : ¬ Function.Injective (γ ∘ τ) := fun h => hγ (fun i j hij =>
        τ.symm.injective (h (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using hij)))
      dsimp only [cechAltOfOrd]
      rw [dite_eq_right hγτ, dite_eq_right hγ, map_zero, smul_zero]

/-- Linear equivalence identifying alternating Čech cochains `cechAltSubmodule (U.ι ≫ sX) (basicOpenSubFam sX t) p q`
with ordered-embedding algebraic cochains `algCechDeRhamObj K t p (q + 1)`. -/
private def cechAltToOrd (p q : ℕ) :
    cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q ≃ₗ[K]
      algCechDeRhamObj K t p (q + 1) := by
  let toFun :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q →ₗ[K]
        algCechDeRhamObj K t p (q + 1) :=
    { toFun := fun c α => deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (c.1 α)
      map_add' := fun c₁ c₂ => by funext α; exact map_add _ (c₁.1 α) (c₂.1 α)
      map_smul' := fun r c => by funext α; exact map_smul _ r (c.1 α) }
  let invFun :
      algCechDeRhamObj K t p (q + 1) →
        cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q :=
    fun g => ⟨cechAltOfOrd sX hTop t p q g, cechAltOfOrd_isAlt sX hTop t p q g⟩
  refine LinearEquiv.ofBijective toFun ⟨?_, ?_⟩
  · have hleft : ∀ c, invFun (toFun c) = c := fun c => by
      apply Subtype.ext; funext γ
      change cechAltOfOrd sX hTop t p q (toFun c) γ = c.1 γ
      by_cases hγ : Function.Injective γ
      · dsimp only [cechAltOfOrd, toFun]
        rw [dite_eq_left hγ]
        let ω : deRhamSec ((basicOpenSup sX t).ι ≫ sX)
            (opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ)) p := c.1 (sortedEmbOfInj γ hγ)
        change (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
            deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) _ p
              (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p
                (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).symm.toAlgHom p ω)) =
          c.1 γ
        rw [deRhamMap_algEquiv_apply_symm]
        have hcomp := sortedEmbOfInj_comp_perm γ hγ
        have hc := c.2.2 (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
        have hcongr := deRhamSecRes_cech_congr ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenSubFam sX t) c.1 hcomp (le_refl _) (le_of_eq (by rw [hcomp]))
        rw [deRhamSecRes_id, LinearMap.id_apply] at hcongr
        have hstep := congrArg
          (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (by rw [hcomp])) p)
          (hc.symm.trans hcongr)
        rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply, map_zsmul,
            deRhamSecRes_comp_apply] at hstep
        exact hstep
      · dsimp only [cechAltOfOrd]; rw [dite_eq_right hγ, c.2.1 γ hγ]
    exact Function.LeftInverse.injective hleft
  · intro g
    refine ⟨invFun g, ?_⟩
    funext α
    change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (cechAltOfOrd sX hTop t p q g α) = g α
    dsimp only [cechAltOfOrd]
    rw [dite_eq_left α.injective, sortedPermOfInj_of_ordEmb, map_one, Units.val_one, one_zsmul]
    have haux : ∀ (α₁ : Fin (q + 1) ↪o Fin c) (h : α₁ = α)
        (hle : opensInter (basicOpenSubFam sX t) α ≤ opensInter (basicOpenSubFam sX t) α₁),
        deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
          (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) hle p
            (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁))) = g α := by
      intro α₁ h hle; subst h
      rw [deRhamSecRes_id, LinearMap.id_apply, deRhamMap_algEquiv_symm_apply]
    exact haux _ (sortedEmbOfInj_of_ordEmb α) _

private lemma cechAltToOrd_dV_raw (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q)
    (α : Fin (q + 2) ↪o Fin c) :
    deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
        (cechDiff ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q x.1 α) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) α := by
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes _ (opensInter_le_face (basicOpenSubFam sX t) α k) p
          (x.1 (α ∘ k.succAbove))) =
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (deRhamMap (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p (x.1 (ordFace k α)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  let ω : deRhamModule K (Sec ((basicOpenSup sX t).ι ≫ sX)
      (opensInter (basicOpenSubFam sX t) (⇑α ∘ k.succAbove))) p := x.1 (ordFace k α)
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secRes _ (opensInter_le_face (basicOpenSubFam sX t) α k)) p ω) =
    deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
      (deRhamMap (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p ω)
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  refine congrArg (fun φ => deRhamMap φ p ω) ?_
  have hface := locSubToCovU_face sX hTop t α k
  ext z
  let z' : Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) (ordFace k α)) := z
  have h1 := congrArg (fun φ => (locSubToCovU sX hTop t α).symm
    (φ ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) hface
  change (locSubToCovU sX hTop t α).symm
      (secRes _ (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) =
    (locSubToCovU sX hTop t α).symm
      (locSubToCovU sX hTop t α
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)
          ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) at h1
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at h1
  exact h1

/-- Top open equality for the 1-open cover `singleOpenCover hTop`. -/
private lemma singleOpenCover_inter_eq :
    opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) ↔ True
  rw [mem_opensInter]
  exact ⟨fun _ => trivial, fun _ _ => trivial⟩

end AffinePurityPrep

section AffinePurityMain

variable {K : Type u} [Field K] [CharZero K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- Linear equivalence on the 1-open cover `singleOpenCover hTop`:
`cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0`. -/
private def cechSingleToOrd (p : ℕ) :
    cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0 := by
  let eTop : Sec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) ≃ₐ[K]
      Sec sX ⊤ :=
    secEqEquiv sX (singleOpenCover_inter_eq hTop)
  let toFun : cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 →ₗ[K] algCechDeRhamObj K t p 0 :=
    { toFun := fun x α =>
        deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
          (deRhamMap eTop.toAlgHom p (x.1 (fun _ : Fin 1 => (0 : Fin 1))))
      map_add' := fun x₁ x₂ => by
        funext α
        change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
            (deRhamMap eTop.toAlgHom p (x₁.1 (fun _ => 0) + x₂.1 (fun _ => 0))) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun r x => by
        funext α
        change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
            (deRhamMap eTop.toAlgHom p (r • x.1 (fun _ => 0))) = _
        rw [map_smul, map_smul]; rfl }
  let invFun : algCechDeRhamObj K t p 0 → cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 := fun g =>
    ⟨fun γ =>
      have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
      deRhamSecRes sX (le_of_eq (by rw [hγ])) p
        (deRhamMap eTop.symm.toAlgHom p
          (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p (g (ordEmpty c)))),
     isAltCech_zero sX (singleOpenCover hTop).open_ p _⟩
  refine LinearEquiv.ofBijective toFun ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    apply Subtype.ext; funext γ
    have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
    subst hγ
    have h0 := congrFun hEq (ordEmpty c)
    change deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
        (deRhamMap eTop.toAlgHom p (x₁.1 (fun _ : Fin 1 => (0 : Fin 1)))) =
      deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
        (deRhamMap eTop.toAlgHom p (x₂.1 (fun _ : Fin 1 => (0 : Fin 1)))) at h0
    have h1 := congrArg (fun ω => deRhamMap eTop.symm.toAlgHom p
      (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p ω)) h0
    simp only [deRhamMap_algEquiv_symm_apply] at h1
    exact h1
  · intro g
    refine ⟨invFun g, ?_⟩
    funext α
    have hα := ordEmpty_unique α
    subst hα
    change deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
        (deRhamMap eTop.toAlgHom p
          (deRhamSecRes sX _ p
            (deRhamMap eTop.symm.toAlgHom p
              (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p (g (ordEmpty c)))))) =
      g (ordEmpty c)
    rw [deRhamSecRes_id, LinearMap.id_apply, deRhamMap_algEquiv_apply_symm,
        deRhamMap_algEquiv_apply_symm]

private lemma cechAltToOrd_dH (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t (p + 1) q
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p q x) =
      algCechDeRhamDH (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) := by
  funext α
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom (p + 1)
      (deRhamDiff K _ p (x.1 α)) =
    deRhamDiff K _ p (deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (x.1 α))
  exact deRhamMap_diff _ p (x.1 α)

private lemma cechAltToOrd_dV (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t p (q + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV p q x) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) :=
  funext fun α => cechAltToOrd_dV_raw sX hTop t p q x α

private lemma cechSingleToOrd_dH (p : ℕ)
    (x : cechAltSubmodule sX (singleOpenCover hTop).open_ p 0) :
    cechSingleToOrd sX hTop t (p + 1) ((cechAltBicomplex sX (singleOpenCover hTop)).dH p 0 x) =
      algCechDeRhamDH (K := K) t p 0 (cechSingleToOrd sX hTop t p x) := by
  funext α
  change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom (p + 1)
      (deRhamMap _ (p + 1) (deRhamDiff K _ p (x.1 (fun _ => 0)))) =
    deRhamDiff K _ p (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
      (deRhamMap _ p (x.1 (fun _ => 0))))
  rw [deRhamMap_diff, deRhamMap_diff]

/-- Pullback chain map restricted to alternating complexes `cechAltComplex sX CovX → cechAltComplex (U.ι ≫ sX) CovU`. -/
private def pullbackAltSingle :
    KChainMap
      (cechAltComplex sX (singleOpenCover hTop))
      (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)) := by
  let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
  have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
      (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
  let φ := pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
    (basicOpenCover sX hTop t) (singleOpenCover hTop) ρ hρ
  let inclX := cechAltIncl sX (singleOpenCover hTop)
  let inclU := cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)
  let fNat : ∀ m : ℕ,
      (cechAltComplex sX (singleOpenCover hTop)).obj (Int.ofNat m) →ₗ[K]
      (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).obj (Int.ofNat m) := fun m =>
    { toFun := fun x p q h =>
        ⟨(φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x)) p q h, by
          cases q with
          | zero => exact isAltCech_zero ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p _
          | succ q' =>
            have hx0 : x p (q' + 1) h = 0 :=
              @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
                (singleOpenCover hTop).open_ p (q' + 1) (Nat.succ_le_succ (Nat.zero_le q'))) _ 0
            have hval : (φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x)) p (q' + 1) h = 0 := by
              funext α
              change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
                  ((x p (q' + 1) h).1 (ρ ∘ α)) = 0
              rw [hx0]; exact map_zero _
            rw [hval]
            exact (cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenSubFam sX t) p (q' + 1)).zero_mem⟩
      map_add' := fun x₁ x₂ => by
        funext p q h; apply Subtype.ext
        have htot : φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) (x₁ + x₂)) =
            φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x₁) +
            φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x₂) := by
          rw [map_add, map_add]
        exact congrFun (congrFun (congrFun htot p) q) h
      map_smul' := fun r x => by
        funext p q h; apply Subtype.ext
        have htot : φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) (r • x)) =
            r • φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x) := by
          rw [map_smul, map_smul]
        exact congrFun (congrFun (congrFun htot p) q) h }
  refine
    { f := fun n => match n with
        | Int.ofNat m => fNat m
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat m => LinearMap.ext fun x => by
            have h1 := inclU.comm_apply (Int.ofNat m) (fNat m x)
            have h2 := φ.comm_apply (Int.ofNat m) (inclX.f (Int.ofNat m) x)
            have h3 := inclX.comm_apply (Int.ofNat m) x
            have hval0 : inclU.f (Int.ofNat m) (fNat m x) = φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x) := rfl
            have hval1 : inclU.f (Int.ofNat m + 1) (fNat (m + 1)
                ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) =
                φ.f (Int.ofNat m + 1) (inclX.f (Int.ofNat m + 1)
                  ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) := rfl
            have hEq : inclU.f (Int.ofNat m + 1) ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                  (basicOpenCover sX hTop t)).d (Int.ofNat m) (fNat m x)) =
                inclU.f (Int.ofNat m + 1) (fNat (m + 1)
                  ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) := by
              rw [← h1, hval0, h2, h3, ← hval1]
            funext p q h; apply Subtype.ext
            exact congrFun (congrFun (congrFun hEq p) q) h
        | Int.negSucc 0 => LinearMap.ext fun _ => by
            funext p q h; apply Subtype.ext; funext α
            exact (congrFun (congrFun (congrFun (congrFun (map_zero (φ.f (Int.ofNat 0))) p) q) h) α).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }

private lemma pullbackAltSingle_sq :
    let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
    have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
        (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
    (pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
        (basicOpenCover sX hTop t) (singleOpenCover hTop) ρ hρ).comp
      (cechAltIncl sX (singleOpenCover hTop)) =
    (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).comp
      (pullbackAltSingle sX hTop t) := by
  apply KChainMap.ext; intro n; cases n with
  | ofNat _ => exact LinearMap.ext fun _ => rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

/-- Compatibility of `pullbackAltSingle` in Čech degree `0` with `algCechDeRhamDV p 0`. -/
private lemma cechAltToOrd_pullback_zero (p : ℕ)
    (x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj p) :
    cechAltToOrd sX hTop t p 0 (((pullbackAltSingle sX hTop t).f (Int.ofNat p) x) p 0 ⟨add_zero p⟩) =
      algCechDeRhamDV (K := K) t p 0 (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩)) := by
  funext α
  let ω0 : deRhamSec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) p :=
    (x p 0 ⟨add_zero p⟩).1 (fun _ : Fin 1 => (0 : Fin 1))
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    ∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩) (ordFace k α))
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  let eTop : Sec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) ≃ₐ[K]
      Sec sX ⊤ :=
    secEqEquiv sX (singleOpenCover_inter_eq hTop)
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α)) p
      (deRhamMap (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom p
        (deRhamMap eTop.toAlgHom p ω0))
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  refine congrArg (fun φ => deRhamMap φ p ω0) ?_
  ext a
  apply (locSubToCovU sX hTop t α).injective
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  have h0 := AlgHom.congr_fun (locSubToCovU_zero sX hTop t α) (eTop a)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h0
  rw [h0]
  have haux : ∀ (O : X.Opens) (hO : O = ⊤) (a' : Sec sX O)
      (hle : opensInter (basicOpenSubFam sX t) α ≤ (basicOpenSup sX t).ι ⁻¹ᵁ O),
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl hle a' =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) (secEqEquiv sX hO a') := by
    intro O hO a' hle; subst hO; rfl
  exact haux _ (singleOpenCover_inter_eq hTop) a _

private lemma objEq_sub_nat (n' : ℕ) : Int.ofNat (n' + 1) - 1 = Int.ofNat n' := by
  change (n' + 1 : ℤ) - 1 = (n' : ℤ); omega

/-- Extract the second component of `Fib(pullbackAltSingle)` in degree `n' + 1` as a `totObj n'`. -/
private def fibAltSnd (n' : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (n' + 1)) →ₗ[K]
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj n' :=
  ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq
    (objEq_sub_nat n')).toLinearMap.comp (LinearMap.snd K _ _)

private lemma fibAltSnd_d (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    fibAltSnd sX hTop t m ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) =
      (pullbackAltSingle sX hTop t).f (Int.ofNat m) xy.1 -
        (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
          (sub_add_cancel (Int.ofNat m) 1) xy.2 := by
  have hcomp : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (z : C.obj i),
      C.objEq h2 (C.objEq h1 z) = z := by intro C i j h1 h2 z; subst h1; rfl
  exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat m) (Int.ofNat m + 1 - 1) _ _ _

private lemma fibAltSnd_dEq_nat (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
        (sub_add_cancel (Int.ofNat (m' + 1)) 1) xy.2 =
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
        (fibAltSnd sX hTop t m' xy) := by
  have haux : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (hij : i = j) (hik : i + 1 = Int.ofNat (m' + 1))
      (hjk : j + 1 = Int.ofNat (m' + 1)) (z : C.obj i),
      C.dEq hik z = C.dEq hjk (C.objEq hij z) := by
    intro C i j hij hik hjk z; subst hij; rfl
  exact haux (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat (m' + 1) - 1) (Int.ofNat m') (objEq_sub_nat m')
    (sub_add_cancel (Int.ofNat (m' + 1)) 1) rfl xy.2

/-- Degree-`n` linear map `Fib(pullbackAltSingle)^n → Tot(algCechDeRham)^n`. -/
private def fibAltToAlgFun (n : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n) →ₗ[K]
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).totObj n where
  toFun xy p q h :=
    match q, h with
    | 0, h =>
      have hp : p = n := by have := h.down; omega
      hp ▸ cechSingleToOrd sX hTop t n (xy.1 n 0 ⟨add_zero n⟩)
    | q' + 1, h =>
      match n, h with
      | 0, h => absurd h.down (by omega)
      | n' + 1, h =>
        (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
          (fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩)
  map_add' xy₁ xy₂ := by
    funext p q h
    cases q with
    | zero =>
      have hp : p = n := by have := h.down; omega
      subst hp
      exact map_add (cechSingleToOrd sX hTop t p) _ _
    | succ q' =>
      cases n with
      | zero => exact absurd h.down (by omega)
      | succ n' =>
        let a₁ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy₁ p q' ⟨by have := h.down; omega⟩
        let a₂ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy₂ p q' ⟨by have := h.down; omega⟩
        have hsum : (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = a₁ + a₂ := by
          rw [map_add]; rfl
        change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
            (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩) =
          (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a₁ +
          (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a₂
        rw [hsum, map_add (cechAltToOrd sX hTop t p q') a₁ a₂, smul_add]
  map_smul' r xy := by
    funext p q h
    cases q with
    | zero =>
      have hp : p = n := by have := h.down; omega
      subst hp
      exact map_smul (cechSingleToOrd sX hTop t p) r _
    | succ q' =>
      cases n with
      | zero => exact absurd h.down (by omega)
      | succ n' =>
        let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩
        have hsm : (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = r • a := by
          rw [map_smul]; rfl
        change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
            (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩) =
          r • ((-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a)
        rw [hsm, map_smul (cechAltToOrd sX hTop t p q') r a, smul_comm]

private lemma fibAltSnd_d_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1)))
    (p q : ℕ) (h : PLift (p + q = m' + 1)) :
    fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p q h =
      ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p q h -
        (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p q h := by
  have h1 := fibAltSnd_d sX hTop t (m' + 1) xy
  rw [fibAltSnd_dEq_nat sX hTop t m' xy] at h1
  exact congrFun (congrFun (congrFun h1 p) q) h

private lemma zsmul_neg_one_pow_succ_sub {M : Type*} [AddCommGroup M] (k : ℕ) (a b : M) :
    (-1 : ℤ) ^ (k + 0) • a + (-1 : ℤ) ^ (k + 1) • b = (-1 : ℤ) ^ ((k + 1) + 0) • (b - a) := by
  rw [add_zero k, add_zero (k + 1)]
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [pow_succ (-1 : ℤ) k, h, one_mul, one_zsmul, neg_one_zsmul, neg_one_zsmul, neg_sub]
    abel
  · rw [pow_succ (-1 : ℤ) k, h, neg_one_mul, neg_neg, one_zsmul, one_zsmul, neg_one_zsmul]
    abel

private lemma zsmul_neg_one_pow_neg_succ {M : Type*} [AddCommGroup M] (r : ℕ) (a : M) :
    (-1 : ℤ) ^ (0 + r) • a = -((-1 : ℤ) ^ (0 + (r + 1)) • a) := by
  rw [zero_add r, zero_add (r + 1)]
  rcases neg_one_pow_eq_or ℤ r with h | h
  · rw [pow_succ (-1 : ℤ) r, h, one_mul, one_zsmul, neg_one_zsmul, neg_neg]
  · rw [pow_succ (-1 : ℤ) r, h, neg_one_mul, neg_neg, one_zsmul, neg_one_zsmul]

private lemma zsmul_neg_one_pow_pair {M : Type*} [AddCommGroup M] (p r : ℕ) (a b : M) :
    (-1 : ℤ) ^ (p + (r + 1)) • a + (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ ((p + 1) + r) • b) =
      -((-1 : ℤ) ^ ((p + 1) + (r + 1)) • (a + (-1 : ℤ) ^ (p + 1) • b)) := by
  have h1 : (p + 1) + (r + 1) = (p + (r + 1)) + 1 := by omega
  have h2 : (p + 1) + r = p + (r + 1) := by omega
  rw [h1, h2]
  rcases neg_one_pow_eq_or ℤ (p + (r + 1)) with hpr | hpr <;>
    rcases neg_one_pow_eq_or ℤ (p + 1) with hp | hp <;>
    simp only [pow_succ (-1 : ℤ) (p + (r + 1)), hpr, hp, one_mul, neg_one_mul, neg_neg,
      one_zsmul, neg_one_zsmul] <;>
    abel

omit [CharZero K] in
private lemma map_neg_one_pow_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N) (k : ℕ) (x : M) :
    f ((-1 : ℤ) ^ k • x) = (-1 : ℤ) ^ k • f x := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul, map_neg]

private lemma neg_one_pow_zsmul_neg {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) :
    (-1 : ℤ) ^ k • (-x) = -((-1 : ℤ) ^ k • x) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul]

private lemma fibAltToAlgFun_comm_q1_succ_hLHS (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (m' + 1) 1 ⟨rfl⟩ =
      algCechDeRhamDH (K := K) t m' 1
        ((-1 : ℤ) ^ (m' + 0) • cechAltToOrd sX hTop t m' 0
          (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) +
      (-1 : ℤ) ^ (m' + 1) • algCechDeRhamDV (K := K) t (m' + 1) 0
        (cechSingleToOrd sX hTop t (m' + 1) (xy.1 (m' + 1) 0 ⟨add_zero (m' + 1)⟩)) :=
  KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) m' 0 ⟨rfl⟩ _

private lemma fibAltToAlgFun_comm_q1_succ_hRHS (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ =
      (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
        ((((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0) -
         ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
           (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩) :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0)) := by
  have hpt := fibAltSnd_d_succ sX hTop t m' xy (m' + 1) 0 ⟨add_zero (m' + 1)⟩
  have htot := KBicomplex.totD_succ_zero (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)) m' m' ⟨add_zero (m' + 1)⟩ (fibAltSnd sX hTop t m' xy)
  change (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
      (fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy)
        (m' + 1) 0 ⟨add_zero (m' + 1)⟩) = _
  refine congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0 v) ?_
  exact hpt.trans (congrArg (_ - ·) htot)

private lemma fibAltToAlgFun_comm_q1_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (m' + 1) 1 ⟨rfl⟩ =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ := by
  have h1 := fibAltToAlgFun_comm_q1_succ_hLHS sX hTop t m' xy
  have h2 := fibAltToAlgFun_comm_q1_succ_hRHS sX hTop t m' xy
  let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0 :=
    ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩
  let b : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0 :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
      (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)
  have ha : cechAltToOrd sX hTop t (m' + 1) 0 a =
      algCechDeRhamDV (K := K) t (m' + 1) 0
        (cechSingleToOrd sX hTop t (m' + 1) (xy.1 (m' + 1) 0 ⟨add_zero (m' + 1)⟩)) :=
    cechAltToOrd_pullback_zero sX hTop t (m' + 1) xy.1
  have hb : cechAltToOrd sX hTop t (m' + 1) 0 b =
      algCechDeRhamDH (K := K) t m' 1
        (cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) :=
    cechAltToOrd_dH sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)
  have hsub : cechAltToOrd sX hTop t (m' + 1) 0 (a - b) =
      cechAltToOrd sX hTop t (m' + 1) 0 a - cechAltToOrd sX hTop t (m' + 1) 0 b :=
    map_sub (cechAltToOrd sX hTop t (m' + 1) 0) a b
  have hL : algCechDeRhamDH (K := K) t m' 1
      ((-1 : ℤ) ^ (m' + 0) • cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) =
      (-1 : ℤ) ^ (m' + 0) • algCechDeRhamDH (K := K) t m' 1
        (cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) :=
    map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t m' 1) (m' + 0) _
  have hL' := h1.trans (congrArg (· + _) hL)
  have hR' := h2.trans (congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • v)
    (hsub.trans (congrArg₂ (· - ·) ha hb)))
  exact hL'.trans ((zsmul_neg_one_pow_succ_sub m' _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm_qsucc_hRHS0 (m' p r : ℕ) (h : PLift (p + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 2) h =
      -((-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨by have := h.down; omega⟩)) := by
  have hpr : p + (r + 1) = m' + 1 := by have := h.down; omega
  have hpt := fibAltSnd_d_succ sX hTop t m' xy p (r + 1) ⟨hpr⟩
  have hφ0 : ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p (r + 1) ⟨hpr⟩ = 0 := by
    apply Subtype.ext; funext α
    have hc0 : xy.1 p (r + 1) ⟨hpr⟩ = 0 :=
      @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
        (singleOpenCover hTop).open_ p (r + 1) (Nat.succ_le_succ (Nat.zero_le r))) _ 0
    change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
        ((xy.1 p (r + 1) ⟨hpr⟩).1 _) = 0
    rw [hc0]; exact map_zero _
  let w : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨hpr⟩
  have hneg : (fibAltSnd sX hTop t (m' + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 1) ⟨hpr⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1)) = -w := by
    rw [hpt, hφ0, zero_sub]; rfl
  change (-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1)
      (fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 1) ⟨hpr⟩) =
    -((-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1) w)
  rw [hneg, map_neg (cechAltToOrd sX hTop t p (r + 1)) w, neg_one_pow_zsmul_neg]

private lemma fibAltToAlgFun_comm_qsucc_zero (m' r : ℕ) (h : PLift (0 + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        0 (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) 0 (r + 2) h := by
  have hpr : 0 + (r + 1) = m' + 1 := by have := h.down; omega
  have hr : 0 + r = m' := by omega
  let y0 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) 0 r :=
    fibAltSnd sX hTop t m' xy 0 r ⟨hr⟩
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) 0 (r + 2) h =
      algCechDeRhamDV (K := K) t 0 (r + 1) ((-1 : ℤ) ^ (0 + r) • cechAltToOrd sX hTop t 0 r y0) :=
    KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) (r + 1) h _
  have htot := KBicomplex.totD_zero_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)) m' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' 0 r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ (0 + (r + 1)) • cechAltToOrd sX hTop t 0 (r + 1) v)) htot)
  have hdV := cechAltToOrd_dV sX hTop t 0 r y0
  have hmap := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t 0 (r + 1)) (0 + r)
    (cechAltToOrd sX hTop t 0 r y0)
  rw [hLHS, hRHS, hmap, hdV]
  exact zsmul_neg_one_pow_neg_succ r _

private lemma fibAltToAlgFun_comm_qsucc_succ (m' p' r : ℕ)
    (h : PLift ((p' + 1) + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (p' + 1) (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (p' + 1) (r + 2) h := by
  have hpr : (p' + 1) + (r + 1) = m' + 1 := by have := h.down; omega
  have h1 : p' + (r + 1) = m' := by omega
  have h2 : (p' + 1) + r = m' := by omega
  let y1 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p' (r + 1) :=
    fibAltSnd sX hTop t m' xy p' (r + 1) ⟨h1⟩
  let y2 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) r :=
    fibAltSnd sX hTop t m' xy (p' + 1) r ⟨h2⟩
  let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p' (r + 1) y1
  let b : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV (p' + 1) r y2
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (p' + 1) (r + 2) h =
      algCechDeRhamDH (K := K) t p' (r + 2) ((-1 : ℤ) ^ (p' + (r + 1)) • cechAltToOrd sX hTop t p' (r + 1) y1) +
      (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) (r + 1)
        ((-1 : ℤ) ^ ((p' + 1) + r) • cechAltToOrd sX hTop t (p' + 1) r y2) :=
    KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) p' (r + 1) h _
  have htot : ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) (p' + 1) (r + 1) ⟨hpr⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (p' + 1) (r + 1)) =
      a + (-1 : ℤ) ^ (p' + 1) • b :=
    KBicomplex.totD_succ_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t)) m' p' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' (p' + 1) r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • cechAltToOrd sX hTop t (p' + 1) (r + 1) v)) htot)
  have hadd : cechAltToOrd sX hTop t (p' + 1) (r + 1) (a + (-1 : ℤ) ^ (p' + 1) • b) =
      cechAltToOrd sX hTop t (p' + 1) (r + 1) a +
      (-1 : ℤ) ^ (p' + 1) • cechAltToOrd sX hTop t (p' + 1) (r + 1) b := by
    have hzb : cechAltToOrd sX hTop t (p' + 1) (r + 1) ((-1 : ℤ) ^ (p' + 1) • b) =
        (-1 : ℤ) ^ (p' + 1) • cechAltToOrd sX hTop t (p' + 1) (r + 1) b :=
      map_neg_one_pow_zsmul (cechAltToOrd sX hTop t (p' + 1) (r + 1)).toLinearMap (p' + 1) b
    exact (map_add (cechAltToOrd sX hTop t (p' + 1) (r + 1)) a _).trans (congrArg _ hzb)
  have hdH : cechAltToOrd sX hTop t (p' + 1) (r + 1) a =
      algCechDeRhamDH (K := K) t p' (r + 2) (cechAltToOrd sX hTop t p' (r + 1) y1) :=
    cechAltToOrd_dH sX hTop t p' (r + 1) y1
  have hdV : cechAltToOrd sX hTop t (p' + 1) (r + 1) b =
      algCechDeRhamDV (K := K) t (p' + 1) (r + 1) (cechAltToOrd sX hTop t (p' + 1) r y2) :=
    cechAltToOrd_dV sX hTop t (p' + 1) r y2
  have hmapH := map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t p' (r + 2)) (p' + (r + 1))
    (cechAltToOrd sX hTop t p' (r + 1) y1)
  have hmapV := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t (p' + 1) (r + 1)) ((p' + 1) + r)
    (cechAltToOrd sX hTop t (p' + 1) r y2)
  have hL' := hLHS.trans (congrArg₂ (· + ·) hmapH
    (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hmapV))
  have hR' := hRHS.trans (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • v))
    (hadd.trans (congrArg₂ (· + ·) hdH (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hdV))))
  exact hL'.trans ((zsmul_neg_one_pow_pair p' r _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm_qsucc (m' p r : ℕ) (h : PLift (p + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        p (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 2) h := by
  cases p with
  | zero => exact fibAltToAlgFun_comm_qsucc_zero sX hTop t m' r h xy
  | succ p' => exact fibAltToAlgFun_comm_qsucc_succ sX hTop t m' p' r h xy

private lemma fibAltToAlgFun_comm (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) =
      fibAltToAlgFun sX hTop t (m + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) := by
  funext p q h
  cases q with
  | zero =>
    have hp : p = m + 1 := by have := h.down; omega
    subst hp
    let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := xy.1
    change (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) (m + 1) 0 ⟨add_zero (m + 1)⟩ =
      cechSingleToOrd sX hTop t (m + 1)
        (((cechAltBicomplex sX (singleOpenCover hTop)).totD m x) (m + 1) 0 ⟨add_zero (m + 1)⟩)
    rw [KBicomplex.totD_succ_zero (algCechDeRhamBicomplex K (Sec sX ⊤) t) m m,
        KBicomplex.totD_succ_zero (cechAltBicomplex sX (singleOpenCover hTop)) m m]
    exact (cechSingleToOrd_dH sX hTop t m (x m 0 ⟨add_zero m⟩)).symm
  | succ q' =>
    cases q' with
    | zero =>
      have hp : p = m := by have := h.down; omega
      subst hp
      cases p with
      | zero =>
        have hval0 : fibAltSnd sX hTop t 0
            ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) =
            (pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1 := by
          rw [fibAltSnd_d sX hTop t 0 xy]
          have hd0 : (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
              (sub_add_cancel (Int.ofNat 0) 1) xy.2 = 0 := rfl
          rw [hd0, sub_zero]
        change (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD 0 (fibAltToAlgFun sX hTop t 0 xy) 0 1 ⟨rfl⟩ =
          (-1 : ℤ) ^ (0 + 0) • cechAltToOrd sX hTop t 0 0
            (fibAltSnd sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) 0 0 ⟨rfl⟩)
        rw [hval0, KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) 0 0]
        change algCechDeRhamDV (K := K) t 0 0 (cechSingleToOrd sX hTop t 0 (xy.1 0 0 ⟨rfl⟩)) =
          (-1 : ℤ) ^ 0 • cechAltToOrd sX hTop t 0 0
            (((pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1) 0 0 ⟨rfl⟩)
        rw [pow_zero, one_zsmul]
        exact (cechAltToOrd_pullback_zero sX hTop t 0 xy.1).symm
      | succ m' => exact fibAltToAlgFun_comm_q1_succ sX hTop t m' xy
    | succ r =>
      cases m with
      | zero => have := h.down; omega
      | succ m' => exact fibAltToAlgFun_comm_qsucc sX hTop t m' p r h xy

/-- Degreewise-bijective chain map `Fib(pullbackAltSingle) → Tot(algCechDeRhamBicomplex K (Sec sX ⊤) t)`
with exact sign twist `(-1)^(p + q')`. -/
private def fibAltToAlg :
    KChainMap
      (KComplex.fib (pullbackAltSingle sX hTop t))
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).tot where
  f n := match n with
    | Int.ofNat m => fibAltToAlgFun sX hTop t m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun xy => fibAltToAlgFun_comm sX hTop t m xy
    | Int.negSucc 0 => LinearMap.ext fun xy => by
        funext p q h
        change (0 : (algCechDeRhamBicomplex K (Sec sX ⊤) t).obj p q) =
          fibAltToAlgFun sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy) p q h
        have hpq : p + q = 0 := h.down
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp; subst hq
        have hd1 : (KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy = 0 := by
          refine Prod.ext rfl ?_
          have hsubU : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenCover sX hTop t)).obj (-1 + 1 - 1)) := by
            have hneg : (-1 : ℤ) + 1 - 1 = Int.negSucc 0 := rfl
            rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsubU _ _
        rw [hd1, map_zero]; rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma neg_one_pow_zsmul_inj {M : Type*} [AddCommGroup M] (k : ℕ) {a b : M}
    (h : (-1 : ℤ) ^ k • a = (-1 : ℤ) ^ k • b) : a = b := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul] at h; exact h
  · rw [h1, neg_one_zsmul, neg_one_zsmul] at h; exact neg_injective h

private lemma neg_one_pow_zsmul_invol {M : Type*} [AddCommGroup M] (k : ℕ) (a : M) :
    (-1 : ℤ) ^ k • ((-1 : ℤ) ^ k • a) = a := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul]
  · rw [h1, neg_one_zsmul, neg_one_zsmul, neg_neg]

private lemma fibAltToAlg_bijective (n : ℤ) :
    Function.Bijective ((fibAltToAlg sX hTop t).f n) := by
  cases n with
  | negSucc k =>
    have hsub1 : Subsingleton ((cechAltComplex sX (singleOpenCover hTop)).obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    have hsub2 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t)).obj (Int.negSucc k - 1)) := by
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
    have hsub3 : Subsingleton ((algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun _ _ _ => Prod.ext (@Subsingleton.elim _ hsub1 _ _) (@Subsingleton.elim _ hsub2 _ _),
            fun _ => ⟨(PUnit.unit, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega) PUnit.unit),
              @Subsingleton.elim _ hsub3 _ _⟩⟩
  | ofNat m =>
    constructor
    · intro xy₁ xy₂ hEq
      refine Prod.ext ?_ ?_
      · funext p q h
        cases q with
        | zero =>
          have hp : p = m := by have := h.down; omega
          subst hp
          have hpt := congrFun (congrFun (congrFun hEq p) 0) ⟨add_zero p⟩
          exact (cechSingleToOrd sX hTop t p).injective hpt
        | succ q' =>
          exact @Subsingleton.elim _
            (cechAltSubmodule_subsingleton_of_ge sX (singleOpenCover hTop).open_ p (q' + 1)
              (Nat.succ_le_succ (Nat.zero_le q'))) _ _
      · cases m with
        | zero =>
          have hsub0 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenCover sX hTop t)).obj (Int.ofNat 0 - 1)) := by
            have hneg : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsub0 _ _
        | succ m' =>
          apply ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
            (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m')).injective
          change fibAltSnd sX hTop t m' xy₁ = fibAltSnd sX hTop t m' xy₂
          funext p q' h
          have hpt := congrFun (congrFun (congrFun hEq p) (q' + 1)) ⟨by have := h.down; omega⟩
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₁ p q' h) =
            (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₂ p q' h) at hpt
          exact (cechAltToOrd sX hTop t p q').injective (neg_one_pow_zsmul_inj (p + q') hpt)
    · intro z
      let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := fun p q h =>
        match q, h with
        | 0, h =>
          have hp : p = m := by have := h.down; omega
          hp ▸ (cechSingleToOrd sX hTop t m).symm (z m 0 ⟨add_zero m⟩)
        | _ + 1, _ => 0
      cases m with
      | zero =>
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (show Int.negSucc 0 = Int.ofNat 0 - 1 from rfl) PUnit.unit), ?_⟩
        funext p q h
        have hpq : p + q = 0 := h.down
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp; subst hq
        exact (cechSingleToOrd sX hTop t 0).apply_symm_apply (z 0 0 ⟨rfl⟩)
      | succ m' =>
        let y : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj m' := fun p q' h =>
          (-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) ⟨by have := h.down; omega⟩)
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y), ?_⟩
        funext p q h
        cases q with
        | zero =>
          have hp : p = m' + 1 := by have := h.down; omega
          subst hp
          exact (cechSingleToOrd sX hTop t (m' + 1)).apply_symm_apply (z (m' + 1) 0 ⟨add_zero (m' + 1)⟩)
        | succ q' =>
          have hy_eq : fibAltSnd sX hTop t m'
              (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) = y := by
            have hcomp : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : C.obj i),
                C.objEq h2 (C.objEq h1 v) = v := by intro C i j h1 h2 v; subst h1; rfl
            exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
              (Int.ofNat m') (Int.ofNat (m' + 1) - 1) (objEq_sub_nat m').symm (objEq_sub_nat m') y
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              (fibAltSnd sX hTop t m' (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) p q' ⟨by have := h.down; omega⟩) =
            z p (q' + 1) h
          rw [hy_eq]
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              ((-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) h)) = z p (q' + 1) h
          rw [map_zsmul, neg_one_pow_zsmul_invol]
          exact (cechAltToOrd sX hTop t p q').apply_symm_apply (z p (q' + 1) h)

include hTop in
/-- **Affine Local Algebraic de Rham Purity:**
On an affine separated `K`-scheme `X` (over a char-0 field `K`) with permutably regular
`t : Fin c → Sec sX ⊤`, a free `Ω¹_{Sec(⊤)/K}`-basis extending `dt₀, …, dt_{c-1}`, and
`U = ⨆ i, X.basicOpen (t i)`, supported cohomology vanishes in all degrees `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_affine [X.IsSeparated]
    (hreg : IsPermRegular (Sec sX ⊤) t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    {U : X.Opens} (hUeq : U = basicOpenSup sX t)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) := by
  subst hUeq
  let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
  have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
      (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
  let eCov := H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hU
    (singleOpenCover hTop) (basicOpenCover sX hTop t) ρ hρ n
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((supportComplex (j := (basicOpenSup sX t).ι) (sX := sX) rfl
        (singleOpenCover hTop) (basicOpenCover sX hTop t) ρ hρ).H (Int.negSucc k)) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; apply Subtype.ext
      have hsub1 : Subsingleton ((cechDeRhamComplex sX (singleOpenCover hTop)).obj (Int.negSucc k)) :=
        inferInstanceAs (Subsingleton PUnit)
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      have hsub2 : Subsingleton ((cechDeRhamComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).obj (Int.negSucc k - 1)) := by
        rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
      exact Prod.ext (@Subsingleton.elim _ hsub1 _ _) (@Subsingleton.elim _ hsub2 _ _)
    exact @Equiv.subsingleton _ _ eCov.symm.toEquiv hsub
  | ofNat m =>
    have hm : m < 2 * c := by
      change (m : ℤ) < 2 * (c : ℤ) at hn
      omega
    have hq1 : (KComplex.fibMap (cechAltIncl sX (singleOpenCover hTop))
        (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
        (pullbackAltSingle_sq sX hTop t)).IsQuasiIso :=
      KComplex.fibMap_isQuasiIso _ _ _
        (cechAltIncl_isQuasiIso sX (singleOpenCover hTop))
        (cechAltIncl_isQuasiIso ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    have hq2 : (fibAltToAlg sX hTop t).IsQuasiIso :=
      KChainMap.isQuasiIso_of_bijective _ (fibAltToAlg_bijective sX hTop t)
    have hsubAlg : Subsingleton ((algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.H (Int.ofNat m)) :=
      algCechDeRhamBicomplex_tot_H_subsingleton hreg b hb m hm
    let eAll := ((hq2.equiv (Int.ofNat m)).symm.trans (hq1.equiv (Int.ofNat m))).trans eCov
    exact @Equiv.subsingleton _ _ eAll.symm.toEquiv hsubAlg

end AffinePurityMain

/-! ## Part 3: Arbitrary Affine Sub-Opens & Finite-Chart Global Purity -/

section OpenAndCoverPurity

variable {K : Type u} [Field K] [CharZero K]

/-- Transport `H_dR_support_vanish_of_permRegular_affine` to a principal basic open `X.basicOpen g`
inside an affine open `V` via `IsPermRegular.localization_away` and `Algebra.FormallyEtale.of_isLocalization`. -/
private theorem H_dR_support_vanish_of_permRegular_basicOpen {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
    {c : ℕ} (t : Fin c → Sec sX V) (hreg : IsPermRegular (Sec sX V) t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i))
    (hWV : W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)))
    (g : Sec sX V)
    (hD : Nonempty (FinAffineCover (X.basicOpen (secToΓ sX V g)).toScheme))
    (hWD : Nonempty (FinAffineCover (W ⊓ X.basicOpen (secToΓ sX V g)).toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support
      (j := X.homOfLE (inf_le_right : W ⊓ X.basicOpen (secToΓ sX V g) ≤ X.basicOpen (secToΓ sX V g)))
      (sX := (X.basicOpen (secToΓ sX V g)).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hD hWD n) := by
  let D : X.Opens := X.basicOpen (secToΓ sX V g)
  have hDV : D ≤ V := X.basicOpen_le (secToΓ sX V g)
  have hDaff : IsAffineOpen D := hV.basicOpen (secToΓ sX V g)
  have hDtop : D.ι ⁻¹ᵁ D = (⊤ : D.toScheme.Opens) := by
    apply Opens.ext; ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  let eSecD : Sec sX D ≃ₐ[K] Sec (D.ι ≫ sX) ⊤ :=
    (openImmersionSecEquivLocal sX D D (le_refl D)).trans (secEqEquiv (D.ι ≫ sX) hDtop)
  let φ : Sec sX V →ₐ[K] Sec (D.ι ≫ sX) ⊤ := eSecD.toAlgHom.comp (secRes sX hDV)
  let algVD : Algebra (Sec sX V) (Sec (D.ι ≫ sX) ⊤) := φ.toRingHom.toAlgebra
  let _ := algVD
  have _ : IsScalarTower K (Sec sX V) (Sec (D.ι ≫ sX) ⊤) :=
    IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  have _ : IsLocalization.Away g (Sec (D.ι ≫ sX) ⊤) := by
    let alg0 : Algebra (Sec sX V) (Sec sX D) :=
      (X.presheaf.map (homOfLE hDV).op).hom.toAlgebra
    let _ := alg0
    have hL0 : IsLocalization.Away g (Sec sX D) :=
      hV.isLocalization_basicOpen (secToΓ sX V g)
    let eA : Sec sX D ≃ₐ[Sec sX V] Sec (D.ι ≫ sX) ⊤ :=
      { toRingEquiv := eSecD.toRingEquiv
        commutes' := fun _ => rfl }
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g) eA
  let tD : Fin c → Sec (D.ι ≫ sX) ⊤ := fun i => φ (t i)
  have hregD : IsPermRegular (Sec (D.ι ≫ sX) ⊤) tD := hreg.localization_away g (Sec (D.ι ≫ sX) ⊤)
  have _ : Algebra.FormallyEtale (Sec sX V) (Sec (D.ι ≫ sX) ⊤) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Sec (D.ι ≫ sX) ⊤) (Submonoid.powers g)
  let bD : Module.Basis (Fin c ⊕ ι) (Sec (D.ι ≫ sX) ⊤) (KaehlerDifferential K (Sec (D.ι ≫ sX) ⊤)) :=
    (b.baseChange (Sec (D.ι ≫ sX) ⊤)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Sec sX V) (Sec (D.ι ≫ sX) ⊤))
  have hbD : ∀ i : Fin c, bD (Sum.inl i) = KaehlerDifferential.D K (Sec (D.ι ≫ sX) ⊤) (tD i) := by
    intro i
    simp only [bD, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb i]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K
      (Sec sX V) (Sec (D.ι ≫ sX) ⊤) (t i)
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm
  let U_D : D.toScheme.Opens := D.ι ⁻¹ᵁ (W ⊓ D)
  have hUD_eq : U_D = basicOpenSup (D.ι ≫ sX) tD := by
    apply Opens.ext; ext x
    change x ∈ U_D ↔ x ∈ ⨆ i : Fin c, D.toScheme.basicOpen (secToΓ (D.ι ≫ sX) ⊤ (tD i))
    rw [Opens.mem_iSup]
    have hWD_eq : W ⊓ D = ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX hDV (t i))) := by
      have h1 : W ⊓ D = (W ⊓ V) ⊓ D := by
        apply Opens.ext; ext z; change (z ∈ W ∧ z ∈ D) ↔ ((z ∈ W ∧ z ∈ V) ∧ z ∈ D)
        exact ⟨fun ⟨hw, hd⟩ => ⟨⟨hw, hDV hd⟩, hd⟩, fun ⟨⟨hw, _⟩, hd⟩ => ⟨hw, hd⟩⟩
      rw [h1, hWV]
      apply Opens.ext; ext z
      change (z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)) ∧ z ∈ D) ↔
        z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX hDV (t i)))
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨⟨i, hi⟩, hd⟩
        refine ⟨i, ?_⟩
        change z ∈ X.basicOpen (X.presheaf.map (homOfLE hDV).op (secToΓ sX V (t i)))
        rw [Scheme.basicOpen_res]
        exact ⟨hd, hi⟩
      · rintro ⟨i, hi⟩
        change z ∈ X.basicOpen (X.presheaf.map (homOfLE hDV).op (secToΓ sX V (t i))) at hi
        rw [Scheme.basicOpen_res] at hi
        exact ⟨⟨i, hi.2⟩, hi.1⟩
    have hmem_basic : ∀ i : Fin c,
        x ∈ D.toScheme.basicOpen (secToΓ (D.ι ≫ sX) ⊤ (tD i)) ↔
          x.1 ∈ X.basicOpen (secToΓ sX D (secRes sX hDV (t i))) := by
      intro i
      have htD_app : secToΓ (D.ι ≫ sX) ⊤ (tD i) =
          D.ι.appLE D ⊤ (le_of_eq hDtop.symm) (secToΓ sX D (secRes sX hDV (t i))) := by
        change secEqEquiv (D.ι ≫ sX) hDtop
            (secPullback (f := D.ι) (sY := sX) rfl (le_refl (D.ι ⁻¹ᵁ D)) (secRes sX hDV (t i))) = _
        have haux : ∀ (O : D.toScheme.Opens) (hO : D.ι ⁻¹ᵁ D = O) (hle : O ≤ D.ι ⁻¹ᵁ D),
            secEqEquiv (D.ι ≫ sX) hO
              (secPullback (f := D.ι) (sY := sX) rfl (le_refl (D.ι ⁻¹ᵁ D)) (secRes sX hDV (t i))) =
            (D.ι.appLE D O hle).hom (secToΓ sX D (secRes sX hDV (t i))) := by
          intro O hO hle; subst hO; rfl
        exact haux ⊤ hDtop (le_of_eq hDtop.symm)
      rw [htD_app, Scheme.Hom.appLE]
      change x ∈ D.toScheme.basicOpen
          (D.toScheme.presheaf.map (homOfLE (le_of_eq hDtop.symm)).op
            (D.ι.app D (secToΓ sX D (secRes sX hDV (t i))))) ↔ _
      rw [Scheme.basicOpen_res, top_inf_eq]
      have hpre := congrArg (fun O : D.toScheme.Opens => x ∈ O)
        (Scheme.preimage_basicOpen D.ι (secToΓ sX D (secRes sX hDV (t i))))
      exact (iff_of_eq hpre).symm
    simp_rw [hmem_basic]
    have hpt : x ∈ U_D ↔ x.1 ∈ W ⊓ D := Iff.rfl
    rw [hpt, hWD_eq]
    simp only [Opens.mem_iSup]
  have hTopD : IsAffineOpen (⊤ : D.toScheme.Opens) := by
    rw [← D.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_top_eq_opensRange,
        Scheme.Opens.opensRange_ι]
    exact hDaff
  let eU := preimageOpensIsoLocal (inf_le_right : W ⊓ D ≤ D)
  have hUD_cov : Nonempty (FinAffineCover U_D.toScheme) := ⟨pullbackIsoCover (Classical.choice hWD) eU⟩
  have hvanD := H_dR_support_vanish_of_permRegular_affine (D.ι ≫ sX) hTopD tD hregD bD hbD hUD_eq hD hUD_cov n hn
  let iso := H_dR_support_iso
    (sX₁ := D.ι ≫ sX) (sX₂ := D.ι ≫ sX)
    (sU₁ := U_D.ι ≫ D.ι ≫ sX) (sU₂ := (W ⊓ D).ι ≫ sX)
    (j₁ := U_D.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ D ≤ D))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl D.toScheme) eU (Category.id_comp _)
    (by rw [← Category.assoc, preimageOpensIsoLocal_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoLocal_hom_homOfLE _)
    hD hD hUD_cov hWD n
  exact @Equiv.subsingleton _ _ iso.toEquiv hvanD

/-- **Arbitrary Affine Sub-Open Purity:**
If `V : X.Opens` is an affine open carrying a permutably regular sequence `t : Fin c → Sec sX V`
with `W ⊓ V = ⨆ i, X.basicOpen (t i)` and a free `Ω¹_{Sec(V)/K}`-basis extending `dt_i`,
then EVERY affine open `O ≤ V` satisfies `H^n_{O \ (W ⊓ O)}(O) = 0` for all `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_open {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (hV : IsAffineOpen V)
    {c : ℕ} (t : Fin c → Sec sX V) (hreg : IsPermRegular (Sec sX V) t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX V) (KaehlerDifferential K (Sec sX V)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX V) (t i))
    (hWV : W ⊓ V = ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)))
    {O : X.Opens} (hOaff : IsAffineOpen O) (hOV : O ≤ V)
    (hO : Nonempty (FinAffineCover O.toScheme))
    (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n) := by
  classical
  have hpt : ∀ x : O, ∃ f : Γ(X, V), X.basicOpen f ≤ O ∧ (x : X) ∈ X.basicOpen f :=
    fun x => hV.exists_basicOpen_le x (hOV x.2)
  choose fpt hfpt_le hfpt_mem using hpt
  have hcov_set : (O : Set X) ⊆ ⋃ x : O, (X.basicOpen (fpt x) : Set X) :=
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hfpt_mem ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hOaff.isCompact.elim_finite_subcover
    (fun x : O => (X.basicOpen (fpt x) : Set X))
    (fun x => (X.basicOpen (fpt x)).isOpen) hcov_set
  let m := F.card
  let eF : Fin m ≃ F := (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin F).symm
  let r : Fin m → Sec sX V := fun j => (secToΓ sX V).symm (fpt (eF j).1)
  have hr_le : ∀ j : Fin m, X.basicOpen (secToΓ sX V (r j)) ≤ O := fun j => by
    simp only [r, RingEquiv.apply_symm_apply]; exact hfpt_le (eF j).1
  have hr_cov : ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) = O := by
    apply Opens.ext; ext z
    change z ∈ ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) ↔ z ∈ O
    rw [Opens.mem_iSup]
    constructor
    · rintro ⟨j, hj⟩; exact hr_le j hj
    · intro hz
      obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF hz)
      refine ⟨eF.symm ⟨x, hxF⟩, ?_⟩
      dsimp only [r]
      rw [RingEquiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hzx
  let WO : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ O)
  let B : Fin m → O.toScheme.Opens := fun j => O.ι ⁻¹ᵁ X.basicOpen (secToΓ sX V (r j))
  have hBcov : WO ⊔ ⨆ j : Fin m, B j = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => Or.inr ?_⟩
    have hx : x.1 ∈ ⨆ j : Fin m, X.basicOpen (secToΓ sX V (r j)) := by rw [hr_cov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨j, hj⟩ := hx
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  have hBaff : ∀ j : Fin m, IsAffineOpen (B j) := fun j => by
    rw [← O.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hr_le j)]
    exact hV.basicOpen (secToΓ sX V (r j))
  let eWO := preimageOpensIsoLocal (inf_le_right : W ⊓ O ≤ O)
  have hWO_cov : Nonempty (FinAffineCover WO.toScheme) := ⟨pullbackIsoCover (Classical.choice hWO) eWO⟩
  have hvanO : Subsingleton (H_dR_support (j := WO.ι) (sX := O.ι ≫ sX) rfl hO hWO_cov n) := by
    refine H_dR_support_vanish_of_cover (O.ι ≫ sX) B hBcov hO hWO_cov
      (fun j => ⟨FinAffineCover.ofIsAffineOpen (hBaff j)⟩) (2 * (c : ℤ)) ?_ n hn
    intro s hs Os hOs hWOs d hd
    let g : Sec sX V := prodSub r s
    let D : X.Opens := X.basicOpen (secToΓ sX V g)
    have hD_eq : D = s.inf (fun j => X.basicOpen (secToΓ sX V (r j))) :=
      basicOpen_prodSub sX r s hs
    have hD_le : D ≤ O := by
      obtain ⟨j₀, hj₀⟩ := hs
      rw [hD_eq]
      exact (Finset.inf_le hj₀).trans (hr_le j₀)
    have hOs_eq : Os = O.ι ⁻¹ᵁ D := by
      apply Opens.ext; ext x
      dsimp only [Os]
      rw [hD_eq]
      change x ∈ s.inf B ↔ x.1 ∈ s.inf (fun j => X.basicOpen (secToΓ sX V (r j)))
      rw [mem_finset_inf_opens, mem_finset_inf_opens]; rfl
    have hDaff : IsAffineOpen D := hV.basicOpen (secToΓ sX V g)
    have hD_cov : Nonempty (FinAffineCover D.toScheme) := ⟨FinAffineCover.ofIsAffineOpen hDaff⟩
    have hWD_cov : Nonempty (FinAffineCover (W ⊓ D).toScheme) := by
      have hWD_eq : W ⊓ D = ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i))) := by
        have h1 : W ⊓ D = (W ⊓ V) ⊓ D := by
          apply Opens.ext; ext z; change (z ∈ W ∧ z ∈ D) ↔ ((z ∈ W ∧ z ∈ V) ∧ z ∈ D)
          exact ⟨fun ⟨hw, hd'⟩ => ⟨⟨hw, X.basicOpen_le _ hd'⟩, hd'⟩, fun ⟨⟨hw, _⟩, hd'⟩ => ⟨hw, hd'⟩⟩
        rw [h1, hWV]
        apply Opens.ext; ext z
        change (z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX V (t i)) ∧ z ∈ D) ↔
          z ∈ ⨆ i : Fin c, X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i)))
        simp only [Opens.mem_iSup]
        constructor
        · rintro ⟨⟨i, hi⟩, hd'⟩
          refine ⟨i, ?_⟩
          change z ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (secToΓ sX V (t i)))
          rw [Scheme.basicOpen_res]; exact ⟨hd', hi⟩
        · rintro ⟨i, hi⟩
          change z ∈ X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (secToΓ sX V (t i))) at hi
          rw [Scheme.basicOpen_res] at hi; exact ⟨⟨i, hi.2⟩, hi.1⟩
      exact ⟨FinAffineCover.ofOpensFamily
        (fun i : Fin c => X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t i))))
        (fun i => by
          rw [hWD_eq]
          exact le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX D (secRes sX (X.basicOpen_le _) (t j)))) i)
        (fun i => hDaff.basicOpen _) hWD_eq.symm⟩
    have hvanD := H_dR_support_vanish_of_permRegular_basicOpen sX hV t hreg b hb hWV g hD_cov hWD_cov d hd
    have hWOs_eq : WO ⊓ Os = O.ι ⁻¹ᵁ (W ⊓ D) := by
      rw [hOs_eq]; apply Opens.ext; ext z
      change (z.1 ∈ W ∧ z.1 ∈ O) ∧ z.1 ∈ D ↔ z.1 ∈ W ∧ z.1 ∈ D
      exact ⟨fun ⟨⟨hw, _⟩, hd'⟩ => ⟨hw, hd'⟩, fun ⟨hw, hd'⟩ => ⟨⟨hw, hD_le hd'⟩, hd'⟩⟩
    let eOs : Os.toScheme ≅ D.toScheme :=
      IsOpenImmersion.isoOfRangeEq (Os.ι ≫ O.ι) D.ι (by
        have hr : (Os.ι ≫ O.ι).opensRange = D.ι.opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hOs_eq,
              Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
              Scheme.Opens.opensRange_ι, inf_eq_right.mpr hD_le]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    let eWOs : (WO ⊓ Os).toScheme ≅ (W ⊓ D).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((WO ⊓ Os).ι ≫ O.ι) (W ⊓ D).ι (by
        have hr : ((WO ⊓ Os).ι ≫ O.ι).opensRange = (W ⊓ D).ι.opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, hWOs_eq,
              Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
              Scheme.Opens.opensRange_ι, inf_eq_right.mpr (inf_le_right.trans hD_le)]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    let iso := H_dR_support_iso
      (sX₁ := Os.ι ≫ O.ι ≫ sX) (sX₂ := D.ι ≫ sX)
      (sU₁ := (WO ⊓ Os).ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ D).ι ≫ sX)
      (j₁ := O.toScheme.homOfLE (inf_le_right : WO ⊓ Os ≤ Os))
      (j₂ := X.homOfLE (inf_le_right : W ⊓ D ≤ D))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eOs eWOs
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
      (by rw [← cancel_mono D.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
          ← Category.assoc, Scheme.homOfLE_ι])
      hOs hD_cov hWOs hWD_cov d
    exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanD
  let isoO := H_dR_support_iso
    (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
    (sU₁ := WO.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
    (j₁ := WO.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl O.toScheme) eWO (Category.id_comp _)
    (by rw [← Category.assoc, preimageOpensIsoLocal_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoLocal_hom_homOfLE _)
    hO hO hWO_cov hWO n
  exact @Equiv.subsingleton _ _ isoO.toEquiv hvanO

/-- **Global Finite-Chart Local Complete-Intersection Purity:**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X` (over a char-0 field `K`) with each
`V i` affine, and on each `V i` the open `W ⊓ V i` is cut out by a permutably regular length-`c`
sequence whose differentials extend to a free `Ω¹`-basis of `V i`, then `H^n_{X \ W}(X) = 0`
for all `n < 2 * c`! -/
theorem H_dR_support_vanish_of_permRegular_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m c : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hchart : ∀ i : Fin m, ∃ (t : Fin c → Sec sX (V i)),
      IsPermRegular (Sec sX (V i)) t ∧
      (W ⊓ V i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V i) (t j))) ∧
      ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V i)) (KaehlerDifferential K (Sec sX (V i)))),
        ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K (Sec sX (V i)) (t j))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  refine H_dR_support_vanish_of_affine_cover sX V hVaff hcov hX hW (2 * (c : ℤ)) ?_ n hn
  intro O hOaff ⟨i, hOV⟩ hO hWO d hd
  obtain ⟨t, hreg, hWV, r, b, hb⟩ := hchart i
  let _ : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  exact H_dR_support_vanish_of_permRegular_open sX (hVaff i) t hreg b hb hWV hOaff hOV hO hWO d hd

end OpenAndCoverPurity

end HodgeComputer.CechDeRham
