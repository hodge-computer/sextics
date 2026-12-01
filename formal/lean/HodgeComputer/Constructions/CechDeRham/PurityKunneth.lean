import HodgeComputer.Constructions.CechDeRham.KunnethInduction

/-!
# PurityKunneth: Supported de Rham Cohomology Vanishing on Products & Below Degree 2

Over a base field `K`, this module establishes:
1. `prodComplementOpen π₁ π₂ U V := π₁ ⁻¹ᵁ U ⊔ π₂ ⁻¹ᵁ V` (the open in `P ≈ X ×_K Y` whose
   complement is `(X \ U) × (Y \ V)`).
2. `prodComplementOpen_nonempty_cover`: existence of a finite affine cover of `prodComplementOpen`.
3. `H_dR_support_vanish_prod`: over a field `K`, for separated `X, Y, P` with `D : KProdData`,
   if `H^p_{X \ U}(X) = 0` for `p < a` and `H^q_{Y \ V}(Y) = 0` for `q < b`, then
   `H^n_{(X \ U) × (Y \ V)}(P) = 0` for all `n < a + b`.
4. `H_dR_support_vanish_below_two`: if `U.ι^*` is bijective on `H^0` and injective on `H^1`,
   then `H^p_{X \ U}(X) = 0` for all `p < 2`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Pure Homological Algebra for Product Support Vanishing -/

section HomologicalHelpers

variable {K : Type u} [CommRing K]

/-- If `C.obj n` is subsingleton, then `C.H n` is subsingleton. -/
private lemma H_subsingleton_of_obj_subsingleton (C : KComplex.{u, v} K) (n : ℤ)
    [Subsingleton (C.obj n)] : Subsingleton (C.H n) := by
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  congr 1
  exact Subtype.ext (Subsingleton.elim x.1 y.1)

/-- Transporting `Subsingleton` cohomology forward across a quasi-isomorphism. -/
private lemma H_subsingleton_of_qis {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hA : Subsingleton (A.H n)) : Subsingleton (B.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).symm.toEquiv hA

/-- Transporting `Subsingleton` cohomology backward across a quasi-isomorphism. -/
private lemma H_subsingleton_of_qis_symm {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hB : Subsingleton (B.H n)) : Subsingleton (A.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).toEquiv hB

/-- If `H^n(Fib (fibCompMap f g)) = 0`, then `H^n(Fib f) = 0` (octahedral vanishing). -/
private lemma fib_vanish_of_fibCompMap_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h : Subsingleton ((KComplex.fib (KComplex.fibCompMap f g)).H n)) :
    Subsingleton ((KComplex.fib f).H n) := by
  let Φ := KComplex.fibCompMap f g
  refine ⟨fun x₁ x₂ => ?_⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have hΦz : Φ.mapH n ((KComplex.fibCompIncl f g).mapH n x) = 0 :=
    (KComplex.fibComp_exact_at_mid f g n _).mpr ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := (KComplex.fib_exact_at_A Φ n _).mp hΦz
  have hw0 : w = 0 := Subsingleton.elim _ _
  have hincl0 : (KComplex.fibCompIncl f g).mapH n x = 0 := by rw [← hw, hw0, map_zero]
  have haux : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (KComplex.fib f).H m),
      (KComplex.fibCompIncl f g).mapH m u = 0 →
      Subsingleton ((KComplex.fib Φ).H m) → u = 0 := by
    intro m hm u hu hsub
    subst hm
    obtain ⟨y, hy⟩ := (KComplex.fibComp_exact_at_left f g (n - 1) u).mp hu
    have hconn0 : KComplex.fibConnecting Φ ((n - 1) + 1)
        ((KComplex.fib g).H_equiv (add_sub_cancel_right (n - 1) 1).symm y) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨z', hz'⟩ := (KComplex.fib_exact_at_B Φ ((n - 1) + 1) _).mp hconn0
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib (g.comp f)).H i),
        Φ.mapH j ((KComplex.fib (g.comp f)).H_equiv hij v) =
          (KComplex.fib g).H_equiv hij (Φ.mapH i v) := by
      intro i j hij v; subst hij; rfl
    have hH_inv : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib g).H i),
        (KComplex.fib g).H_equiv hij.symm ((KComplex.fib g).H_equiv hij v) = v := by
      intro i j hij v; subst hij; rfl
    have hy_im : Φ.mapH (n - 1)
        ((KComplex.fib (g.comp f)).H_equiv (add_sub_cancel_right (n - 1) 1) z') = y := by
      rw [hcomm ((n - 1) + 1 - 1) (n - 1) (add_sub_cancel_right (n - 1) 1) z', hz']
      exact hH_inv (n - 1) ((n - 1) + 1 - 1) (add_sub_cancel_right (n - 1) 1).symm y
    rw [← hy]
    exact (KComplex.fibComp_exact_at_right f g (n - 1) y).mpr ⟨_, hy_im⟩
  exact haux n (sub_add_cancel n 1) x hincl0 h

/-- Naturality of `tensorFibMap` in the right tensor factor `C₁ → C₂`. -/
private lemma tensorFibMap_natural_right {A B C₁ C₂ : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap C₁ C₂) (hB : B.IsNatSupported)
    (hsq : (tensorChainMap f (KChainMap.id C₂)).comp (tensorChainMap (KChainMap.id A) g) =
      (tensorChainMap (KChainMap.id B) g).comp (tensorChainMap f (KChainMap.id C₁))) :
    (KComplex.fibMap (tensorChainMap (KChainMap.id A) g)
        (tensorChainMap (KChainMap.id B) g) hsq).comp (tensorFibMap (C := C₁) f hB) =
      (tensorFibMap (C := C₂) f hB).comp
        (tensorChainMap (KChainMap.id (KComplex.fib f)) g) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc k =>
    have hsub : Subsingleton
        ((KComplex.fib (tensorChainMap f (KChainMap.id C₂))).obj (Int.negSucc k)) :=
      KComplex.fib_isNatSupported _ (tensorComplex_isNatSupported A C₂)
        (tensorComplex_isNatSupported B C₂) k
    exact LinearMap.ext fun _ => @Subsingleton.elim _ hsub _ _
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex (KComplex.fib f) C₁).totObj m) =>
      Prod.ext ?_ ?_
    · funext p q h
      have hmap : TensorProduct.map
            (LinearMap.id : A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p)) (g.f (Int.ofNat q)) ∘ₗ
          TensorProduct.map (LinearMap.fst K (A.obj (Int.ofNat p)) (B.obj (Int.ofNat p - 1)))
            LinearMap.id =
        TensorProduct.map (LinearMap.fst K (A.obj (Int.ofNat p)) (B.obj (Int.ofNat p - 1)))
            LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) :=
        TensorProduct.ext' fun _ _ => rfl
      exact LinearMap.congr_fun hmap (x p q h)
    · cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C₂).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        have e : Int.ofNat m' = Int.ofNat (m' + 1) - 1 := by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega
        let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K]
            B.obj (Int.ofNat p') :=
          fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
            change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
        let gx₁ : (tensorBicomplex B C₁).totObj m' := fun p' q h =>
          TensorProduct.map (projB p') LinearMap.id (x (p' + 1) q ⟨by have := h.down; omega⟩)
        let y : (tensorBicomplex (KComplex.fib f) C₂).totObj (m' + 1) := fun p q h =>
          TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) (x p q h)
        let gx₂ : (tensorBicomplex B C₂).totObj m' := fun p' q h =>
          TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change (tensorChainMap (KChainMap.id B) g).f (Int.ofNat (m' + 1) - 1)
            ((tensorComplex B C₁).objEq e gx₁) = (tensorComplex B C₂).objEq e gx₂
        refine (KChainMap.f_objEq (tensorChainMap (KChainMap.id B) g) e gx₁).trans
          (congrArg ((tensorComplex B C₂).objEq e) ?_)
        funext p' q h
        have hmap2 : TensorProduct.map
              (LinearMap.id : B.obj (Int.ofNat p') →ₗ[K] B.obj (Int.ofNat p'))
              (g.f (Int.ofNat q)) ∘ₗ
            TensorProduct.map (projB p') LinearMap.id =
          TensorProduct.map (projB p') LinearMap.id ∘ₗ
            TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) :=
          TensorProduct.ext' fun _ _ => rfl
        exact LinearMap.congr_fun hmap2 (x (p' + 1) q ⟨by have := h.down; omega⟩)

private lemma tensorProduct_subsingleton_left {M N : Type v} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hM : Subsingleton M) : Subsingleton (M ⊗[K] N) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : M ⊗[K] N, z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      have hm : m = 0 := @Subsingleton.elim _ hM m 0
      rw [hm, TensorProduct.zero_tmul]
    | add z₁ z₂ h1 h2 => rw [h1, h2, add_zero]
  rw [hzero x, hzero y]

private lemma tensorProduct_subsingleton_right {M N : Type v} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hN : Subsingleton N) : Subsingleton (M ⊗[K] N) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : M ⊗[K] N, z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      have hn : n = 0 := @Subsingleton.elim _ hN n 0
      rw [hn, TensorProduct.tmul_zero]
    | add z₁ z₂ h1 h2 => rw [h1, h2, add_zero]
  rw [hzero x, hzero y]

end HomologicalHelpers

section FieldHomologicalHelpers

variable {K : Type u} [Field K]

/-- Over a field `K`, if `H^p(A) = 0` for `p < a` and `H^q(B) = 0` for `q < b`, then
`H^n(A ⊗_K B) = 0` for all `n < a + b`. -/
private lemma tensorComplex_H_subsingleton_of_vanish (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (a b : ℤ)
    (ha : ∀ p : ℤ, p < a → Subsingleton (A.H p))
    (hb : ∀ q : ℤ, q < b → Subsingleton (B.H q))
    (n : ℤ) (hn : n < a + b) : Subsingleton ((tensorComplex A B).H n) := by
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((tensorComplex A B).obj (Int.negSucc k)) :=
      tensorComplex_isNatSupported A B k
    exact @H_subsingleton_of_obj_subsingleton _ _ (tensorComplex A B) (Int.negSucc k) hsub
  | ofNat m =>
    have htot : Subsingleton ((tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj m) := by
      refine ⟨fun x y => ?_⟩
      funext p q hpq
      have hsub : Subsingleton (A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q)) := by
        have hlt : (p : ℤ) + (q : ℤ) < a + b := by
          have : p + q = m := hpq.down
          have hm : (m : ℤ) < a + b := hn
          omega
        by_cases hp : (p : ℤ) < a
        · exact tensorProduct_subsingleton_left (ha (Int.ofNat p) hp)
        · have hq : (q : ℤ) < b := by omega
          exact tensorProduct_subsingleton_right (hb (Int.ofNat q) hq)
      exact @Subsingleton.elim _ hsub _ _
    exact @Equiv.subsingleton _ _ (kunnethAlgEquiv A B hA hB m).symm.toEquiv htot

/-- Pure algebraic Künneth vanishing for the iterated fiber `Fib(Fib(rA ⊗ id) → Fib(rA ⊗ id))`. -/
private lemma fib_fibMap_tensor_vanish {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (rA : KChainMap A₁ A₂) (rB : KChainMap B₁ B₂)
    (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hB₁ : B₁.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (hsq : (tensorChainMap rA (KChainMap.id B₂)).comp (tensorChainMap (KChainMap.id A₁) rB) =
      (tensorChainMap (KChainMap.id A₂) rB).comp (tensorChainMap rA (KChainMap.id B₁)))
    (a b : ℤ)
    (ha : ∀ p : ℤ, p < a → Subsingleton ((KComplex.fib rA).H p))
    (hb : ∀ q : ℤ, q < b → Subsingleton ((KComplex.fib rB).H q))
    (n : ℤ) (hn : n < a + b) :
    Subsingleton ((KComplex.fib (KComplex.fibMap (tensorChainMap (KChainMap.id A₁) rB)
      (tensorChainMap (KChainMap.id A₂) rB) hsq)).H n) := by
  let FA := KComplex.fib rA
  let FB := KComplex.fib rB
  have hFA : FA.IsNatSupported := KComplex.fib_isNatSupported rA hA₁ hA₂
  have hFB : FB.IsNatSupported := KComplex.fib_isNatSupported rB hB₁ hB₂
  have h0 : Subsingleton ((tensorComplex FA FB).H n) :=
    tensorComplex_H_subsingleton_of_vanish FA FB hFA hFB a b ha hb n hn
  -- Step 1: `FA ⊗ FB ≃_qis FB ⊗ FA`
  have h1 : Subsingleton ((tensorComplex FB FA).H n) :=
    H_subsingleton_of_qis (tensorSwap FA FB) (tensorSwap_isQuasiIso FA FB) n h0
  -- Step 2: `FB ⊗ FA ≃_qis Fib(rB ⊗ id_FA)`
  have h2 : Subsingleton ((KComplex.fib (tensorChainMap rB (KChainMap.id FA))).H n) :=
    H_subsingleton_of_qis (tensorFibMap (C := FA) rB hB₂)
      (tensorFibMap_isQuasiIso (C := FA) rB hB₂) n h1
  -- Step 3: `Fib(rB ⊗ id_FA) ≃_qis Fib(id_FA ⊗ rB)` via `tensorSwap`
  have hsw : (tensorChainMap (KChainMap.id FA) rB).comp (tensorSwap B₁ FA) =
      (tensorSwap B₂ FA).comp (tensorChainMap rB (KChainMap.id FA)) :=
    (tensorSwap_natural rB (KChainMap.id FA)).symm
  have h3 : Subsingleton ((KComplex.fib (tensorChainMap (KChainMap.id FA) rB)).H n) :=
    H_subsingleton_of_qis
      (KComplex.fibMap (tensorSwap B₁ FA) (tensorSwap B₂ FA) hsw)
      (KComplex.fibMap_isQuasiIso _ _ hsw (tensorSwap_isQuasiIso B₁ FA)
        (tensorSwap_isQuasiIso B₂ FA)) n h2
  -- Step 4: `Fib(id_FA ⊗ rB) ≃_qis Fib(fibMap (id_A₁ ⊗ rB) (id_A₂ ⊗ rB))` via `tensorFibMap`
  have hnat := tensorFibMap_natural_right rA rB hA₂ hsq
  exact H_subsingleton_of_qis
    (KComplex.fibMap (tensorFibMap (C := B₁) rA hA₂) (tensorFibMap (C := B₂) rA hA₂) hnat)
    (KComplex.fibMap_isQuasiIso _ _ hnat
      (tensorFibMap_isQuasiIso (C := B₁) rA hA₂) (tensorFibMap_isQuasiIso (C := B₂) rA hA₂))
    n h3

end FieldHomologicalHelpers

/-! ## Part 2: Product Complement Open & Finite Affine Cover -/

section ProdComplement

variable {K : Type u} [CommRing K]

/-- The open subset `π₁ ⁻¹ᵁ U ⊔ π₂ ⁻¹ᵁ V ⊆ P` whose complement is `(X \ U) × (Y \ V)`. -/
def prodComplementOpen {X Y P : Scheme.{u}} (π₁ : P ⟶ X) (π₂ : P ⟶ Y)
    (U : X.Opens) (V : Y.Opens) : P.Opens :=
  π₁ ⁻¹ᵁ U ⊔ π₂ ⁻¹ᵁ V

/-- `prodComplementOpen D.π₁ D.π₂ U V` admits a finite affine cover whenever `X, Y, U, V` do. -/
lemma prodComplementOpen_nonempty_cover {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme)) :
    Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme) :=
  ⟨((D.restrictLeft U).cover (Classical.choice hU) (Classical.choice hY)).sumOpens
    ((D.restrictRight V).cover (Classical.choice hX) (Classical.choice hV))⟩

end ProdComplement

/-! ## Part 3: Cover Pullback & Excision Helpers for `W = W₁ ⊔ W₂` -/

section ExcisionHelpers

variable {K : Type u} [CommRing K]

/-- Pull back a finite affine cover along a scheme isomorphism `e : A ≅ B`. -/
private def coverPullbackIso {A B : Scheme.{u}} (e : A ≅ B) (CovB : FinAffineCover B) :
    FinAffineCover A where
  m := CovB.m
  open_ i := e.hom ⁻¹ᵁ CovB.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact CovB.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ CovB.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, CovB.open_ i := by rw [CovB.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-- Pullback along a scheme isomorphism `e : A ≅ B` on the pulled-back cover is a quasi-iso. -/
private lemma pullbackChainMap_isQuasiIso_of_iso {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    (e : A ≅ B) (he : e.hom ≫ sB = sA) (CovB : FinAffineCover B) :
    (pullbackChainMap he (coverPullbackIso e CovB) CovB id (fun _ => le_refl _)).IsQuasiIso := by
  let CovA := coverPullbackIso e CovB
  have he' : e.inv ≫ sA = sB := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hinv : ∀ i, CovB.open_ i ≤ e.inv ⁻¹ᵁ CovA.open_ i := fun i x hx => by
    change e.hom (e.inv x) ∈ CovB.open_ i
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    exact hx
  let φ := pullbackChainMap he CovA CovB id (fun _ => le_refl _)
  let ψ := pullbackChainMap he' CovB CovA id hinv
  have hψφ : ψ.comp φ = KChainMap.id (cechDeRhamComplex sB CovB) := by
    refine (pullbackChainMap_comp he' he CovB CovA CovB id hinv id (fun _ => le_refl _)).trans ?_
    exact (pullbackChainMap_congr e.inv_hom_id _ (Category.id_comp sB) CovB CovB rfl _
      (fun _ => le_refl _)).trans (refinementMap_id sB CovB)
  have hφψ : φ.comp ψ = KChainMap.id (cechDeRhamComplex sA CovA) := by
    refine (pullbackChainMap_comp he he' CovA CovB CovA id (fun _ => le_refl _) id hinv).trans ?_
    exact (pullbackChainMap_congr e.hom_inv_id _ (Category.id_comp sA) CovA CovA rfl _
      (fun _ => le_refl _)).trans (refinementMap_id sA CovA)
  intro n
  refine ⟨Function.LeftInverse.injective (g := ψ.mapH n) fun x => ?_,
    Function.RightInverse.surjective (g := ψ.mapH n) fun y => ?_⟩
  · have := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    rw [hψφ, KChainMap.mapH_id] at this
    exact this
  · have := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm y
    rw [hφψ, KChainMap.mapH_id] at this
    exact this

/-- Equality of composed `pullbackChainMap`s from equal scheme compositions and index maps. -/
private lemma pullbackChainMap_sq_eq {A B₁ B₂ C : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB₁ : B₁ ⟶ Spec (CommRingCat.of K)}
    {sB₂ : B₂ ⟶ Spec (CommRingCat.of K)} {sC : C ⟶ Spec (CommRingCat.of K)}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (hf₁ : f₁ ≫ sB₁ = sA) (hg₁ : g₁ ≫ sC = sB₁)
    (hf₂ : f₂ ≫ sB₂ = sA) (hg₂ : g₂ ≫ sC = sB₂)
    (hmor : f₁ ≫ g₁ = f₂ ≫ g₂)
    (CovA : FinAffineCover A) (CovB₁ : FinAffineCover B₁) (CovB₂ : FinAffineCover B₂)
    (CovC : FinAffineCover C)
    (ρ₁ : Fin CovA.m → Fin CovB₁.m) (hρ₁ : ∀ i, CovA.open_ i ≤ f₁ ⁻¹ᵁ CovB₁.open_ (ρ₁ i))
    (σ₁ : Fin CovB₁.m → Fin CovC.m) (hσ₁ : ∀ i, CovB₁.open_ i ≤ g₁ ⁻¹ᵁ CovC.open_ (σ₁ i))
    (ρ₂ : Fin CovA.m → Fin CovB₂.m) (hρ₂ : ∀ i, CovA.open_ i ≤ f₂ ⁻¹ᵁ CovB₂.open_ (ρ₂ i))
    (σ₂ : Fin CovB₂.m → Fin CovC.m) (hσ₂ : ∀ i, CovB₂.open_ i ≤ g₂ ⁻¹ᵁ CovC.open_ (σ₂ i))
    (hidx : σ₁ ∘ ρ₁ = σ₂ ∘ ρ₂) :
    (pullbackChainMap hf₁ CovA CovB₁ ρ₁ hρ₁).comp (pullbackChainMap hg₁ CovB₁ CovC σ₁ hσ₁) =
      (pullbackChainMap hf₂ CovA CovB₂ ρ₂ hρ₂).comp (pullbackChainMap hg₂ CovB₂ CovC σ₂ hσ₂) := by
  rw [pullbackChainMap_comp, pullbackChainMap_comp]
  exact pullbackChainMap_congr hmor _ _ CovA CovC hidx _ _

/-- Equality of a `pullbackChainMap` composed with a `refinementMap` and a single `pullbackChainMap`. -/
private lemma pullbackChainMap_comp_refinement {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f : A ⟶ B} (hf : f ≫ sB = sA)
    (CovA : FinAffineCover A) (CovB CovB' : FinAffineCover B)
    (ρ : Fin CovA.m → Fin CovB'.m) (hρ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB'.open_ (ρ i))
    (r : Fin CovB'.m → Fin CovB.m) (hr : ∀ i, CovB'.open_ i ≤ CovB.open_ (r i))
    (ρ₀ : Fin CovA.m → Fin CovB.m) (hρ₀ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB.open_ (ρ₀ i))
    (hidx : r ∘ ρ = ρ₀) :
    (pullbackChainMap hf CovA CovB' ρ hρ).comp (refinementMap sB CovB CovB' r hr) =
      pullbackChainMap hf CovA CovB ρ₀ hρ₀ := by
  refine (pullbackChainMap_comp hf (Category.id_comp sB) CovA CovB' CovB ρ hρ r
    (fun j => hr j)).trans ?_
  exact pullbackChainMap_congr (Category.comp_id f) _ hf CovA CovB hidx _ hρ₀

/-- Excision quasi-isomorphism for any two opens `W₁, W₂ ⊆ P` with `W := W₁ ⊔ W₂` and any
intersection model `W₁₂` embedded into `W₁` and `W₂` via open immersions `j₁, j₂` with common
range `W₁ ⊓ W₂` in `P`. -/
private lemma openUnion_excision_isQuasiIso {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (hrange : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (CovW : FinAffineCover (W₁ ⊔ W₂).toScheme)
    (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme)
    (CovW₁₂ : FinAffineCover W₁₂)
    (i₁ : Fin CovW₁.m → Fin CovW.m)
    (hi₁ : ∀ k, CovW₁.open_ k ≤ (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₁ k))
    (i₂ : Fin CovW₂.m → Fin CovW.m)
    (hi₂ : ∀ k, CovW₂.open_ k ≤ (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₂ k))
    (ρ₁ : Fin CovW₁₂.m → Fin CovW₁.m) (hρ₁ : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁ k))
    (ρ₂ : Fin CovW₁₂.m → Fin CovW₂.m) (hρ₂ : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₂ k))
    (hidx : i₂ ∘ ρ₂ = i₁ ∘ ρ₁)
    (hsq : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₂ hρ₂).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁ CovW i₁ hi₁)) :
    (KComplex.fibMap
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁)
      hsq).IsQuasiIso := by
  let W : P.Opens := W₁ ⊔ W₂
  let Ua : W.toScheme.Opens := W.ι ⁻¹ᵁ W₁
  let Va : W.toScheme.Opens := W.ι ⁻¹ᵁ W₂
  have hUVa : Ua ⊔ Va = ⊤ := by
    apply Opens.ext; ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  -- Canonical isomorphisms `Ua ≅ W₁`, `Va ≅ W₂`, `Ua ⊓ Va ≅ W₁₂` over `W.toScheme`:
  let e₁ : Ua.toScheme ≅ W₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Ua.ι ≫ W.ι) W₁.ι (by
      have hr : (Ua.ι ≫ W.ι).opensRange = W₁.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr le_sup_left]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₁_P : e₁.hom ≫ W₁.ι = Ua.ι ≫ W.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₁_W : e₁.hom ≫ P.homOfLE (le_sup_left : W₁ ≤ W) = Ua.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, he₁_P]
  let e₂ : Va.toScheme ≅ W₂.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Va.ι ≫ W.ι) W₂.ι (by
      have hr : (Va.ι ≫ W.ι).opensRange = W₂.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr le_sup_right]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₂_P : e₂.hom ≫ W₂.ι = Va.ι ≫ W.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₂_W : e₂.hom ≫ P.homOfLE (le_sup_right : W₂ ≤ W) = Va.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, he₂_P]
  let e₁₂ : (Ua ⊓ Va).toScheme ≅ W₁₂ :=
    IsOpenImmersion.isoOfRangeEq ((Ua ⊓ Va).ι ≫ W.ι) (j₁ ≫ W₁.ι) (by
      have hr : ((Ua ⊓ Va).ι ≫ W.ι).opensRange = (j₁ ≫ W₁.ι).opensRange := by
        rw [hrange, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
        have hpre : Ua ⊓ Va = W.ι ⁻¹ᵁ (W₁ ⊓ W₂) := rfl
        rw [hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₁₂_P : e₁₂.hom ≫ j₁ ≫ W₁.ι = (Ua ⊓ Va).ι ≫ W.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₁₂_1 : e₁₂.hom ≫ j₁ = W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) ≫ e₁.hom := by
    rw [← cancel_mono W₁.ι, Category.assoc, Category.assoc, he₁₂_P, he₁_P, ← Category.assoc,
      Scheme.homOfLE_ι]
  have he₁₂_2 : e₁₂.hom ≫ j₂ = W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) ≫ e₂.hom := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, hcomm, he₁₂_P, he₂_P, ← Category.assoc,
      Scheme.homOfLE_ι]
  -- Build the pulled-back `ExcisionCoverQuad Ua Va` on `W.toScheme`:
  let CovUa := coverPullbackIso e₁ CovW₁
  let CovVa := coverPullbackIso e₂ CovW₂
  let CovUVa := coverPullbackIso e₁₂ CovW₁₂
  let Q : ExcisionCoverQuad Ua Va := {
    CovX := CovW
    CovU := CovUa
    CovV := CovVa
    CovUV := CovUVa
    ρX := i₁
    hρX := fun k x hx => by
      have h1 := hi₁ k hx
      change Ua.ι x ∈ CovW.open_ (i₁ k)
      rw [← he₁_W]
      exact h1
    ρV := ρ₂
    hρV := fun k x hx => by
      have h1 := hρ₂ k hx
      change e₂.hom (W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) x) ∈ CovW₂.open_ (ρ₂ k)
      rw [← Scheme.Hom.comp_apply, ← he₁₂_2, Scheme.Hom.comp_apply]
      exact h1
    πV := i₂
    hπV := fun k x hx => by
      have h1 := hi₂ k hx
      change Va.ι x ∈ CovW.open_ (i₂ k)
      rw [← he₂_W]
      exact h1
    πUV := ρ₁
    hπUV := fun k x hx => by
      have h1 := hρ₁ k hx
      change e₁.hom (W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) x) ∈ CovW₁.open_ (ρ₁ k)
      rw [← Scheme.Hom.comp_apply, ← he₁₂_1, Scheme.Hom.comp_apply]
      exact h1
    hidx := hidx }
  have hQ_qis : (Q.map (W.ι ≫ sP)).IsQuasiIso :=
    ExcisionCoverQuad.isQuasiIso_of_sup_eq_top (W.ι ≫ sP) hUVa Q
  -- Compare `fibMap` with `Q.map` along the isomorphism chain maps `(id, φ₁, φ₂, φ₁₂)`:
  have he₁_s : e₁.hom ≫ W₁.ι ≫ sP = Ua.ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc, he₁_P, Category.assoc]
  have he₂_s : e₂.hom ≫ W₂.ι ≫ sP = Va.ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc, he₂_P, Category.assoc]
  have he₁₂_s : e₁₂.hom ≫ j₁ ≫ W₁.ι ≫ sP = (Ua ⊓ Va).ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc j₁, ← Category.assoc, he₁₂_P, Category.assoc]
  let φ₁ := pullbackChainMap he₁_s CovUa CovW₁ id (fun _ => le_refl _)
  let φ₂ := pullbackChainMap he₂_s CovVa CovW₂ id (fun _ => le_refl _)
  let φ₁₂ := pullbackChainMap he₁₂_s CovUVa CovW₁₂ id (fun _ => le_refl _)
  have hφ₁ : φ₁.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₁ he₁_s CovW₁
  have hφ₂ : φ₂.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₂ he₂_s CovW₂
  have hφ₁₂ : φ₁₂.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₁₂ he₁₂_s CovW₁₂
  have hsq1 : (pullbackChainMap (f := Ua.ι) (sY := W.ι ≫ sP) rfl CovUa CovW i₁ Q.hρX).comp
      (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) =
      φ₁.comp (pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W)) (sY := W.ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁ CovW i₁ hi₁) := by
    refine (KChainMap.comp_id _).trans ?_
    refine ((pullbackChainMap_comp he₁_s (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUa CovW₁ CovW id (fun _ => le_refl _) i₁ hi₁).trans ?_).symm
    exact pullbackChainMap_congr he₁_W _ rfl CovUa CovW rfl _ Q.hρX
  have hsq2 : (pullbackChainMap (f := W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va))
      (sY := Va.ι ≫ W.ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUVa CovVa ρ₂ Q.hρV).comp φ₂ =
      φ₁₂.comp (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₂ hρ₂) :=
    pullbackChainMap_sq_eq _ _ _ _ he₁₂_2.symm CovUVa CovVa CovW₁₂ CovW₂ _ _ _ _ _ _ _ _ rfl
  let αL := KComplex.fibMap (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) φ₁ hsq1
  let αR := KComplex.fibMap φ₂ φ₁₂ hsq2
  have hαL : αL.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ hsq1 (fun n => by rw [KChainMap.mapH_id]; exact Function.bijective_id) hφ₁
  have hαR : αR.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ hsq2 hφ₂ hφ₁₂
  have hsq_top : (pullbackChainMap (f := Va.ι) (sY := W.ι ≫ sP) rfl CovVa CovW i₂ Q.hπV).comp
      (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) =
      φ₂.comp (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W)) (sY := W.ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂) := by
    refine (KChainMap.comp_id _).trans ?_
    refine ((pullbackChainMap_comp he₂_s (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovVa CovW₂ CovW id (fun _ => le_refl _) i₂ hi₂).trans ?_).symm
    exact pullbackChainMap_congr he₂_W _ rfl CovVa CovW rfl _ Q.hπV
  have hsq_bot : (pullbackChainMap (f := W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua))
      (sY := Ua.ι ≫ W.ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUVa CovUa ρ₁ Q.hπUV).comp φ₁ =
      φ₁₂.comp (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁) :=
    pullbackChainMap_sq_eq _ _ _ _ he₁₂_1.symm CovUVa CovUa CovW₁₂ CovW₁ _ _ _ _ _ _ _ _ rfl
  have hsq_fib : αR.comp
      (KComplex.fibMap
        (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W)) (sY := W.ι ≫ sP)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂)
        (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁)
        hsq) =
      (Q.map (W.ι ≫ sP)).comp αL := by
    apply KChainMap.ext; intro n
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact (LinearMap.congr_fun (congrArg (fun φ => φ.f n) hsq_top) p.1).symm
    · exact (LinearMap.congr_fun (congrArg (fun φ => φ.f (n - 1)) hsq_bot) p.2).symm
  exact KChainMap.isQuasiIso_of_square hsq_fib hαL hQ_qis hαR

/-- Given opens `W₁, W₂ ⊆ P` with `W := W₁ ⊔ W₂`, an intersection model `W₁₂` with open immersions
`j₁ : W₁₂ ⟶ W₁`, `j₂ : W₁₂ ⟶ W₂` of common range `W₁ ⊓ W₂`, and compatible covers of
`P, W₁, W₂, W₁₂`, vanishing of `H^n(Fib(ψ_P))` implies vanishing of `H^n_{P \ (W₁ ⊔ W₂)}(P)`! -/
private lemma openUnion_vanish_of_fibMap_vanish {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (hrange : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (hP : Nonempty (FinAffineCover P))
    (hW : Nonempty (FinAffineCover (W₁ ⊔ W₂).toScheme))
    (CovP : FinAffineCover P) (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme) (CovW₁₂ : FinAffineCover W₁₂)
    (ρ₁P : Fin CovW₁.m → Fin CovP.m) (hρ₁P : ∀ k, CovW₁.open_ k ≤ W₁.ι ⁻¹ᵁ CovP.open_ (ρ₁P k))
    (ρ₂P : Fin CovW₂.m → Fin CovP.m) (hρ₂P : ∀ k, CovW₂.open_ k ≤ W₂.ι ⁻¹ᵁ CovP.open_ (ρ₂P k))
    (ρ₁₂_1 : Fin CovW₁₂.m → Fin CovW₁.m)
    (hρ₁₂_1 : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁₂_1 k))
    (ρ₁₂_2 : Fin CovW₁₂.m → Fin CovW₂.m)
    (hρ₁₂_2 : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₁₂_2 k))
    (hidx_prod : ρ₂P ∘ ρ₁₂_2 = ρ₁P ∘ ρ₁₂_1)
    (hsq_P : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2).comp
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1).comp
      (pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P))
    (n : ℤ)
    (hvan : Subsingleton ((KComplex.fib (KComplex.fibMap
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1)
      hsq_P)).H n)) :
    Subsingleton (H_dR_support (j := (W₁ ⊔ W₂).ι) (sX := sP) rfl hP hW n) := by
  let p₁ := pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P
  let p₂ := pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P
  let p₁₂_1 := pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1
  let p₁₂_2 := pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
    (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2
  let ψ_P := KComplex.fibMap p₂ p₁₂_1 hsq_P
  -- 3-block covers `{CovW₁₂, CovW₁, CovW₂}` on `W₁ ⊔ W₂`, `W₁`, `W₂`:
  let fam₀ : Fin CovW₁₂.m → P.Opens := fun k => (j₁ ≫ W₁.ι) ''ᵁ CovW₁₂.open_ k
  let fam₁ : Fin CovW₁.m → P.Opens := CovW₁.toAmbient
  let fam₂ : Fin CovW₂.m → P.Opens := CovW₂.toAmbient
  have hfam₀_le : ∀ k, fam₀ k ≤ W₁ ⊓ W₂ := fun k x ⟨y, _, hy⟩ => by
    have : x ∈ (j₁ ≫ W₁.ι).opensRange := ⟨y, hy⟩
    rwa [hrange] at this
  have hfam₀_le₁ : ∀ k, fam₀ k ≤ W₁ := fun k => (hfam₀_le k).trans inf_le_left
  have hfam₀_le₂ : ∀ k, fam₀ k ≤ W₂ := fun k => (hfam₀_le k).trans inf_le_right
  have hfam₀_aff : ∀ k, IsAffineOpen (fam₀ k) := fun k =>
    (j₁ ≫ W₁.ι).isAffineOpen_iff_of_isOpenImmersion.mpr (CovW₁₂.isAffine k)
  let CovW₁' : FinAffineCover W₁.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fam₀ fam₁)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₁ a)
      (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_le b) k)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
      (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fam₀ fam₁ k ↔ x ∈ W₁
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; exact hfam₀_le₁ a hk
        · rw [Fin.append_right] at hk; exact CovW₁.toAmbient_le b hk
      · intro hx
        have h' : x ∈ ⨆ b, fam₁ b := by rw [CovW₁.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
        exact ⟨Fin.natAdd CovW₁₂.m b, by rw [Fin.append_right]; exact hb⟩)
  let CovW₂' : FinAffineCover W₂.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fam₀ fam₂)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₂ a)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_le b) k)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fam₀ fam₂ k ↔ x ∈ W₂
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; exact hfam₀_le₂ a hk
        · rw [Fin.append_right] at hk; exact CovW₂.toAmbient_le b hk
      · intro hx
        have h' : x ∈ ⨆ b, fam₂ b := by rw [CovW₂.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
        exact ⟨Fin.natAdd CovW₁₂.m b, by rw [Fin.append_right]; exact hb⟩)
  let CovW' : FinAffineCover (W₁ ⊔ W₂).toScheme := FinAffineCover.ofOpensFamily
    (Fin.append (Fin.append fam₀ fam₁) fam₂)
    (fun k => Fin.addCases (fun i => by
        rw [Fin.append_left]
        refine (?_ : Fin.append fam₀ fam₁ i ≤ W₁).trans le_sup_left
        refine Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₁ a)
          (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_le b) i)
      (fun b => by rw [Fin.append_right]; exact (CovW₂.toAmbient_le b).trans le_sup_right) k)
    (fun k => Fin.addCases (fun i => by
        rw [Fin.append_left]
        exact Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
          (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_isAffine b) i)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append (Fin.append fam₀ fam₁) fam₂ k ↔ x ∈ W₁ ⊔ W₂
      simp only [Opens.mem_iSup, Opens.mem_sup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun i hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; revert hk
          refine Fin.addCases (fun a ha => ?_) (fun b hb => ?_) i
          · rw [Fin.append_left] at ha; exact Or.inl (hfam₀_le₁ a ha)
          · rw [Fin.append_right] at hb; exact Or.inl (CovW₁.toAmbient_le b hb)
        · rw [Fin.append_right] at hk; exact Or.inr (CovW₂.toAmbient_le b hk)
      · rintro (hx | hx)
        · have h' : x ∈ ⨆ b, fam₁ b := by rw [CovW₁.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
          exact ⟨Fin.castAdd CovW₂.m (Fin.natAdd CovW₁₂.m b), by
            rw [Fin.append_left, Fin.append_right]; exact hb⟩
        · have h' : x ∈ ⨆ b, fam₂ b := by rw [CovW₂.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
          exact ⟨Fin.natAdd (CovW₁₂.m + CovW₁.m) b, by rw [Fin.append_right]; exact hb⟩)
  -- Index maps & inclusion proofs:
  let r₁ : Fin (CovW₁₂.m + CovW₁.m) → Fin CovW₁.m := Fin.append ρ₁₂_1 id
  let r₂ : Fin (CovW₁₂.m + CovW₂.m) → Fin CovW₂.m := Fin.append ρ₁₂_2 id
  let ρW' : Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) → Fin CovP.m :=
    Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P
  let i₁ : Fin (CovW₁₂.m + CovW₁.m) → Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) :=
    Fin.castAdd CovW₂.m
  let i₂ : Fin (CovW₁₂.m + CovW₂.m) → Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) :=
    Fin.append (Fin.castAdd CovW₂.m ∘ Fin.castAdd CovW₁.m) (Fin.natAdd (CovW₁₂.m + CovW₁.m))
  let idx₁ : Fin CovW₁₂.m → Fin (CovW₁₂.m + CovW₁.m) := Fin.castAdd CovW₁.m
  let idx₂ : Fin CovW₁₂.m → Fin (CovW₁₂.m + CovW₂.m) := Fin.castAdd CovW₂.m
  have hr₁ : ∀ k, CovW₁'.open_ k ≤ CovW₁.open_ (r₁ k) := fun k => by
    refine Fin.addCases (fun a x hx => ?_) (fun b x hx => ?_) k
    · change W₁.ι x ∈ Fin.append fam₀ fam₁ (Fin.castAdd CovW₁.m a) at hx
      change x ∈ CovW₁.open_ (Fin.append ρ₁₂_1 id (Fin.castAdd CovW₁.m a))
      rw [Fin.append_left] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : j₁ y = x := W₁.ι.isOpenEmbedding.injective hxy
      rw [← hye]
      exact hρ₁₂_1 a hy
    · change W₁.ι x ∈ Fin.append fam₀ fam₁ (Fin.natAdd CovW₁₂.m b) at hx
      change x ∈ CovW₁.open_ (Fin.append ρ₁₂_1 id (Fin.natAdd CovW₁₂.m b))
      rw [Fin.append_right] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : y = x := W₁.ι.isOpenEmbedding.injective hxy
      rwa [← hye]
  have hr₂ : ∀ k, CovW₂'.open_ k ≤ CovW₂.open_ (r₂ k) := fun k => by
    refine Fin.addCases (fun a x hx => ?_) (fun b x hx => ?_) k
    · change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m a) at hx
      change x ∈ CovW₂.open_ (Fin.append ρ₁₂_2 id (Fin.castAdd CovW₂.m a))
      rw [Fin.append_left] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hxy' : W₂.ι (j₂ y) = W₂.ι x := by
        rw [← Scheme.Hom.comp_apply, hcomm]; exact hxy
      have hye : j₂ y = x := W₂.ι.isOpenEmbedding.injective hxy'
      rw [← hye]
      exact hρ₁₂_2 a hy
    · change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.natAdd CovW₁₂.m b) at hx
      change x ∈ CovW₂.open_ (Fin.append ρ₁₂_2 id (Fin.natAdd CovW₁₂.m b))
      rw [Fin.append_right] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : y = x := W₂.ι.isOpenEmbedding.injective hxy
      rwa [← hye]
  have hρW' : ∀ k, CovW'.open_ k ≤ (W₁ ⊔ W₂).ι ⁻¹ᵁ CovP.open_ (ρW' k) := fun k => by
    refine Fin.addCases (fun a => ?_) (fun b x hx => ?_) k
    · refine Fin.addCases (fun c x hx => ?_) (fun d x hx => ?_) a
      · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
        rw [Fin.append_left, Fin.append_left] at hx
        change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
        rw [Fin.append_left, Fin.append_left]
        obtain ⟨y, hy, hxy⟩ := hx
        rw [← hxy]
        exact hρ₁P (ρ₁₂_1 c) (hρ₁₂_1 c hy)
      · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
        rw [Fin.append_left, Fin.append_right] at hx
        change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
        rw [Fin.append_left, Fin.append_right]
        obtain ⟨y, hy, hxy⟩ := hx
        rw [← hxy]
        exact hρ₁P d hy
    · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
      rw [Fin.append_right] at hx
      change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
      rw [Fin.append_right]
      obtain ⟨y, hy, hxy⟩ := hx
      rw [← hxy]
      exact hρ₂P b hy
  have hi₁ : ∀ k, CovW₁'.open_ k ≤
      (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW'.open_ (i₁ k) := fun k x hx => by
    change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂) x) ∈
      Fin.append (Fin.append fam₀ fam₁) fam₂ (Fin.castAdd CovW₂.m k)
    have hk : Fin.append (Fin.append fam₀ fam₁) fam₂ (Fin.castAdd CovW₂.m k) =
        Fin.append fam₀ fam₁ k := Fin.append_left _ _ k
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, hk]
    exact hx
  have hi₂ : ∀ k, CovW₂'.open_ k ≤
      (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW'.open_ (i₂ k) := fun k =>
    Fin.addCases (fun a x hx => by
      change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) x) ∈
        Fin.append (Fin.append fam₀ fam₁) fam₂ (i₂ (Fin.castAdd CovW₂.m a))
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m a) at hx
      rw [Fin.append_left] at hx
      simpa [i₂, Fin.append_left] using hx)
      (fun b x hx => by
        change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) x) ∈
          Fin.append (Fin.append fam₀ fam₁) fam₂ (i₂ (Fin.natAdd CovW₁₂.m b))
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.natAdd CovW₁₂.m b) at hx
        rw [Fin.append_right] at hx
        simpa [i₂, Fin.append_right] using hx) k
  have hidx₁ : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁'.open_ (idx₁ k) := fun k x hx => by
    change W₁.ι (j₁ x) ∈ Fin.append fam₀ fam₁ (Fin.castAdd CovW₁.m k)
    rw [Fin.append_left]
    exact ⟨x, hx, rfl⟩
  have hidx₂ : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂'.open_ (idx₂ k) := fun k x hx => by
    change W₂.ι (j₂ x) ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m k)
    rw [Fin.append_left, ← Scheme.Hom.comp_apply, hcomm]
    exact ⟨x, hx, rfl⟩
  -- Chain maps on the 3-block covers:
  let fW := pullbackChainMap (f := (W₁ ⊔ W₂).ι) (sY := sP) rfl CovW' CovP ρW' hρW'
  let g₁ := pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂))
    (sY := (W₁ ⊔ W₂).ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁' CovW' i₁ hi₁
  let g₂ := pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂))
    (sY := (W₁ ⊔ W₂).ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂' CovW' i₂ hi₂
  let h₁ := pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁' idx₁ hidx₁
  let h₂ := pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
    (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂' idx₂ hidx₂
  let ref₁ := refinementMap (W₁.ι ≫ sP) CovW₁ CovW₁' r₁ hr₁
  let ref₂ := refinementMap (W₂.ι ≫ sP) CovW₂ CovW₂' r₂ hr₂
  -- Five strictly commuting squares (a)-(e):
  have hsq_a : g₁.comp fW = ref₁.comp p₁ :=
    pullbackChainMap_sq_eq _ _ _ _ (by rw [Scheme.homOfLE_ι, Category.id_comp])
      CovW₁' CovW' CovW₁ CovP _ _ _ _ _ _ _ _ (by
        funext k
        refine Fin.addCases (fun c => by
            change ρW' (i₁ (Fin.castAdd CovW₁.m c)) = ρ₁P (r₁ (Fin.castAdd CovW₁.m c))
            simp [ρW', i₁, r₁, Fin.append_left])
          (fun d => by
            change ρW' (i₁ (Fin.natAdd CovW₁₂.m d)) = ρ₁P (r₁ (Fin.natAdd CovW₁₂.m d))
            simp [ρW', i₁, r₁, Fin.append_left, Fin.append_right]) k)
  have hsq_b : g₂.comp fW = ref₂.comp p₂ :=
    pullbackChainMap_sq_eq _ _ _ _ (by rw [Scheme.homOfLE_ι, Category.id_comp])
      CovW₂' CovW' CovW₂ CovP _ _ _ _ _ _ _ _ (by
        funext k
        refine Fin.addCases (fun c => by
            change ρW' (i₂ (Fin.castAdd CovW₂.m c)) = ρ₂P (r₂ (Fin.castAdd CovW₂.m c))
            simp only [ρW', i₂, r₂, Function.comp_apply, Fin.append_left]
            exact (congrFun hidx_prod c).symm)
          (fun d => by
            change ρW' (i₂ (Fin.natAdd CovW₁₂.m d)) = ρ₂P (r₂ (Fin.natAdd CovW₁₂.m d))
            simp [ρW', i₂, r₂, Fin.append_right]) k)
  have hsq_c : h₁.comp ref₁ = p₁₂_1 :=
    pullbackChainMap_comp_refinement rfl CovW₁₂ CovW₁ CovW₁' idx₁ hidx₁ r₁ hr₁ ρ₁₂_1 hρ₁₂_1
      (funext fun c => Fin.append_left ρ₁₂_1 id c)
  have hsq_d : h₂.comp ref₂ = p₁₂_2 :=
    pullbackChainMap_comp_refinement _ CovW₁₂ CovW₂ CovW₂' idx₂ hidx₂ r₂ hr₂ ρ₁₂_2 hρ₁₂_2
      (funext fun c => Fin.append_left ρ₁₂_2 id c)
  have hidx_e : i₂ ∘ idx₂ = i₁ ∘ idx₁ :=
    funext fun c => by simp [i₁, i₂, idx₁, idx₂, Fin.append_left]
  have hmor_e : j₂ ≫ P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) =
      j₁ ≫ P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂) := by
    rw [← cancel_mono (W₁ ⊔ W₂).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      Scheme.homOfLE_ι, hcomm]
  have hsq_e : h₂.comp g₂ = h₁.comp g₁ :=
    pullbackChainMap_sq_eq _ _ _ _ hmor_e CovW₁₂ CovW₂' CovW₁' CovW' _ _ _ _ _ _ _ _ hidx_e
  -- Excision quasi-iso `exc_W : Fib(g₁) → Fib(h₂)` and refinement quasi-isos:
  let exc_W := KComplex.fibMap g₂ h₁ hsq_e
  have hexc_W_qis : exc_W.IsQuasiIso :=
    openUnion_excision_isQuasiIso sP W₁ W₂ j₁ j₂ hcomm hrange
      CovW' CovW₁' CovW₂' CovW₁₂ i₁ hi₁ i₂ hi₂ idx₁ hidx₁ idx₂ hidx₂ hidx_e hsq_e
  let Φ := KComplex.fibCompMap fW g₁
  let Ψ := exc_W.comp Φ
  let ref₁_fib : KChainMap (KComplex.fib p₁) (KComplex.fib (g₁.comp fW)) :=
    KComplex.fibMap (KChainMap.id (cechDeRhamComplex sP CovP)) ref₁
      (by rw [KChainMap.comp_id]; exact hsq_a)
  let ref₂_fib : KChainMap (KComplex.fib p₁₂_2) (KComplex.fib h₂) :=
    KComplex.fibMap ref₂ (KChainMap.id (cechDeRhamComplex (j₁ ≫ W₁.ι ≫ sP) CovW₁₂))
      (by rw [KChainMap.id_comp]; exact hsq_d)
  have href₁_fib_qis : ref₁_fib.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ _
      (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id)
      (refinementMap_isQuasiIso (W₁.ι ≫ sP) CovW₁ CovW₁' r₁ hr₁)
  have href₂_fib_qis : ref₂_fib.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso (W₂.ι ≫ sP) CovW₂ CovW₂' r₂ hr₂)
      (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id)
  have hsq_final : Ψ.comp ref₁_fib = ref₂_fib.comp ψ_P := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hsq_b) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hsq_c) p.2
  have hΨ_van : Subsingleton ((KComplex.fib Ψ).H n) :=
    H_subsingleton_of_qis (KComplex.fibMap ref₁_fib ref₂_fib hsq_final)
      (KComplex.fibMap_isQuasiIso _ _ hsq_final href₁_fib_qis href₂_fib_qis) n hvan
  have hΦ_van : Subsingleton ((KComplex.fib Φ).H n) :=
    H_subsingleton_of_qis_symm
      (KComplex.fibMap (KChainMap.id (KComplex.fib (g₁.comp fW))) exc_W (by rw [KChainMap.comp_id]))
      (KComplex.fibMap_isQuasiIso _ _ _
        (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id) hexc_W_qis)
      n hΨ_van
  have hfW_van : Subsingleton ((KComplex.fib fW).H n) :=
    fib_vanish_of_fibCompMap_fib_vanish fW g₁ n hΦ_van
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv (j := (W₁ ⊔ W₂).ι) (sX := sP) rfl hP hW CovP CovW' ρW' hρW' n).symm.toEquiv
    hfW_van

end ExcisionHelpers

/-! ## Part 4: Product Support Vanishing (`H_dR_support_vanish_prod`) -/

section ProdSupportVanish

variable {K : Type u} [Field K]

/-- Helper: `KProdHom` from `((D.restrictLeft U).restrictRight V)` to `(D.restrictRight V)` along
`U.ι × id_V`. -/
private def prodHom_restrictLeftRight_to_right {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (f₂ : ((D.restrictLeft U).π₂ ⁻¹ᵁ V).toScheme ⟶ (D.π₂ ⁻¹ᵁ V).toScheme)
    (hf₂ : f₂ ≫ (D.π₂ ⁻¹ᵁ V).ι = ((D.restrictLeft U).π₂ ⁻¹ᵁ V).ι ≫ (D.π₁ ⁻¹ᵁ U).ι) :
    KProdHom ((D.restrictLeft U).restrictRight V) (D.restrictRight V) where
  fX := U.ι
  fY := 𝟙 V.toScheme
  fP := f₂
  hX := rfl
  hY := Category.id_comp _
  hP := by rw [← Category.assoc, hf₂, Category.assoc]
  h₁ := by
    change f₂ ≫ (D.π₂ ⁻¹ᵁ V).ι ≫ D.π₁ =
      (((D.restrictLeft U).π₂ ⁻¹ᵁ V).ι ≫ (D.restrictLeft U).π₁) ≫ U.ι
    rw [← Category.assoc, hf₂, Category.assoc, Category.assoc, D.restrictLeft_π₁_ι U]
  h₂ := by
    rw [Category.comp_id, ← cancel_mono V.ι, Category.assoc, D.restrictRight_π₂_ι V,
      ← Category.assoc, hf₂, (D.restrictLeft U).restrictRight_π₂_ι V, D.restrictLeft_π₂,
      Category.assoc]

/-- **Product Support Vanishing:** Over a field `K`, for separated `K`-schemes `X, Y, P` with
product data `D : KProdData sX sY sP` and opens `U ⊆ X`, `V ⊆ Y`, if `H^p_{X \ U}(X) = 0` for
`p < a` and `H^q_{Y \ V}(Y) = 0` for `q < b`, then `H^n_{(X \ U) × (Y \ V)}(P) = 0` for all
`n < a + b`. -/
theorem H_dR_support_vanish_prod {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme))
    (a b : ℤ)
    (hUa : ∀ p : ℤ, p < a → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p))
    (hVb : ∀ q : ℤ, q < b → Subsingleton (H_dR_support (j := V.ι) (sX := sY) rfl hY hV q)) :
    ∀ n : ℤ, n < a + b →
      Subsingleton (H_dR_support (j := (prodComplementOpen D.π₁ D.π₂ U V).ι) (sX := sP) rfl hP hW n) := by
  -- Step 1: Pick compatible finite affine covers `(CovX, CovU, ρU)` and `(CovY, CovV, ρV)`.
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU U.ι CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let CovY := Classical.choice hY
  let exV := FinAffineCover.exists_refining_preimage hV V.ι CovY
  let CovV := exV.choose
  let ρV := exV.choose_spec.choose
  let hρV := exV.choose_spec.choose_spec
  let rX := pullbackChainMap (f := U.ι) (sY := sX) rfl CovU CovX ρU hρU
  let rY := pullbackChainMap (f := V.ι) (sY := sY) rfl CovV CovY ρV hρV
  have hFX_van : ∀ p : ℤ, p < a → Subsingleton ((KComplex.fib rX).H p) := fun p hp =>
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU CovX CovU ρU hρU p).toEquiv (hUa p hp)
  have hFY_van : ∀ q : ℤ, q < b → Subsingleton ((KComplex.fib rY).H q) := fun q hq =>
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := V.ι) (sX := sY) rfl hY hV CovY CovV ρV hρV q).toEquiv (hVb q hq)
  -- Step 2: Tensor square & vanishing of `Fib(ψ_tens)` below `a + b`.
  let CX := cechDeRhamComplex sX CovX
  let CU := cechDeRhamComplex (U.ι ≫ sX) CovU
  let CY := cechDeRhamComplex sY CovY
  let CV := cechDeRhamComplex (V.ι ≫ sY) CovV
  have hsq_tens : (tensorChainMap rX (KChainMap.id CV)).comp (tensorChainMap (KChainMap.id CX) rY) =
      (tensorChainMap (KChainMap.id CU) rY).comp (tensorChainMap rX (KChainMap.id CY)) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, KChainMap.comp_id, KChainMap.id_comp,
      KChainMap.id_comp, KChainMap.comp_id]
  let ψ_tens := KComplex.fibMap (tensorChainMap (KChainMap.id CX) rY)
    (tensorChainMap (KChainMap.id CU) rY) hsq_tens
  have hψ_tens_van : ∀ n : ℤ, n < a + b → Subsingleton ((KComplex.fib ψ_tens).H n) := fun n hn =>
    fib_fibMap_tensor_vanish rX rY
      (cechDeRhamComplex_isNatSupported sX CovX) (cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU)
      (cechDeRhamComplex_isNatSupported sY CovY) (cechDeRhamComplex_isNatSupported (V.ι ≫ sY) CovV)
      hsq_tens a b hFX_van hFY_van n hn
  -- Step 3: Geometric product square on `P`, `W₁ = π₁ ⁻¹ᵁ U`, `W₂ = π₂ ⁻¹ᵁ V`, `W₁₂ = W₁ ∩ W₂`.
  let W₁ : P.Opens := D.π₁ ⁻¹ᵁ U
  let W₂ : P.Opens := D.π₂ ⁻¹ᵁ V
  let W : P.Opens := prodComplementOpen D.π₁ D.π₂ U V
  let D₁ := D.restrictLeft U
  let D₂ := D.restrictRight V
  let D₁₂ := D₁.restrictRight V
  let W₁₂_op : W₁.toScheme.Opens := D₁.π₂ ⁻¹ᵁ V
  have hW₁₂_range : (W₁₂_op.ι ≫ W₁.ι).opensRange = W₁ ⊓ W₂ := by
    have hpre : W₁₂_op = W₁.ι ⁻¹ᵁ W₂ := rfl
    rw [hpre, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  let e₁₂_inf : W₁₂_op.toScheme ≅ (W₁ ⊓ W₂).toScheme :=
    IsOpenImmersion.isoOfRangeEq (W₁₂_op.ι ≫ W₁.ι) (W₁ ⊓ W₂).ι (by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hW₁₂_range,
        Scheme.Opens.opensRange_ι])
  let f₂ : W₁₂_op.toScheme ⟶ W₂.toScheme :=
    e₁₂_inf.hom ≫ P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  have hf₂_open : IsOpenImmersion f₂ := inferInstance
  have hf₂_P : f₂ ≫ W₂.ι = W₁₂_op.ι ≫ W₁.ι := by
    change (e₁₂_inf.hom ≫ P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) ≫ W₂.ι = _
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let F₁ : KProdHom D₁ D := KProdHom.ofRestrictLeft D U
  let F₂ : KProdHom D₂ D := KProdHom.ofRestrictRight D V
  let F₁₂_1 : KProdHom D₁₂ D₁ := KProdHom.ofRestrictRight D₁ V
  let F₁₂_2 : KProdHom D₁₂ D₂ := prodHom_restrictLeftRight_to_right D U V f₂ hf₂_P
  let CovP := D.cover CovX CovY
  let CovW₁ := D₁.cover CovU CovY
  let CovW₂ := D₂.cover CovX CovV
  let CovW₁₂ := D₁₂.cover CovU CovV
  let ρ₁P : Fin CovW₁.m → Fin CovP.m := prodIdx ρU id
  let ρ₂P : Fin CovW₂.m → Fin CovP.m := prodIdx id ρV
  let ρ₁₂_1 : Fin CovW₁₂.m → Fin CovW₁.m := prodIdx id ρV
  let ρ₁₂_2 : Fin CovW₁₂.m → Fin CovW₂.m := prodIdx ρU id
  have hρ₁P : ∀ k, CovW₁.open_ k ≤ W₁.ι ⁻¹ᵁ CovP.open_ (ρ₁P k) :=
    F₁.cover_le CovU CovX CovY CovY ρU hρU id (fun _ => le_refl _)
  have hρ₂P : ∀ k, CovW₂.open_ k ≤ W₂.ι ⁻¹ᵁ CovP.open_ (ρ₂P k) :=
    F₂.cover_le CovX CovX CovV CovY id (fun _ => le_refl _) ρV hρV
  have hρ₁₂_1 : ∀ k, CovW₁₂.open_ k ≤ W₁₂_op.ι ⁻¹ᵁ CovW₁.open_ (ρ₁₂_1 k) :=
    F₁₂_1.cover_le CovU CovU CovV CovY id (fun _ => le_refl _) ρV hρV
  have hρ₁₂_2 : ∀ k, CovW₁₂.open_ k ≤ f₂ ⁻¹ᵁ CovW₂.open_ (ρ₁₂_2 k) :=
    F₁₂_2.cover_le CovU CovX CovV CovV ρU hρU id (fun _ => le_refl _)
  let p₁ := pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P
  let p₂ := pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P
  let p₁₂_1 := pullbackChainMap (f := W₁₂_op.ι) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1
  let p₁₂_2 := pullbackChainMap (f := f₂) (sY := W₂.ι ≫ sP)
    (by rw [← Category.assoc, hf₂_P, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2
  have hidx_prod : ρ₂P ∘ ρ₁₂_2 = ρ₁P ∘ ρ₁₂_1 := by
    funext k
    simp only [Function.comp_apply, ρ₁P, ρ₂P, ρ₁₂_1, ρ₁₂_2, prodIdx, KProdData.coverFst,
      KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
  have hsq_P : p₁₂_2.comp p₂ = p₁₂_1.comp p₁ :=
    pullbackChainMap_sq_eq _ _ _ _ hf₂_P CovW₁₂ CovW₂ CovW₁ CovP _ _ _ _ _ _ _ _ hidx_prod
  let ψ_P := KComplex.fibMap p₂ p₁₂_1 hsq_P
  -- Transfer vanishing from `Fib(ψ_tens)` to `Fib(ψ_P)` via Künneth quasi-isomorphisms.
  have hnat_L : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {Y₀ : Scheme.{u}} {sY₀ : Y₀ ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sA' sY₀ sP'} {D₂' : KProdData sB' sY₀ sQ'}
      (F : KProdHom D₁' D₂') (hFY : F.fY = 𝟙 Y₀)
      (CA : FinAffineCover A') (CB : FinAffineCover B') (CY₀ : FinAffineCover Y₀)
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fX ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CA CY₀) (D₂'.cover CB CY₀) (prodIdx ρ id)
        (F.cover_le CA CB CY₀ CY₀ ρ hρ id (by intro j; rw [hFY]; exact le_refl _))).comp
        (kunnethChainMap D₂' CB CY₀) =
      (kunnethChainMap D₁' CA CY₀).comp
        (tensorChainMap (pullbackChainMap F.hX CA CB ρ hρ)
          (KChainMap.id (cechDeRhamComplex sY₀ CY₀))) := by
    intro A' B' P' Q' sA' sB' sP' sQ' Y₀ sY₀ D₁' D₂' F hFY CA CB CY₀ ρ hρ
    have hn := kunnethChainMap_natural F CA CB CY₀ CY₀ ρ hρ id (by intro j; rw [hFY]; exact le_refl _)
    have hid : pullbackChainMap F.hY CY₀ CY₀ id (by intro j; rw [hFY]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sY₀ CY₀) :=
      (pullbackChainMap_congr hFY F.hY (Category.id_comp sY₀) CY₀ CY₀ rfl _ _).trans
        (refinementMap_id sY₀ CY₀)
    rw [hid] at hn; exact hn
  have hnat_R : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {X₀ : Scheme.{u}} {sX₀ : X₀ ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sX₀ sA' sP'} {D₂' : KProdData sX₀ sB' sQ'}
      (F : KProdHom D₁' D₂') (hFX : F.fX = 𝟙 X₀)
      (CX₀ : FinAffineCover X₀) (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fY ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CX₀ CA) (D₂'.cover CX₀ CB) (prodIdx id ρ)
        (F.cover_le CX₀ CX₀ CA CB id (by intro i; rw [hFX]; exact le_refl _) ρ hρ)).comp
        (kunnethChainMap D₂' CX₀ CB) =
      (kunnethChainMap D₁' CX₀ CA).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX₀ CX₀))
          (pullbackChainMap F.hY CA CB ρ hρ)) := by
    intro A' B' P' Q' sA' sB' sP' sQ' X₀ sX₀ D₁' D₂' F hFX CX₀ CA CB ρ hρ
    have hn := kunnethChainMap_natural F CX₀ CX₀ CA CB id (by intro i; rw [hFX]; exact le_refl _) ρ hρ
    have hid : pullbackChainMap F.hX CX₀ CX₀ id (by intro i; rw [hFX]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sX₀ CX₀) :=
      (pullbackChainMap_congr hFX F.hX (Category.id_comp sX₀) CX₀ CX₀ rfl _ _).trans
        (refinementMap_id sX₀ CX₀)
    rw [hid] at hn; exact hn
  let κ := kunnethChainMap D CovX CovY
  let κ₁ := kunnethChainMap D₁ CovU CovY
  let κ₂ := kunnethChainMap D₂ CovX CovV
  let κ₁₂ := kunnethChainMap D₁₂ CovU CovV
  have hκ1 : p₁.comp κ = κ₁.comp (tensorChainMap rX (KChainMap.id CY)) :=
    hnat_L F₁ rfl CovU CovX CovY ρU hρU
  have hκ2 : p₂.comp κ = κ₂.comp (tensorChainMap (KChainMap.id CX) rY) :=
    hnat_R F₂ rfl CovX CovV CovY ρV hρV
  have hκ12_1 : p₁₂_1.comp κ₁ = κ₁₂.comp (tensorChainMap (KChainMap.id CU) rY) :=
    hnat_R F₁₂_1 rfl CovU CovV CovY ρV hρV
  have hκ12_2 : p₁₂_2.comp κ₂ = κ₁₂.comp (tensorChainMap rX (KChainMap.id CV)) :=
    hnat_L F₁₂_2 rfl CovU CovX CovV ρU hρU
  let κ_top := KComplex.fibMap κ κ₁ hκ1
  let κ_bot := KComplex.fibMap κ₂ κ₁₂ hκ12_2
  have hκ_top_qis : κ_top.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso κ κ₁ hκ1 (kunnethChainMap_isQuasiIso D CovX CovY)
      (kunnethChainMap_isQuasiIso D₁ CovU CovY)
  have hκ_bot_qis : κ_bot.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso κ₂ κ₁₂ hκ12_2 (kunnethChainMap_isQuasiIso D₂ CovX CovV)
      (kunnethChainMap_isQuasiIso D₁₂ CovU CovV)
  have hsq_κ : ψ_P.comp κ_top = κ_bot.comp ψ_tens := by
    apply KChainMap.ext; intro n
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) hκ2) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (n - 1)) hκ12_1) p.2
  have hψ_P_van : ∀ n : ℤ, n < a + b → Subsingleton ((KComplex.fib ψ_P).H n) := fun n hn =>
    H_subsingleton_of_qis (KComplex.fibMap κ_top κ_bot hsq_κ)
      (KComplex.fibMap_isQuasiIso κ_top κ_bot hsq_κ hκ_top_qis hκ_bot_qis) n (hψ_tens_van n hn)
  -- Step 4: Conclude via 3-block excision and octahedral vanishing on `W = W₁ ⊔ W₂`.
  intro n hn
  exact openUnion_vanish_of_fibMap_vanish sP W₁ W₂ W₁₂_op.ι f₂ hf₂_P hW₁₂_range hP hW
    CovP CovW₁ CovW₂ CovW₁₂ ρ₁P hρ₁P ρ₂P hρ₂P ρ₁₂_1 hρ₁₂_1 ρ₁₂_2 hρ₁₂_2
    hidx_prod hsq_P n (hψ_P_van n hn)

end ProdSupportVanish

/-! ## Part 5: Vanishing Below Degree 2 (`H_dR_support_vanish_below_two`) -/

section BelowTwo

variable {K : Type u} [CommRing K]

/-- If `U.ι^* : H^0(X) → H^0(U)` is bijective and `U.ι^* : H^1(X) → H^1(U)` is injective, then
`H^p_{X \ U}(X) = 0` for all `p < 2`. -/
theorem H_dR_support_vanish_below_two {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (h0 : Function.Bijective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 0))
    (h1 : Function.Injective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 1)) :
    ∀ p : ℤ, p < 2 → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p) := by
  let CovX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU U.ι CovX
  let CovU := hex.choose
  let ρ := hex.choose_spec.choose
  let hρ := hex.choose_spec.choose_spec
  let φ := pullbackChainMap (f := U.ι) (sY := sX) rfl CovU CovX ρ hρ
  have hφ0 : Function.Bijective (φ.mapH 0) := by
    rw [H_dR_pullback_eq_pullbackChainMap (f := U.ι) (sY := sX) rfl hU hX CovU CovX ρ hρ 0] at h0
    have h' := (Function.Bijective.of_comp_iff' (H_dR_equiv (U.ι ≫ sX) hU CovU 0).bijective _).mp h0
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX hX CovX 0).symm.bijective).mp h'
  have hφ1 : Function.Injective (φ.mapH 1) := by
    rw [H_dR_pullback_eq_pullbackChainMap (f := U.ι) (sY := sX) rfl hU hX CovU CovX ρ hρ 1] at h1
    have h' : Function.Injective ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap) :=
      (Function.Injective.of_comp_iff (H_dR_equiv (U.ι ≫ sX) hU CovU 1).injective _).mp h1
    intro x y hxy
    have hx : ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap)
        (H_dR_equiv sX hX CovX 1 x) =
        ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap)
          (H_dR_equiv sX hX CovX 1 y) := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact hxy
    exact (H_dR_equiv sX hX CovX 1).injective (h' hx)
  intro p hp
  change Subsingleton ((KComplex.fib φ).H p)
  cases p with
  | negSucc k =>
    have hsub : Subsingleton ((KComplex.fib φ).obj (Int.negSucc k)) :=
      KComplex.fib_isNatSupported φ (cechDeRhamComplex_isNatSupported sX CovX)
        (cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU) k
    exact @H_subsingleton_of_obj_subsingleton _ _ (KComplex.fib φ) (Int.negSucc k) hsub
  | ofNat m =>
    have hm : m = 0 ∨ m = 1 := by change (m : ℤ) < 2 at hp; omega
    rcases hm with rfl | rfl
    · refine ⟨fun x y => ?_⟩
      rw [← sub_eq_zero]
      set z := x - y
      have hproj : (KComplex.fibProj φ).mapH 0 z = 0 :=
        hφ0.1 (by rw [map_zero]; exact (KComplex.fib_exact_at_A φ 0 _).mpr ⟨z, rfl⟩)
      obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ 0 z).mp hproj
      have hneg : Subsingleton ((cechDeRhamComplex (U.ι ≫ sX) CovU).obj ((0 : ℤ) - 1)) := by
        have h01 : (0 : ℤ) - 1 = Int.negSucc 0 := rfl
        rw [h01]
        exact cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU 0
      have hHneg : Subsingleton ((cechDeRhamComplex (U.ι ≫ sX) CovU).H ((0 : ℤ) - 1)) :=
        @H_subsingleton_of_obj_subsingleton _ _ _ _ hneg
      have hb0 : b = 0 := @Subsingleton.elim _ hHneg b 0
      rw [← hb, hb0, map_zero]
    · refine ⟨fun x y => ?_⟩
      rw [← sub_eq_zero]
      set z := x - y
      have hproj : (KComplex.fibProj φ).mapH 1 z = 0 :=
        hφ1 (by rw [map_zero]; exact (KComplex.fib_exact_at_A φ 1 _).mpr ⟨z, rfl⟩)
      obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ 1 z).mp hproj
      obtain ⟨a, ha⟩ := hφ0.2 b
      rw [← hb]
      exact (KComplex.fib_exact_at_B φ 1 b).mpr ⟨a, ha⟩

end BelowTwo

end HodgeComputer.CechDeRham
