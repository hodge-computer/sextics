import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Bicomplex
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Supported Čech–de Rham Cohomology, Zariski Excision, and Mayer–Vietoris

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Homological Algebra of Kernels and Octahedral Fiber Sequences (`KComplex`):**
   - `KComplex.ker` and `KComplex.kerToFib_isQuasiIso` for degreewise surjective chain maps.
   - Full octahedral exact sequence `H^n(Fib f) → H^n(Fib (g ∘ f)) → H^n(Fib g) → H^{n+1}(Fib f)`.
   - `KComplex.fibComp_five_lemma`: if `Fib f₁ → Fib f₂` and `Fib g₁ → Fib g₂` are quasi-isos
     in a commuting 3×2 diagram, then `Fib (g₁ ∘ f₁) → Fib (g₂ ∘ f₂)` is a quasi-iso.
   - `KComplex.fibCompMap_bijective_of_fib_vanish`, `KComplex.fib_vanish_of_comp_and_right`,
     `KComplex.mapH_bijective_of_fib_vanish`.
2. **Open Subschemes and Finite Affine Cover Operations:**
   - `isSeparated_opens`: open subschemes of a separated scheme are separated.
   - `FinAffineCover.ofOpensFamily`, `FinAffineCover.sumCover`, `FinAffineCover.restrictAffine`.
3. **Cover-Independent Supported Cohomology `H_dR_support`:**
   - `supportComplex`, `supportCoverIso`, canonical `H_dR_support`, `H_dR_support_equiv`.
   - Exact sequence of a pair `(X, U)`, forget-support map `H_dR_support_to_H_dR`, and
     `H_dR_pullback_bijective_of_support_vanish`.
   - Closed-triple restriction, extension isomorphism (`H_dR_support_restrict_bijective`), and
     stratification vanishing (`H_dR_support_vanish_of_strat`).
   - Direct cocycle constructor `H_dR_support_of_ker_cocycle` for relative Čech–de Rham classes.
4. **Zariski Excision & Supported Mayer–Vietoris:**
   - `H_dR_support_excision_affine` (25-line exact kernel isomorphism on `CovU ⊔ {V}` vs
     `CovUV ⊔ {V}`).
   - `H_dR_support_excision` (general finite-affine-cover `V` with `U ⊔ V = ⊤` via induction
     and `fibComp_five_lemma`).
   - `H_dR_support_mayer_vietoris_vanish` and `H_dR_support_vanish_of_cover` (finite-cover
     local-to-global vanishing of supported de Rham cohomology).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Homological Algebra of Kernels and Octahedral Fiber Triangles -/

namespace KComplex

variable {K : Type u} [CommRing K]

lemma d_comp_d_apply (A : KComplex.{u, v} K) (n : ℤ) (a : A.obj n) :
    A.d (n + 1) (A.d n a) = 0 :=
  LinearMap.congr_fun (A.d_comp_d n) a

/-- Canonical cohomology transport along `m = n`. -/
def H_equiv (A : KComplex.{u, v} K) {m n : ℤ} (h : m = n) : A.H m ≃ₗ[K] A.H n := by
  subst h; exact LinearEquiv.refl K _

lemma _root_.HodgeComputer.CechDeRham.KChainMap.comp_assoc {A B C D : KComplex.{u, v} K}
    (h : KChainMap C D) (g : KChainMap B C) (f : KChainMap A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.KChainMap.id_comp {A B : KComplex.{u, v} K} (f : KChainMap A B) :
    (KChainMap.id B).comp f = f := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.KChainMap.comp_id {A B : KComplex.{u, v} K} (f : KChainMap A B) :
    f.comp (KChainMap.id A) = f := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma _root_.HodgeComputer.CechDeRham.deRhamMap_comp_apply {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap (g.comp f) p ω = deRhamMap g p (deRhamMap f p ω) :=
  LinearMap.congr_fun (deRhamMap_comp g f p) ω

lemma _root_.HodgeComputer.CechDeRham.refinementMap_isQuasiIso {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j, V.open_ j ≤ U.open_ (ρ j)) :
    (refinementMap sX U V ρ hρ).IsQuasiIso := by
  intro n
  rw [refinementMap_mapH_eq_coverIso]
  exact (coverIso sX U V n).bijective

/-- Kernel subcomplex `ker(φ)` of a chain map `φ : A → B`. -/
def ker {A B : KComplex.{u, v} K} (φ : KChainMap A B) : KComplex.{u, v} K where
  obj n := LinearMap.ker (φ.f n)
  d n :=
    { toFun := fun a => ⟨A.d n a.1, by
        rw [LinearMap.mem_ker, ← φ.comm_apply n a.1, LinearMap.mem_ker.mp a.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (A.d n) _ _)
      map_smul' := fun r a => Subtype.ext (map_smul (A.d n) r a.1) }
  d_comp_d n := LinearMap.ext fun a => Subtype.ext (A.d_comp_d_apply n a.1)

/-- Canonical inclusion `ker(φ) → A`. -/
def kerIncl {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    KChainMap (ker φ) A where
  f n := (LinearMap.ker (φ.f n)).subtype
  comm _ := LinearMap.ext fun _ => rfl

/-- Canonical chain map `ker(φ) → Fib(φ)` sending `a ↦ (a.1, 0)`. -/
def kerToFib {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    KChainMap (ker φ) (fib φ) where
  f n :=
    { toFun := fun a => (a.1, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }
  comm n := LinearMap.ext fun a => Prod.ext rfl (by
    change B.objEq (add_sub_cancel_right n 1).symm
        (φ.f n a.1 - B.dEq (sub_add_cancel n 1) 0) = 0
    rw [LinearMap.mem_ker.mp a.2, map_zero, sub_self, map_zero])

lemma fibProj_comp_kerToFib {A B : KComplex.{u, v} K} (φ : KChainMap A B) :
    (fibProj φ).comp (kerToFib φ) = kerIncl φ := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma fibMap_proj_mapH {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂)
    (hsq : φ₂.comp pA = pB.comp φ₁) (n : ℤ) (z : (fib φ₁).H n) :
    (fibProj φ₂).mapH n ((fibMap pA pB hsq).mapH n z) =
      pA.mapH n ((fibProj φ₁).mapH n z) :=
  LinearMap.congr_fun
    (show ((fibProj φ₂).mapH n).comp ((fibMap pA pB hsq).mapH n) =
        (pA.mapH n).comp ((fibProj φ₁).mapH n) by
      rw [← KChainMap.mapH_comp, fibMap_proj, KChainMap.mapH_comp]) z

/-- For any degreewise surjective chain map `φ : A → B`, `kerToFib φ : ker(φ) → Fib(φ)` is a
quasi-isomorphism! -/
theorem kerToFib_isQuasiIso {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hsurj : ∀ n, Function.Surjective (φ.f n)) :
    (kerToFib φ).IsQuasiIso := by
  intro n
  have h1 : (n - 1) + 1 = n := sub_add_cancel n 1
  have h2 : (n - 2) + 1 = n - 1 := by omega
  have hker_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (a : (ker φ).obj (n - 1)),
      ((ker φ).dEq hm a).1 = A.dEq hm a.1 := by
    intro m hm a; subst hm; rfl
  have hfib_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib φ).obj (n - 1)),
      (fib φ).dEq hm p =
        (A.dEq hm p.1,
         B.objEq (by omega) (φ.f (n - 1) p.1 - B.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  constructor
  · -- Injectivity on `H^n`
    intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set x0 := x₁ - x₂
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective ((ker φ).boundariesInCycles n) x0
    rw [← hx] at hEq ⊢
    change Submodule.Quotient.mk (p := (fib φ).boundariesInCycles n)
      (⟨(x.1.1, 0), by
        change (fib φ).d n ((kerToFib φ).f n x.1) = 0
        rw [(kerToFib φ).comm_apply n x.1, x.2, map_zero]⟩ : (fib φ).cycles n) = 0 at hEq
    rw [Submodule.Quotient.mk_eq_zero] at hEq
    obtain ⟨⟨a', b'⟩, hab⟩ : ((x.1.1, 0) : (fib φ).obj n) ∈ (fib φ).boundaries n := hEq
    rw [hfib_dEq n h1 (a', b')] at hab
    have ha : A.dEq h1 a' = x.1.1 := congrArg Prod.fst hab
    have hb : φ.f (n - 1) a' - B.dEq (sub_add_cancel (n - 1) 1) b' = 0 := by
      have h0 := congrArg Prod.snd hab
      simpa using h0
    obtain ⟨c, hc⟩ := hsurj (n - 1 - 1) b'
    have hker_mem : a' - A.dEq (sub_add_cancel (n - 1) 1) c ∈ LinearMap.ker (φ.f (n - 1)) := by
      rw [LinearMap.mem_ker, map_sub, ← φ.comm_dEq (sub_add_cancel (n - 1) 1) c, hc]
      exact hb
    rw [Submodule.Quotient.mk_eq_zero]
    let z : (ker φ).obj (n - 1) := ⟨a' - A.dEq (sub_add_cancel (n - 1) 1) c, hker_mem⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [hker_dEq n h1 z]
    change A.dEq h1 (a' - A.dEq (sub_add_cancel (n - 1) 1) c) = x.1.1
    rw [map_sub, ha]
    have hdd : A.dEq h1 (A.dEq (sub_add_cancel (n - 1) 1) c) = 0 := by
      have hstep : ∀ (k₁ k₂ : ℤ) (hk₁ : (n - 1 - 1) + 1 = k₁) (hk₂ : k₁ + 1 = k₂),
          A.dEq hk₂ (A.dEq hk₁ c) = 0 := by
        intro k₁ k₂ hk₁ hk₂; subst hk₁; subst hk₂; exact A.d_comp_d_apply (n - 1 - 1) c
      exact hstep (n - 1) n (sub_add_cancel (n - 1) 1) h1
    rw [hdd, sub_zero]
  · -- Surjectivity on `H^n`
    intro z
    induction z using Submodule.Quotient.induction_on with | H z =>
    rcases z with ⟨⟨a, b⟩, hz⟩
    have hda : A.d n a = 0 := congrArg Prod.fst hz
    have hφa : φ.f n a - B.dEq (sub_add_cancel n 1) b = 0 := by
      have h0 := congrArg Prod.snd hz
      exact (B.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact h0)
    obtain ⟨c, hc⟩ := hsurj (n - 1) b
    have hker_mem : a - A.dEq h1 c ∈ LinearMap.ker (φ.f n) := by
      rw [LinearMap.mem_ker, map_sub, ← φ.comm_dEq h1 c, hc]
      exact hφa
    have hcyc : (ker φ).d n ⟨a - A.dEq h1 c, hker_mem⟩ = 0 := by
      apply Subtype.ext
      change A.d n (a - A.dEq h1 c) = 0
      rw [map_sub, hda]
      have hdd : A.d n (A.dEq h1 c) = 0 := by
        have hstep : ∀ (k : ℤ) (hk : (n - 1) + 1 = k), A.d k (A.dEq hk c) = 0 := by
          intro k hk; subst hk; exact A.d_comp_d_apply (n - 1) c
        exact hstep n h1
      rw [hdd, sub_zero]
    refine ⟨(ker φ).mkH n ⟨a - A.dEq h1 c, hker_mem⟩ hcyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change ((a - A.dEq h1 c, 0) - (a, b) : (fib φ).obj n) ∈ (fib φ).boundaries n
    refine ⟨(-c, 0), ?_⟩
    rw [hfib_dEq n h1 (-c, 0)]
    refine Prod.ext ?_ ?_
    · change A.dEq h1 (-c) = (a - A.dEq h1 c) - a
      rw [map_neg]; abel
    · change B.objEq (by omega) (φ.f (n - 1) (-c) - B.dEq (sub_add_cancel (n - 1) 1) 0) = 0 - b
      simp [map_neg, hc]

/-- Inclusion chain map `Fib(f) → Fib(g ∘ f)` sending `(a, b) ↦ (a, g b)`. -/
def fibCompIncl {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C) :
    KChainMap (fib f) (fib (g.comp f)) :=
  fibMap (KChainMap.id A) g (by apply KChainMap.ext; intro n; rfl)

/-- Connecting map `H^n(Fib g) →ₗ[K] H^{n+1}(Fib f)` for composable chain maps `f : A → B`,
`g : B → C`, defined as `fibConnecting f (n + 1) ∘ fibProj g`. -/
def fibCompConnecting {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C)
    (n : ℤ) : (fib g).H n →ₗ[K] (fib f).H (n + 1) :=
  (fibConnecting f (n + 1)).comp
    ((B.H_equiv (add_sub_cancel_right n 1).symm).toLinearMap.comp ((fibProj g).mapH n))

/-- Helper: naturality of `fibCompIncl` in a 3×2 commuting diagram. -/
lemma fibCompIncl_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) :
    (fibCompIncl f₂ g₂).comp (fibMap pA pB h1) =
      (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
        KChainMap.comp_assoc])).comp (fibCompIncl f₁ g₁) := by
  apply KChainMap.ext; intro n
  refine LinearMap.ext fun x => Prod.ext rfl ?_
  exact LinearMap.congr_fun (congrArg (fun φ => φ.f (n - 1)) h2) x.2

/-- Helper: naturality of `fibCompMap` in a 3×2 commuting diagram. -/
lemma fibCompMap_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) :
    (fibCompMap f₂ g₂).comp
      (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
        KChainMap.comp_assoc])) =
      (fibMap pB pC h2).comp (fibCompMap f₁ g₁) := by
  apply KChainMap.ext; intro n
  refine LinearMap.ext fun x => Prod.ext ?_ rfl
  exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) h1) x.1

/-- Helper: naturality of `fibCompConnecting` in a 3×2 commuting diagram. -/
lemma fibCompConnecting_natural {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁) (n : ℤ) :
    ((fibMap pA pB h1).mapH (n + 1)).comp (fibCompConnecting f₁ g₁ n) =
      (fibCompConnecting f₂ g₂ n).comp ((fibMap pB pC h2).mapH n) := by
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, fibCompConnecting, LinearEquiv.coe_coe]
  have h1' := LinearMap.congr_fun (fibMap_connecting pA pB h1 (n + 1))
    (B₁.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g₁).mapH n z))
  simp only [LinearMap.comp_apply] at h1'
  rw [h1']
  congr 1
  have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (u : B₁.H i),
      pB.mapH j (B₁.H_equiv hij u) = B₂.H_equiv hij (pB.mapH i u) := by
    intro i j hij u; subst hij; rfl
  rw [hcomm_H n (n + 1 - 1) (add_sub_cancel_right n 1).symm,
      ← fibMap_proj_mapH pB pC h2 n z]

/-- Octahedral exactness at `H^n(Fib (g ∘ f))`. -/
theorem fibComp_exact_at_mid {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib (g.comp f)).H n) :
    (fibCompMap f g).mapH n z = 0 ↔
      ∃ x : (fib f).H n, (fibCompIncl f g).mapH n x = z := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  rcases z with ⟨⟨a, c⟩, hz⟩
  have hda : A.d n a = 0 := congrArg Prod.fst hz
  have hgf : g.f n (f.f n a) - C.dEq (sub_add_cancel n 1) c = 0 := by
    have h0 := congrArg Prod.snd hz
    exact (C.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact h0)
  have h1 : (n - 1) + 1 = n := sub_add_cancel n 1
  have hfibg_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib g).obj (n - 1)),
      (fib g).dEq hm p =
        (B.dEq hm p.1,
         C.objEq (by omega) (g.f (n - 1) p.1 - C.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  have hfibgf_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib (g.comp f)).obj (n - 1)),
      (fib (g.comp f)).dEq hm p =
        (A.dEq hm p.1,
         C.objEq (by omega) (g.f (n - 1) (f.f (n - 1) p.1) - C.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  constructor
  · intro h0
    change Submodule.Quotient.mk (⟨(f.f n a, c), _⟩ : (fib g).cycles n) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨⟨b', c'⟩, hbc⟩ : ((f.f n a, c) : (fib g).obj n) ∈ (fib g).boundaries n := h0
    rw [hfibg_dEq n h1 (b', c')] at hbc
    have hdb' : B.dEq h1 b' = f.f n a := congrArg Prod.fst hbc
    have hc' : g.f (n - 1) b' - C.dEq (sub_add_cancel (n - 1) 1) c' = c := by
      simpa using congrArg Prod.snd hbc
    have hx_cyc : (fib f).d n (a, b') = 0 := by
      refine Prod.ext hda ?_
      change B.objEq (add_sub_cancel_right n 1).symm (f.f n a - B.dEq h1 b') = 0
      rw [hdb', sub_self, map_zero]
    refine ⟨(fib f).mkH n (a, b') hx_cyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change ((a, g.f (n - 1) b') - (a, c) : (fib (g.comp f)).obj n) ∈ (fib (g.comp f)).boundaries n
    refine ⟨(0, -c'), ?_⟩
    rw [hfibgf_dEq n h1 (0, -c')]
    refine Prod.ext (by change A.dEq h1 0 = a - a; rw [map_zero, sub_self]) ?_
    change C.objEq (by omega)
        (g.f (n - 1) (f.f (n - 1) 0) - C.dEq (sub_add_cancel (n - 1) 1) (-c')) =
      g.f (n - 1) b' - c
    simp only [map_zero, map_neg, sub_neg_eq_add, zero_add, objEq_refl, LinearEquiv.refl_apply]
    exact eq_sub_of_add_eq (by rw [← hc']; abel)
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Submodule.Quotient.induction_on with | H x =>
    rcases x with ⟨⟨a', b'⟩, hx'⟩
    have hfa' : f.f n a' - B.dEq h1 b' = 0 :=
      (B.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact congrArg Prod.snd hx')
    change Submodule.Quotient.mk (⟨(f.f n a', g.f (n - 1) b'), _⟩ : (fib g).cycles n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨(b', 0), ?_⟩
    rw [hfibg_dEq n h1 (b', 0)]
    refine Prod.ext (sub_eq_zero.mp hfa').symm ?_
    simp

/-- Octahedral exactness at `H^n(Fib g)`. -/
theorem fibComp_exact_at_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (y : (fib g).H n) :
    fibCompConnecting f g n y = 0 ↔
      ∃ z : (fib (g.comp f)).H n, (fibCompMap f g).mapH n z = y := by
  constructor
  · intro h0
    have h0' : fibConnecting f (n + 1)
        (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y)) = 0 := h0
    obtain ⟨a_cls, ha_cls⟩ := (fib_exact_at_B f (n + 1) _).mp h0'
    have hfa : f.mapH n ((A.H_equiv (add_sub_cancel_right n 1)) a_cls) = (fibProj g).mapH n y := by
      have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : A.H i),
          f.mapH j (A.H_equiv hij u) = B.H_equiv hij (f.mapH i u) := by
        intro i j hij u; subst hij; rfl
      rw [hcomm (n + 1 - 1) n (add_sub_cancel_right n 1) a_cls, ha_cls]
      have hH_inv : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
          B.H_equiv hij.symm (B.H_equiv hij u) = u := by
        intro i j hij u; subst hij; rfl
      exact hH_inv n (n + 1 - 1) (add_sub_cancel_right n 1).symm _
    set a0 := A.H_equiv (add_sub_cancel_right n 1) a_cls
    have hgf0 : (g.comp f).mapH n a0 = 0 := by
      rw [KChainMap.mapH_comp, LinearMap.comp_apply, hfa]
      exact (fib_exact_at_A g n _).mpr ⟨y, rfl⟩
    obtain ⟨z₀, hz₀⟩ := (fib_exact_at_A (g.comp f) n a0).mp hgf0
    have hdiff : (fibProj g).mapH n (y - (fibCompMap f g).mapH n z₀) = 0 := by
      rw [map_sub]
      have hproj : ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
          (f.mapH n).comp ((fibProj (g.comp f)).mapH n) := by
        rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]
      have := LinearMap.congr_fun hproj z₀
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₀, hfa, sub_self]
    obtain ⟨c, hc⟩ := (fib_exact_at_fib g n _).mp hdiff
    refine ⟨z₀ + fibConnecting (g.comp f) n c, ?_⟩
    rw [map_add]
    have hconn := LinearMap.congr_fun
      (fibMap_connecting (φ₁ := g.comp f) (φ₂ := g) f (KChainMap.id C)
        (by apply KChainMap.ext; intro k; rfl) n) c
    simp only [LinearMap.comp_apply, KChainMap.mapH_id, LinearMap.id_apply] at hconn
    change (fibCompMap f g).mapH n (fibConnecting (g.comp f) n c) = fibConnecting g n c at hconn
    rw [hconn, hc, add_sub_cancel]
  · rintro ⟨z, hz⟩
    rw [← hz]
    change fibConnecting f (n + 1)
      (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n ((fibCompMap f g).mapH n z))) = 0
    have hproj : (fibProj g).mapH n ((fibCompMap f g).mapH n z) =
        f.mapH n ((fibProj (g.comp f)).mapH n z) := by
      have := LinearMap.congr_fun
        (show ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
            (f.mapH n).comp ((fibProj (g.comp f)).mapH n) by
          rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]) z
      exact this
    rw [hproj]
    refine (fib_exact_at_B f (n + 1) _).mpr ⟨A.H_equiv (add_sub_cancel_right n 1).symm
      ((fibProj (g.comp f)).mapH n z), ?_⟩
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : A.H i),
        f.mapH j (A.H_equiv hij u) = B.H_equiv hij (f.mapH i u) := by
      intro i j hij u; subst hij; rfl
    exact hcomm n (n + 1 - 1) (add_sub_cancel_right n 1).symm _

/-- Octahedral exactness at `H^{n+1}(Fib f)`. -/
theorem fibComp_exact_at_left {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (x : (fib f).H (n + 1)) :
    (fibCompIncl f g).mapH (n + 1) x = 0 ↔
      ∃ y : (fib g).H n, fibCompConnecting f g n y = x := by
  constructor
  · intro h0
    have hproj : (fibProj f).mapH (n + 1) x = 0 := by
      have hp : ((fibProj (g.comp f)).mapH (n + 1)).comp ((fibCompIncl f g).mapH (n + 1)) =
          (fibProj f).mapH (n + 1) := by
        rw [← KChainMap.mapH_comp, fibCompIncl, fibMap_proj, KChainMap.id_comp]
      have := LinearMap.congr_fun hp x
      simp only [LinearMap.comp_apply] at this
      rw [← this, h0, map_zero]
    obtain ⟨b, hb⟩ := (fib_exact_at_fib f (n + 1) x).mp hproj
    have hconn : fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) b) = 0 := by
      have hc := LinearMap.congr_fun
        (fibMap_connecting (φ₁ := f) (φ₂ := g.comp f) (KChainMap.id A) g
          (by apply KChainMap.ext; intro k; rfl) (n + 1)) b
      simp only [LinearMap.comp_apply] at hc
      change (fibCompIncl f g).mapH (n + 1) (fibConnecting f (n + 1) b) =
        fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) b) at hc
      rw [← hc, hb, h0]
    obtain ⟨a, ha⟩ := (fib_exact_at_B (g.comp f) (n + 1) _).mp hconn
    have hgb : g.mapH (n + 1 - 1) (b - f.mapH (n + 1 - 1) a) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← KChainMap.mapH_comp, ha, sub_self]
    have hgb' : g.mapH n (B.H_equiv (add_sub_cancel_right n 1) (b - f.mapH (n + 1 - 1) a)) = 0 := by
      have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
          g.mapH j (B.H_equiv hij u) = C.H_equiv hij (g.mapH i u) := by
        intro i j hij u; subst hij; rfl
      rw [hcomm (n + 1 - 1) n (add_sub_cancel_right n 1), hgb, map_zero]
    obtain ⟨y, hy⟩ := (fib_exact_at_A g n _).mp hgb'
    refine ⟨y, ?_⟩
    change fibConnecting f (n + 1) (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y)) = x
    have hH_inv : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
        B.H_equiv hij.symm (B.H_equiv hij u) = u := by
      intro i j hij u; subst hij; rfl
    rw [hy, hH_inv (n + 1 - 1) n (add_sub_cancel_right n 1), map_sub, hb]
    have hf0 : fibConnecting f (n + 1) (f.mapH (n + 1 - 1) a) = 0 :=
      (fib_exact_at_B f (n + 1) _).mpr ⟨a, rfl⟩
    rw [hf0, sub_zero]
  · rintro ⟨y, hy⟩
    rw [← hy]
    change (fibCompIncl f g).mapH (n + 1)
      (fibConnecting f (n + 1) (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y))) = 0
    have hc := LinearMap.congr_fun
      (fibMap_connecting (φ₁ := f) (φ₂ := g.comp f) (KChainMap.id A) g
        (by apply KChainMap.ext; intro k; rfl) (n + 1))
      (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y))
    simp only [LinearMap.comp_apply] at hc
    change (fibCompIncl f g).mapH (n + 1) (fibConnecting f (n + 1) _) =
      fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) _) at hc
    rw [hc]
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
        g.mapH j (B.H_equiv hij u) = C.H_equiv hij (g.mapH i u) := by
      intro i j hij u; subst hij; rfl
    rw [hcomm n (n + 1 - 1) (add_sub_cancel_right n 1).symm,
        (fib_exact_at_A g n _).mpr ⟨y, rfl⟩, map_zero, map_zero]

/-- **Octahedral 5-Lemma for Mapping Fibers:** In a commuting 3×2 diagram of chain complexes,
if `Fib(f₁) → Fib(f₂)` and `Fib(g₁) → Fib(g₂)` are quasi-isos, then
`Fib(g₁ ∘ f₁) → Fib(g₂ ∘ f₂)` is a quasi-iso! -/
theorem fibComp_five_lemma {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁)
    (hL : (fibMap pA pB h1).IsQuasiIso) (hR : (fibMap pB pC h2).IsQuasiIso) :
    (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
      KChainMap.comp_assoc])).IsQuasiIso := by
  set pM := fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
    KChainMap.comp_assoc])
  set pL := fibMap pA pB h1
  set pR := fibMap pB pC h2
  have hsqI : ∀ k, ((fibCompIncl f₂ g₂).mapH k).comp (pL.mapH k) =
      (pM.mapH k).comp ((fibCompIncl f₁ g₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, fibCompIncl_natural pA pB pC h1 h2, KChainMap.mapH_comp]
  have hsqM : ∀ k, ((fibCompMap f₂ g₂).mapH k).comp (pM.mapH k) =
      (pR.mapH k).comp ((fibCompMap f₁ g₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, fibCompMap_natural pA pB pC h1 h2, KChainMap.mapH_comp]
  have hsqC : ∀ k, (pL.mapH (k + 1)).comp (fibCompConnecting f₁ g₁ k) =
      (fibCompConnecting f₂ g₂ k).comp (pR.mapH k) :=
    fibCompConnecting_natural pA pB pC h1 h2
  intro n
  constructor
  · -- Injectivity
    intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set z := x₁ - x₂
    have hR0 : pR.mapH n ((fibCompMap f₁ g₁).mapH n z) = 0 := by
      have := LinearMap.congr_fun (hsqM n) z
      simp only [LinearMap.comp_apply] at this
      rw [← this, hEq, map_zero]
    have hM0 : (fibCompMap f₁ g₁).mapH n z = 0 := (hR n).1 (hR0.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := (fibComp_exact_at_mid f₁ g₁ n z).mp hM0
    have hI2 : (fibCompIncl f₂ g₂).mapH n (pL.mapH n x) = 0 := by
      have := LinearMap.congr_fun (hsqI n) x
      simp only [LinearMap.comp_apply] at this
      rw [this, hx, hEq]
    have hn : (n - 1) + 1 = n := sub_add_cancel n 1
    have hL0 : ∃ y₂ : (fib g₂).H (n - 1),
        (fib f₂).H_equiv hn (fibCompConnecting f₂ g₂ (n - 1) y₂) = pL.mapH n x := by
      have hcomm : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f₂).H m),
          (fibCompIncl f₂ g₂).mapH m u = 0 →
            ∃ y₂ : (fib g₂).H (n - 1), (fib f₂).H_equiv hm (fibCompConnecting f₂ g₂ (n - 1) y₂) = u := by
        intro m hm u hu; subst hm
        obtain ⟨y₂, hy₂⟩ := (fibComp_exact_at_left f₂ g₂ (n - 1) u).mp hu
        exact ⟨y₂, hy₂⟩
      exact hcomm n hn (pL.mapH n x) hI2
    obtain ⟨y₂, hy₂⟩ := hL0
    obtain ⟨y₁, hy₁⟩ := (hR (n - 1)).2 y₂
    have hx_eq : pL.mapH n x = pL.mapH n ((fib f₁).H_equiv hn (fibCompConnecting f₁ g₁ (n - 1) y₁)) := by
      rw [← hy₂, ← hy₁]
      have hcomm : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f₁).H ((n - 1) + 1)),
          pL.mapH m ((fib f₁).H_equiv hm u) = (fib f₂).H_equiv hm (pL.mapH ((n - 1) + 1) u) := by
        intro m hm u; subst hm; rfl
      rw [hcomm n hn]
      congr 1
      exact (LinearMap.congr_fun (hsqC (n - 1)) y₁).symm
    have hx' : x = (fib f₁).H_equiv hn (fibCompConnecting f₁ g₁ (n - 1) y₁) := (hL n).1 hx_eq
    rw [← hx, hx']
    have hzero : ∀ (m : ℤ) (hm : (n - 1) + 1 = m),
        (fibCompIncl f₁ g₁).mapH m ((fib f₁).H_equiv hm (fibCompConnecting f₁ g₁ (n - 1) y₁)) = 0 := by
      intro m hm; subst hm
      exact (fibComp_exact_at_left f₁ g₁ (n - 1) _).mpr ⟨y₁, rfl⟩
    exact hzero n hn
  · -- Surjectivity
    intro z₂
    obtain ⟨y₁, hy₁⟩ := (hR n).2 ((fibCompMap f₂ g₂).mapH n z₂)
    have hC2 : pL.mapH (n + 1) (fibCompConnecting f₁ g₁ n y₁) = 0 := by
      have := LinearMap.congr_fun (hsqC n) y₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hy₁]
      exact (fibComp_exact_at_right f₂ g₂ n _).mpr ⟨z₂, rfl⟩
    have hC1 : fibCompConnecting f₁ g₁ n y₁ = 0 := (hL (n + 1)).1 (hC2.trans (map_zero _).symm)
    obtain ⟨z₁, hz₁⟩ := (fibComp_exact_at_right f₁ g₁ n y₁).mp hC1
    have hdiff : (fibCompMap f₂ g₂).mapH n (z₂ - pM.mapH n z₁) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun (hsqM n) z₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₁, hy₁, sub_self]
    obtain ⟨x₂, hx₂⟩ := (fibComp_exact_at_mid f₂ g₂ n _).mp hdiff
    obtain ⟨x₁, hx₁⟩ := (hL n).2 x₂
    refine ⟨z₁ + (fibCompIncl f₁ g₁).mapH n x₁, ?_⟩
    rw [map_add]
    have := LinearMap.congr_fun (hsqI n) x₁
    simp only [LinearMap.comp_apply] at this
    rw [← this, hx₁, hx₂, add_sub_cancel]

/-- If `H^n(Fib f) = 0` and `H^{n+1}(Fib f) = 0`, then `fibCompMap f g` is bijective in degree `n`. -/
lemma fibCompMap_bijective_of_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective ((fibCompMap f g).mapH n) := by
  refine ⟨?_, fibCompMap_surjective_of_fib_vanish f g n h1⟩
  intro x₁ x₂ hEq
  rw [← sub_eq_zero] at hEq ⊢
  rw [← map_sub] at hEq
  obtain ⟨y, hy⟩ := (fibComp_exact_at_mid f g n (x₁ - x₂)).mp hEq
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [← hy, hy0, map_zero]

/-- If `H^n(Fib (g ∘ f)) = 0` and `H^{n-1}(Fib g) = 0`, then `H^n(Fib f) = 0`. -/
lemma fib_vanish_of_comp_and_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (hmid : Subsingleton ((fib (g.comp f)).H n))
    (hright : Subsingleton ((fib g).H (n - 1))) :
    Subsingleton ((fib f).H n) := by
  refine ⟨fun x₁ x₂ => ?_⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have h0 : (fibCompIncl f g).mapH n x = 0 := Subsingleton.elim _ _
  have hn : (n - 1) + 1 = n := sub_add_cancel n 1
  have haux : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f).H m),
      (fibCompIncl f g).mapH m u = 0 → u = 0 := by
    intro m hm u hu; subst hm
    obtain ⟨y, hy⟩ := (fibComp_exact_at_left f g (n - 1) u).mp hu
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [← hy, hy0, map_zero]
  exact haux n hn x h0

/-- If `H^n(Fib f) = 0` and `H^{n+1}(Fib f) = 0`, then `f.mapH n : H^n(A) → H^n(B)` is bijective! -/
lemma mapH_bijective_of_fib_vanish {A B : KComplex.{u, v} K}
    (f : KChainMap A B) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective (f.mapH n) := by
  constructor
  · intro a₁ a₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    obtain ⟨z, hz⟩ := (fib_exact_at_A f n (a₁ - a₂)).mp hEq
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [← hz, hz0, map_zero]
  · intro b
    have haux : ∀ (m : ℤ) (hm : m - 1 = n),
        Subsingleton ((fib f).H m) → ∃ a : A.H n, f.mapH n a = b := by
      intro m hm hsub; subst hm
      have hb0 : fibConnecting f m b = 0 := Subsingleton.elim _ _
      exact (fib_exact_at_B f m b).mp hb0
    exact haux (n + 1) (add_sub_cancel_right n 1) h1

end KComplex

/-! ## Part 2: Open Subschemes & Finite Affine Cover Operations -/

section OpenCovers

variable {K : Type u} [CommRing K]

/-- Every open subscheme of a separated scheme is separated. -/
instance isSeparated_opens {X : Scheme.{u}} [X.IsSeparated] (U : X.Opens) :
    U.toScheme.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from U.ι]; infer_instance⟩

/-- Convert a finite family of affine opens of `X` whose supremum is `U` into a
`FinAffineCover U.toScheme`. -/
def FinAffineCover.ofOpensFamily {X : Scheme.{u}} {U : X.Opens} {m : ℕ}
    (V : Fin m → X.Opens) (hVle : ∀ i, V i ≤ U) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = U) : FinAffineCover U.toScheme where
  m := m
  open_ i := U.ι ⁻¹ᵁ V i
  isAffine i := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hVle i)]
    exact hVaff i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i : Fin m, U.ι ⁻¹ᵁ V i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : U.ι x ∈ ⨆ i : Fin m, V i := by rw [hcov]; exact x.2
    rw [Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hi⟩

/-- Push a `FinAffineCover U.toScheme` forward to a family of affine opens of `X` inside `U`. -/
def FinAffineCover.toAmbient {X : Scheme.{u}} {U : X.Opens} (Cov : FinAffineCover U.toScheme) :
    Fin Cov.m → X.Opens :=
  fun i => U.ι ''ᵁ Cov.open_ i

lemma FinAffineCover.toAmbient_le {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) (i : Fin Cov.m) : Cov.toAmbient i ≤ U :=
  U.ι_image_le (Cov.open_ i)

lemma FinAffineCover.toAmbient_isAffine {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) (i : Fin Cov.m) : IsAffineOpen (Cov.toAmbient i) :=
  U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (Cov.isAffine i)

lemma FinAffineCover.toAmbient_iSup {X : Scheme.{u}} {U : X.Opens}
    (Cov : FinAffineCover U.toScheme) : ⨆ i : Fin Cov.m, Cov.toAmbient i = U := by
  apply Opens.ext; ext x
  change x ∈ ⨆ i : Fin Cov.m, U.ι ''ᵁ Cov.open_ i ↔ x ∈ U
  simp only [Opens.mem_iSup]
  constructor
  · rintro ⟨i, hx⟩; exact Cov.toAmbient_le i hx
  · intro hx
    have hmem : (⟨x, hx⟩ : U.toScheme) ∈ ⨆ i : Fin Cov.m, Cov.open_ i := by
      rw [Cov.covers]; trivial
    obtain ⟨i, hi⟩ : ∃ i : Fin Cov.m, (⟨x, hx⟩ : U.toScheme) ∈ Cov.open_ i :=
      TopologicalSpace.Opens.mem_iSup.mp hmem
    exact ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩

/-- Disjoint-union cover of two finite families of affine opens covering `U` and `V` (`U ⊔ V = W`). -/
def FinAffineCover.sumOpens {X : Scheme.{u}} {U V : X.Opens}
    (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    FinAffineCover (U ⊔ V).toScheme :=
  FinAffineCover.ofOpensFamily
    (Fin.append CovU.toAmbient CovV.toAmbient)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovU.toAmbient_le i).trans le_sup_left
      · rw [Fin.append_right]; exact (CovV.toAmbient_le j).trans le_sup_right)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovU.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append CovU.toAmbient CovV.toAmbient k ↔ x ∈ U ⊔ V
      simp only [Opens.mem_iSup, Opens.mem_sup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact Or.inl (CovU.toAmbient_le i hk)
        · rw [Fin.append_right] at hk; exact Or.inr (CovV.toAmbient_le j hk)
      · rintro (hx | hx)
        · have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
          exact ⟨Fin.castAdd CovV.m i, by rw [Fin.append_left]; exact hi⟩
        · have hx' : x ∈ ⨆ j, CovV.toAmbient j := by rw [CovV.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at hx'; obtain ⟨j, hj⟩ := hx'
          exact ⟨Fin.natAdd CovU.m j, by rw [Fin.append_right]; exact hj⟩)

/-- If `U` and `V` admit finite affine covers in a separated scheme `X`, so does `U ⊓ V`. -/
def FinAffineCover.interOpens {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    FinAffineCover (U ⊓ V).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun k : Fin (CovU.m * CovV.m) =>
      CovU.toAmbient (finProdFinEquiv.symm k).1 ⊓ CovV.toAmbient (finProdFinEquiv.symm k).2)
    (fun k => le_inf
      (inf_le_left.trans (CovU.toAmbient_le _))
      (inf_le_right.trans (CovV.toAmbient_le _)))
    (fun k => (CovU.toAmbient_isAffine _).inf (CovV.toAmbient_isAffine _))
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k : Fin (CovU.m * CovV.m),
          CovU.toAmbient (finProdFinEquiv.symm k).1 ⊓ CovV.toAmbient (finProdFinEquiv.symm k).2 ↔
        x ∈ U ⊓ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨k, h1, h2⟩
        exact ⟨CovU.toAmbient_le _ h1, CovV.toAmbient_le _ h2⟩
      · rintro ⟨hxU, hxV⟩
        have hU : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hxU
        have hV : x ∈ ⨆ j, CovV.toAmbient j := by rw [CovV.toAmbient_iSup]; exact hxV
        rw [Opens.mem_iSup] at hU hV
        obtain ⟨i, hi⟩ := hU
        obtain ⟨j, hj⟩ := hV
        refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
        · simpa using hi
        · simpa using hj)

/-- A single affine open `V` admits the 1-open cover `{⊤}` of `V.toScheme`. -/
def FinAffineCover.ofIsAffineOpen {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    FinAffineCover V.toScheme :=
  FinAffineCover.ofOpensFamily (fun _ : Fin 1 => V) (fun _ => le_refl V) (fun _ => hV)
    (by apply Opens.ext; ext x; simp)

end OpenCovers

/-! ## Part 3: Cover-Independent Supported Cohomology `H_dR_support` -/

section SupportedCohomology

variable {K : Type u} [CommRing K]

/-- Supported Čech–de Rham complex `Fib(j^* : C(CovX) → C(CovU))` for a compatible pair of
covers `(CovX, CovU, ρ, hρ)` along a `K`-morphism `j : U ⟶ X`. -/
def supportComplex {X U : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) :
    KComplex.{u, u} K :=
  KComplex.fib (pullbackChainMap hj CovU CovX ρ hρ)

/-- Helper: `pullbackChainMap` commutes with `refinementMap` whenever the refinement indices
intertwine (`rX ∘ ρ' = ρ ∘ rU`). -/
private lemma pullback_refinement_sq {X U : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX CovX' : FinAffineCover X) (CovU CovU' : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (ρ' : Fin CovU'.m → Fin CovX'.m) (hρ' : ∀ i, CovU'.open_ i ≤ j ⁻¹ᵁ CovX'.open_ (ρ' i))
    (rX : Fin CovX'.m → Fin CovX.m) (hrX : ∀ i, CovX'.open_ i ≤ CovX.open_ (rX i))
    (rU : Fin CovU'.m → Fin CovU.m) (hrU : ∀ i, CovU'.open_ i ≤ CovU.open_ (rU i))
    (hidx : rX ∘ ρ' = ρ ∘ rU) :
    (pullbackChainMap hj CovU' CovX' ρ' hρ').comp (refinementMap sX CovX CovX' rX hrX) =
      (refinementMap sU CovU CovU' rU hrU).comp (pullbackChainMap hj CovU CovX ρ hρ) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcomp_idx : rX ∘ (ρ' ∘ α) = ρ ∘ (rU ∘ α) := congrArg (· ∘ α) hidx
    change deRhamMap (secPullback hj _) p (deRhamMap (secPullback (Category.id_comp sX) _) p _) =
      deRhamMap (secPullback (Category.id_comp sU) _) p (deRhamMap (secPullback hj _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin CovX.m) (hγ : γ₁ = γ₂)
        (h1 : CovU'.inter α ≤ j ⁻¹ᵁ CovX'.inter (ρ' ∘ α))
        (h2 : CovX'.inter (ρ' ∘ α) ≤ (𝟙 X) ⁻¹ᵁ CovX.inter γ₁)
        (h3 : CovU'.inter α ≤ (𝟙 U) ⁻¹ᵁ CovU.inter (rU ∘ α))
        (h4 : CovU.inter (rU ∘ α) ≤ j ⁻¹ᵁ CovX.inter γ₂),
        deRhamMap ((secPullback hj h1).comp (secPullback (Category.id_comp sX) h2)) p (c p q h γ₁) =
        deRhamMap ((secPullback (Category.id_comp sU) h3).comp (secPullback hj h4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ h1 h2 h3 h4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (Scheme.Hom.appLE (𝟙 X) _ _ h2 ≫ j.appLE _ _ h1).hom a =
        (j.appLE _ _ h4 ≫ Scheme.Hom.appLE (𝟙 U) _ _ h3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have hfm : ∀ (f₁ f₂ : U ⟶ X) (hf : f₁ = f₂)
          (p1 : CovU'.inter α ≤ f₁ ⁻¹ᵁ CovX.inter γ₁)
          (p2 : CovU'.inter α ≤ f₂ ⁻¹ᵁ CovX.inter γ₁),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hf p1 p2; subst hf; rfl
      exact hfm _ _ (by simp) _ _
    exact haux _ _ hcomp_idx _ _ _ _

/-- Canonical refinement isomorphism between `supportComplex` for any two compatible cover pairs
`(CovX₁, CovU₁, ρ₁)` and `(CovX₂, CovU₂, ρ₂)` along `j : U ⟶ X`. -/
def supportCoverIso {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (n : ℤ) :
    (supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H n ≃ₗ[K]
      (supportComplex hj CovX₂ CovU₂ ρ₂ hρ₂).H n :=
  let CovX₁₂ := CovX₁.interCover CovX₂
  let CovU₁₂ := CovU₁.interCover CovU₂
  let ρ₁₂ : Fin CovU₁₂.m → Fin CovX₁₂.m := fun k =>
    let ab := finProdFinEquiv.symm k
    finProdFinEquiv (ρ₁ ab.1, ρ₂ ab.2)
  let hρ₁₂ : ∀ k, CovU₁₂.open_ k ≤ j ⁻¹ᵁ CovX₁₂.open_ (ρ₁₂ k) := fun k => by
    dsimp only [CovU₁₂, CovX₁₂, ρ₁₂, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨hρ₁ _ hx.1, hρ₂ _ hx.2⟩
  let hsq₁ := pullback_refinement_sq hj CovX₁ CovX₁₂ CovU₁ CovU₁₂ ρ₁ hρ₁ ρ₁₂ hρ₁₂
    (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂)
    (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂)
    (funext fun r => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  let hsq₂ := pullback_refinement_sq hj CovX₂ CovX₁₂ CovU₂ CovU₁₂ ρ₂ hρ₂ ρ₁₂ hρ₁₂
    (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂)
    (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂)
    (funext fun r => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  let q₁ := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
    (refinementMap sU CovU₁ CovU₁₂ (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
    hsq₁
    (refinementMap_isQuasiIso sX CovX₁ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sU CovU₁ CovU₁₂ _ _)
  let q₂ := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
    (refinementMap sU CovU₂ CovU₁₂ (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
    hsq₂
    (refinementMap_isQuasiIso sX CovX₂ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sU CovU₂ CovU₁₂ _ _)
  (q₁.equiv n).trans (q₂.equiv n).symm

/-- `supportCoverIso` intertwines `fibProj` with `coverIso` on the common refinement! -/
private lemma supportCoverIso_fibProj {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (n : ℤ) (z : (supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H n) :
    coverIso sX CovX₂ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n
          (supportCoverIso hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂ n z)) =
      coverIso sX CovX₁ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).mapH n z) := by
  let CovX₁₂ := CovX₁.interCover CovX₂
  let CovU₁₂ := CovU₁.interCover CovU₂
  let ρ₁₂ : Fin CovU₁₂.m → Fin CovX₁₂.m := fun k =>
    let ab := finProdFinEquiv.symm k
    finProdFinEquiv (ρ₁ ab.1, ρ₂ ab.2)
  let hρ₁₂ : ∀ k, CovU₁₂.open_ k ≤ j ⁻¹ᵁ CovX₁₂.open_ (ρ₁₂ k) := fun k => by
    dsimp only [CovU₁₂, CovX₁₂, ρ₁₂, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨hρ₁ _ hx.1, hρ₂ _ hx.2⟩
  let hsq₁ := pullback_refinement_sq hj CovX₁ CovX₁₂ CovU₁ CovU₁₂ ρ₁ hρ₁ ρ₁₂ hρ₁₂
    (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂)
    (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂)
    (funext fun r => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  let hsq₂ := pullback_refinement_sq hj CovX₂ CovX₁₂ CovU₂ CovU₁₂ ρ₂ hρ₂ ρ₁₂ hρ₁₂
    (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂)
    (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂)
    (funext fun r => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  let q₁ := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₁ CovX₁₂ (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
    (refinementMap sU CovU₁ CovU₁₂ (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
    hsq₁
    (refinementMap_isQuasiIso sX CovX₁ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sU CovU₁ CovU₁₂ _ _)
  let q₂ := KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₂ CovX₁₂ (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
    (refinementMap sU CovU₂ CovU₁₂ (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
    hsq₂
    (refinementMap_isQuasiIso sX CovX₂ CovX₁₂ _ _)
    (refinementMap_isQuasiIso sU CovU₂ CovU₁₂ _ _)
  let z0 : (KComplex.fib (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).H n := z
  let y := (q₂.equiv n).symm (q₁.equiv n z0)
  have hy : q₂.equiv n y = q₁.equiv n z0 := (q₂.equiv n).apply_symm_apply _
  have hp1 : (KComplex.fibProj (pullbackChainMap hj CovU₁₂ CovX₁₂ ρ₁₂ hρ₁₂)).mapH n
        (q₁.equiv n z0) =
      coverIso sX CovX₁ CovX₁₂ n
        ((KComplex.fibProj (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).mapH n z0) := by
    change (KComplex.fibProj _).mapH n ((KComplex.fibMap _ _ hsq₁).mapH n z0) = _
    rw [KComplex.fibMap_proj_mapH, refinementMap_mapH_eq_coverIso]; rfl
  have hp2 : (KComplex.fibProj (pullbackChainMap hj CovU₁₂ CovX₁₂ ρ₁₂ hρ₁₂)).mapH n
        (q₂.equiv n y) =
      coverIso sX CovX₂ CovX₁₂ n
        ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n y) := by
    change (KComplex.fibProj _).mapH n ((KComplex.fibMap _ _ hsq₂).mapH n y) = _
    rw [KComplex.fibMap_proj_mapH, refinementMap_mapH_eq_coverIso]; rfl
  change coverIso sX CovX₂ CovX₁₂ n
      ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n y) = _
  rw [← hp2, hy, hp1]

attribute [irreducible] supportCoverIso

/-- Canonical supported de Rham cohomology `H^n_{X \ U}(X, Ω•)` along `j : U ⟶ X`. -/
def H_dR_support {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) : Type u :=
  let CovX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX
  (supportComplex hj CovX hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec).H n

instance {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    AddCommGroup (H_dR_support hj hX hU n) := by
  unfold H_dR_support; infer_instance

instance {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    Module K (H_dR_support hj hX hU n) := by
  unfold H_dR_support; infer_instance

/-- Canonical isomorphism identifying `H^n(supportComplex hj CovX CovU ρ hρ)` with
`H_dR_support hj hX hU n` for ANY compatible cover pair `(CovX, CovU, ρ, hρ)`. -/
def H_dR_support_equiv {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) (n : ℤ) :
    (supportComplex hj CovX CovU ρ hρ).H n ≃ₗ[K] H_dR_support hj hX hU n :=
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  supportCoverIso hj CovX CovX₀ CovU hex.choose ρ hρ hex.choose_spec.choose hex.choose_spec.choose_spec n

/-- Forget-support linear map `H^n_{X \ U}(X, Ω•) →ₗ[K] H^n_{dR}(X/K)`. -/
def H_dR_support_to_H_dR {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    H_dR_support hj hX hU n →ₗ[K] H_dR sX hX n :=
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  (KComplex.fibProj (pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
    hex.choose_spec.choose_spec)).mapH n

/-- `H_dR_support_to_H_dR` commutes with `H_dR_support_equiv` and `H_dR_equiv` on ANY compatible
cover pair `(CovX, CovU, ρ, hρ)`. -/
lemma H_dR_support_to_H_dR_equiv {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) (n : ℤ)
    (z : (supportComplex hj CovX CovU ρ hρ).H n) :
    H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z) =
      H_dR_equiv sX hX CovX n ((KComplex.fibProj (pullbackChainMap hj CovU CovX ρ hρ)).mapH n z) := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  let CovX₁₂ := CovX.interCover CovX₀
  apply (coverIso sX CovX₀ CovX₁₂ n).injective
  have hL := supportCoverIso_fibProj hj CovX CovX₀ CovU hex.choose ρ hρ
    hex.choose_spec.choose hex.choose_spec.choose_spec n z
  have hEq : H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z) =
      (KComplex.fibProj (pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
        hex.choose_spec.choose_spec)).mapH n
        (supportCoverIso hj CovX CovX₀ CovU hex.choose ρ hρ
          hex.choose_spec.choose hex.choose_spec.choose_spec n z) := rfl
  rw [hEq, hL]
  have htr := LinearEquiv.congr_fun (coverIso_trans sX CovX CovX₀ CovX₁₂ n)
    ((KComplex.fibProj (pullbackChainMap hj CovU CovX ρ hρ)).mapH n z)
  change coverIso sX CovX CovX₁₂ n _ =
    coverIso sX CovX₀ CovX₁₂ n (coverIso sX CovX CovX₀ n _)
  exact htr.symm

/-- Pair exactness: `H_dR_pullback hj (H_dR_support_to_H_dR z) = 0`! -/
lemma H_dR_pullback_support_to_H_dR {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (z : H_dR_support hj hX hU n) :
    H_dR_pullback hj hU hX n (H_dR_support_to_H_dR hj hX hU n z) = 0 := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX₀
      hex.choose_spec.choose hex.choose_spec.choose_spec n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hsymm : (H_dR_equiv sX hX CovX₀ n).symm (H_dR_support_to_H_dR hj hX hU n z) =
      H_dR_support_to_H_dR hj hX hU n z := by
    have : H_dR_equiv sX hX CovX₀ n = LinearEquiv.refl K _ := coverIso_self sX CovX₀ n
    rw [this]; rfl
  rw [hsymm]
  have h0 : (pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
      hex.choose_spec.choose_spec).mapH n (H_dR_support_to_H_dR hj hX hU n z) = 0 :=
    (KComplex.fib_exact_at_A _ n _).mpr ⟨z, rfl⟩
  rw [h0, map_zero]

/-- If `H^n_{X \ U}(X) = 0` and `H^{n+1}_{X \ U}(X) = 0`, then
`H_dR_pullback hj : H^n_{dR}(X) → H^n_{dR}(U)` is BIJECTIVE! -/
theorem H_dR_pullback_bijective_of_support_vanish {X U : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hj hX hU n))
    (h1 : Subsingleton (H_dR_support hj hX hU (n + 1))) :
    Function.Bijective (H_dR_pullback hj hU hX n) := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX₀
      hex.choose_spec.choose hex.choose_spec.choose_spec n]
  have hbij : Function.Bijective
      ((pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
        hex.choose_spec.choose_spec).mapH n) :=
    KComplex.mapH_bijective_of_fib_vanish _ n h0 h1
  exact (H_dR_equiv sU hU hex.choose n).bijective.comp
    (hbij.comp (H_dR_equiv sX hX CovX₀ n).symm.bijective)

/-- Chain-level restriction map `supportComplex (jW ≫ jU) → supportComplex jW` on a triple of
compatible covers. -/
private def supportRestrictChainMap {X U W : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (CovX : FinAffineCover X) (CovU : FinAffineCover U) (CovW : FinAffineCover W)
    (ρU : Fin CovU.m → Fin CovX.m) (hρU : ∀ i, CovU.open_ i ≤ jU ⁻¹ᵁ CovX.open_ (ρU i))
    (ρW : Fin CovW.m → Fin CovU.m) (hρW : ∀ i, CovW.open_ i ≤ jW ⁻¹ᵁ CovU.open_ (ρW i)) :
    KChainMap
      (supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW)
        (fun i => (hρW i).trans (fun _ hx => hρU (ρW i) hx)))
      (supportComplex hjW CovU CovW ρW hρW) :=
  KComplex.fibMap
    (φ₁ := pullbackChainMap (f := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovW CovX (ρU ∘ ρW)
      (fun i => (hρW i).trans (fun _ hx => hρU (ρW i) hx)))
    (φ₂ := pullbackChainMap hjW CovW CovU ρW hρW)
    (pullbackChainMap hjU CovU CovX ρU hρU)
    (KChainMap.id (cechDeRhamComplex sW CovW))
    (by
      rw [KChainMap.id_comp]
      exact pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU)

/-- Closed-triple restriction map `H^n_{X \ W}(X) →ₗ[K] H^n_{U \ W}(U)` for `W ⟶ U ⟶ X`. -/
def H_dR_support_restrict {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ) :
    H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n →ₗ[K]
      H_dR_support hjW hU hW n :=
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  e2.toLinearMap ∘ₗ
    (supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW).mapH n ∘ₗ
    e1.symm.toLinearMap

/-- `H_dR_support_restrict` commutes with `H_dR_support_to_H_dR` and `H_dR_pullback jU`! -/
lemma H_dR_support_to_H_dR_restrict {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (z : H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n) :
    H_dR_support_to_H_dR hjW hU hW n (H_dR_support_restrict hjU hjW hX hU hW n z) =
      H_dR_pullback hjU hU hX n
        (H_dR_support_to_H_dR (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n z) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  let fComp := supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW
  set z' := e1.symm z
  have hz : e1 z' = z := e1.apply_symm_apply z
  have hres : H_dR_support_restrict hjU hjW hX hU hW n (e1 z') = e2 (fComp.mapH n z') := by
    change e2 (fComp.mapH n (e1.symm (e1 z'))) = e2 (fComp.mapH n z')
    rw [e1.symm_apply_apply]
  rw [← hz, hres,
      H_dR_support_to_H_dR_equiv hjW hU hW CovU CovW ρW hρW n,
      H_dR_support_to_H_dR_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
        CovX CovW (ρU ∘ ρW) hρWU n,
      H_dR_pullback_eq_pullbackChainMap hjU hU hX CovU CovX ρU hρU n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH (pullbackChainMap hjU CovU CovX ρU hρU)
    (KChainMap.id (cechDeRhamComplex sW CovW)) _ n z'

/-- **Closed-Triple Extension Isomorphism:** If `H^n_{X \ U}(X) = 0` and `H^{n+1}_{X \ U}(X) = 0`,
then `H_dR_support_restrict : H^n_{X \ W}(X) → H^n_{U \ W}(U)` is BIJECTIVE! -/
theorem H_dR_support_restrict_bijective {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hjU hX hU n))
    (h1 : Subsingleton (H_dR_support hjU hX hU (n + 1))) :
    Function.Bijective (H_dR_support_restrict hjU hjW hX hU hW n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  let fComp := supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW
  have h0' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).toEquiv h0
  have h1' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H (n + 1)) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU (n + 1)).toEquiv h1
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hbij := KComplex.fibCompMap_bijective_of_fib_vanish
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n h0' h1'
  have hbij' : Function.Bijective (fComp.mapH n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW))
        (hφ : (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ)
        (hsq : (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) =
          (KChainMap.id (cechDeRhamComplex sW CovW)).comp φ),
        Function.Bijective ((KComplex.fibMap (φ₁ := φ) (φ₂ := pullbackChainMap hjW CovW CovU ρW hρW)
          (pullbackChainMap hjU CovU CovX ρU hρU) (KChainMap.id (cechDeRhamComplex sW CovW)) hsq).mapH n) := by
      intro φ hφ hsq; subst hφ; exact hbij
    exact haux _ hcomp _
  change Function.Bijective (e2.toLinearMap ∘ₗ fComp.mapH n ∘ₗ e1.symm.toLinearMap)
  exact e2.bijective.comp (hbij'.comp e1.symm.bijective)

/-- **Closed-Triple Stratification Vanishing:** If `H^n_{X \ U}(X) = 0` and `H^n_{U \ W}(U) = 0`,
then `H^n_{X \ W}(X) = 0`! -/
theorem H_dR_support_vanish_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hXU : Subsingleton (H_dR_support hjU hX hU n))
    (hUW : Subsingleton (H_dR_support hjW hU hW n)) :
    Subsingleton (H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  have hXU' : Subsingleton ((supportComplex hjU CovX CovU ρU hρU).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).toEquiv hXU
  have hUW' : Subsingleton ((supportComplex hjW CovU CovW ρW hρW).H n) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n).toEquiv hUW
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hsub := KComplex.fib_comp_vanish_of_vanish
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n hXU' hUW'
  have hsub' : Subsingleton
      ((supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW) hρWU).H n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW)),
        (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ →
        Subsingleton ((KComplex.fib φ).H n) := by
      intro φ hφ; subst hφ; exact hsub
    exact haux _ hcomp
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
      CovX CovW (ρU ∘ ρW) hρWU n).symm.toEquiv hsub'

/-- Reverse closed-triple vanishing: if `H^n_{X \ W}(X) = 0` and `H^{n-1}_{U \ W}(U) = 0`,
then `H^n_{X \ U}(X) = 0`! -/
theorem H_dR_support_vanish_left_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hXW : Subsingleton (H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n))
    (hUW : Subsingleton (H_dR_support hjW hU hW (n - 1))) :
    Subsingleton (H_dR_support hjU hX hU n) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  have hXW' : Subsingleton
      ((supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW) hρWU).H n) :=
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
        CovX CovW (ρU ∘ ρW) hρWU n).toEquiv hXW
  have hUW' : Subsingleton ((supportComplex hjW CovU CovW ρW hρW).H (n - 1)) :=
    @Equiv.subsingleton _ _ (H_dR_support_equiv hjW hU hW CovU CovW ρW hρW (n - 1)).toEquiv hUW
  have hcomp := pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU
  have hXW'' : Subsingleton
      ((KComplex.fib ((pullbackChainMap hjW CovW CovU ρW hρW).comp
        (pullbackChainMap hjU CovU CovX ρU hρU))).H n) := by
    have haux : ∀ (φ : KChainMap (cechDeRhamComplex sX CovX) (cechDeRhamComplex sW CovW)),
        (pullbackChainMap hjW CovW CovU ρW hρW).comp (pullbackChainMap hjU CovU CovX ρU hρU) = φ →
        Subsingleton ((KComplex.fib φ).H n) →
        Subsingleton ((KComplex.fib ((pullbackChainMap hjW CovW CovU ρW hρW).comp
          (pullbackChainMap hjU CovU CovX ρU hρU))).H n) := by
      intro φ hφ hs; subst hφ; exact hs
    exact haux _ hcomp hXW'
  have hsub := KComplex.fib_vanish_of_comp_and_right
    (pullbackChainMap hjU CovU CovX ρU hρU) (pullbackChainMap hjW CovW CovU ρW hρW) n hXW'' hUW'
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv hjU hX hU CovX CovU ρU hρU n).symm.toEquiv hsub

/-- Direct cocycle constructor for `H_dR_support`: any cocycle `c` on `CovX` whose pullback to
`CovU` vanishes strictly defines a supported class `z ∈ H_dR_support hj hX hU n` whose
forget-support image in `H_dR` is `H_dR_equiv sX hX CovX n [c]`! -/
def H_dR_support_of_ker_cocycle {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (n : ℤ) (c : (cechDeRhamComplex sX CovX).obj n)
    (hc : (cechDeRhamComplex sX CovX).d n c = 0)
    (hker : (pullbackChainMap hj CovU CovX ρ hρ).f n c = 0) :
    H_dR_support hj hX hU n :=
  let c0 : (KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).obj n :=
    ⟨c, LinearMap.mem_ker.mpr hker⟩
  H_dR_support_equiv hj hX hU CovX CovU ρ hρ n
    ((KComplex.kerToFib (pullbackChainMap hj CovU CovX ρ hρ)).mapH n
      ((KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).mkH n c0 (Subtype.ext hc)))

lemma H_dR_support_to_H_dR_of_ker_cocycle {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (n : ℤ) (c : (cechDeRhamComplex sX CovX).obj n)
    (hc : (cechDeRhamComplex sX CovX).d n c = 0)
    (hker : (pullbackChainMap hj CovU CovX ρ hρ).f n c = 0) :
    H_dR_support_to_H_dR hj hX hU n
        (H_dR_support_of_ker_cocycle hj hX hU CovX CovU ρ hρ n c hc hker) =
      H_dR_equiv sX hX CovX n ((cechDeRhamComplex sX CovX).mkH n c hc) := by
  let c0 : (KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).obj n :=
    ⟨c, LinearMap.mem_ker.mpr hker⟩
  let z0 : (supportComplex hj CovX CovU ρ hρ).H n :=
    (KComplex.kerToFib (pullbackChainMap hj CovU CovX ρ hρ)).mapH n
      ((KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).mkH n c0 (Subtype.ext hc))
  change H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z0) = _
  rw [H_dR_support_to_H_dR_equiv hj hX hU CovX CovU ρ hρ n z0]
  rfl

/-- **Iso Invariance:** If `j : U ⟶ X` is an isomorphism (e.g. `U = ⊤`), then
`H_dR_support hj hX hU n` vanishes in every degree `n`! -/
theorem H_dR_support_vanish_of_isIso {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} [IsIso j] (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    Subsingleton (H_dR_support hj hX hU n) := by
  let CovX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX
  let φ := pullbackChainMap hj hex.choose CovX hex.choose_spec.choose hex.choose_spec.choose_spec
  have hinv : inv j ≫ sU = sX := by
    rw [← hj, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hqis : φ.IsQuasiIso := by
    intro d
    have hbi : Function.Bijective (H_dR_pullback hj hU hX d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hX hU d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hX hU d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have hcomp : inv j ≫ j = 𝟙 X := IsIso.inv_hom_id j
        have haux : ∀ (g : X ⟶ X) (hg : g = 𝟙 X) (hgs : g ≫ sX = sX),
            H_dR_pullback hgs hX hX d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (inv j ≫ j) hcomp _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have hcomp : j ≫ inv j = 𝟙 U := IsIso.hom_inv_id j
        have haux : ∀ (g : U ⟶ U) (hg : g = 𝟙 U) (hgs : g ≫ sU = sU),
            H_dR_pullback hgs hU hU d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (j ≫ inv j) hcomp _
    rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX
        hex.choose_spec.choose hex.choose_spec.choose_spec d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sU hU hex.choose d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX hX CovX d).symm.bijective).mp h1
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  set z := x - y
  have hproj0 : (KComplex.fibProj φ).mapH n z = 0 :=
    (hqis n).1 (by
      rw [map_zero]
      exact (KComplex.fib_exact_at_A φ n _).mpr ⟨z, rfl⟩)
  obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ n z).mp hproj0
  obtain ⟨a, ha⟩ := (hqis (n - 1)).2 b
  rw [← hb]
  exact (KComplex.fib_exact_at_B φ n b).mpr ⟨a, ha⟩

/-- **Scheme-Isomorphism Invariance of Supported Cohomology:** Given scheme isomorphisms
`eX : X₁ ≅ X₂` and `eU : U₁ ≅ U₂` intertwining `j₁ : U₁ ⟶ X₁` and `j₂ : U₂ ⟶ X₂` over `Spec K`,
`H_dR_support j₁ n ≃ₗ[K] H_dR_support j₂ n`. -/
def H_dR_support_iso {X₁ X₂ U₁ U₂ : Scheme.{u}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ) :
    H_dR_support hj₂ hX₂ hU₂ n ≃ₗ[K] H_dR_support hj₁ hX₁ hU₁ n :=
  let CovX₂ := Classical.choice hX₂
  let exU₂ := FinAffineCover.exists_refining_preimage hU₂ j₂ CovX₂
  let CovU₂ := exU₂.choose
  let ρ₂ := exU₂.choose_spec.choose
  let hρ₂ := exU₂.choose_spec.choose_spec
  -- Pull back `CovX₂` along `eX.hom` and `CovU₂` along `eU.hom` (isos preserve `IsAffineOpen`!):
  let CovX₁ : FinAffineCover X₁ :=
    { m := CovX₂.m
      open_ := fun i => eX.hom ⁻¹ᵁ CovX₂.open_ i
      isAffine := fun i => by
        rw [← eX.hom.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf]
        have hrange : eX.hom.opensRange = ⊤ := by
          apply Opens.ext; ext x
          change x ∈ Set.range eX.hom ↔ True
          exact ⟨fun _ => trivial, fun _ => ⟨eX.inv x, by
            rw [← Scheme.Hom.comp_apply, eX.inv_hom_id]; rfl⟩⟩
        rw [hrange, top_inf_eq]
        exact CovX₂.isAffine i
      covers := by
        apply Opens.ext; ext x
        change x ∈ ⨆ i, eX.hom ⁻¹ᵁ CovX₂.open_ i ↔ True
        simp only [Opens.mem_iSup, iff_true]
        have hx : eX.hom x ∈ ⨆ i, CovX₂.open_ i := by rw [CovX₂.covers]; trivial
        rw [Opens.mem_iSup] at hx; exact hx }
  let CovU₁ : FinAffineCover U₁ :=
    { m := CovU₂.m
      open_ := fun i => eU.hom ⁻¹ᵁ CovU₂.open_ i
      isAffine := fun i => by
        rw [← eU.hom.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf]
        have hrange : eU.hom.opensRange = ⊤ := by
          apply Opens.ext; ext x
          change x ∈ Set.range eU.hom ↔ True
          exact ⟨fun _ => trivial, fun _ => ⟨eU.inv x, by
            rw [← Scheme.Hom.comp_apply, eU.inv_hom_id]; rfl⟩⟩
        rw [hrange, top_inf_eq]
        exact CovU₂.isAffine i
      covers := by
        apply Opens.ext; ext x
        change x ∈ ⨆ i, eU.hom ⁻¹ᵁ CovU₂.open_ i ↔ True
        simp only [Opens.mem_iSup, iff_true]
        have hx : eU.hom x ∈ ⨆ i, CovU₂.open_ i := by rw [CovU₂.covers]; trivial
        rw [Opens.mem_iSup] at hx; exact hx }
  let hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₂ i) := fun i x hx => by
    change eX.hom (j₁ x) ∈ CovX₂.open_ (ρ₂ i)
    have hpt : eX.hom (j₁ x) = j₂ (eU.hom x) := by
      rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
    rw [hpt]
    exact hρ₂ i hx
  let pX := pullbackChainMap heX CovX₁ CovX₂ id (fun _ => le_refl _)
  let pU := pullbackChainMap heU CovU₁ CovU₂ id (fun _ => le_refl _)
  have hpX_qis : pX.IsQuasiIso := fun d => by
    have hinv : eX.inv ≫ sX₁ = sX₂ := by
      rw [← heX, ← Category.assoc, eX.inv_hom_id, Category.id_comp]
    have hbi : Function.Bijective (H_dR_pullback heX hX₁ hX₂ d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hX₂ hX₁ d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hX₂ hX₁ d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : X₂ ⟶ X₂) (hg : g = 𝟙 X₂) (hgs : g ≫ sX₂ = sX₂),
            H_dR_pullback hgs hX₂ hX₂ d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eX.inv ≫ eX.hom) eX.inv_hom_id _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : X₁ ⟶ X₁) (hg : g = 𝟙 X₁) (hgs : g ≫ sX₁ = sX₁),
            H_dR_pullback hgs hX₁ hX₁ d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eX.hom ≫ eX.inv) eX.hom_inv_id _
    rw [H_dR_pullback_eq_pullbackChainMap heX hX₁ hX₂ CovX₁ CovX₂ id (fun _ => le_refl _) d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sX₁ hX₁ CovX₁ d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX₂ hX₂ CovX₂ d).symm.bijective).mp h1
  have hpU_qis : pU.IsQuasiIso := fun d => by
    have hinv : eU.inv ≫ sU₁ = sU₂ := by
      rw [← heU, ← Category.assoc, eU.inv_hom_id, Category.id_comp]
    have hbi : Function.Bijective (H_dR_pullback heU hU₁ hU₂ d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hU₂ hU₁ d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hU₂ hU₁ d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : U₂ ⟶ U₂) (hg : g = 𝟙 U₂) (hgs : g ≫ sU₂ = sU₂),
            H_dR_pullback hgs hU₂ hU₂ d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eU.inv ≫ eU.hom) eU.inv_hom_id _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : U₁ ⟶ U₁) (hg : g = 𝟙 U₁) (hgs : g ≫ sU₁ = sU₁),
            H_dR_pullback hgs hU₁ hU₁ d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eU.hom ≫ eU.inv) eU.hom_inv_id _
    rw [H_dR_pullback_eq_pullbackChainMap heU hU₁ hU₂ CovU₁ CovU₂ id (fun _ => le_refl _) d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sU₁ hU₁ CovU₁ d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sU₂ hU₂ CovU₂ d).symm.bijective).mp h1
  have hsq_chain : (pullbackChainMap hj₁ CovU₁ CovX₁ ρ₂ hρ₁).comp pX =
      pU.comp (pullbackChainMap hj₂ CovU₂ CovX₂ ρ₂ hρ₂) := by
    apply KChainMap.ext; intro d; cases d with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat deg =>
      refine LinearMap.ext fun c => ?_; funext p q h α
      change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
        deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
      rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
      refine congrArg (fun φ => deRhamMap φ p _) ?_
      ext a
      change (eX.hom.appLE _ _ _ ≫ j₁.appLE _ _ _).hom a =
        (j₂.appLE _ _ _ ≫ eU.hom.appLE _ _ _).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have haux : ∀ (f₁ f₂ : U₁ ⟶ X₂) (hf : f₁ = f₂)
          (p1 : CovU₁.inter α ≤ f₁ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α))
          (p2 : CovU₁.inter α ≤ f₂ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α)),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hf p1 p2; subst hf; rfl
      exact haux _ _ hsq.symm _ _
  let q := KComplex.fibMap_isQuasiIso pX pU hsq_chain hpX_qis hpU_qis
  (H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n).symm.trans
    ((q.equiv n).trans (H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₂ hρ₁ n))

end SupportedCohomology

/-! ## Part 4: Zariski Excision & Supported Mayer–Vietoris -/

section Excision

variable {K : Type u} [CommRing K]

/-- For an open immersion `U.ι : ↑U ⟶ X` and `W : X.Opens` with `W ≤ U`, `secPullback` along
`U.ι` from `W` to `U.ι ⁻¹ᵁ W` is an isomorphism of `K`-algebras! -/
private def openImmersionSecEquiv {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a
    rw [Scheme.Opens.ι_appLE]
    rfl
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

/-- Consequently, `deRhamMap` of `secPullback` along `U.ι` from `W ≤ U` to `U.ι ⁻¹ᵁ W` is
bijective! -/
private lemma deRhamMap_openImmersion_bijective {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U) (p : ℕ) :
    Function.Bijective
      (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))) p) := by
  let e := openImmersionSecEquiv sX U W hWU
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have h := congrArg (deRhamMap e.symm.toAlgHom p) hEq
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₁ =
      ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₂ at h
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at h
    exact h
  · intro y
    refine ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) y = y
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]; rfl

/-- A compatible cover quadruple for Excision on `X` with opens `U, V : X.Opens`:
covers of `X`, `U`, `V`, `U ⊓ V` with strictly commuting refinement indices `πV ∘ ρV = ρX ∘ πUV`. -/
structure ExcisionCoverQuad {X : Scheme.{u}} (U V : X.Opens) where
  CovX : FinAffineCover X
  CovU : FinAffineCover U.toScheme
  CovV : FinAffineCover V.toScheme
  CovUV : FinAffineCover (U ⊓ V).toScheme
  ρX : Fin CovU.m → Fin CovX.m
  hρX : ∀ i, CovU.open_ i ≤ U.ι ⁻¹ᵁ CovX.open_ (ρX i)
  ρV : Fin CovUV.m → Fin CovV.m
  hρV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV.open_ (ρV i)
  πV : Fin CovV.m → Fin CovX.m
  hπV : ∀ i, CovV.open_ i ≤ V.ι ⁻¹ᵁ CovX.open_ (πV i)
  πUV : Fin CovUV.m → Fin CovU.m
  hπUV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ CovU.open_ (πUV i)
  hidx : πV ∘ ρV = ρX ∘ πUV

/-- Strictly commuting square induced by an `ExcisionCoverQuad`. -/
lemma ExcisionCoverQuad.comm_sq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) :
    (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV).comp
      (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV) =
    (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV).comp
      (pullbackChainMap (f := U.ι) (sY := sX) rfl Q.CovU Q.CovX Q.ρX Q.hρX) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat deg =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
      deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have hα : (Q.πV ∘ Q.ρV) ∘ α = (Q.ρX ∘ Q.πUV) ∘ α := congrArg (· ∘ α) Q.hidx
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin Q.CovX.m) (hγ : γ₁ = γ₂)
        (q1 : Q.CovUV.inter α ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ Q.CovV.inter (Q.ρV ∘ α))
        (q2 : Q.CovV.inter (Q.ρV ∘ α) ≤ V.ι ⁻¹ᵁ Q.CovX.inter γ₁)
        (q3 : Q.CovUV.inter α ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ Q.CovU.inter (Q.πUV ∘ α))
        (q4 : Q.CovU.inter (Q.πUV ∘ α) ≤ U.ι ⁻¹ᵁ Q.CovX.inter γ₂),
        deRhamMap ((secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) q1).comp
          (secPullback (f := V.ι) (sY := sX) rfl q2)) p (c p q h γ₁) =
        deRhamMap ((secPullback (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) q3).comp
          (secPullback (f := U.ι) (sY := sX) rfl q4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ q1 q2 q3 q4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (V.ι.appLE _ _ q2 ≫ (X.homOfLE inf_le_right).appLE _ _ q1).hom a =
        (U.ι.appLE _ _ q4 ≫ (X.homOfLE inf_le_left).appLE _ _ q3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have h1 : X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ V.ι = (U ⊓ V).ι := Scheme.homOfLE_ι X _
      have h2 : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι = (U ⊓ V).ι := Scheme.homOfLE_ι X _
      have hf : ∀ (f₁ f₂ : (U ⊓ V).toScheme ⟶ X) (hfeq : f₁ = f₂)
          (r1 : Q.CovUV.inter α ≤ f₁ ⁻¹ᵁ Q.CovX.inter γ₁)
          (r2 : Q.CovUV.inter α ≤ f₂ ⁻¹ᵁ Q.CovX.inter γ₁),
          (f₁.appLE _ _ r1).hom a = (f₂.appLE _ _ r2).hom a := by
        intro f₁ f₂ hfeq r1 r2; subst hfeq; rfl
      exact hf _ _ (h1.trans h2.symm) _ _
    exact haux _ _ hα _ _ _ _

/-- The excision chain map `Fib(C(CovX) → C(CovU)) → Fib(C(CovV) → C(CovUV))` of a quadruple. -/
def ExcisionCoverQuad.map {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) :
    KChainMap
      (supportComplex (j := U.ι) (sX := sX) rfl Q.CovX Q.CovU Q.ρX Q.hρX)
      (supportComplex (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovV Q.CovUV Q.ρV Q.hρV) :=
  KComplex.fibMap
    (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV)
    (Q.comm_sq sX)

/-- Common refinement of two `ExcisionCoverQuad`s. -/
def ExcisionCoverQuad.inter {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (Q₁ Q₂ : ExcisionCoverQuad U V) : ExcisionCoverQuad U V where
  CovX := Q₁.CovX.interCover Q₂.CovX
  CovU := Q₁.CovU.interCover Q₂.CovU
  CovV := Q₁.CovV.interCover Q₂.CovV
  CovUV := Q₁.CovUV.interCover Q₂.CovUV
  ρX k := finProdFinEquiv (Q₁.ρX (finProdFinEquiv.symm k).1, Q₂.ρX (finProdFinEquiv.symm k).2)
  hρX k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hρX _ hx.1, Q₂.hρX _ hx.2⟩
  ρV k := finProdFinEquiv (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2)
  hρV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hρV _ hx.1, Q₂.hρV _ hx.2⟩
  πV k := finProdFinEquiv (Q₁.πV (finProdFinEquiv.symm k).1, Q₂.πV (finProdFinEquiv.symm k).2)
  hπV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hπV _ hx.1, Q₂.hπV _ hx.2⟩
  πUV k := finProdFinEquiv (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2)
  hπUV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hπUV _ hx.1, Q₂.hπUV _ hx.2⟩
  hidx := by
    funext k
    change finProdFinEquiv (Q₁.πV (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2))).1,
      Q₂.πV (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2))).2) =
      finProdFinEquiv (Q₁.ρX (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2))).1,
      Q₂.ρX (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2))).2)
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Prod.ext (congrFun Q₁.hidx (finProdFinEquiv.symm k).1)
      (congrFun Q₂.hidx (finProdFinEquiv.symm k).2)

/-- Being a quasi-isomorphism for `Q.map sX` is independent of the choice of `ExcisionCoverQuad`! -/
lemma ExcisionCoverQuad.isQuasiIso_iff {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (Q₁ Q₂ : ExcisionCoverQuad U V) :
    (Q₁.map sX).IsQuasiIso ↔ (Q₂.map sX).IsQuasiIso := by
  let Q₁₂ := Q₁.inter Q₂
  -- Helper: refinement from `Q` to `Q'` along commuting index projections gives a commuting square of `fibMap`s!
  have href : ∀ (Q Q' : ExcisionCoverQuad U V)
      (rX : Fin Q'.CovX.m → Fin Q.CovX.m) (hrX : ∀ i, Q'.CovX.open_ i ≤ Q.CovX.open_ (rX i))
      (rU : Fin Q'.CovU.m → Fin Q.CovU.m) (hrU : ∀ i, Q'.CovU.open_ i ≤ Q.CovU.open_ (rU i))
      (rV : Fin Q'.CovV.m → Fin Q.CovV.m) (hrV : ∀ i, Q'.CovV.open_ i ≤ Q.CovV.open_ (rV i))
      (rUV : Fin Q'.CovUV.m → Fin Q.CovUV.m) (hrUV : ∀ i, Q'.CovUV.open_ i ≤ Q.CovUV.open_ (rUV i))
      (h1 : rX ∘ Q'.ρX = Q.ρX ∘ rU) (h2 : rV ∘ Q'.ρV = Q.ρV ∘ rUV)
      (h3 : rX ∘ Q'.πV = Q.πV ∘ rV) (h4 : rU ∘ Q'.πUV = Q.πUV ∘ rUV),
      (Q.map sX).IsQuasiIso ↔ (Q'.map sX).IsQuasiIso := by
    intro Q Q' rX hrX rU hrU rV hrV rUV hrUV h1 h2 h3 h4
    have hsq_pull : ∀ {Y₁ Y₂ : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (CommRingCat.of K)}
        {s₂ : Y₂ ⟶ Spec (CommRingCat.of K)} {f : Y₁ ⟶ Y₂} (hf : f ≫ s₂ = s₁)
        (C₁ C₁' : FinAffineCover Y₁) (C₂ C₂' : FinAffineCover Y₂)
        (ρ : Fin C₁.m → Fin C₂.m) (hρ : ∀ i, C₁.open_ i ≤ f ⁻¹ᵁ C₂.open_ (ρ i))
        (ρ' : Fin C₁'.m → Fin C₂'.m) (hρ' : ∀ i, C₁'.open_ i ≤ f ⁻¹ᵁ C₂'.open_ (ρ' i))
        (a₁ : Fin C₁'.m → Fin C₁.m) (ha₁ : ∀ i, C₁'.open_ i ≤ C₁.open_ (a₁ i))
        (a₂ : Fin C₂'.m → Fin C₂.m) (ha₂ : ∀ i, C₂'.open_ i ≤ C₂.open_ (a₂ i))
        (ha : a₂ ∘ ρ' = ρ ∘ a₁),
        (pullbackChainMap hf C₁' C₂' ρ' hρ').comp (refinementMap s₂ C₂ C₂' a₂ ha₂) =
        (refinementMap s₁ C₁ C₁' a₁ ha₁).comp (pullbackChainMap hf C₁ C₂ ρ hρ) := by
      intro Y₁ Y₂ s₁ s₂ f hf C₁ C₁' C₂ C₂' ρ hρ ρ' hρ' a₁ ha₁ a₂ ha₂ ha
      apply KChainMap.ext; intro d; cases d with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat deg =>
        refine LinearMap.ext fun c => ?_; funext p q h α
        change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
          deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
        rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
        have hα : (a₂ ∘ ρ') ∘ α = (ρ ∘ a₁) ∘ α := congrArg (· ∘ α) ha
        have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin C₂.m) (hγ : γ₁ = γ₂)
            (q1 : C₁'.inter α ≤ f ⁻¹ᵁ C₂'.inter (ρ' ∘ α))
            (q2 : C₂'.inter (ρ' ∘ α) ≤ (𝟙 Y₂) ⁻¹ᵁ C₂.inter γ₁)
            (q3 : C₁'.inter α ≤ (𝟙 Y₁) ⁻¹ᵁ C₁.inter (a₁ ∘ α))
            (q4 : C₁.inter (a₁ ∘ α) ≤ f ⁻¹ᵁ C₂.inter γ₂),
            deRhamMap ((secPullback hf q1).comp (secPullback (Category.id_comp s₂) q2)) p (c p q h γ₁) =
            deRhamMap ((secPullback (Category.id_comp s₁) q3).comp (secPullback hf q4)) p (c p q h γ₂) := by
          intro γ₁ γ₂ hγ q1 q2 q3 q4; subst hγ
          refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
          ext a
          change (Scheme.Hom.appLE (𝟙 Y₂) _ _ q2 ≫ f.appLE _ _ q1).hom a =
            (f.appLE _ _ q4 ≫ Scheme.Hom.appLE (𝟙 Y₁) _ _ q3).hom a
          rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
          have hfm : ∀ (f₁ f₂ : Y₁ ⟶ Y₂) (hfeq : f₁ = f₂)
              (p1 : C₁'.inter α ≤ f₁ ⁻¹ᵁ C₂.inter γ₁)
              (p2 : C₁'.inter α ≤ f₂ ⁻¹ᵁ C₂.inter γ₁),
              (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
            intro f₁ f₂ hfeq p1 p2; subst hfeq; rfl
          exact hfm _ _ (by simp) _ _
        exact haux _ _ hα _ _ _ _
    let rL := KComplex.fibMap (refinementMap sX Q.CovX Q'.CovX rX hrX)
      (refinementMap (U.ι ≫ sX) Q.CovU Q'.CovU rU hrU)
      (hsq_pull rfl Q.CovU Q'.CovU Q.CovX Q'.CovX Q.ρX Q.hρX Q'.ρX Q'.hρX rU hrU rX hrX h1)
    let rR := KComplex.fibMap (refinementMap (V.ι ≫ sX) Q.CovV Q'.CovV rV hrV)
      (refinementMap ((U ⊓ V).ι ≫ sX) Q.CovUV Q'.CovUV rUV hrUV)
      (hsq_pull (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q'.CovUV Q.CovV Q'.CovV
        Q.ρV Q.hρV Q'.ρV Q'.hρV rUV hrUV rV hrV h2)
    have hrL_qis : rL.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso sX Q.CovX Q'.CovX rX hrX)
      (refinementMap_isQuasiIso (U.ι ≫ sX) Q.CovU Q'.CovU rU hrU)
    have hrR_qis : rR.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso (V.ι ≫ sX) Q.CovV Q'.CovV rV hrV)
      (refinementMap_isQuasiIso ((U ⊓ V).ι ≫ sX) Q.CovUV Q'.CovUV rUV hrUV)
    have hsq_fib : (Q'.map sX).comp rL = rR.comp (Q.map sX) := by
      have hVsq := hsq_pull (s₁ := V.ι ≫ sX) (s₂ := sX) rfl
        Q.CovV Q'.CovV Q.CovX Q'.CovX Q.πV Q.hπV Q'.πV Q'.hπV rV hrV rX hrX h3
      have hUVsq := hsq_pull (s₁ := (U ⊓ V).ι ≫ sX) (s₂ := U.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        Q.CovUV Q'.CovUV Q.CovU Q'.CovU Q.πUV Q.hπUV Q'.πUV Q'.hπUV rUV hrUV rU hrU h4
      apply KChainMap.ext; intro d
      refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hVsq) p.1
      · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hUVsq) p.2
    constructor
    · intro hQ n
      have hcomp : (Q'.map sX).mapH n ∘ rL.mapH n = rR.mapH n ∘ (Q.map sX).mapH n :=
        congrArg DFunLike.coe ((KChainMap.mapH_comp (Q'.map sX) rL n).symm.trans
          ((congrArg (fun φ => φ.mapH n) hsq_fib).trans (KChainMap.mapH_comp rR (Q.map sX) n)))
      exact (Function.Bijective.of_comp_iff _ (hrL_qis n)).mp
        (hcomp ▸ (hrR_qis n).comp (hQ n))
    · intro hQ' n
      have hcomp : rR.mapH n ∘ (Q.map sX).mapH n = (Q'.map sX).mapH n ∘ rL.mapH n :=
        congrArg DFunLike.coe ((KChainMap.mapH_comp rR (Q.map sX) n).symm.trans
          ((congrArg (fun φ => φ.mapH n) hsq_fib.symm).trans (KChainMap.mapH_comp (Q'.map sX) rL n)))
      exact (Function.Bijective.of_comp_iff' (hrR_qis n) _).mp
        (hcomp ▸ (hQ' n).comp (hrL_qis n))
  have h1 := href Q₁ Q₁₂ (Q₁.CovX.interCoverLeft Q₂.CovX) (Q₁.CovX.interCoverLeft_le Q₂.CovX)
    (Q₁.CovU.interCoverLeft Q₂.CovU) (Q₁.CovU.interCoverLeft_le Q₂.CovU)
    (Q₁.CovV.interCoverLeft Q₂.CovV) (Q₁.CovV.interCoverLeft_le Q₂.CovV)
    (Q₁.CovUV.interCoverLeft Q₂.CovUV) (Q₁.CovUV.interCoverLeft_le Q₂.CovUV)
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  have h2 := href Q₂ Q₁₂ (Q₁.CovX.interCoverRight Q₂.CovX) (Q₁.CovX.interCoverRight_le Q₂.CovX)
    (Q₁.CovU.interCoverRight Q₂.CovU) (Q₁.CovU.interCoverRight_le Q₂.CovU)
    (Q₁.CovV.interCoverRight Q₂.CovV) (Q₁.CovV.interCoverRight_le Q₂.CovV)
    (Q₁.CovUV.interCoverRight Q₂.CovUV) (Q₁.CovUV.interCoverRight_le Q₂.CovUV)
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  exact h1.trans h2.symm

/-- Canonical `ExcisionCoverQuad` built from any finite affine covers of `U` and `V` (`U ⊔ V = ⊤`)
via nested block covers `{CovUV, CovU, CovV}`. -/
def ExcisionCoverQuad.ofCovers {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    ExcisionCoverQuad U V :=
  let CovUV := CovU.interOpens CovV
  let n0 := CovUV.m
  let n1 := CovU.m
  let n2 := CovV.m
  let fUV : Fin n0 → X.Opens := CovUV.toAmbient
  let fU : Fin n1 → X.Opens := CovU.toAmbient
  let fV : Fin n2 → X.Opens := CovV.toAmbient
  let CovU' : FinAffineCover U.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fUV fU)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovUV.toAmbient_le i).trans inf_le_left
      · rw [Fin.append_right]; exact CovU.toAmbient_le j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovU.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fUV fU k ↔ x ∈ U
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact (CovUV.toAmbient_le i hk).1
        · rw [Fin.append_right] at hk; exact CovU.toAmbient_le j hk
      · intro hx
        have h' : x ∈ ⨆ j, fU j := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by rw [Fin.append_right]; exact hj⟩)
  let CovV' : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fUV fV)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovUV.toAmbient_le i).trans inf_le_right
      · rw [Fin.append_right]; exact CovV.toAmbient_le j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fUV fV k ↔ x ∈ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact (CovUV.toAmbient_le i hk).2
        · rw [Fin.append_right] at hk; exact CovV.toAmbient_le j hk
      · intro hx
        have h' : x ∈ ⨆ j, fV j := by rw [CovV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by rw [Fin.append_right]; exact hj⟩)
  let CovX' : FinAffineCover X :=
    { m := (n0 + n1) + n2
      open_ := Fin.append (Fin.append fUV fU) fV
      isAffine := fun k => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [Fin.append_left]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine a
          · rw [Fin.append_right]; exact CovU.toAmbient_isAffine b
        · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j
      covers := by
        rw [← hUV]
        apply Opens.ext; ext x
        change x ∈ ⨆ k, Fin.append (Fin.append fUV fU) fV k ↔ x ∈ U ⊔ V
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨k, hk⟩
          revert hk
          refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
          · rw [Fin.append_left] at hk
            revert hk
            refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) i
            · rw [Fin.append_left] at hk; exact Or.inl (CovUV.toAmbient_le a hk).1
            · rw [Fin.append_right] at hk; exact Or.inl (CovU.toAmbient_le b hk)
          · rw [Fin.append_right] at hk; exact Or.inr (CovV.toAmbient_le j hk)
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ j, fU j := by rw [CovU.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.castAdd n2 (Fin.natAdd n0 j), by rw [Fin.append_left, Fin.append_right]; exact hj⟩
          · have h' : x ∈ ⨆ j, fV j := by rw [CovV.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.natAdd (n0 + n1) j, by rw [Fin.append_right]; exact hj⟩ }
  { CovX := CovX'
    CovU := CovU'
    CovV := CovV'
    CovUV := CovUV
    ρX := Fin.castAdd n2
    hρX := fun i x hx => by
      let i' : Fin (n0 + n1) := i
      change U.ι x ∈ Fin.append (Fin.append fUV fU) fV (Fin.castAdd n2 i')
      rw [Fin.append_left]; exact hx
    ρV := Fin.castAdd n2
    hρV := fun i x hx => by
      change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ Fin.append fUV fV (Fin.castAdd n2 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Fin.append_left]
      exact ⟨x, hx, rfl⟩
    πV := Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a)) (fun j => Fin.natAdd (n0 + n1) j)
    hπV := fun k x hx => by
      let k' : Fin (n0 + n2) := k
      change V.ι x ∈ Fin.append fUV fV k' at hx
      change V.ι x ∈ Fin.append (Fin.append fUV fU) fV
        (Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a))
          (fun j => Fin.natAdd (n0 + n1) j) k')
      revert hx
      refine Fin.addCases (fun a hx => ?_) (fun j hx => ?_) k'
      · simp only [Fin.addCases_left, Fin.append_left]
        rwa [Fin.append_left] at hx
      · simp only [Fin.addCases_right, Fin.append_right]
        rwa [Fin.append_right] at hx
    πUV := Fin.castAdd n1
    hπUV := fun i x hx => by
      change U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ Fin.append fUV fU (Fin.castAdd n1 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Fin.append_left]
      exact ⟨x, hx, rfl⟩
    hidx := by
      funext i
      change Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a))
          (fun j => Fin.natAdd (n0 + n1) j) (Fin.castAdd n2 i) =
        Fin.castAdd n2 (Fin.castAdd n1 i)
      simp [Fin.addCases_left] }

/-- **Affine Zariski Excision (Quasi-Iso Form):** For an affine open `V` with `U ⊔ V = ⊤` and
ANY `ExcisionCoverQuad U V`, the excision chain map `Q.map sX` is a quasi-isomorphism! -/
theorem ExcisionCoverQuad.isQuasiIso_of_isAffineOpen {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.map sX).IsQuasiIso := by
  let CovU := Q.CovU
  let m := CovU.m
  let openX : Fin (m + 1) → X.Opens := Fin.snoc CovU.toAmbient V
  have hopenX_aff : ∀ k, IsAffineOpen (openX k) :=
    Fin.lastCases (by simp [openX, hV]) (fun i => by simp [openX, CovU.toAmbient_isAffine])
  have hopenX_cov : ⨆ k, openX k = ⊤ := by
    rw [← hUV]
    apply Opens.ext; ext x
    change x ∈ ⨆ k, openX k ↔ x ∈ U ⊔ V
    simp only [Opens.mem_iSup, Opens.mem_sup]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.lastCases (fun hk => ?_) (fun i hk => ?_) k
      · simp only [openX, Fin.snoc_last] at hk; exact Or.inr hk
      · simp only [openX, Fin.snoc_castSucc] at hk; exact Or.inl (CovU.toAmbient_le i hk)
    · rintro (hx | hx)
      · have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
        exact ⟨i.castSucc, by simp [openX, hi]⟩
      · exact ⟨Fin.last m, by simp [openX, hx]⟩
  let CovX : FinAffineCover X := ⟨m + 1, openX, hopenX_aff, hopenX_cov⟩
  let openV_amb : Fin (m + 1) → X.Opens := fun k => openX k ⊓ V
  let CovV : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily openV_amb
    (fun _ => inf_le_right) (fun k => (hopenX_aff k).inf hV)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, openX k ⊓ V ↔ x ∈ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨_, _, h2⟩; exact h2
      · intro hx; exact ⟨Fin.last m, by simp [openX, hx], hx⟩)
  let CovUV : FinAffineCover (U ⊓ V).toScheme := FinAffineCover.ofOpensFamily
    (fun i : Fin m => CovU.toAmbient i ⊓ V)
    (fun i => inf_le_inf_right V (CovU.toAmbient_le i))
    (fun i => (CovU.toAmbient_isAffine i).inf hV)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ i, CovU.toAmbient i ⊓ V ↔ x ∈ U ⊓ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨i, h1, h2⟩; exact ⟨CovU.toAmbient_le i h1, h2⟩
      · rintro ⟨hxU, hxV⟩
        have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hxU
        rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
        exact ⟨i, hi, hxV⟩)
  let Q₀ : ExcisionCoverQuad U V :=
    { CovX := CovX
      CovU := CovU
      CovV := CovV
      CovUV := CovUV
      ρX := Fin.castSucc
      hρX := fun i x hx => by
        change U.ι x ∈ openX i.castSucc
        simp only [openX, Fin.snoc_castSucc]; exact ⟨x, hx, rfl⟩
      ρV := Fin.castSucc
      hρV := fun i x hx => by
        change (U ⊓ V).ι x ∈ CovU.toAmbient i ⊓ V at hx
        change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ openX i.castSucc ⊓ V
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        have hsnoc : openX i.castSucc = CovU.toAmbient i :=
          Fin.snoc_castSucc (α := fun _ => X.Opens) V CovU.toAmbient i
        rw [hsnoc]; exact hx
      πV := id
      hπV := fun _ _ hx => hx.1
      πUV := id
      hπUV := fun i x hx => by
        have h1 : U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ CovU.toAmbient i := by
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hx.1
        exact (Scheme.Opens.mem_ι_image_iff U).mp h1
      hidx := rfl }
  rw [Q.isQuasiIso_iff sX Q₀]
  let φX := pullbackChainMap (f := U.ι) (sY := sX) rfl Q₀.CovU Q₀.CovX Q₀.ρX Q₀.hρX
  let φV := pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
    (sY := V.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q₀.CovUV Q₀.CovV Q₀.ρV Q₀.hρV
  let pV := pullbackChainMap (f := V.ι) (sY := sX) rfl Q₀.CovV Q₀.CovX Q₀.πV Q₀.hπV
  -- Helper: bijectivity of `deRhamMap` on pure-`U` tuples for `φX` and `φV`!
  have hbiX : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m) (p : ℕ),
      Function.Bijective
        (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl
          (show CovU.inter α ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α) from
            fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρX (α k) (opensInter_le CovU.open_ α k hx))) p) := by
    intro q α p
    have hEq : CovU.inter α = U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α) := by
      apply Opens.ext; ext x
      change x ∈ opensInter CovU.open_ α ↔ U.ι x ∈ opensInter openX (Fin.castSucc ∘ α)
      simp only [mem_opensInter, Function.comp_apply, openX, Fin.snoc_castSucc,
        FinAffineCover.toAmbient]
      exact forall_congr' fun k => (Scheme.Opens.mem_ι_image_iff U).symm
    have hle : CovX.inter (Fin.castSucc ∘ α) ≤ U :=
      (opensInter_le openX (Fin.castSucc ∘ α) 0).trans (by
        simp only [Function.comp_apply, openX, Fin.snoc_castSucc]; exact CovU.toAmbient_le _)
    have haux : ∀ (W₁ : U.toScheme.Opens) (hW : W₁ = U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α))
        (hle' : W₁ ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α)),
        Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl hle') p) := by
      intro W₁ hW hle'; subst hW
      exact deRhamMap_openImmersion_bijective sX U (CovX.inter (Fin.castSucc ∘ α)) hle p
    exact haux (CovU.inter α) hEq _
  have hbiV : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m) (p : ℕ),
      Function.Bijective
        (deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι])
          (show CovUV.inter α ≤ (X.homOfLE inf_le_right) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α) from
            fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρV (α k) (opensInter_le CovUV.open_ α k hx))) p) := by
    intro q α p
    have hopen_eq : (U ⊓ V).ι ''ᵁ CovUV.inter α = V.ι ''ᵁ CovV.inter (Fin.castSucc ∘ α) := by
      let γ : Fin (q + 1) → Fin CovV.m := Fin.castSucc ∘ α
      apply Opens.ext; ext x
      constructor
      · rintro ⟨⟨x', hx'⟩, hx1, rfl⟩
        have hx1' : ∀ k, (⟨x', hx'⟩ : (U ⊓ V).toScheme) ∈ CovUV.open_ (α k) :=
          (mem_opensInter _ _ _).mp hx1
        refine ⟨⟨x', hx'.2⟩, (mem_opensInter _ _ _).mpr fun k => ?_, rfl⟩
        change x' ∈ openX (α k).castSucc ⊓ V
        simp only [openX, Fin.snoc_castSucc]
        exact hx1' k
      · rintro ⟨⟨x', hx'⟩, hx1, rfl⟩
        have hx1' : ∀ k, (⟨x', hx'⟩ : V.toScheme) ∈ CovV.open_ (γ k) :=
          (mem_opensInter _ _ _).mp hx1
        have hmem0 : x' ∈ CovU.toAmbient (α 0) ⊓ V := by
          have h0 := hx1' 0
          change x' ∈ openX (α 0).castSucc ⊓ V at h0
          simpa only [openX, Fin.snoc_castSucc] using h0
        refine ⟨⟨x', ⟨CovU.toAmbient_le (α 0) hmem0.1, hx'⟩⟩, (mem_opensInter _ _ _).mpr fun k => ?_, rfl⟩
        have hk := hx1' k
        change x' ∈ openX (α k).castSucc ⊓ V at hk
        have hsnoc : openX (α k).castSucc = CovU.toAmbient (α k) :=
          Fin.snoc_castSucc (α := fun _ => X.Opens) V CovU.toAmbient (α k)
        rw [hsnoc] at hk
        exact hk
    have hW_le_UV : (U ⊓ V).ι ''ᵁ CovUV.inter α ≤ U ⊓ V := (U ⊓ V).ι_image_le _
    have hW_le_V : (U ⊓ V).ι ''ᵁ CovUV.inter α ≤ V := hW_le_UV.trans inf_le_right
    have hUV_eq : CovUV.inter α = (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α) := by
      apply Opens.ext; ext x; exact (Scheme.Opens.mem_ι_image_iff (U ⊓ V)).symm
    have hV_eq : CovV.inter (Fin.castSucc ∘ α) = V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α) := by
      rw [hopen_eq]; apply Opens.ext; ext x; exact (Scheme.Opens.mem_ι_image_iff V).symm
    have hbi1 : Function.Bijective
        (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl (le_of_eq hUV_eq)) p) := by
      have haux : ∀ (W₁ : (U ⊓ V).toScheme.Opens)
          (hW : W₁ = (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (hle' : W₁ ≤ (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          Function.Bijective (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl hle') p) := by
        intro W₁ hW hle'; subst hW
        exact deRhamMap_openImmersion_bijective sX (U ⊓ V) _ hW_le_UV p
      exact haux _ hUV_eq _
    have hbi2 : Function.Bijective
        (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl (le_of_eq hV_eq)) p) := by
      have haux : ∀ (W₁ : V.toScheme.Opens)
          (hW : W₁ = V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (hle' : W₁ ≤ V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          Function.Bijective (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl hle') p) := by
        intro W₁ hW hle'; subst hW
        exact deRhamMap_openImmersion_bijective sX V _ hW_le_V p
      exact haux _ hV_eq _
    have hcomp_dR :
        ((deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι])
            (show CovUV.inter α ≤ (X.homOfLE inf_le_right) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α) from
              fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρV (α k) (opensInter_le CovUV.open_ α k hx))) p) ∘
         (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl (le_of_eq hV_eq)) p)) =
        (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl (le_of_eq hUV_eq)) p) := by
      funext ω
      rw [Function.comp_apply, ← deRhamMap_comp_apply]
      refine congrArg (fun φ => deRhamMap φ p ω) ?_
      ext a
      change (V.ι.appLE _ _ _ ≫ (X.homOfLE inf_le_right).appLE _ _ _).hom a =
        ((U ⊓ V).ι.appLE _ _ _).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      have hhi := Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V)
      have hf : ∀ (f₁ f₂ : (U ⊓ V).toScheme ⟶ X) (hfeq : f₁ = f₂)
          (p1 : CovUV.inter α ≤ f₁ ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (p2 : CovUV.inter α ≤ f₂ ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hfeq p1 p2; subst hfeq; rfl
      exact hf _ _ hhi _ _
    exact (Function.Bijective.of_comp_iff _ hbi2).mp (hcomp_dR.symm ▸ hbi1)
  have hsurjX : ∀ d, Function.Surjective (φX.f d) := by
    intro d; cases d with
    | negSucc _ => intro y; cases y; exact ⟨0, rfl⟩
    | ofNat deg =>
      intro y
      refine ⟨fun p q h α =>
        if hall : ∀ k, α k ≠ Fin.last m then
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          deRhamSecRes sX (le_of_eq (by rw [hα])) p
            ((Equiv.ofBijective _ (hbiX α' p)).symm (y p q h α'))
        else 0, ?_⟩
      funext p q h α
      have hall : ∀ k, (Fin.castSucc ∘ α) k ≠ Fin.last m := fun k => Fin.castSucc_ne_last (α k)
      change deRhamMap (secPullback (f := U.ι) (sY := sX) rfl _) p
        (if hall' : ∀ k, (Fin.castSucc ∘ α) k ≠ Fin.last m then _ else 0) = y p q h α
      rw [dite_eq_left hall]
      have hα' : (fun k => ((Fin.castSucc ∘ α) k).castPred (hall k)) = α :=
        funext fun k => Fin.castPred_castSucc
      have hfin : ∀ (β : Fin (q + 1) → Fin m) (hβ : β = α)
          (hEq : CovX.inter (Fin.castSucc ∘ α) = CovX.inter (Fin.castSucc ∘ β))
          (hle : CovU.inter α ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α)),
          deRhamMap (secPullback (f := U.ι) (sY := sX) rfl hle) p
            (deRhamSecRes sX (le_of_eq hEq) p
              ((Equiv.ofBijective _ (hbiX β p)).symm (y p q h β))) = y p q h α := by
        intro β hβ hEq hle; subst hβ
        rw [deRhamSecRes_id, LinearMap.id_apply]
        exact (Equiv.ofBijective _ (hbiX β p)).apply_symm_apply (y p q h β)
      exact hfin _ hα' (by rw [hα']) _
  have hsurjV : ∀ d, Function.Surjective (φV.f d) := by
    intro d; cases d with
    | negSucc _ => intro y; cases y; exact ⟨0, rfl⟩
    | ofNat deg =>
      intro y
      refine ⟨fun p q h α =>
        let α0 : Fin (q + 1) → Fin (m + 1) := α
        if hall : ∀ k, α0 k ≠ Fin.last m then
          let α' : Fin (q + 1) → Fin m := fun k => (α0 k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α0 := funext fun k => Fin.castSucc_castPred (α0 k) (hall k)
          deRhamSecRes (V.ι ≫ sX) (le_of_eq (congrArg (opensInter CovV.open_) hα.symm)) p
            ((Equiv.ofBijective _ (hbiV α' p)).symm (y p q h α'))
        else 0, ?_⟩
      funext p q h α
      let γ : Fin (q + 1) → Fin (m + 1) := Fin.castSucc ∘ α
      have hall : ∀ k, γ k ≠ Fin.last m := fun k => Fin.castSucc_ne_last (α k)
      change deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) _) p
        (if hall' : ∀ k, γ k ≠ Fin.last m then _ else 0) = y p q h α
      rw [dite_eq_left hall]
      have hα' : (fun k => (γ k).castPred (hall k)) = α :=
        funext fun k => Fin.castPred_castSucc
      have hfin : ∀ (β : Fin (q + 1) → Fin m) (hβ : β = α)
          (hEq : CovV.inter (Fin.castSucc ∘ α) = CovV.inter (Fin.castSucc ∘ β))
          (hle : Q₀.CovUV.inter α ≤
            X.homOfLE (inf_le_right : U ⊓ V ≤ V) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α)),
          deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
              (by rw [← Category.assoc, Scheme.homOfLE_ι]) hle) p
            (deRhamSecRes (V.ι ≫ sX) (le_of_eq hEq) p
              ((Equiv.ofBijective _ (hbiV β p)).symm (y p q h β))) = y p q h α := by
        intro β hβ hEq hle; subst hβ
        rw [deRhamSecRes_id, LinearMap.id_apply]
        exact (Equiv.ofBijective _ (hbiV β p)).apply_symm_apply (y p q h β)
      exact hfin _ hα' (by rw [hα']) _
  let pUV := pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q₀.CovUV Q₀.CovU Q₀.πUV Q₀.hπUV
  let kerMap : KChainMap (KComplex.ker φX) (KComplex.ker φV) :=
    { f := fun d =>
        { toFun := fun a => ⟨pV.f d a.1, by
            rw [LinearMap.mem_ker]
            have hpt := LinearMap.congr_fun (congrArg (fun ψ => ψ.f d) (Q₀.comm_sq sX)) a.1
            change φV.f d (pV.f d a.1) = pUV.f d (φX.f d a.1) at hpt
            rw [hpt, LinearMap.mem_ker.mp a.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add (pV.f d) _ _)
          map_smul' := fun r a => Subtype.ext (map_smul (pV.f d) r a.1) }
      comm := fun d => LinearMap.ext fun a => Subtype.ext (pV.comm_apply d a.1) }
  have hkerMap_qis : kerMap.IsQuasiIso := by
    have hbij_f : ∀ d, Function.Bijective (kerMap.f d) := by
      intro d; cases d with
      | negSucc _ =>
        exact ⟨fun a b _ => Subtype.ext (by cases a.1; cases b.1; rfl),
          fun y => ⟨0, Subtype.ext (by cases y.1; rfl)⟩⟩
      | ofNat deg =>
        have hhit_bi : ∀ {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) (p : ℕ)
            (hhit : ∃ k, α k = Fin.last m),
            Function.Bijective
              (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl
                (show CovV.inter α ≤ V.ι ⁻¹ᵁ CovX.inter (id ∘ α) from
                  fun x hx => (mem_opensInter _ _ _).mpr fun k => (opensInter_le CovV.open_ α k hx).1)) p) := by
          intro q α p ⟨k₀, hk₀⟩
          have hleV : CovX.inter α ≤ V :=
            (opensInter_le openX α k₀).trans (by rw [hk₀]; simp [openX])
          have hEq : CovV.inter α = V.ι ⁻¹ᵁ CovX.inter α := by
            apply Opens.ext; ext x
            change x ∈ opensInter CovV.open_ α ↔ V.ι x ∈ opensInter openX α
            simp only [mem_opensInter, CovV, FinAffineCover.ofOpensFamily, openV_amb]
            exact ⟨fun h k => (h k).1, fun h k => ⟨h k, x.2⟩⟩
          have haux : ∀ (W₁ : V.toScheme.Opens) (hW : W₁ = V.ι ⁻¹ᵁ CovX.inter α)
              (hle' : W₁ ≤ V.ι ⁻¹ᵁ CovX.inter α),
              Function.Bijective (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl hle') p) := by
            intro W₁ hW hle'; subst hW
            exact deRhamMap_openImmersion_bijective sX V (CovX.inter α) hleV p
          exact haux (CovV.inter α) hEq _
        have hkerX_zero : ∀ (a : (KComplex.ker φX).obj (Int.ofNat deg)) (p q : ℕ)
            (h : PLift (p + q = deg)) (α : Fin (q + 1) → Fin (m + 1)),
            (∀ k, α k ≠ Fin.last m) → a.1 p q h α = 0 := by
          intro a p q h α hall
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          have hker0 : φX.f (Int.ofNat deg) a.1 = 0 := a.2
          have h0 : φX.f (Int.ofNat deg) a.1 p q h α' = 0 :=
            congrFun (congrFun (congrFun (congrFun hker0 p) q) h) α'
          have ha'0 : a.1 p q h (Fin.castSucc ∘ α') = 0 :=
            (hbiX α' p).1 (h0.trans (map_zero _).symm)
          have htr : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin (m + 1)), γ₁ = γ₂ →
              a.1 p q h γ₁ = 0 → a.1 p q h γ₂ = 0 := by
            intro γ₁ γ₂ hγ hzero; subst hγ; exact hzero
          exact htr _ _ hα ha'0
        have hkerV_zero : ∀ (b : (KComplex.ker φV).obj (Int.ofNat deg)) (p q : ℕ)
            (h : PLift (p + q = deg)) (α : Fin (q + 1) → Fin (m + 1)),
            (∀ k, α k ≠ Fin.last m) → b.1 p q h α = 0 := by
          intro b p q h α hall
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          have hker0 : φV.f (Int.ofNat deg) b.1 = 0 := b.2
          have h0 : φV.f (Int.ofNat deg) b.1 p q h α' = 0 :=
            congrFun (congrFun (congrFun (congrFun hker0 p) q) h) α'
          have hb'0 : b.1 p q h (Fin.castSucc ∘ α') = 0 :=
            (hbiV α' p).1 (h0.trans (map_zero _).symm)
          have htr : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin (m + 1)), γ₁ = γ₂ →
              b.1 p q h γ₁ = 0 → b.1 p q h γ₂ = 0 := by
            intro γ₁ γ₂ hγ hzero; subst hγ; exact hzero
          exact htr _ _ hα hb'0
        constructor
        · intro a₁ a₂ hEq
          apply Subtype.ext; funext p q h α
          by_cases hhit : ∃ k, α k = Fin.last m
          · exact (hhit_bi α p hhit).1
              (congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val hEq) p) q) h) α)
          · push Not at hhit
            rw [hkerX_zero a₁ p q h α hhit, hkerX_zero a₂ p q h α hhit]
        · intro b
          let a : (cechDeRhamComplex sX CovX).obj (Int.ofNat deg) := fun p q h α =>
            if hhit : ∃ k, α k = Fin.last m then
              (Equiv.ofBijective _ (hhit_bi α p hhit)).symm (b.1 p q h α)
            else 0
          have ha_ker : φX.f (Int.ofNat deg) a = 0 := by
            funext p q h α
            have hnhit : ¬ ∃ k, (Fin.castSucc ∘ α) k = Fin.last m := by
              rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last (α k) hk
            have ha0 : a p q h (Fin.castSucc ∘ α) = 0 := dite_eq_right hnhit
            change deRhamMap (secPullback _ _) p (a p q h (Fin.castSucc ∘ α)) = 0
            rw [ha0, map_zero]
          refine ⟨⟨a, ha_ker⟩, Subtype.ext ?_⟩
          funext p q h α
          by_cases hhit : ∃ k, α k = Fin.last m
          · have ha1 : a p q h α = (Equiv.ofBijective _ (hhit_bi α p hhit)).symm (b.1 p q h α) :=
              dite_eq_left hhit
            change deRhamMap (secPullback _ _) p (a p q h α) = b.1 p q h α
            rw [ha1]
            exact (Equiv.ofBijective _ (hhit_bi α p hhit)).apply_symm_apply (b.1 p q h α)
          · have ha0 : a p q h α = 0 := dite_eq_right hhit
            change deRhamMap (secPullback _ _) p (a p q h α) = b.1 p q h α
            rw [ha0, map_zero]
            push Not at hhit
            exact (hkerV_zero b p q h α hhit).symm
    intro d
    constructor
    · intro x₁ x₂ hEq
      rw [← sub_eq_zero] at hEq ⊢; rw [← map_sub] at hEq
      generalize hxdef : x₁ - x₂ = x at hEq ⊢
      induction x using Submodule.Quotient.induction_on with | H x =>
      change Submodule.Quotient.mk (p := (KComplex.ker φV).boundariesInCycles d)
        (⟨kerMap.f d x.1, by
          change (KComplex.ker φV).d d (kerMap.f d x.1) = 0
          rw [kerMap.comm_apply d x.1, x.2, map_zero]⟩ : (KComplex.ker φV).cycles d) = 0 at hEq
      rw [Submodule.Quotient.mk_eq_zero] at hEq
      obtain ⟨y, hy⟩ : kerMap.f d x.1 ∈ (KComplex.ker φV).boundaries d := hEq
      obtain ⟨u, hu⟩ := (hbij_f (d - 1)).2 y
      change Submodule.Quotient.mk x = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨u, (hbij_f d).1 ?_⟩
      rw [← kerMap.comm_dEq (sub_add_cancel d 1) u, hu, hy]; rfl
    · intro ycls
      induction ycls using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨x, hx⟩ := (hbij_f d).2 y.1
      have hdx : (KComplex.ker φX).d d x = 0 := (hbij_f (d + 1)).1 (by
        rw [← kerMap.comm_apply d x, hx, y.2, map_zero])
      refine ⟨(KComplex.ker φX).mkH d x hdx, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; exact Subtype.ext hx
  -- 2-out-of-3 on `(kerToFib φV) ∘ kerMap = Q₀.map ∘ (kerToFib φX)`:
  have hsq_ker : (KComplex.kerToFib φV).comp kerMap = (Q₀.map sX).comp (KComplex.kerToFib φX) := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun a => Prod.ext rfl (by
      change (0 : (cechDeRhamComplex ((U ⊓ V).ι ≫ sX) Q₀.CovUV).obj (d - 1)) = pUV.f (d - 1) 0
      exact (map_zero _).symm)
  have hqX := KComplex.kerToFib_isQuasiIso φX hsurjX
  have hqV := KComplex.kerToFib_isQuasiIso φV hsurjV
  intro d
  have hcomp : (Q₀.map sX).mapH d ∘ (KComplex.kerToFib φX).mapH d =
      (KComplex.kerToFib φV).mapH d ∘ kerMap.mapH d :=
    congrArg DFunLike.coe ((KChainMap.mapH_comp (Q₀.map sX) (KComplex.kerToFib φX) d).symm.trans
      ((congrArg (fun φ => φ.mapH d) hsq_ker.symm).trans
        (KChainMap.mapH_comp (KComplex.kerToFib φV) kerMap d)))
  exact (Function.Bijective.of_comp_iff _ (hqX d)).mp (hcomp ▸ (hqV d).comp (hkerMap_qis d))

/-- Canonical scheme isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ (W ⊓ V).toScheme`. -/
private def preimageOpensIso {X : Scheme.{u}} (V W : X.Opens) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ (W ⊓ V).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) (W ⊓ V).ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = (W ⊓ V).ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_comm]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma preimageOpensIso_hom_fac {X : Scheme.{u}} (V W : X.Opens) :
    (preimageOpensIso V W).hom ≫ (W ⊓ V).ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma preimageOpensIso_hom_homOfLE {X : Scheme.{u}} (V W : X.Opens) :
    (preimageOpensIso V W).hom ≫ X.homOfLE (inf_le_right : W ⊓ V ≤ V) = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIso_hom_fac]

/-- Canonical scheme isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` when `W ≤ V`. -/
private def preimageOpensIsoOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma preimageOpensIsoOfLE_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoOfLE hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma preimageOpensIsoOfLE_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoOfLE hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIsoOfLE_hom_fac]

/-- Canonical scheme isomorphism `((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).toScheme ≅ (U ⊓ W).toScheme` when `W ≤ V`. -/
private def preimageInfOpensIso {X : Scheme.{u}} {W V : X.Opens} (U : X.Opens) (hWV : W ≤ V) :
    ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).toScheme ≅ (U ⊓ W).toScheme :=
  IsOpenImmersion.isoOfRangeEq (((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι) (U ⊓ W).ι (by
    have hrange : (((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι).opensRange = (U ⊓ W).ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      have hpre : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W) = V.ι ⁻¹ᵁ (U ⊓ W) := rfl
      rw [hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr (inf_le_right.trans hWV)]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

private lemma preimageInfOpensIso_hom_fac {X : Scheme.{u}} {W V : X.Opens}
    (U : X.Opens) (hWV : W ≤ V) :
    (preimageInfOpensIso U hWV).hom ≫ (U ⊓ W).ι = ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Pull back a finite affine cover along a scheme isomorphism `e : X₁ ≅ X₂`. -/
private def FinAffineCover.pullbackIso {X₁ X₂ : Scheme.{u}} (e : X₁ ≅ X₂)
    (Cov : FinAffineCover X₂) : FinAffineCover X₁ where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion,
        Scheme.Hom.image_preimage_eq_opensRange_inf]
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

/-- Pullback along a scheme isomorphism `e : X₁ ≅ X₂` on `Cov.pullbackIso e` is a quasi-iso! -/
private lemma pullbackChainMap_iso_isQuasiIso {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
    {s₁ : X₁ ⟶ Spec (CommRingCat.of K)} {s₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ s₂ = s₁) (Cov : FinAffineCover X₂) :
    (pullbackChainMap he (Cov.pullbackIso e) Cov id (fun _ => le_refl _)).IsQuasiIso := by
  intro d
  have hinv : e.inv ≫ s₁ = s₂ := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbi : Function.Bijective (H_dR_pullback he ⟨Cov.pullbackIso e⟩ ⟨Cov⟩ d) := by
    refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv ⟨Cov⟩ ⟨Cov.pullbackIso e⟩ d)
        fun x => ?_,
      Function.RightInverse.surjective (g := H_dR_pullback hinv ⟨Cov⟩ ⟨Cov.pullbackIso e⟩ d)
        fun y => ?_⟩
    · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      have haux : ∀ (g : X₂ ⟶ X₂) (hg : g = 𝟙 X₂) (hgs : g ≫ s₂ = s₂),
          H_dR_pullback hgs ⟨Cov⟩ ⟨Cov⟩ d x = x := by
        intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
      exact haux (e.inv ≫ e.hom) e.inv_hom_id _
    · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      have haux : ∀ (g : X₁ ⟶ X₁) (hg : g = 𝟙 X₁) (hgs : g ≫ s₁ = s₁),
          H_dR_pullback hgs ⟨Cov.pullbackIso e⟩ ⟨Cov.pullbackIso e⟩ d y = y := by
        intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
      exact haux (e.hom ≫ e.inv) e.hom_inv_id _
  rw [H_dR_pullback_eq_pullbackChainMap he ⟨Cov.pullbackIso e⟩ ⟨Cov⟩
      (Cov.pullbackIso e) Cov id (fun _ => le_refl _) d] at hbi
  have h1 := (Function.Bijective.of_comp_iff'
    (H_dR_equiv s₁ ⟨Cov.pullbackIso e⟩ (Cov.pullbackIso e) d).bijective _).mp hbi
  exact (Function.Bijective.of_comp_iff _ (H_dR_equiv s₂ ⟨Cov⟩ Cov d).symm.bijective).mp h1

/-- Helper: commuting square of `pullbackChainMap`s from a commuting square of morphisms and
matching cover indices. -/
private lemma pullbackChainMap_comm_sq {A B C D : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {sC : C ⟶ Spec (CommRingCat.of K)} {sD : D ⟶ Spec (CommRingCat.of K)}
    {f1 : B ⟶ A} {f2 : C ⟶ A} {g1 : D ⟶ B} {g2 : D ⟶ C}
    (hf1 : f1 ≫ sA = sB) (hf2 : f2 ≫ sA = sC) (hg1 : g1 ≫ sB = sD) (hg2 : g2 ≫ sC = sD)
    (hsq : g1 ≫ f1 = g2 ≫ f2)
    (CovA : FinAffineCover A) (CovB : FinAffineCover B)
    (CovC : FinAffineCover C) (CovD : FinAffineCover D)
    (r1 : Fin CovB.m → Fin CovA.m) (hr1 : ∀ i, CovB.open_ i ≤ f1 ⁻¹ᵁ CovA.open_ (r1 i))
    (r2 : Fin CovC.m → Fin CovA.m) (hr2 : ∀ i, CovC.open_ i ≤ f2 ⁻¹ᵁ CovA.open_ (r2 i))
    (q1 : Fin CovD.m → Fin CovB.m) (hq1 : ∀ i, CovD.open_ i ≤ g1 ⁻¹ᵁ CovB.open_ (q1 i))
    (q2 : Fin CovD.m → Fin CovC.m) (hq2 : ∀ i, CovD.open_ i ≤ g2 ⁻¹ᵁ CovC.open_ (q2 i))
    (hidx : r1 ∘ q1 = r2 ∘ q2) :
    (pullbackChainMap hg1 CovD CovB q1 hq1).comp (pullbackChainMap hf1 CovB CovA r1 hr1) =
    (pullbackChainMap hg2 CovD CovC q2 hq2).comp (pullbackChainMap hf2 CovC CovA r2 hr2) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat deg =>
    refine LinearMap.ext fun c => ?_; funext p q h α
    change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
      deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have hα : (r1 ∘ q1) ∘ α = (r2 ∘ q2) ∘ α := congrArg (· ∘ α) hidx
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin CovA.m) (hγ : γ₁ = γ₂)
        (k1 : CovD.inter α ≤ g1 ⁻¹ᵁ CovB.inter (q1 ∘ α))
        (k2 : CovB.inter (q1 ∘ α) ≤ f1 ⁻¹ᵁ CovA.inter γ₁)
        (k3 : CovD.inter α ≤ g2 ⁻¹ᵁ CovC.inter (q2 ∘ α))
        (k4 : CovC.inter (q2 ∘ α) ≤ f2 ⁻¹ᵁ CovA.inter γ₂),
        deRhamMap ((secPullback hg1 k1).comp (secPullback hf1 k2)) p (c p q h γ₁) =
        deRhamMap ((secPullback hg2 k3).comp (secPullback hf2 k4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ k1 k2 k3 k4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (f1.appLE _ _ k2 ≫ g1.appLE _ _ k1).hom a =
        (f2.appLE _ _ k4 ≫ g2.appLE _ _ k3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have hf : ∀ (m₁ m₂ : D ⟶ A) (hm : m₁ = m₂)
          (t1 : CovD.inter α ≤ m₁ ⁻¹ᵁ CovA.inter γ₁)
          (t2 : CovD.inter α ≤ m₂ ⁻¹ᵁ CovA.inter γ₁),
          (m₁.appLE _ _ t1).hom a = (m₂.appLE _ _ t2).hom a := by
        intro m₁ m₂ hm t1 t2; subst hm; rfl
      exact hf _ _ hsq _ _
    exact haux _ _ hα _ _ _ _

/-- Transferring `IsQuasiIso` of a `fibMap` across 4 scheme isomorphisms! -/
private lemma fibMap_isQuasiIso_iff_of_isos
    {X₁ U₁ X₂ U₂ X₁' U₁' X₂' U₂' : Scheme.{u}}
    [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated]
    [X₁'.IsSeparated] [U₁'.IsSeparated] [X₂'.IsSeparated] [U₂'.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
    {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {sX₁' : X₁' ⟶ Spec (CommRingCat.of K)} {sU₁' : U₁' ⟶ Spec (CommRingCat.of K)}
    {sX₂' : X₂' ⟶ Spec (CommRingCat.of K)} {sU₂' : U₂' ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} {fX : X₂ ⟶ X₁} {fU : U₂ ⟶ U₁}
    (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂) (hfX : fX ≫ sX₁ = sX₂) (hfU : fU ≫ sU₁ = sU₂)
    (hsq : fU ≫ j₁ = j₂ ≫ fX)
    {j₁' : U₁' ⟶ X₁'} {j₂' : U₂' ⟶ X₂'} {fX' : X₂' ⟶ X₁'} {fU' : U₂' ⟶ U₁'}
    (hj₁' : j₁' ≫ sX₁' = sU₁') (hj₂' : j₂' ≫ sX₂' = sU₂')
    (hfX' : fX' ≫ sX₁' = sX₂') (hfU' : fU' ≫ sU₁' = sU₂')
    (hsq' : fU' ≫ j₁' = j₂' ≫ fX')
    (eX₁ : X₁' ≅ X₁) (eU₁ : U₁' ≅ U₁) (eX₂ : X₂' ≅ X₂) (eU₂ : U₂' ≅ U₂)
    (heX₁ : eX₁.hom ≫ sX₁ = sX₁') (heU₁ : eU₁.hom ≫ sU₁ = sU₁')
    (heX₂ : eX₂.hom ≫ sX₂ = sX₂') (heU₂ : eU₂.hom ≫ sU₂ = sU₂')
    (hj₁_sq : j₁' ≫ eX₁.hom = eU₁.hom ≫ j₁) (hj₂_sq : j₂' ≫ eX₂.hom = eU₂.hom ≫ j₂)
    (hfX_sq : fX' ≫ eX₁.hom = eX₂.hom ≫ fX) (hfU_sq : fU' ≫ eU₁.hom = eU₂.hom ≫ fU)
    (CovX₁ : FinAffineCover X₁) (CovU₁ : FinAffineCover U₁)
    (CovX₂ : FinAffineCover X₂) (CovU₂ : FinAffineCover U₂)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j₂ ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (πX : Fin CovX₂.m → Fin CovX₁.m) (hπX : ∀ i, CovX₂.open_ i ≤ fX ⁻¹ᵁ CovX₁.open_ (πX i))
    (πU : Fin CovU₂.m → Fin CovU₁.m) (hπU : ∀ i, CovU₂.open_ i ≤ fU ⁻¹ᵁ CovU₁.open_ (πU i))
    (hidx : πX ∘ ρ₂ = ρ₁ ∘ πU)
    (hρ₁' : ∀ i, (CovU₁.pullbackIso eU₁).open_ i ≤ j₁' ⁻¹ᵁ (CovX₁.pullbackIso eX₁).open_ (ρ₁ i))
    (hρ₂' : ∀ i, (CovU₂.pullbackIso eU₂).open_ i ≤ j₂' ⁻¹ᵁ (CovX₂.pullbackIso eX₂).open_ (ρ₂ i))
    (hπX' : ∀ i, (CovX₂.pullbackIso eX₂).open_ i ≤ fX' ⁻¹ᵁ (CovX₁.pullbackIso eX₁).open_ (πX i))
    (hπU' : ∀ i, (CovU₂.pullbackIso eU₂).open_ i ≤ fU' ⁻¹ᵁ (CovU₁.pullbackIso eU₁).open_ (πU i)) :
    (KComplex.fibMap
        (pullbackChainMap hfX CovX₂ CovX₁ πX hπX)
        (pullbackChainMap hfU CovU₂ CovU₁ πU hπU)
        (pullbackChainMap_comm_sq hfX hj₁ hj₂ hfU hsq.symm CovX₁ CovX₂ CovU₁ CovU₂
          πX hπX ρ₁ hρ₁ ρ₂ hρ₂ πU hπU hidx)).IsQuasiIso ↔
    (KComplex.fibMap
        (pullbackChainMap hfX' (CovX₂.pullbackIso eX₂) (CovX₁.pullbackIso eX₁) πX hπX')
        (pullbackChainMap hfU' (CovU₂.pullbackIso eU₂) (CovU₁.pullbackIso eU₁) πU hπU')
        (pullbackChainMap_comm_sq hfX' hj₁' hj₂' hfU' hsq'.symm
          (CovX₁.pullbackIso eX₁) (CovX₂.pullbackIso eX₂)
          (CovU₁.pullbackIso eU₁) (CovU₂.pullbackIso eU₂)
          πX hπX' ρ₁ hρ₁' ρ₂ hρ₂' πU hπU' hidx)).IsQuasiIso := by
  let pX₁ := pullbackChainMap heX₁ (CovX₁.pullbackIso eX₁) CovX₁ id (fun _ => le_refl _)
  let pU₁ := pullbackChainMap heU₁ (CovU₁.pullbackIso eU₁) CovU₁ id (fun _ => le_refl _)
  let pX₂ := pullbackChainMap heX₂ (CovX₂.pullbackIso eX₂) CovX₂ id (fun _ => le_refl _)
  let pU₂ := pullbackChainMap heU₂ (CovU₂.pullbackIso eU₂) CovU₂ id (fun _ => le_refl _)
  let r1 := KComplex.fibMap pX₁ pU₁
    (pullbackChainMap_comm_sq heX₁ hj₁ hj₁' heU₁ hj₁_sq CovX₁ (CovX₁.pullbackIso eX₁)
      CovU₁ (CovU₁.pullbackIso eU₁) id (fun _ => le_refl _) ρ₁ hρ₁ ρ₁ hρ₁' id (fun _ => le_refl _)
      rfl)
  let r2 := KComplex.fibMap pX₂ pU₂
    (pullbackChainMap_comm_sq heX₂ hj₂ hj₂' heU₂ hj₂_sq CovX₂ (CovX₂.pullbackIso eX₂)
      CovU₂ (CovU₂.pullbackIso eU₂) id (fun _ => le_refl _) ρ₂ hρ₂ ρ₂ hρ₂' id (fun _ => le_refl _)
      rfl)
  have hr1 : r1.IsQuasiIso := KComplex.fibMap_isQuasiIso pX₁ pU₁ _
    (pullbackChainMap_iso_isQuasiIso eX₁ heX₁ CovX₁)
    (pullbackChainMap_iso_isQuasiIso eU₁ heU₁ CovU₁)
  have hr2 : r2.IsQuasiIso := KComplex.fibMap_isQuasiIso pX₂ pU₂ _
    (pullbackChainMap_iso_isQuasiIso eX₂ heX₂ CovX₂)
    (pullbackChainMap_iso_isQuasiIso eU₂ heU₂ CovU₂)
  have hfaceX := pullbackChainMap_comm_sq heX₁ hfX hfX' heX₂ hfX_sq
    CovX₁ (CovX₁.pullbackIso eX₁) CovX₂ (CovX₂.pullbackIso eX₂)
    id (fun _ => le_refl _) πX hπX πX hπX' id (fun _ => le_refl _) rfl
  have hfaceU := pullbackChainMap_comm_sq heU₁ hfU hfU' heU₂ hfU_sq
    CovU₁ (CovU₁.pullbackIso eU₁) CovU₂ (CovU₂.pullbackIso eU₂)
    id (fun _ => le_refl _) πU hπU πU hπU' id (fun _ => le_refl _) rfl
  set m1 := KComplex.fibMap
    (pullbackChainMap hfX CovX₂ CovX₁ πX hπX) (pullbackChainMap hfU CovU₂ CovU₁ πU hπU) _
  set m2 := KComplex.fibMap
    (pullbackChainMap hfX' (CovX₂.pullbackIso eX₂) (CovX₁.pullbackIso eX₁) πX hπX')
    (pullbackChainMap hfU' (CovU₂.pullbackIso eU₂) (CovU₁.pullbackIso eU₁) πU hπU') _
  have hcube : m2.comp r1 = r2.comp m1 := by
    apply KChainMap.ext; intro d; refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hfaceX) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hfaceU) p.2
  constructor
  · intro hm1 n
    have hcomp : m2.mapH n ∘ r1.mapH n = r2.mapH n ∘ m1.mapH n := by
      have h := congrArg (fun φ => φ.mapH n) hcube
      rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
      exact congrArg DFunLike.coe h
    exact (Function.Bijective.of_comp_iff _ (hr1 n)).mp (hcomp ▸ (hr2 n).comp (hm1 n))
  · intro hm2 n
    have hcomp : r2.mapH n ∘ m1.mapH n = m2.mapH n ∘ r1.mapH n := by
      have h := congrArg (fun φ => φ.mapH n) hcube.symm
      rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
      exact congrArg DFunLike.coe h
    exact (Function.Bijective.of_comp_iff' (hr2 n) _).mp (hcomp ▸ (hm2 n).comp (hr1 n))

/-- **2-out-of-3 Restriction Principle for Excision:** If `V₁ ≤ V` with `U ⊔ V₁ = ⊤`, and excision
holds for `(X, U, V₁)` AND for `(V, V.ι ⁻¹ᵁ U, V.ι ⁻¹ᵁ V₁)`, then excision holds for `(X, U, V)`! -/
private lemma ExcisionCoverQuad.isQuasiIso_of_le {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V) (hUV₁ : U ⊔ V₁ = ⊤)
    (CovV₁ : FinAffineCover V₁.toScheme)
    (hQ₁ : ∀ Q₁ : ExcisionCoverQuad U V₁, (Q₁.map sX).IsQuasiIso)
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  let CovU := Q.CovU
  let CovV := Q.CovV
  let CovUV₁ := CovU.interOpens CovV₁
  let CovUV := CovU.interOpens CovV
  let n0 := CovUV₁.m
  let n1 := CovUV.m
  let n2 := CovU.m
  let n3 := CovV₁.m
  let n4 := CovV.m
  let b0 := CovUV₁.toAmbient
  let b1 := CovUV.toAmbient
  let b2 := CovU.toAmbient
  let b3 := CovV₁.toAmbient
  let b4 := CovV.toAmbient
  let fUV : Fin (n0 + n1) → X.Opens := Fin.append b0 b1
  let fU : Fin ((n0 + n1) + n2) → X.Opens := Fin.append fUV b2
  let fV₁ : Fin (n0 + n3) → X.Opens := Fin.append b0 b3
  let fV : Fin (((n0 + n1) + n3) + n4) → X.Opens := Fin.append (Fin.append fUV b3) b4
  let fX : Fin ((((n0 + n1) + n2) + n3) + n4) → X.Opens := Fin.append (Fin.append fU b3) b4
  let CovUV_b : FinAffineCover (U ⊓ V).toScheme := FinAffineCover.ofOpensFamily fUV
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans (inf_le_inf_left U hV₁V)
      · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_le j)
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
      · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fUV t ↔ x ∈ U ⊓ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
        · simp only [fUV, Fin.append_left] at ht; exact inf_le_inf_left U hV₁V (CovUV₁.toAmbient_le i ht)
        · simp only [fUV, Fin.append_right] at ht; exact CovUV.toAmbient_le j ht
      · intro hx
        have h' : x ∈ ⨆ j, b1 j := by rw [CovUV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by simp only [fUV, Fin.append_right]; exact hj⟩)
  let CovU_b : FinAffineCover U.toScheme := FinAffineCover.ofOpensFamily fU
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fU, Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) s
        · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans inf_le_left
        · simp only [fUV, Fin.append_right]; exact (CovUV.toAmbient_le j).trans inf_le_left
      · simp only [fU, Fin.append_right]; exact CovU.toAmbient_le l)
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fU, Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) s
        · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
        · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
      · simp only [fU, Fin.append_right]; exact CovU.toAmbient_isAffine l)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fU t ↔ x ∈ U
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun s ht => ?_) (fun l ht => ?_) t
        · simp only [fU, Fin.append_left] at ht
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) s
          · simp only [fUV, Fin.append_left] at ht; exact (CovUV₁.toAmbient_le i ht).1
          · simp only [fUV, Fin.append_right] at ht; exact (CovUV.toAmbient_le j ht).1
        · simp only [fU, Fin.append_right] at ht; exact CovU.toAmbient_le l ht
      · intro hx
        have h' : x ∈ ⨆ l, b2 l := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
        exact ⟨Fin.natAdd (n0 + n1) l, by simp only [fU, Fin.append_right]; exact hl⟩)
  let CovV₁_b : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily fV₁
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fV₁, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans inf_le_right
      · simp only [fV₁, Fin.append_right]; exact CovV₁.toAmbient_le j)
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fV₁, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
      · simp only [fV₁, Fin.append_right]; exact CovV₁.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fV₁ t ↔ x ∈ V₁
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
        · simp only [fV₁, Fin.append_left] at ht; exact (CovUV₁.toAmbient_le i ht).2
        · simp only [fV₁, Fin.append_right] at ht; exact CovV₁.toAmbient_le j ht
      · intro hx
        have h' : x ∈ ⨆ j, b3 j := by rw [CovV₁.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by simp only [fV₁, Fin.append_right]; exact hj⟩)
  let CovV_b : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily fV
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fV, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun l => ?_) s
        · simp only [Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) r
          · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans (inf_le_right.trans hV₁V)
          · simp only [fUV, Fin.append_right]; exact (CovUV.toAmbient_le j).trans inf_le_right
        · simp only [Fin.append_right]; exact (CovV₁.toAmbient_le l).trans hV₁V
      · simp only [fV, Fin.append_right]; exact CovV.toAmbient_le l)
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fV, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun l => ?_) s
        · simp only [Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) r
          · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
          · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
        · simp only [Fin.append_right]; exact CovV₁.toAmbient_isAffine l
      · simp only [fV, Fin.append_right]; exact CovV.toAmbient_isAffine l)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fV t ↔ x ∈ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun s ht => ?_) (fun l ht => ?_) t
        · simp only [fV, Fin.append_left] at ht
          revert ht
          refine Fin.addCases (fun r ht => ?_) (fun l ht => ?_) s
          · simp only [Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) r
            · simp only [fUV, Fin.append_left] at ht; exact hV₁V (CovUV₁.toAmbient_le i ht).2
            · simp only [fUV, Fin.append_right] at ht; exact (CovUV.toAmbient_le j ht).2
          · simp only [Fin.append_right] at ht; exact hV₁V (CovV₁.toAmbient_le l ht)
        · simp only [fV, Fin.append_right] at ht; exact CovV.toAmbient_le l ht
      · intro hx
        have h' : x ∈ ⨆ l, b4 l := by rw [CovV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
        exact ⟨Fin.natAdd ((n0 + n1) + n3) l, by simp only [fV, Fin.append_right]; exact hl⟩)
  let CovX_b : FinAffineCover X :=
    { m := (((n0 + n1) + n2) + n3) + n4
      open_ := fX
      isAffine := fun t => by
        refine Fin.addCases (fun s => ?_) (fun l => ?_) t
        · simp only [fX, Fin.append_left]
          refine Fin.addCases (fun r => ?_) (fun l => ?_) s
          · simp only [Fin.append_left]
            refine Fin.addCases (fun q => ?_) (fun l => ?_) r
            · simp only [fU, Fin.append_left]
              refine Fin.addCases (fun i => ?_) (fun j => ?_) q
              · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
              · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
            · simp only [fU, Fin.append_right]; exact CovU.toAmbient_isAffine l
          · simp only [Fin.append_right]; exact CovV₁.toAmbient_isAffine l
        · simp only [fX, Fin.append_right]; exact CovV.toAmbient_isAffine l
      covers := by
        rw [← hUV₁]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fX t ↔ x ∈ U ⊔ V₁
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro _; have : x ∈ (⊤ : X.Opens) := trivial; rw [← hUV₁] at this; exact this
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ l, b2 l := by rw [CovU.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
            exact ⟨Fin.castAdd n4 (Fin.castAdd n3 (Fin.natAdd (n0 + n1) l)),
              by simp only [fX, fU, Fin.append_left, Fin.append_right]; exact hl⟩
          · have h' : x ∈ ⨆ l, b3 l := by rw [CovV₁.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
            exact ⟨Fin.castAdd n4 (Fin.natAdd ((n0 + n1) + n2) l),
              by simp only [fX, Fin.append_left, Fin.append_right]; exact hl⟩ }
  let ρX_XV : Fin ((n0 + n1) + n2) → Fin ((((n0 + n1) + n2) + n3) + n4) :=
    fun t => Fin.castAdd n4 (Fin.castAdd n3 t)
  let ρV_XV : Fin (n0 + n1) → Fin (((n0 + n1) + n3) + n4) :=
    fun s => Fin.castAdd n4 (Fin.castAdd n3 s)
  let πV_XV : Fin (((n0 + n1) + n3) + n4) → Fin ((((n0 + n1) + n2) + n3) + n4) :=
    Fin.addCases
      (fun s => Fin.castAdd n4 (Fin.addCases
        (fun r => Fin.castAdd n3 (Fin.castAdd n2 r))
        (fun l => Fin.natAdd ((n0 + n1) + n2) l) s))
      (fun l => Fin.natAdd (((n0 + n1) + n2) + n3) l)
  let πUV_XV : Fin (n0 + n1) → Fin ((n0 + n1) + n2) := Fin.castAdd n2
  let ρV₁ : Fin n0 → Fin (n0 + n3) := Fin.castAdd n3
  let πV₁_V : Fin (n0 + n3) → Fin (((n0 + n1) + n3) + n4) :=
    Fin.addCases
      (fun i => Fin.castAdd n4 (Fin.castAdd n3 (Fin.castAdd n1 i)))
      (fun l => Fin.castAdd n4 (Fin.natAdd (n0 + n1) l))
  let πUV₁_UV : Fin n0 → Fin (n0 + n1) := Fin.castAdd n1
  have hρX_XV : ∀ t, CovU_b.open_ t ≤ U.ι ⁻¹ᵁ CovX_b.open_ (ρX_XV t) := fun t x hx => by
    let t' : Fin ((n0 + n1) + n2) := t
    change U.ι x ∈ fX (Fin.castAdd n4 (Fin.castAdd n3 t'))
    simp only [fX, Fin.append_left]; exact hx
  have hρV_XV : ∀ s, CovUV_b.open_ s ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV_b.open_ (ρV_XV s) :=
    fun s x hx => by
      let s' : Fin (n0 + n1) := s
      change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ fV (Fin.castAdd n4 (Fin.castAdd n3 s'))
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fV, Fin.append_left]; exact hx
  have hπV_XV : ∀ t, CovV_b.open_ t ≤ V.ι ⁻¹ᵁ CovX_b.open_ (πV_XV t) := fun t x hx => by
    let t' : Fin (((n0 + n1) + n3) + n4) := t
    change V.ι x ∈ fV t' at hx
    change V.ι x ∈ fX (πV_XV t')
    revert hx
    refine Fin.addCases (fun s hx => ?_) (fun l hx => ?_) t'
    · simp only [πV_XV, Fin.addCases_left, fX, Fin.append_left]
      simp only [fV, Fin.append_left] at hx
      revert hx
      refine Fin.addCases (fun r hx => ?_) (fun l hx => ?_) s
      · simp only [Fin.addCases_left, Fin.append_left, fU]
        simpa only [Fin.append_left] using hx
      · simp only [Fin.addCases_right, Fin.append_right]
        simpa only [Fin.append_right] using hx
    · simp only [πV_XV, Fin.addCases_right, fX, Fin.append_right]
      simpa only [fV, Fin.append_right] using hx
  have hπUV_XV : ∀ s, CovUV_b.open_ s ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ CovU_b.open_ (πUV_XV s) :=
    fun s x hx => by
      let s' : Fin (n0 + n1) := s
      change U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ fU (Fin.castAdd n2 s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fU, Fin.append_left]; exact hx
  have hρV₁ : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) ⁻¹ᵁ CovV₁_b.open_ (ρV₁ i) :=
    fun i x hx => by
      change V₁.ι (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁) x) ∈ fV₁ (Fin.castAdd n3 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fV₁, Fin.append_left]; exact ⟨x, hx, rfl⟩
  have hπV₁_V : ∀ t, CovV₁_b.open_ t ≤ (X.homOfLE hV₁V) ⁻¹ᵁ CovV_b.open_ (πV₁_V t) := fun t x hx => by
    let t' : Fin (n0 + n3) := t
    change V₁.ι x ∈ fV₁ t' at hx
    change V.ι (X.homOfLE hV₁V x) ∈ fV (πV₁_V t')
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    revert hx
    refine Fin.addCases (fun i hx => ?_) (fun l hx => ?_) t'
    · simp only [πV₁_V, Fin.addCases_left, fV, Fin.append_left, fUV]
      simpa only [fV₁, Fin.append_left] using hx
    · simp only [πV₁_V, Fin.addCases_right, fV, Fin.append_left, Fin.append_right]
      simpa only [fV₁, Fin.append_right] using hx
  have hπUV₁_UV : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_inf_left U hV₁V)) ⁻¹ᵁ CovUV_b.open_ (πUV₁_UV i) :=
    fun i x hx => by
      change (U ⊓ V).ι (X.homOfLE (inf_le_inf_left U hV₁V) x) ∈ fUV (Fin.castAdd n1 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fUV, Fin.append_left]; exact ⟨x, hx, rfl⟩
  let Q_XV : ExcisionCoverQuad U V :=
    { CovX := CovX_b, CovU := CovU_b, CovV := CovV_b, CovUV := CovUV_b
      ρX := ρX_XV, hρX := hρX_XV, ρV := ρV_XV, hρV := hρV_XV
      πV := πV_XV, hπV := hπV_XV, πUV := πUV_XV, hπUV := hπUV_XV
      hidx := by
        funext s
        let s' : Fin (n0 + n1) := s
        change πV_XV (ρV_XV s') = ρX_XV (πUV_XV s')
        simp [πV_XV, ρV_XV, ρX_XV, πUV_XV] }
  let Q_XV₁ : ExcisionCoverQuad U V₁ :=
    { CovX := CovX_b, CovU := CovU_b, CovV := CovV₁_b, CovUV := CovUV₁
      ρX := ρX_XV, hρX := hρX_XV, ρV := ρV₁, hρV := hρV₁
      πV := πV_XV ∘ πV₁_V
      hπV := fun t x hx => by
        have h1 : X.homOfLE hV₁V x ∈ CovV_b.open_ (πV₁_V t) := hπV₁_V t hx
        have h2 : V.ι (X.homOfLE hV₁V x) ∈ CovX_b.open_ (πV_XV (πV₁_V t)) := hπV_XV _ h1
        have hpt : V.ι (X.homOfLE hV₁V x) = V₁.ι x := by
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        change V₁.ι x ∈ CovX_b.open_ (πV_XV (πV₁_V t))
        rwa [← hpt]
      πUV := πUV_XV ∘ πUV₁_UV
      hπUV := fun i x hx => by
        have h1 : X.homOfLE (inf_le_inf_left U hV₁V) x ∈ CovUV_b.open_ (πUV₁_UV i) := hπUV₁_UV i hx
        have h2 : X.homOfLE (inf_le_left : U ⊓ V ≤ U) (X.homOfLE (inf_le_inf_left U hV₁V) x) ∈
            CovU_b.open_ (πUV_XV (πUV₁_UV i)) := hπUV_XV _ h1
        have hhom : X.homOfLE (inf_le_inf_left U hV₁V) ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
            X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) := by
          rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
        have hpt : X.homOfLE (inf_le_left : U ⊓ V ≤ U) (X.homOfLE (inf_le_inf_left U hV₁V) x) =
            X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) x := by
          rw [← Scheme.Hom.comp_apply, hhom]
        change X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) x ∈ CovU_b.open_ (πUV_XV (πUV₁_UV i))
        rwa [← hpt]
      hidx := by
        funext i
        let i' : Fin n0 := i
        change πV_XV (πV₁_V (ρV₁ i')) = ρX_XV (πUV_XV (πUV₁_UV i'))
        simp [πV_XV, πV₁_V, ρV₁, ρX_XV, πUV_XV, πUV₁_UV] }
  rw [Q.isQuasiIso_iff sX Q_XV]
  have h13 : (Q_XV₁.map sX).IsQuasiIso := hQ₁ Q_XV₁
  have hsq23 : (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) (sY := V₁.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovV₁_b ρV₁ hρV₁).comp
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V) =
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV).comp
      (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV_b CovV_b ρV_XV hρV_XV) :=
    pullbackChainMap_comm_sq _ _ _ _
      (by rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      CovV_b CovV₁_b CovUV_b CovUV₁ πV₁_V hπV₁_V ρV_XV hρV_XV ρV₁ hρV₁ πUV₁_UV hπUV₁_UV
      (by funext i; change πV₁_V (ρV₁ i) = ρV_XV (πUV₁_UV i); dsimp only [πV₁_V, ρV₁, ρV_XV, πUV₁_UV]; exact Fin.addCases_left i)
  let φ23 := KComplex.fibMap
    (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V)
    (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV)
    hsq23
  -- Prove `φ23.IsQuasiIso` via `fibMap_isQuasiIso_iff_of_isos` + `hQ₂`!
  have h23 : φ23.IsQuasiIso := by
    let eV : V.toScheme ≅ V.toScheme := Iso.refl V.toScheme
    let eU_V := preimageOpensIso V U
    let eV₁ := preimageOpensIsoOfLE hV₁V
    let eUV₁ := preimageInfOpensIso U hV₁V
    have hj₁_sq : (V.ι ⁻¹ᵁ U).ι ≫ eV.hom = eU_V.hom ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) := by
      simp only [eV, Iso.refl_hom, Category.comp_id]
      exact (preimageOpensIso_hom_homOfLE V U).symm
    have hj₂_sq : V.toScheme.homOfLE (inf_le_right : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ V₁) ≫
        eV₁.hom = eUV₁.hom ≫ X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁) := by
      rw [← cancel_mono V₁.ι, Category.assoc, Category.assoc, preimageOpensIsoOfLE_hom_fac,
          Scheme.homOfLE_ι, preimageInfOpensIso_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]
    have hfX_sq : (V.ι ⁻¹ᵁ V₁).ι ≫ eV.hom = eV₁.hom ≫ X.homOfLE hV₁V := by
      simp only [eV, Iso.refl_hom, Category.comp_id]
      exact (preimageOpensIsoOfLE_hom_homOfLE hV₁V).symm
    have hfU_sq : V.toScheme.homOfLE (inf_le_left : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ U) ≫
        eU_V.hom = eUV₁.hom ≫ X.homOfLE (inf_le_inf_left U hV₁V) := by
      rw [← cancel_mono (U ⊓ V).ι, Category.assoc, Category.assoc, preimageOpensIso_hom_fac,
          Scheme.homOfLE_ι, preimageInfOpensIso_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]
    have hρ₁' : ∀ i, (CovUV_b.pullbackIso eU_V).open_ i ≤
        (V.ι ⁻¹ᵁ U).ι ⁻¹ᵁ (CovV_b.pullbackIso eV).open_ (ρV_XV i) := fun i x hx => by
      change eV.hom ((V.ι ⁻¹ᵁ U).ι x) ∈ CovV_b.open_ (ρV_XV i)
      rw [← Scheme.Hom.comp_apply, hj₁_sq, Scheme.Hom.comp_apply]
      exact hρV_XV i hx
    have hρ₂' : ∀ i, (CovUV₁.pullbackIso eUV₁).open_ i ≤
        (V.toScheme.homOfLE (inf_le_right : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ V₁)) ⁻¹ᵁ
          (CovV₁_b.pullbackIso eV₁).open_ (ρV₁ i) := fun i x hx => by
      change eV₁.hom (V.toScheme.homOfLE inf_le_right x) ∈ CovV₁_b.open_ (ρV₁ i)
      rw [← Scheme.Hom.comp_apply, hj₂_sq, Scheme.Hom.comp_apply]
      exact hρV₁ i hx
    have hπX' : ∀ i, (CovV₁_b.pullbackIso eV₁).open_ i ≤
        (V.ι ⁻¹ᵁ V₁).ι ⁻¹ᵁ (CovV_b.pullbackIso eV).open_ (πV₁_V i) := fun i x hx => by
      change eV.hom ((V.ι ⁻¹ᵁ V₁).ι x) ∈ CovV_b.open_ (πV₁_V i)
      rw [← Scheme.Hom.comp_apply, hfX_sq, Scheme.Hom.comp_apply]
      exact hπV₁_V i hx
    have hπU' : ∀ i, (CovUV₁.pullbackIso eUV₁).open_ i ≤
        (V.toScheme.homOfLE (inf_le_left : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ U)) ⁻¹ᵁ
          (CovUV_b.pullbackIso eU_V).open_ (πUV₁_UV i) := fun i x hx => by
      change eU_V.hom (V.toScheme.homOfLE inf_le_left x) ∈ CovUV_b.open_ (πUV₁_UV i)
      rw [← Scheme.Hom.comp_apply, hfU_sq, Scheme.Hom.comp_apply]
      exact hπUV₁_UV i hx
    let Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁) :=
      { CovX := CovV_b.pullbackIso eV
        CovU := CovUV_b.pullbackIso eU_V
        CovV := CovV₁_b.pullbackIso eV₁
        CovUV := CovUV₁.pullbackIso eUV₁
        ρX := ρV_XV, hρX := hρ₁', ρV := ρV₁, hρV := hρ₂'
        πV := πV₁_V, hπV := hπX', πUV := πUV₁_UV, hπUV := hπU'
        hidx := by funext i; change πV₁_V (ρV₁ i) = ρV_XV (πUV₁_UV i); dsimp only [πV₁_V, ρV₁, ρV_XV, πUV₁_UV]; exact Fin.addCases_left i }
    rw [fibMap_isQuasiIso_iff_of_isos
      (sX₁ := V.ι ≫ sX) (sU₁ := (U ⊓ V).ι ≫ sX) (sX₂ := V₁.ι ≫ sX) (sU₂ := (U ⊓ V₁).ι ≫ sX)
      (sX₁' := V.ι ≫ sX) (sU₁' := (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ sX)
      (sX₂' := (V.ι ⁻¹ᵁ V₁).ι ≫ V.ι ≫ sX) (sU₂' := ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁)).ι ≫ V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by simp only [Scheme.homOfLE_ι])
      eV eU_V eV₁ eUV₁ (Category.id_comp _)
      (by rw [← Category.assoc, preimageOpensIso_hom_fac, Category.assoc])
      (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by rw [← Category.assoc, preimageInfOpensIso_hom_fac, Category.assoc])
      hj₁_sq hj₂_sq hfX_sq hfU_sq
      CovV_b CovUV_b CovV₁_b CovUV₁ ρV_XV hρV_XV ρV₁ hρV₁ πV₁_V hπV₁_V πUV₁_UV hπUV₁_UV
      (by funext i; change πV₁_V (ρV₁ i) = ρV_XV (πUV₁_UV i); dsimp only [πV₁_V, ρV₁, ρV_XV, πUV₁_UV]; exact Fin.addCases_left i)
      hρ₁' hρ₂' hπX' hπU']
    exact hQ₂ Q₂
  -- Finally, `φ23 ∘ Q_XV.map = Q_XV₁.map` strictly on the nose!
  have hcomp : φ23.comp (Q_XV.map sX) = Q_XV₁.map sX := by
    apply KChainMap.ext; intro d; refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · have h1 := pullbackChainMap_comp
        (sX := V₁.ι ≫ sX) (sY := V.ι ≫ sX) (sZ := sX)
        (f := X.homOfLE hV₁V) (g := V.ι)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
        CovV₁_b CovV_b CovX_b πV₁_V hπV₁_V πV_XV hπV_XV
      have hV1 : X.homOfLE hV₁V ≫ V.ι = V₁.ι := Scheme.homOfLE_ι X hV₁V
      have haux : ∀ (f : V₁.toScheme ⟶ X) (hf : f = V₁.ι) (hfs : f ≫ sX = V₁.ι ≫ sX)
          (hp : ∀ t, CovV₁_b.open_ t ≤ f ⁻¹ᵁ CovX_b.open_ ((πV_XV ∘ πV₁_V) t)),
          (pullbackChainMap hfs CovV₁_b CovX_b (πV_XV ∘ πV₁_V) hp).f d p.1 =
          (pullbackChainMap (f := V₁.ι) (sY := sX) rfl CovV₁_b CovX_b (πV_XV ∘ πV₁_V) Q_XV₁.hπV).f d p.1 := by
        intro f hf hfs hp; subst hf; rfl
      exact (LinearMap.congr_fun (congrArg (fun φ => φ.f d) h1) p.1).trans (haux _ hV1 _ _)
    · have h2 := pullbackChainMap_comp
        (sX := (U ⊓ V₁).ι ≫ sX) (sY := (U ⊓ V).ι ≫ sX) (sZ := U.ι ≫ sX)
        (f := X.homOfLE (inf_le_inf_left U hV₁V))
        (g := X.homOfLE (inf_le_left : U ⊓ V ≤ U))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CovUV₁ CovUV_b CovU_b πUV₁_UV hπUV₁_UV πUV_XV hπUV_XV
      have hUV1 : X.homOfLE (inf_le_inf_left U hV₁V) ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
          X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) := by
        rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have haux : ∀ (f : (U ⊓ V₁).toScheme ⟶ U.toScheme) (hf : f = X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U))
          (hfs : f ≫ U.ι ≫ sX = (U ⊓ V₁).ι ≫ sX)
          (hp : ∀ i, CovUV₁.open_ i ≤ f ⁻¹ᵁ CovU_b.open_ ((πUV_XV ∘ πUV₁_UV) i)),
          (pullbackChainMap hfs CovUV₁ CovU_b (πUV_XV ∘ πUV₁_UV) hp).f (d - 1) p.2 =
          (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U)) (sY := U.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovU_b (πUV_XV ∘ πUV₁_UV) Q_XV₁.hπUV).f
            (d - 1) p.2 := by
        intro f hf hfs hp; subst hf; rfl
      exact (LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) h2) p.2).trans (haux _ hUV1 _ _)
  intro n
  have hbi : Function.Bijective (φ23.mapH n ∘ (Q_XV.map sX).mapH n) := by
    have hcoe : (φ23.mapH n : _ → _) ∘ ((Q_XV.map sX).mapH n : _ → _) = ((Q_XV₁.map sX).mapH n : _ → _) := by
      funext z
      induction z using Submodule.Quotient.induction_on with | H z =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) hcomp) z.1
    rw [hcoe]; exact h13 n
  exact (Function.Bijective.of_comp_iff' (h23 n) _).mp hbi

/-- **General Zariski Excision (Quasi-Iso Form):** For ANY separated `K`-scheme `X`, opens
`U, V : X.Opens` with `U ⊔ V = ⊤` admitting finite affine covers, and ANY `ExcisionCoverQuad U V`,
the excision chain map `Q.map sX` is a quasi-isomorphism! -/
theorem ExcisionCoverQuad.isQuasiIso_of_sup_eq_top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  suffices hgen : ∀ (k : ℕ) (X' : Scheme.{u}) [X'.IsSeparated]
      (sX' : X' ⟶ Spec (CommRingCat.of K)) (U' V' : X'.Opens) (hUV' : U' ⊔ V' = ⊤)
      (Q' : ExcisionCoverQuad U' V'),
      (∃ W : Fin k → X'.Opens, (∀ i, IsAffineOpen (W i)) ∧ ⨆ i, W i = V') →
      (Q'.map sX').IsQuasiIso from
    hgen Q.CovV.m X sX U V hUV Q ⟨Q.CovV.toAmbient, Q.CovV.toAmbient_isAffine, Q.CovV.toAmbient_iSup⟩
  intro k
  induction k with
  | zero =>
    intro X' _ sX' U' V' hUV' Q' ⟨Wfam, _, hWsup⟩
    have hVbot : V' = ⊥ := by
      rw [← hWsup]; refine SetLike.ext fun x => ?_
      simp only [Opens.mem_iSup]
      exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
    have hUtop : U' = ⊤ := by rw [hVbot, sup_bot_eq] at hUV'; exact hUV'
    have : IsIso U'.ι := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      exact ⟨inferInstance, ⟨fun x => ⟨⟨x, hUtop.symm ▸ trivial⟩, rfl⟩⟩⟩
    have : IsIso (X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun x => ⟨⟨x.1, ⟨hUtop.symm ▸ trivial, x.2⟩⟩, ?_⟩⟩⟩
      exact Subtype.ext (congrArg
        (fun f : (U' ⊓ V').toScheme ⟶ X' => f.base ⟨x.1, ⟨hUtop.symm ▸ trivial, x.2⟩⟩)
        (Scheme.homOfLE_ι X' (inf_le_right : U' ⊓ V' ≤ V')))
    intro d
    have hsub1 : Subsingleton ((supportComplex (j := U'.ι) (sX := sX') rfl
        Q'.CovX Q'.CovU Q'.ρX Q'.hρX).H d) :=
      @Equiv.subsingleton _ _
        (H_dR_support_equiv (j := U'.ι) (sX := sX') rfl ⟨Q'.CovX⟩ ⟨Q'.CovU⟩ Q'.CovX Q'.CovU
          Q'.ρX Q'.hρX d).toEquiv
        (H_dR_support_vanish_of_isIso (j := U'.ι) (sX := sX') rfl ⟨Q'.CovX⟩ ⟨Q'.CovU⟩ d)
    have hsub2 : Subsingleton ((supportComplex (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
        (sX := V'.ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι])
        Q'.CovV Q'.CovUV Q'.ρV Q'.hρV).H d) :=
      @Equiv.subsingleton _ _
        (H_dR_support_equiv (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sX := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨Q'.CovV⟩ ⟨Q'.CovUV⟩ Q'.CovV Q'.CovUV
          Q'.ρV Q'.hρV d).toEquiv
        (H_dR_support_vanish_of_isIso (j := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
          (sX := V'.ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι]) ⟨Q'.CovV⟩ ⟨Q'.CovUV⟩ d)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    intro X' _ sX' U' V' hUV' Q' ⟨Wfam, hWaff, hWsup⟩
    let W : X'.Opens := Wfam (Fin.last k)
    have hW_aff : IsAffineOpen W := hWaff (Fin.last k)
    have hW_le : W ≤ V' := hWsup ▸ le_iSup Wfam (Fin.last k)
    let fV₁ : Fin k → X'.Opens := fun i => Wfam i.castSucc
    let V₁ : X'.Opens := ⨆ i : Fin k, fV₁ i
    have hV₁_le : V₁ ≤ V' := iSup_le fun i => hWsup ▸ le_iSup Wfam i.castSucc
    have hV_split : V₁ ⊔ W = V' := by
      rw [← hWsup]; apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin k, fV₁ i) ⊔ W ↔ x ∈ ⨆ j, Wfam j
      simp only [Opens.mem_sup, Opens.mem_iSup]
      constructor
      · rintro (⟨i, hi⟩ | hw)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last k, hw⟩
      · rintro ⟨j, hj⟩
        revert hj
        exact Fin.lastCases (fun hj => Or.inr hj) (fun i hj => Or.inl ⟨i, hj⟩) j
    let CovV₁ : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily fV₁
      (fun i => le_iSup fV₁ i) (fun i => hWaff i.castSucc) rfl
    let U₁ : X'.Opens := U' ⊔ W
    have hU₁V₁ : U₁ ⊔ V₁ = ⊤ := by
      rw [← hUV', ← hV_split]; simp only [U₁, sup_assoc, sup_comm W V₁]
    have hU₁_cap_V : U₁ ⊓ V' = (U' ⊓ V') ⊔ W := by
      apply Opens.ext; ext x
      change x ∈ (U' ⊔ W) ⊓ V' ↔ x ∈ (U' ⊓ V') ⊔ W
      simp only [Opens.mem_inf, Opens.mem_sup]
      exact ⟨fun ⟨h1, hv⟩ => h1.imp (fun hu => ⟨hu, hv⟩) id,
        fun h => h.elim (fun ⟨hu, hv⟩ => ⟨Or.inl hu, hv⟩) (fun hw => ⟨Or.inr hw, hW_le hw⟩)⟩
    let CovU' := Q'.CovU
    let CovUV' := CovU'.interOpens Q'.CovV
    let b0 := CovUV'.toAmbient
    let b1 := CovU'.toAmbient
    let b2 : Fin 1 → X'.Opens := fun _ => W
    let b3 := fV₁
    let n0 := CovUV'.m
    let n1 := CovU'.m
    let fU : Fin (n0 + n1) → X'.Opens := Fin.append b0 b1
    let fU₁V : Fin (n0 + 1) → X'.Opens := Fin.append b0 b2
    let fU₁ : Fin ((n0 + n1) + 1) → X'.Opens := Fin.append fU b2
    let fV : Fin ((n0 + 1) + k) → X'.Opens := Fin.append fU₁V b3
    let fX : Fin (((n0 + n1) + 1) + k) → X'.Opens := Fin.append fU₁ b3
    let CovU_b : FinAffineCover U'.toScheme := FinAffineCover.ofOpensFamily fU
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · simp only [fU, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans inf_le_left
        · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_le j)
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
        · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j)
      (by
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU t ↔ x ∈ U'
        simp only [Opens.mem_iSup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
          · simp only [fU, Fin.append_left] at ht; exact (CovUV'.toAmbient_le i ht).1
          · simp only [fU, Fin.append_right] at ht; exact CovU'.toAmbient_le j ht
        · intro hx
          have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
          exact ⟨Fin.natAdd n0 j, by simp only [fU, Fin.append_right]; exact hj⟩)
    let CovU₁V_b : FinAffineCover (U₁ ⊓ V').toScheme := FinAffineCover.ofOpensFamily fU₁V
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun _ => ?_) t
        · simp only [fU₁V, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans (inf_le_inf_right V' le_sup_left)
        · simp only [fU₁V, Fin.append_right]; exact le_inf le_sup_right hW_le)
      (fun t => by
        refine Fin.addCases (fun i => ?_) (fun _ => ?_) t
        · simp only [fU₁V, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
        · simp only [fU₁V, Fin.append_right]; exact hW_aff)
      (by
        rw [hU₁_cap_V]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU₁V t ↔ x ∈ (U' ⊓ V') ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun _ ht => ?_) t
          · simp only [fU₁V, Fin.append_left] at ht; exact Or.inl (CovUV'.toAmbient_le i ht)
          · simp only [fU₁V, Fin.append_right] at ht; exact Or.inr ht
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ i, b0 i := by rw [CovUV'.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨i, hi⟩ := h'
            exact ⟨Fin.castAdd 1 i, by simp only [fU₁V, Fin.append_left]; exact hi⟩
          · exact ⟨Fin.natAdd n0 0, by simp only [fU₁V, Fin.append_right]; exact hx⟩)
    let CovU₁_b : FinAffineCover U₁.toScheme := FinAffineCover.ofOpensFamily fU₁
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun _ => ?_) t
        · simp only [fU₁, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) s
          · simp only [fU, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans (inf_le_left.trans le_sup_left)
          · simp only [fU, Fin.append_right]; exact (CovU'.toAmbient_le j).trans le_sup_left
        · simp only [fU₁, Fin.append_right]; exact le_sup_right)
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun _ => ?_) t
        · simp only [fU₁, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) s
          · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
          · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j
        · simp only [fU₁, Fin.append_right]; exact hW_aff)
      (by
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fU₁ t ↔ x ∈ U' ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun s ht => ?_) (fun _ ht => ?_) t
          · simp only [fU₁, Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) s
            · simp only [fU, Fin.append_left] at ht; exact Or.inl (CovUV'.toAmbient_le i ht).1
            · simp only [fU, Fin.append_right] at ht; exact Or.inl (CovU'.toAmbient_le j ht)
          · simp only [fU₁, Fin.append_right] at ht; exact Or.inr ht
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.castAdd 1 (Fin.natAdd n0 j),
              by simp only [fU₁, fU, Fin.append_left, Fin.append_right]; exact hj⟩
          · exact ⟨Fin.natAdd (n0 + n1) 0, by simp only [fU₁, Fin.append_right]; exact hx⟩)
    let CovV_b : FinAffineCover V'.toScheme := FinAffineCover.ofOpensFamily fV
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun j => ?_) t
        · simp only [fV, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun _ => ?_) s
          · simp only [fU₁V, Fin.append_left]; exact (CovUV'.toAmbient_le i).trans inf_le_right
          · simp only [fU₁V, Fin.append_right]; exact hW_le
        · simp only [fV, Fin.append_right]; exact hWsup ▸ le_iSup Wfam j.castSucc)
      (fun t => by
        refine Fin.addCases (fun s => ?_) (fun j => ?_) t
        · simp only [fV, Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun _ => ?_) s
          · simp only [fU₁V, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
          · simp only [fU₁V, Fin.append_right]; exact hW_aff
        · simp only [fV, Fin.append_right]; exact hWaff j.castSucc)
      (by
        rw [← hV_split]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fV t ↔ x ∈ V₁ ⊔ W
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases (fun s ht => ?_) (fun j ht => ?_) t
          · simp only [fV, Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun _ ht => ?_) s
            · simp only [fU₁V, Fin.append_left] at ht
              have hv : x ∈ V' := (CovUV'.toAmbient_le i ht).2
              rw [← hV_split] at hv; exact hv
            · simp only [fU₁V, Fin.append_right] at ht; exact Or.inr ht
          · simp only [fV, Fin.append_right] at ht; exact Or.inl (le_iSup fV₁ j ht)
        · rintro (hx | hx)
          · rw [Opens.mem_iSup] at hx; obtain ⟨j, hj⟩ := hx
            exact ⟨Fin.natAdd (n0 + 1) j, by simp only [fV, Fin.append_right]; exact hj⟩
          · exact ⟨Fin.castAdd k (Fin.natAdd n0 0),
              by simp only [fV, fU₁V, Fin.append_left, Fin.append_right]; exact hx⟩)
    let CovX_b : FinAffineCover X' :=
      { m := ((n0 + n1) + 1) + k
        open_ := fX
        isAffine := fun t => by
          refine Fin.addCases (fun s => ?_) (fun j => ?_) t
          · simp only [fX, Fin.append_left]
            refine Fin.addCases (fun r => ?_) (fun _ => ?_) s
            · simp only [fU₁, Fin.append_left]
              refine Fin.addCases (fun i => ?_) (fun j => ?_) r
              · simp only [fU, Fin.append_left]; exact CovUV'.toAmbient_isAffine i
              · simp only [fU, Fin.append_right]; exact CovU'.toAmbient_isAffine j
            · simp only [fU₁, Fin.append_right]; exact hW_aff
          · simp only [fX, Fin.append_right]; exact hWaff j.castSucc
        covers := by
          rw [← hU₁V₁]
          apply Opens.ext; ext x
          change x ∈ ⨆ t, fX t ↔ x ∈ (U' ⊔ W) ⊔ V₁
          simp only [Opens.mem_iSup, Opens.mem_sup]
          constructor
          · rintro ⟨t, ht⟩
            revert ht
            refine Fin.addCases (fun s ht => ?_) (fun j ht => ?_) t
            · simp only [fX, Fin.append_left] at ht
              revert ht
              refine Fin.addCases (fun r ht => ?_) (fun _ ht => ?_) s
              · simp only [fU₁, Fin.append_left] at ht
                revert ht
                refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) r
                · simp only [fU, Fin.append_left] at ht; exact Or.inl (Or.inl (CovUV'.toAmbient_le i ht).1)
                · simp only [fU, Fin.append_right] at ht; exact Or.inl (Or.inl (CovU'.toAmbient_le j ht))
              · simp only [fU₁, Fin.append_right] at ht; exact Or.inl (Or.inr ht)
            · simp only [fX, Fin.append_right] at ht; exact Or.inr (le_iSup fV₁ j ht)
          · rintro ((hx | hx) | hx)
            · have h' : x ∈ ⨆ j, b1 j := by rw [CovU'.toAmbient_iSup]; exact hx
              rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
              exact ⟨Fin.castAdd k (Fin.castAdd 1 (Fin.natAdd n0 j)),
                by simp only [fX, fU₁, fU, Fin.append_left, Fin.append_right]; exact hj⟩
            · exact ⟨Fin.castAdd k (Fin.natAdd (n0 + n1) 0),
                by simp only [fX, fU₁, Fin.append_left, Fin.append_right]; exact hx⟩
            · rw [Opens.mem_iSup] at hx; obtain ⟨j, hj⟩ := hx
              exact ⟨Fin.natAdd ((n0 + n1) + 1) j, by simp only [fX, Fin.append_right]; exact hj⟩ }
    let iU_U₁ : Fin (n0 + n1) → Fin ((n0 + n1) + 1) := Fin.castAdd 1
    let iU₁_X : Fin ((n0 + n1) + 1) → Fin (((n0 + n1) + 1) + k) := Fin.castAdd k
    let iUV_U₁V : Fin n0 → Fin (n0 + 1) := Fin.castAdd 1
    let iU₁V_V : Fin (n0 + 1) → Fin ((n0 + 1) + k) := Fin.castAdd k
    let pUV_U : Fin n0 → Fin (n0 + n1) := Fin.castAdd n1
    let pU₁V_U₁ : Fin (n0 + 1) → Fin ((n0 + n1) + 1) :=
      Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd n1 i)) (fun r => Fin.natAdd (n0 + n1) r)
    let pV_X : Fin ((n0 + 1) + k) → Fin (((n0 + n1) + 1) + k) :=
      Fin.addCases (fun s => Fin.castAdd k (pU₁V_U₁ s)) (fun j => Fin.natAdd ((n0 + n1) + 1) j)
    have hiU₁_X : ∀ s, CovU₁_b.open_ s ≤ U₁.ι ⁻¹ᵁ CovX_b.open_ (iU₁_X s) := fun s x hx => by
      let s' : Fin ((n0 + n1) + 1) := s
      change U₁.ι x ∈ fX (Fin.castAdd k s'); simp only [fX, Fin.append_left]; exact hx
    have hiU_U₁ : ∀ t, CovU_b.open_ t ≤ (X'.homOfLE (le_sup_left : U' ≤ U₁)) ⁻¹ᵁ CovU₁_b.open_ (iU_U₁ t) :=
      fun t x hx => by
        let t' : Fin (n0 + n1) := t
        change U₁.ι (X'.homOfLE (le_sup_left : U' ≤ U₁) x) ∈ fU₁ (Fin.castAdd 1 t')
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU₁, Fin.append_left]; exact hx
    have hiU₁V_V : ∀ s, CovU₁V_b.open_ s ≤
        (X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V')) ⁻¹ᵁ CovV_b.open_ (iU₁V_V s) := fun s x hx => by
      let s' : Fin (n0 + 1) := s
      change V'.ι (X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V') x) ∈ fV (Fin.castAdd k s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fV, Fin.append_left]; exact hx
    have hiUV_U₁V : ∀ i, CovUV'.open_ i ≤
        (X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁))) ⁻¹ᵁ CovU₁V_b.open_ (iUV_U₁V i) :=
      fun i x hx => by
        change (U₁ ⊓ V').ι (X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) x) ∈
          fU₁V (Fin.castAdd 1 i)
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU₁V, Fin.append_left]
        exact ⟨x, hx, rfl⟩
    have hpU₁V_U₁ : ∀ s, CovU₁V_b.open_ s ≤
        (X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) ⁻¹ᵁ CovU₁_b.open_ (pU₁V_U₁ s) := fun s x hx => by
      let s' : Fin (n0 + 1) := s
      change (U₁ ⊓ V').ι x ∈ fU₁V s' at hx
      change U₁.ι (X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁) x) ∈ fU₁ (pU₁V_U₁ s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      revert hx
      refine Fin.addCases (fun i hx => ?_) (fun r hx => ?_) s'
      · simp only [pU₁V_U₁, Fin.addCases_left, fU₁, Fin.append_left, fU]
        simpa only [fU₁V, Fin.append_left] using hx
      · simp only [pU₁V_U₁, Fin.addCases_right, fU₁, Fin.append_right]
        simpa only [fU₁V, Fin.append_right] using hx
    let Q_b : ExcisionCoverQuad U' V' :=
      { CovX := CovX_b, CovU := CovU_b, CovV := CovV_b, CovUV := CovUV'
        ρX := iU₁_X ∘ iU_U₁
        hρX := fun t x hx => by
          let t' : Fin (n0 + n1) := t
          change U'.ι x ∈ fX (Fin.castAdd k (Fin.castAdd 1 t'))
          simp only [fX, fU₁, Fin.append_left]; exact hx
        ρV := iU₁V_V ∘ iUV_U₁V
        hρV := fun i x hx => by
          change V'.ι (X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V') x) ∈
            fV (Fin.castAdd k (Fin.castAdd 1 i))
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
          simp only [fV, fU₁V, Fin.append_left]
          exact ⟨x, hx, rfl⟩
        πV := pV_X
        hπV := fun t x hx => by
          let t' : Fin ((n0 + 1) + k) := t
          change V'.ι x ∈ fV t' at hx
          change V'.ι x ∈ fX (pV_X t')
          revert hx
          refine Fin.addCases (fun s hx => ?_) (fun j hx => ?_) t'
          · simp only [pV_X, Fin.addCases_left, fX, Fin.append_left]
            simp only [fV, Fin.append_left] at hx
            revert hx
            refine Fin.addCases (fun i hx => ?_) (fun r hx => ?_) s
            · simp only [pU₁V_U₁, Fin.addCases_left, fU₁, Fin.append_left, fU]
              simpa only [fU₁V, Fin.append_left] using hx
            · simp only [pU₁V_U₁, Fin.addCases_right, fU₁, Fin.append_right]
              simpa only [fU₁V, Fin.append_right] using hx
          · simp only [pV_X, Fin.addCases_right, fX, Fin.append_right]
            simpa only [fV, Fin.append_right] using hx
        πUV := pUV_U
        hπUV := fun i x hx => by
          change U'.ι (X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U') x) ∈ fU (Fin.castAdd n1 i)
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; simp only [fU, Fin.append_left]
          exact ⟨x, hx, rfl⟩
        hidx := by
          funext i
          let i' : Fin n0 := i
          change pV_X (iU₁V_V (iUV_U₁V i')) = iU₁_X (iU_U₁ (pUV_U i'))
          simp [pV_X, pU₁V_U₁, iU₁V_V, iUV_U₁V, iU₁_X, iU_U₁, pUV_U] }
    rw [Q'.isQuasiIso_iff sX' Q_b]
    -- Step A: Left square `Fib(X' → U₁) → Fib(V' → U₁ ⊓ V')` via `isQuasiIso_of_le` + IH (`k`)!
    let Q_L : ExcisionCoverQuad U₁ V' :=
      { CovX := CovX_b, CovU := CovU₁_b, CovV := CovV_b, CovUV := CovU₁V_b
        ρX := iU₁_X, hρX := hiU₁_X, ρV := iU₁V_V, hρV := hiU₁V_V
        πV := pV_X, hπV := Q_b.hπV, πUV := pU₁V_U₁, hπUV := hpU₁V_U₁
        hidx := by
          funext s
          let s' : Fin (n0 + 1) := s
          change pV_X (iU₁V_V s') = iU₁_X (pU₁V_U₁ s')
          simp [pV_X, iU₁V_V, iU₁_X] }
    have hL_qis : (Q_L.map sX').IsQuasiIso := by
      have hV_sup : (V'.ι ⁻¹ᵁ U₁) ⊔ (V'.ι ⁻¹ᵁ V₁) = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ U₁ ∨ x.1 ∈ V₁ ↔ True
        have hx : x.1 ∈ U₁ ⊔ V₁ := by rw [hU₁V₁]; trivial
        exact ⟨fun _ => trivial, fun _ => hx⟩
      have hV₁_aff_in_V : ∀ i : Fin k, IsAffineOpen (V'.ι ⁻¹ᵁ fV₁ i) := fun i => by
        rw [← V'.ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr ((le_iSup fV₁ i).trans hV₁_le)]
        exact hWaff i.castSucc
      have hV₁_sup_in_V : (⨆ i : Fin k, V'.ι ⁻¹ᵁ fV₁ i) = V'.ι ⁻¹ᵁ V₁ := by
        apply Opens.ext; ext x
        change (x ∈ ⨆ i : Fin k, V'.ι ⁻¹ᵁ fV₁ i) ↔ x.1 ∈ ⨆ i : Fin k, fV₁ i
        simp only [Opens.mem_iSup]; rfl
      exact ExcisionCoverQuad.isQuasiIso_of_le sX' hV₁_le hU₁V₁ CovV₁
        (fun Q₁ => ih X' sX' U₁ V₁ hU₁V₁ Q₁ ⟨fV₁, fun i => hWaff i.castSucc, rfl⟩)
        (fun Q₂ => ih V'.toScheme (V'.ι ≫ sX') (V'.ι ⁻¹ᵁ U₁) (V'.ι ⁻¹ᵁ V₁) hV_sup Q₂
          ⟨fun i => V'.ι ⁻¹ᵁ fV₁ i, hV₁_aff_in_V, hV₁_sup_in_V⟩)
        Q_L
    -- Step B: Right square `Fib(U₁ → U') → Fib(U₁ ⊓ V' → U' ⊓ V')` via `isQuasiIso_of_le` + affine `W`!
    have hR_sq := pullbackChainMap_comm_sq
      (sA := U₁.ι ≫ sX') (sB := (U₁ ⊓ V').ι ≫ sX') (sC := U'.ι ≫ sX') (sD := (U' ⊓ V').ι ≫ sX')
      (f1 := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁))
      (f2 := X'.homOfLE (le_sup_left : U' ≤ U₁))
      (g1 := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
      (g2 := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U'))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (by rw [← cancel_mono U₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      CovU₁_b CovU₁V_b CovU_b CovUV' pU₁V_U₁ hpU₁V_U₁ iU_U₁ hiU_U₁
      iUV_U₁V hiUV_U₁V pUV_U Q_b.hπUV
      (by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i)
    have hR_qis : (KComplex.fibMap
        (pullbackChainMap (f := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) (sY := U₁.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovU₁_b pU₁V_U₁ hpU₁V_U₁)
        (pullbackChainMap (f := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U')) (sY := U'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovU_b pUV_U Q_b.hπUV)
        hR_sq).IsQuasiIso := by
      let eU₁ : U₁.toScheme ≅ U₁.toScheme := Iso.refl U₁.toScheme
      let eU' := preimageOpensIsoOfLE (le_sup_left : U' ≤ U₁)
      let eU₁V := preimageOpensIsoOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)
      have hU_cap_U₁V : U' ⊓ (U₁ ⊓ V') = U' ⊓ V' := by
        rw [← inf_assoc, inf_eq_left.mpr (le_sup_left : U' ≤ U₁)]
      let eUV' : ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).toScheme ≅ (U' ⊓ V').toScheme :=
        IsOpenImmersion.isoOfRangeEq
          (((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι) (U' ⊓ V').ι (by
            have hrange : (((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι).opensRange =
                (U' ⊓ V').ι.opensRange := by
              rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
              have hpre : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) = U₁.ι ⁻¹ᵁ (U' ⊓ (U₁ ⊓ V')) := rfl
              rw [hpre, hU_cap_U₁V, Scheme.Hom.image_preimage_eq_opensRange_inf,
                  Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
                  inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
            exact (Scheme.Hom.coe_opensRange _).symm.trans
              ((congrArg (fun O : X'.Opens => (O : Set X')) hrange).trans (Scheme.Hom.coe_opensRange _)))
      have heUV'_fac : eUV'.hom ≫ (U' ⊓ V').ι =
          ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hj₁_sq : (U₁.ι ⁻¹ᵁ U').ι ≫ eU₁.hom = eU'.hom ≫ X'.homOfLE (le_sup_left : U' ≤ U₁) := by
        simp only [eU₁, Iso.refl_hom, Category.comp_id]
        exact (preimageOpensIsoOfLE_hom_homOfLE _).symm
      have hj₂_sq : U₁.toScheme.homOfLE
            (inf_le_right : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≤ U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≫ eU₁V.hom =
          eUV'.hom ≫ X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) := by
        rw [← cancel_mono (U₁ ⊓ V').ι, Category.assoc, Category.assoc,
            preimageOpensIsoOfLE_hom_fac, Scheme.homOfLE_ι, heUV'_fac,
            ← Category.assoc, Scheme.homOfLE_ι]
      have hfX_sq : (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ≫ eU₁.hom =
          eU₁V.hom ≫ X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁) := by
        simp only [eU₁, Iso.refl_hom, Category.comp_id]
        exact (preimageOpensIsoOfLE_hom_homOfLE _).symm
      have hfU_sq : U₁.toScheme.homOfLE
            (inf_le_left : (U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) ≤ U₁.ι ⁻¹ᵁ U') ≫ eU'.hom =
          eUV'.hom ≫ X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U') := by
        rw [← cancel_mono U'.ι, Category.assoc, Category.assoc,
            preimageOpensIsoOfLE_hom_fac, Scheme.homOfLE_ι, heUV'_fac,
            ← Category.assoc, Scheme.homOfLE_ι]
      have hρ₁' : ∀ i, (CovU_b.pullbackIso eU').open_ i ≤
          (U₁.ι ⁻¹ᵁ U').ι ⁻¹ᵁ (CovU₁_b.pullbackIso eU₁).open_ (iU_U₁ i) := fun i x hx => by
        change eU₁.hom ((U₁.ι ⁻¹ᵁ U').ι x) ∈ CovU₁_b.open_ (iU_U₁ i)
        rw [← Scheme.Hom.comp_apply, hj₁_sq, Scheme.Hom.comp_apply]; exact hiU_U₁ i hx
      have hρ₂' : ∀ i, (CovUV'.pullbackIso eUV').open_ i ≤
          (U₁.toScheme.homOfLE inf_le_right) ⁻¹ᵁ
            (CovU₁V_b.pullbackIso eU₁V).open_ (iUV_U₁V i) := fun i x hx => by
        change eU₁V.hom (U₁.toScheme.homOfLE inf_le_right x) ∈ CovU₁V_b.open_ (iUV_U₁V i)
        rw [← Scheme.Hom.comp_apply, hj₂_sq, Scheme.Hom.comp_apply]; exact hiUV_U₁V i hx
      have hπX' : ∀ i, (CovU₁V_b.pullbackIso eU₁V).open_ i ≤
          (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ (CovU₁_b.pullbackIso eU₁).open_ (pU₁V_U₁ i) := fun i x hx => by
        change eU₁.hom ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι x) ∈ CovU₁_b.open_ (pU₁V_U₁ i)
        rw [← Scheme.Hom.comp_apply, hfX_sq, Scheme.Hom.comp_apply]; exact hpU₁V_U₁ i hx
      have hπU' : ∀ i, (CovUV'.pullbackIso eUV').open_ i ≤
          (U₁.toScheme.homOfLE inf_le_left) ⁻¹ᵁ
            (CovU_b.pullbackIso eU').open_ (pUV_U i) := fun i x hx => by
        change eU'.hom (U₁.toScheme.homOfLE inf_le_left x) ∈ CovU_b.open_ (pUV_U i)
        rw [← Scheme.Hom.comp_apply, hfU_sq, Scheme.Hom.comp_apply]; exact Q_b.hπUV i hx
      let Q_R : ExcisionCoverQuad (U₁.ι ⁻¹ᵁ U') (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')) :=
        { CovX := CovU₁_b.pullbackIso eU₁
          CovU := CovU_b.pullbackIso eU'
          CovV := CovU₁V_b.pullbackIso eU₁V
          CovUV := CovUV'.pullbackIso eUV'
          ρX := iU_U₁, hρX := hρ₁', ρV := iUV_U₁V, hρV := hρ₂'
          πV := pU₁V_U₁, hπV := hπX', πUV := pUV_U, hπUV := hπU'
          hidx := by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i }
      rw [fibMap_isQuasiIso_iff_of_isos
        (sX₁ := U₁.ι ≫ sX') (sU₁ := U'.ι ≫ sX') (sX₂ := (U₁ ⊓ V').ι ≫ sX') (sU₂ := (U' ⊓ V').ι ≫ sX')
        (sX₁' := U₁.ι ≫ sX') (sU₁' := (U₁.ι ⁻¹ᵁ U').ι ≫ U₁.ι ≫ sX')
        (sX₂' := (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ≫ U₁.ι ≫ sX')
        (sU₂' := ((U₁.ι ⁻¹ᵁ U') ⊓ (U₁.ι ⁻¹ᵁ (U₁ ⊓ V'))).ι ≫ U₁.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← cancel_mono U₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι])
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by simp only [Scheme.homOfLE_ι])
        eU₁ eU' eU₁V eUV' (Category.id_comp _)
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, heUV'_fac, Category.assoc])
        hj₁_sq hj₂_sq hfX_sq hfU_sq
        CovU₁_b CovU_b CovU₁V_b CovUV' iU_U₁ hiU_U₁ iUV_U₁V hiUV_U₁V pU₁V_U₁ hpU₁V_U₁ pUV_U Q_b.hπUV
        (by funext i; change pU₁V_U₁ (iUV_U₁V i) = iU_U₁ (pUV_U i); dsimp only [pU₁V_U₁, iUV_U₁V, iU_U₁, pUV_U]; exact Fin.addCases_left i)
        hρ₁' hρ₂' hπX' hπU']
      -- Apply `isQuasiIso_of_le` with affine `W₁ := U₁.ι ⁻¹ᵁ W`!
      let W₁ : U₁.toScheme.Opens := U₁.ι ⁻¹ᵁ W
      have hW₁_le : W₁ ≤ U₁.ι ⁻¹ᵁ (U₁ ⊓ V') := fun x hx => ⟨x.2, hW_le hx⟩
      have hW₁_sup : (U₁.ι ⁻¹ᵁ U') ⊔ W₁ = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ U' ∨ x.1 ∈ W ↔ True
        exact ⟨fun _ => trivial, fun _ => x.2⟩
      have hW₁_aff : IsAffineOpen W₁ := by
        rw [← U₁.ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr (le_sup_right : W ≤ U₁)]
        exact hW_aff
      have hW₂_sup : ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ (U₁.ι ⁻¹ᵁ U')) ⊔
          ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ W₁) = ⊤ := by
        apply Opens.ext; ext x
        change x.1.1 ∈ U' ∨ x.1.1 ∈ W ↔ True
        exact ⟨fun _ => trivial, fun _ => x.1.2⟩
      have hW₂_aff : IsAffineOpen ((U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι ⁻¹ᵁ W₁) := by
        rw [← (U₁.ι ⁻¹ᵁ (U₁ ⊓ V')).ι.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr hW₁_le]
        exact hW₁_aff
      exact ExcisionCoverQuad.isQuasiIso_of_le (U₁.ι ≫ sX') hW₁_le hW₁_sup
        (FinAffineCover.ofIsAffineOpen hW₁_aff)
        (fun Q₁ => ExcisionCoverQuad.isQuasiIso_of_isAffineOpen (U₁.ι ≫ sX') hW₁_aff hW₁_sup Q₁)
        (fun Q₂ => ExcisionCoverQuad.isQuasiIso_of_isAffineOpen _ hW₂_aff hW₂_sup Q₂)
        Q_R
    -- Step C: Combine `hL_qis` and `hR_qis` via `KComplex.fibComp_five_lemma`!
    have hcomp_X :
        (pullbackChainMap (f := X'.homOfLE (le_sup_left : U' ≤ U₁)) (sY := U₁.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU_b CovU₁_b iU_U₁ hiU_U₁).comp
        (pullbackChainMap (f := U₁.ι) (sY := sX') rfl CovU₁_b CovX_b iU₁_X hiU₁_X) =
        pullbackChainMap (f := U'.ι) (sY := sX') rfl CovU_b CovX_b Q_b.ρX Q_b.hρX := by
      have h1 := pullbackChainMap_comp
        (sX := U'.ι ≫ sX') (sY := U₁.ι ≫ sX') (sZ := sX')
        (f := X'.homOfLE (le_sup_left : U' ≤ U₁)) (g := U₁.ι)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl CovU_b CovU₁_b CovX_b iU_U₁ hiU_U₁ iU₁_X hiU₁_X
      have heq : X'.homOfLE (le_sup_left : U' ≤ U₁) ≫ U₁.ι = U'.ι := Scheme.homOfLE_ι X' _
      have haux : ∀ (f : U'.toScheme ⟶ X') (hf : f = U'.ι) (hfs : f ≫ sX' = U'.ι ≫ sX')
          (hp : ∀ t, CovU_b.open_ t ≤ f ⁻¹ᵁ CovX_b.open_ (Q_b.ρX t)),
          pullbackChainMap hfs CovU_b CovX_b Q_b.ρX hp =
          pullbackChainMap (f := U'.ι) (sY := sX') rfl CovU_b CovX_b Q_b.ρX Q_b.hρX := by
        intro f hf hfs hp; subst hf; rfl
      exact h1.trans (haux _ heq _ _)
    have hcomp_V :
        (pullbackChainMap (f := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
          (sY := (U₁ ⊓ V').ι ≫ sX') (by rw [← Category.assoc, Scheme.homOfLE_ι])
          CovUV' CovU₁V_b iUV_U₁V hiUV_U₁V).comp
        (pullbackChainMap (f := X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovV_b iU₁V_V hiU₁V_V) =
        pullbackChainMap (f := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovV_b Q_b.ρV Q_b.hρV := by
      have h1 := pullbackChainMap_comp
        (sX := (U' ⊓ V').ι ≫ sX') (sY := (U₁ ⊓ V').ι ≫ sX') (sZ := V'.ι ≫ sX')
        (f := X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)))
        (g := X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V'))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CovUV' CovU₁V_b CovV_b iUV_U₁V hiUV_U₁V iU₁V_V hiU₁V_V
      have heq : X'.homOfLE (inf_le_inf_right V' (le_sup_left : U' ≤ U₁)) ≫
          X'.homOfLE (inf_le_right : U₁ ⊓ V' ≤ V') = X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V') := by
        rw [← cancel_mono V'.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have haux : ∀ (f : (U' ⊓ V').toScheme ⟶ V'.toScheme)
          (hf : f = X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V'))
          (hfs : f ≫ V'.ι ≫ sX' = (U' ⊓ V').ι ≫ sX')
          (hp : ∀ i, CovUV'.open_ i ≤ f ⁻¹ᵁ CovV_b.open_ (Q_b.ρV i)),
          pullbackChainMap hfs CovUV' CovV_b Q_b.ρV hp =
          pullbackChainMap (f := X'.homOfLE (inf_le_right : U' ⊓ V' ≤ V')) (sY := V'.ι ≫ sX')
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovV_b Q_b.ρV Q_b.hρV := by
        intro f hf hfs hp; subst hf; rfl
      exact h1.trans (haux _ heq _ _)
    have h5 := KComplex.fibComp_five_lemma
      (pullbackChainMap (f := V'.ι) (sY := sX') rfl CovV_b CovX_b pV_X Q_b.hπV)
      (pullbackChainMap (f := X'.homOfLE (inf_le_left : U₁ ⊓ V' ≤ U₁)) (sY := U₁.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovU₁V_b CovU₁_b pU₁V_U₁ hpU₁V_U₁)
      (pullbackChainMap (f := X'.homOfLE (inf_le_left : U' ⊓ V' ≤ U')) (sY := U'.ι ≫ sX')
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV' CovU_b pUV_U Q_b.hπUV)
      (Q_L.comm_sq sX') hR_sq hL_qis hR_qis
    -- Transport `h5` along `hcomp_X` and `hcomp_V` to `Q_b.map sX'`!
    have htr : ∀ {A₁ C₁ A₂ C₂ : KComplex.{u, u} K}
        {φ₁ φ₁' : KChainMap A₁ C₁} {φ₂ φ₂' : KChainMap A₂ C₂}
        (e1 : φ₁ = φ₁') (e2 : φ₂ = φ₂')
        (pA : KChainMap A₁ A₂) (pC : KChainMap C₁ C₂)
        (hsq₁ : φ₂.comp pA = pC.comp φ₁) (hsq₂ : φ₂'.comp pA = pC.comp φ₁'),
        (KComplex.fibMap pA pC hsq₁).IsQuasiIso → (KComplex.fibMap pA pC hsq₂).IsQuasiIso := by
      intro A₁ C₁ A₂ C₂ φ₁ φ₁' φ₂ φ₂' e1 e2 pA pC hsq₁ hsq₂ hq
      subst e1; subst e2; exact hq
    exact htr hcomp_X hcomp_V _ _ _ _ h5

/-! ### Public Excision, Supported Mayer–Vietoris, and Local-to-Global Vanishing -/

/-- **General Zariski Excision Isomorphism:** If `U ⊔ V = ⊤` on a separated `K`-scheme `X`, and
`U, V` admit finite affine covers, then
`H^n_{X \ U}(X) ≃ₗ[K] H^n_{V \ (U ⊓ V)}(V)`! -/
def H_dR_support_excision {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) :
    H_dR_support (j := U.ι) (sX := sX) rfl hX hU n ≃ₗ[K]
      H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n :=
  let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
  let hq := ExcisionCoverQuad.isQuasiIso_of_sup_eq_top sX hUV Q
  (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n).symm.trans
    ((hq.equiv n).trans
      (H_dR_support_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n))

/-- **Supported Mayer–Vietoris Vanishing:** If `W ⊔ V₁ ⊔ V₂ = ⊤` on a separated `K`-scheme `X`,
and `H^n_{X \ W}` vanishes on `V₁` and `V₂` while `H^{n-1}_{X \ W}` vanishes on `V₁ ⊓ V₂`,
then `H^n_{X \ W}(X) = 0`! -/
theorem H_dR_support_mayer_vietoris_vanish {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V₁ V₂ : X.Opens} (hcov : W ⊔ V₁ ⊔ V₂ = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV₁ : Nonempty (FinAffineCover V₁.toScheme)) (hV₂ : Nonempty (FinAffineCover V₂.toScheme))
    (n : ℤ)
    (h1 : ∀ hWV₁ : Nonempty (FinAffineCover (W ⊓ V₁).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
        (sX := V₁.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁ hWV₁ n))
    (h2 : ∀ hWV₂ : Nonempty (FinAffineCover (W ⊓ V₂).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
        (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hWV₂ n))
    (h12 : ∀ (hV₁₂ : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme))
        (hWV₁₂ : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme)),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
        (sX := (V₁ ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁₂ hWV₁₂ (n - 1))) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  let W' : X.Opens := W ⊔ V₁
  have hW' : Nonempty (FinAffineCover W'.toScheme) :=
    ⟨(Classical.choice hW).sumOpens (Classical.choice hV₁)⟩
  have hW'V₂ : W' ⊔ V₂ = ⊤ := hcov
  -- 1. `H^n(W', W) = 0` via Excision on `W' = W ⊔ V₁` + `h1`!
  have hW'_W : Subsingleton (H_dR_support (j := X.homOfLE (le_sup_left : W ≤ W'))
      (sX := W'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hW' hW n) := by
    let Ua : W'.toScheme.Opens := W'.ι ⁻¹ᵁ W
    let Va : W'.toScheme.Opens := W'.ι ⁻¹ᵁ V₁
    have hUaVa : Ua ⊔ Va = ⊤ := by
      apply Opens.ext; ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
    let eW := preimageOpensIsoOfLE (le_sup_left : W ≤ W')
    let eV₁ := preimageOpensIsoOfLE (le_sup_right : V₁ ≤ W')
    let eWV₁ := preimageInfOpensIso W (le_sup_right : V₁ ≤ W')
    have hUa : Nonempty (FinAffineCover Ua.toScheme) := ⟨(Classical.choice hW).pullbackIso eW⟩
    have hVa : Nonempty (FinAffineCover Va.toScheme) := ⟨(Classical.choice hV₁).pullbackIso eV₁⟩
    have hWV₁_cov : Nonempty (FinAffineCover (W ⊓ V₁).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₁)⟩
    have hUaVa_cov : Nonempty (FinAffineCover (Ua ⊓ Va).toScheme) :=
      ⟨(Classical.choice hWV₁_cov).pullbackIso eWV₁⟩
    let iso1 := H_dR_support_iso (sX₁ := W'.ι ≫ sX) (sX₂ := W'.ι ≫ sX)
      (sU₁ := Ua.ι ≫ W'.ι ≫ sX) (sU₂ := W.ι ≫ sX)
      (j₁ := Ua.ι) (j₂ := X.homOfLE (le_sup_left : W ≤ W'))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (Iso.refl W'.toScheme) eW (Category.id_comp _)
      (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _) hW' hW' hUa hW n
    let iso2 := H_dR_support_excision (W'.ι ≫ sX) hUaVa hW' hUa hVa hUaVa_cov n
    let iso3 := H_dR_support_iso (sX₁ := Va.ι ≫ W'.ι ≫ sX) (sX₂ := V₁.ι ≫ sX)
      (sU₁ := (Ua ⊓ Va).ι ≫ W'.ι ≫ sX) (sU₂ := (W ⊓ V₁).ι ≫ sX)
      (j₁ := W'.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va))
      (j₂ := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eV₁ eWV₁ (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by rw [← Category.assoc, preimageInfOpensIso_hom_fac, Category.assoc])
      (by rw [← cancel_mono V₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          preimageOpensIsoOfLE_hom_fac, preimageInfOpensIso_hom_fac, ← Category.assoc,
          Scheme.homOfLE_ι]) hVa hV₁ hUaVa_cov hWV₁_cov n
    exact @Equiv.subsingleton _ _ (iso1.trans (iso2.trans iso3.symm)).toEquiv (h1 hWV₁_cov)
  -- 2. `H^n(X, W') = 0` via Excision on `X = W' ⊔ V₂`, stratification `W ⊓ V₂ ≤ W' ⊓ V₂ ≤ V₂`,
  --    and Excision on `W' ⊓ V₂ = (W ⊓ V₂) ⊔ (V₁ ⊓ V₂)`!
  have hX_W' : Subsingleton (H_dR_support (j := W'.ι) (sX := sX) rfl hX hW' n) := by
    have hW'V₂_cov : Nonempty (FinAffineCover (W' ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hW').interOpens (Classical.choice hV₂)⟩
    have hWV₂_cov : Nonempty (FinAffineCover (W ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₂)⟩
    have hV₁₂_cov : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hV₁).interOpens (Classical.choice hV₂)⟩
    have hWV₁₂_cov : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₁₂_cov)⟩
    let isoExc := H_dR_support_excision sX hW'V₂ hX hW' hV₂ hW'V₂_cov n
    -- Need `H^n(V₂, W' ⊓ V₂) = 0`: follows from `H^n(V₂, W ⊓ V₂) = 0` (`h2`) and
    -- `H^{n-1}(W' ⊓ V₂, W ⊓ V₂) = 0` (via Excision + `h12`) by `H_dR_support_vanish_left_of_strat`!
    have hmid : Subsingleton (H_dR_support
        (j := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        (sX := (W' ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hW'V₂_cov hWV₂_cov (n - 1)) := by
      let O := W' ⊓ V₂
      let Ub : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ V₂)
      let Vb : O.toScheme.Opens := O.ι ⁻¹ᵁ (V₁ ⊓ V₂)
      have hUbVb : Ub ⊔ Vb = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ W ⊓ V₂ ∨ x.1 ∈ V₁ ⊓ V₂ ↔ True
        exact ⟨fun _ => trivial, fun _ => x.2.1.imp (fun hw => ⟨hw, x.2.2⟩) (fun hv => ⟨hv, x.2.2⟩)⟩
      let eWV₂ := preimageOpensIsoOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W'))
      let eV₁₂ := preimageOpensIsoOfLE (inf_le_inf_right V₂ (le_sup_right : V₁ ≤ W'))
      have hcap : (W ⊓ V₂) ⊓ (V₁ ⊓ V₂) = W ⊓ (V₁ ⊓ V₂) := by
        apply Opens.ext; ext x; change (x ∈ W ∧ x ∈ V₂) ∧ (x ∈ V₁ ∧ x ∈ V₂) ↔ x ∈ W ∧ (x ∈ V₁ ∧ x ∈ V₂)
        tauto
      let eWV₁₂ : (Ub ⊓ Vb).toScheme ≅ (W ⊓ (V₁ ⊓ V₂)).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((Ub ⊓ Vb).ι ≫ O.ι) (W ⊓ (V₁ ⊓ V₂)).ι (by
          have hrange : ((Ub ⊓ Vb).ι ≫ O.ι).opensRange = (W ⊓ (V₁ ⊓ V₂)).ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
            have hpre : Ub ⊓ Vb = O.ι ⁻¹ᵁ ((W ⊓ V₂) ⊓ (V₁ ⊓ V₂)) := rfl
            rw [hpre, hcap, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
                Scheme.Opens.opensRange_ι,
                inf_eq_right.mpr (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans inf_le_right))]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))
      have heWV₁₂_fac : eWV₁₂.hom ≫ (W ⊓ (V₁ ⊓ V₂)).ι = (Ub ⊓ Vb).ι ≫ O.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hUb : Nonempty (FinAffineCover Ub.toScheme) := ⟨(Classical.choice hWV₂_cov).pullbackIso eWV₂⟩
      have hVb : Nonempty (FinAffineCover Vb.toScheme) := ⟨(Classical.choice hV₁₂_cov).pullbackIso eV₁₂⟩
      have hUbVb_cov : Nonempty (FinAffineCover (Ub ⊓ Vb).toScheme) :=
        ⟨(Classical.choice hWV₁₂_cov).pullbackIso eWV₁₂⟩
      let iso1 := H_dR_support_iso (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
        (sU₁ := Ub.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ V₂).ι ≫ sX)
        (j₁ := Ub.ι) (j₂ := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (Iso.refl O.toScheme) eWV₂ (Category.id_comp _)
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _)
        hW'V₂_cov hW'V₂_cov hUb hWV₂_cov (n - 1)
      let iso2 := H_dR_support_excision (O.ι ≫ sX) hUbVb hW'V₂_cov hUb hVb hUbVb_cov (n - 1)
      let iso3 := H_dR_support_iso (sX₁ := Vb.ι ≫ O.ι ≫ sX) (sX₂ := (V₁ ⊓ V₂).ι ≫ sX)
        (sU₁ := (Ub ⊓ Vb).ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ (V₁ ⊓ V₂)).ι ≫ sX)
        (j₁ := O.toScheme.homOfLE (inf_le_right : Ub ⊓ Vb ≤ Vb))
        (j₂ := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eV₁₂ eWV₁₂ (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, heWV₁₂_fac, Category.assoc])
        (by rw [← cancel_mono (V₁ ⊓ V₂).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            preimageOpensIsoOfLE_hom_fac, heWV₁₂_fac, ← Category.assoc, Scheme.homOfLE_ι])
        hVb hV₁₂_cov hUbVb_cov hWV₁₂_cov (n - 1)
      exact @Equiv.subsingleton _ _ (iso1.trans (iso2.trans iso3.symm)).toEquiv (h12 hV₁₂_cov hWV₁₂_cov)
    have hV₂_W' : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
        (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hW'V₂_cov n) := by
      have hstrat := H_dR_support_vanish_left_of_strat
        (jU := X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
        (jW := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        (sX := V₂.ι ≫ sX) (sU := (W' ⊓ V₂).ι ≫ sX) (sW := (W ⊓ V₂).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hV₂ hW'V₂_cov hWV₂_cov n
      have hcomp_eq : X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')) ≫
          X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂) = X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂) := by
        rw [← cancel_mono V₂.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have h2' : Subsingleton (H_dR_support
          (j := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')) ≫
            X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
          (sX := V₂.ι ≫ sX) (by rw [hcomp_eq, ← Category.assoc, Scheme.homOfLE_ι])
          hV₂ hWV₂_cov n) := by
        have haux : ∀ (f : (W ⊓ V₂).toScheme ⟶ V₂.toScheme)
            (hf : f = X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
            (hfs : f ≫ V₂.ι ≫ sX = (W ⊓ V₂).ι ≫ sX),
            Subsingleton (H_dR_support hfs hV₂ hWV₂_cov n) := by
          intro f hf hfs; subst hf; exact h2 hWV₂_cov
        exact haux _ hcomp_eq _
      exact hstrat h2' hmid
    exact @Equiv.subsingleton _ _ isoExc.toEquiv hV₂_W'
  -- 3. Combine `H^n(X, W') = 0` and `H^n(W', W) = 0` via `H_dR_support_vanish_of_strat`!
  have hstrat := H_dR_support_vanish_of_strat
    (jU := W'.ι) (jW := X.homOfLE (le_sup_left : W ≤ W'))
    (sX := sX) (sU := W'.ι ≫ sX) (sW := W.ι ≫ sX)
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hX hW' hW n hX_W' hW'_W
  have hcomp_eq : X.homOfLE (le_sup_left : W ≤ W') ≫ W'.ι = W.ι := Scheme.homOfLE_ι X _
  have haux : ∀ (f : W.toScheme ⟶ X) (hf : f = W.ι) (hfs : f ≫ sX = W.ι ≫ sX),
      Subsingleton (H_dR_support hfs hX hW n) →
      Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
    intro f hf hfs hs; subst hf; exact hs
  exact haux _ hcomp_eq _ hstrat

/-- **Local-to-Global Supported Cohomology Vanishing (General Finite Open Cover):**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X`, and supported cohomology vanishes
below degree `N` on every nonempty finite intersection `s.inf V`, then `H^n_{X \ W}(X) = 0`
for all `n < N`! -/
theorem H_dR_support_vanish_of_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV : ∀ i, Nonempty (FinAffineCover (V i).toScheme)) (N : ℤ)
    (hloc : ∀ (s : Finset (Fin m)), s.Nonempty →
      let O := s.inf V
      ∀ (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  -- Induct on `m` with ambient open `A : X.Opens`!
  suffices hgen : ∀ (k : ℕ) (A : X.Opens) (hA : Nonempty (FinAffineCover A.toScheme))
      (U : Fin k → X.Opens) (hU : ∀ i, Nonempty (FinAffineCover (U i).toScheme))
      (hAcov : A ≤ W ⊔ ⨆ i, U i),
      (∀ (s : Finset (Fin k)), s.Nonempty →
        let O := A ⊓ s.inf U
        ∀ (hO : Nonempty (FinAffineCover O.toScheme))
          (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (d : ℤ), d < N →
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
            (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO d)) →
      ∀ (hWA : Nonempty (FinAffineCover (W ⊓ A).toScheme)) (d : ℤ), d < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ A ≤ A))
          (sX := A.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hA hWA d) by
    have htop_cov : Nonempty (FinAffineCover (⊤ : X.Opens).toScheme) := by
      let eTop : (⊤ : X.Opens).toScheme ≅ X :=
        IsOpenImmersion.isoOfRangeEq (⊤ : X.Opens).ι (𝟙 X) (by
          rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
              ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
      exact ⟨(Classical.choice hX).pullbackIso eTop⟩
    have hWtop_cov : Nonempty (FinAffineCover (W ⊓ ⊤).toScheme) := by
      rw [inf_top_eq]; exact hW
    have hres := hgen m ⊤ htop_cov V hV (by rw [hcov]) (fun s hs hO hWO d hd => by
      let O := ⊤ ⊓ s.inf V
      have hOeq : O = s.inf V := top_inf_eq _
      have haux : ∀ (O' : X.Opens) (hEq : O' = s.inf V)
          (hO' : Nonempty (FinAffineCover O'.toScheme))
          (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
            (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' d) := by
        intro O' hEq hO' hWO'; subst hEq; exact hloc s hs hO' hWO' d hd
      exact haux O hOeq hO hWO) hWtop_cov n hn
    let eTop : (⊤ : X.Opens).toScheme ≅ X :=
      IsOpenImmersion.isoOfRangeEq (⊤ : X.Opens).ι (𝟙 X) (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
            ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
    let eWTop : (W ⊓ ⊤).toScheme ≅ W.toScheme :=
      IsOpenImmersion.isoOfRangeEq (W ⊓ ⊤).ι W.ι (by simp)
    have htop_hom : eTop.hom = (⊤ : X.Opens).ι := by
      simpa using IsOpenImmersion.isoOfRangeEq_hom_fac (⊤ : X.Opens).ι (𝟙 X) (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
            ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
    let iso := H_dR_support_iso (sX₁ := (⊤ : X.Opens).ι ≫ sX) (sX₂ := sX)
      (sU₁ := (W ⊓ ⊤).ι ≫ sX) (sU₂ := W.ι ≫ sX)
      (j₁ := X.homOfLE (inf_le_right : W ⊓ ⊤ ≤ ⊤)) (j₂ := W.ι)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
      eTop eWTop (by rw [htop_hom])
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac])
      (by rw [htop_hom, IsOpenImmersion.isoOfRangeEq_hom_fac, Scheme.homOfLE_ι])
      htop_cov hX hWtop_cov hW n
    exact @Equiv.subsingleton _ _ iso.toEquiv hres
  intro k
  induction k with
  | zero =>
    intro A hA U _ hAcov _ hWA d _
    have hAW : A ≤ W := by
      have hbot : (⨆ i : Fin 0, U i) = ⊥ := by
        refine SetLike.ext fun x => ?_
        simp only [Opens.mem_iSup]
        exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
      rwa [hbot, sup_bot_eq] at hAcov
    have : IsIso (X.homOfLE (inf_le_right : W ⊓ A ≤ A)) := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun x => ⟨⟨x.1, ⟨hAW x.2, x.2⟩⟩, ?_⟩⟩⟩
      exact Subtype.ext (congrArg
        (fun f : (W ⊓ A).toScheme ⟶ X => f.base ⟨x.1, ⟨hAW x.2, x.2⟩⟩)
        (Scheme.homOfLE_ι X (inf_le_right : W ⊓ A ≤ A)))
    exact H_dR_support_vanish_of_isIso _ hA hWA d
  | succ k ih =>
    intro A hA U hU hAcov hlocA hWA d hd
    let U₁ := A ⊓ U (Fin.last k)
    let U₂ := A ⊓ ⨆ i : Fin k, U i.castSucc
    have hU₁ : Nonempty (FinAffineCover U₁.toScheme) :=
      ⟨(Classical.choice hA).interOpens (Classical.choice (hU (Fin.last k)))⟩
    have hU₂ : Nonempty (FinAffineCover U₂.toScheme) := by
      have hfam : ∀ n (F : Fin n → X.Opens),
          (∀ i, Nonempty (FinAffineCover (F i).toScheme)) →
          Nonempty (FinAffineCover (⨆ i, F i).toScheme) := by
        intro n; induction n with
        | zero =>
          intro F _
          have hbot : (⨆ i : Fin 0, F i) = ⊥ := by
            refine SetLike.ext fun x => ?_
            simp only [Opens.mem_iSup]
            exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
          exact ⟨{
            m := 0
            open_ := Fin.elim0
            isAffine := fun i => Fin.elim0 i
            covers := by
              apply Opens.ext; ext x
              have hfx : x.1 ∈ (⊥ : X.Opens) := hbot ▸ x.2
              exact False.elim hfx }⟩
        | succ n ihn =>
          intro F hF
          have hrest := ihn (fun i => F i.castSucc) (fun i => hF i.castSucc)
          have hsp : (⨆ i : Fin n, F i.castSucc) ⊔ F (Fin.last n) = ⨆ i, F i := by
            refine SetLike.ext fun x => ?_
            simp only [Opens.mem_sup, Opens.mem_iSup]
            exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun hl => ⟨Fin.last n, hl⟩),
              fun ⟨j, hj⟩ => by
                revert hj
                exact Fin.lastCases (fun hj => Or.inr hj) (fun i hj => Or.inl ⟨i, hj⟩) j⟩
          have hsum : Nonempty (FinAffineCover ((⨆ i : Fin n, F i.castSucc) ⊔ F (Fin.last n)).toScheme) :=
            ⟨(Classical.choice hrest).sumOpens (Classical.choice (hF (Fin.last n)))⟩
          rwa [← hsp]
      exact ⟨(Classical.choice hA).interOpens (Classical.choice (hfam k (fun i => U i.castSucc)
        (fun i => hU i.castSucc)))⟩
    -- Transfer to Mayer–Vietoris inside `A.toScheme`!
    let Wa : A.toScheme.Opens := A.ι ⁻¹ᵁ (W ⊓ A)
    let V1a : A.toScheme.Opens := A.ι ⁻¹ᵁ U₁
    let V2a : A.toScheme.Opens := A.ι ⁻¹ᵁ U₂
    have hcovA : Wa ⊔ V1a ⊔ V2a = ⊤ := by
      apply Opens.ext; ext x
      change ((x.1 ∈ W ∧ x.1 ∈ A) ∨ (x.1 ∈ A ∧ x.1 ∈ U (Fin.last k))) ∨
        (x.1 ∈ A ∧ x.1 ∈ ⨆ i : Fin k, U i.castSucc) ↔ True
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hx := hAcov x.2
      rcases hx with hw | hu
      · exact Or.inl (Or.inl ⟨hw, x.2⟩)
      · change x.1 ∈ ⨆ i, U i at hu
        rw [Opens.mem_iSup] at hu; obtain ⟨j, hj⟩ := hu
        revert hj
        exact Fin.lastCases (fun hj => Or.inl (Or.inr ⟨x.2, hj⟩))
          (fun i hj => Or.inr ⟨x.2, Opens.mem_iSup.mpr ⟨i, hj⟩⟩) j
    let eWA := preimageOpensIsoOfLE (inf_le_right : W ⊓ A ≤ A)
    let eU₁ := preimageOpensIsoOfLE (inf_le_left : U₁ ≤ A)
    let eU₂ := preimageOpensIsoOfLE (inf_le_left : U₂ ≤ A)
    have hWa_cov : Nonempty (FinAffineCover Wa.toScheme) := ⟨(Classical.choice hWA).pullbackIso eWA⟩
    have hV1a_cov : Nonempty (FinAffineCover V1a.toScheme) := ⟨(Classical.choice hU₁).pullbackIso eU₁⟩
    have hV2a_cov : Nonempty (FinAffineCover V2a.toScheme) := ⟨(Classical.choice hU₂).pullbackIso eU₂⟩
    -- Helper: transfer vanishing from ambient `B ≤ A` (`W ⊓ B ≤ B`) to `A.toScheme` (`Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B`)!
    have htrans_A : ∀ (B : X.Opens) (hBA : B ≤ A)
        (hB : Nonempty (FinAffineCover B.toScheme))
        (hBa : Nonempty (FinAffineCover (A.ι ⁻¹ᵁ B).toScheme))
        (hWBa : Nonempty (FinAffineCover (Wa ⊓ A.ι ⁻¹ᵁ B).toScheme)) (deg : ℤ),
        (∀ hWB : Nonempty (FinAffineCover (W ⊓ B).toScheme),
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ B ≤ B))
            (sX := B.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hB hWB deg)) →
        Subsingleton (H_dR_support (j := A.toScheme.homOfLE (inf_le_right : Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B))
          (sX := (A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
          hBa hWBa deg) := by
      intro B hBA hB hBa hWBa deg hvan
      have hWB : Nonempty (FinAffineCover (W ⊓ B).toScheme) :=
        ⟨(Classical.choice hW).interOpens (Classical.choice hB)⟩
      let eB := preimageOpensIsoOfLE hBA
      have hcapB : (W ⊓ A) ⊓ B = W ⊓ B := by
        apply Opens.ext; ext x; change (x ∈ W ∧ x ∈ A) ∧ x ∈ B ↔ x ∈ W ∧ x ∈ B
        exact ⟨fun ⟨⟨hw, _⟩, hb⟩ => ⟨hw, hb⟩, fun ⟨hw, hb⟩ => ⟨⟨hw, hBA hb⟩, hb⟩⟩
      let eWB : (Wa ⊓ A.ι ⁻¹ᵁ B).toScheme ≅ (W ⊓ B).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι) (W ⊓ B).ι (by
          have hrange : ((Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι).opensRange = (W ⊓ B).ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
            have hpre : Wa ⊓ A.ι ⁻¹ᵁ B = A.ι ⁻¹ᵁ ((W ⊓ A) ⊓ B) := rfl
            rw [hpre, hcapB, Scheme.Hom.image_preimage_eq_opensRange_inf,
                Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
                inf_eq_right.mpr (inf_le_right.trans hBA)]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))
      let isoB := H_dR_support_iso (sX₁ := (A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (sX₂ := B.ι ≫ sX)
        (sU₁ := (Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (sU₂ := (W ⊓ B).ι ≫ sX)
        (j₁ := A.toScheme.homOfLE (inf_le_right : Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B))
        (j₂ := X.homOfLE (inf_le_right : W ⊓ B ≤ B))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eB eWB (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by rw [← cancel_mono B.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            preimageOpensIsoOfLE_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
            ← Category.assoc, Scheme.homOfLE_ι]) hBa hB hWBa hWB deg
      exact @Equiv.subsingleton _ _ isoB.symm.toEquiv (hvan hWB)
    have hMV := H_dR_support_mayer_vietoris_vanish (A.ι ≫ sX) hcovA hA hWa_cov hV1a_cov hV2a_cov d
      (fun hWV1a => htrans_A U₁ inf_le_left hU₁ hV1a_cov hWV1a d fun hWU₁ => by
        have heq1 : U₁ = A ⊓ ({Fin.last k} : Finset (Fin (k + 1))).inf U := by simp [U₁]
        have haux : ∀ (O' : X.Opens) (hEq : O' = A ⊓ ({Fin.last k} : Finset (Fin (k + 1))).inf U)
            (hO' : Nonempty (FinAffineCover O'.toScheme))
            (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
            Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
              (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' d) := by
          intro O' hEq hO' hWO'; subst hEq
          exact hlocA {Fin.last k} (Finset.singleton_nonempty _) hO' hWO' d hd
        exact haux U₁ heq1 hU₁ hWU₁)
      (fun hWV2a => htrans_A U₂ inf_le_left hU₂ hV2a_cov hWV2a d fun hWU₂ =>
        ih U₂ hU₂ (fun i => U i.castSucc) (fun i => hU i.castSucc)
          (inf_le_right.trans le_sup_right)
          (fun s hs hO hWO deg hdeg => by
            let O := U₂ ⊓ s.inf (fun i => U i.castSucc)
            have hOeq : O = A ⊓ (s.map Fin.castSuccEmb).inf U := by
              obtain ⟨i₀, hi₀⟩ := hs
              apply Opens.ext; ext x
              change (x ∈ A ∧ x ∈ ⨆ i : Fin k, U i.castSucc) ∧ x ∈ s.inf (fun i => U i.castSucc) ↔
                x ∈ A ∧ x ∈ (s.map Fin.castSuccEmb).inf U
              have hinf_eq : (s.map Fin.castSuccEmb).inf U = s.inf (fun i => U i.castSucc) := by
                simp [Finset.inf_map]; rfl
              rw [hinf_eq]
              refine ⟨fun ⟨⟨ha, _⟩, hsx⟩ => ⟨ha, hsx⟩, fun ⟨ha, hsx⟩ => ⟨⟨ha, ?_⟩, hsx⟩⟩
              exact Opens.mem_iSup.mpr ⟨i₀, (Finset.inf_le hi₀ : s.inf (fun i => U i.castSucc) ≤ U i₀.castSucc) hsx⟩
            have haux : ∀ (O' : X.Opens) (hEq : O' = A ⊓ (s.map Fin.castSuccEmb).inf U)
                (hO' : Nonempty (FinAffineCover O'.toScheme))
                (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
                Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
                  (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' deg) := by
              intro O' hEq hO' hWO'; subst hEq
              exact hlocA (s.map Fin.castSuccEmb) (Finset.Nonempty.map hs) hO' hWO' deg hdeg
            exact haux O hOeq hO hWO)
          hWU₂ d hd)
      (fun hV12a hWV12a => by
        have hU₁₂_cov : Nonempty (FinAffineCover (U₁ ⊓ U₂).toScheme) :=
          ⟨(Classical.choice hU₁).interOpens (Classical.choice hU₂)⟩
        have hpre12 : V1a ⊓ V2a = A.ι ⁻¹ᵁ (U₁ ⊓ U₂) := rfl
        have hvan12 : ∀ hWU₁₂ : Nonempty (FinAffineCover (W ⊓ (U₁ ⊓ U₂)).toScheme),
            Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (U₁ ⊓ U₂) ≤ U₁ ⊓ U₂))
              (sX := (U₁ ⊓ U₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
              hU₁₂_cov hWU₁₂ (d - 1)) := fun hWU₁₂ =>
          ih (U₁ ⊓ U₂) hU₁₂_cov (fun i => U i.castSucc) (fun i => hU i.castSucc)
            (inf_le_right.trans (inf_le_right.trans le_sup_right))
            (fun s hs hO hWO deg hdeg => by
              let O := (U₁ ⊓ U₂) ⊓ s.inf (fun i => U i.castSucc)
              have hOeq : O = A ⊓ (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U := by
                obtain ⟨i₀, hi₀⟩ := hs
                apply Opens.ext; ext x
                have hinf_eq : (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U =
                    U (Fin.last k) ⊓ s.inf (fun i => U i.castSucc) := by
                  rw [Finset.inf_insert, Finset.inf_map]; rfl
                rw [hinf_eq]
                change ((x ∈ A ∧ x ∈ U (Fin.last k)) ∧ (x ∈ A ∧ x ∈ ⨆ i : Fin k, U i.castSucc)) ∧
                    x ∈ s.inf (fun i => U i.castSucc) ↔
                  x ∈ A ∧ (x ∈ U (Fin.last k) ∧ x ∈ s.inf (fun i => U i.castSucc))
                refine ⟨fun ⟨⟨⟨ha, hl⟩, _⟩, hsx⟩ => ⟨ha, hl, hsx⟩,
                  fun ⟨ha, hl, hsx⟩ => ⟨⟨⟨ha, hl⟩, ⟨ha, ?_⟩⟩, hsx⟩⟩
                exact Opens.mem_iSup.mpr ⟨i₀, (Finset.inf_le hi₀ :
                  s.inf (fun i => U i.castSucc) ≤ U i₀.castSucc) hsx⟩
              have haux : ∀ (O' : X.Opens)
                  (hEq : O' = A ⊓ (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U)
                  (hO' : Nonempty (FinAffineCover O'.toScheme))
                  (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
                  Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
                    (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' deg) := by
                intro O' hEq hO' hWO'; subst hEq
                exact hlocA _ (Finset.insert_nonempty _ _) hO' hWO' deg hdeg
              exact haux O hOeq hO hWO)
            hWU₁₂ (d - 1) (by omega)
        exact htrans_A (U₁ ⊓ U₂) (inf_le_left.trans inf_le_left) hU₁₂_cov hV12a hWV12a (d - 1) hvan12)
    let isoA := H_dR_support_iso (sX₁ := A.ι ≫ sX) (sX₂ := A.ι ≫ sX)
      (sU₁ := Wa.ι ≫ A.ι ≫ sX) (sU₂ := (W ⊓ A).ι ≫ sX)
      (j₁ := Wa.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ A ≤ A))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (Iso.refl A.toScheme) eWA (Category.id_comp _)
      (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _)
      hA hA hWa_cov hWA d
    exact @Equiv.subsingleton _ _ isoA.toEquiv hMV

/-- **Local-to-Global Supported Cohomology Vanishing (Affine Open Cover of the Support):**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X` with each `V i` affine, and
supported cohomology vanishes below degree `N` on every affine open `O ≤ V i` (for some `i`),
then `H^n_{X \ W}(X) = 0` for all `n < N`! -/
theorem H_dR_support_vanish_of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (N : ℤ)
    (hloc : ∀ (O : X.Opens) (hOaff : IsAffineOpen O) (_ : ∃ i, O ≤ V i)
        (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  refine H_dR_support_vanish_of_cover sX V hcov hX hW
    (fun i => ⟨FinAffineCover.ofIsAffineOpen (hVaff i)⟩) N ?_ n hn
  intro s hs O hO hWO d hd
  have hOaff : IsAffineOpen (s.inf V) := by
    clear O hO hWO d hd
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a t hat iht =>
      by_cases ht : t.Nonempty
      · rw [Finset.inf_insert]
        exact (hVaff a).inf (iht ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using hVaff a
  obtain ⟨i₀, hi₀⟩ := hs
  exact hloc O hOaff ⟨i₀, Finset.inf_le hi₀⟩ hO hWO d hd

end Excision

end HodgeComputer.CechDeRham
