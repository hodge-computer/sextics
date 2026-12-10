import HodgeComputer.Constructions.CechDeRham.Core
import HodgeComputer.Constructions.CechDeRham.Local
import HodgeComputer.Constructions.CechDeRham.CechHodge
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue

/-!
# Two-chart descent for curve residues

The affine splitting argument is extracted from `FptCurveDvrTrace.lean`.
It applies to arbitrary form degree and in arbitrary characteristic. Its input is
an overlap residue killing restrictions from both affine charts. The constructor
`TwoOpenResidue.ofFiniteDiffTrace` binds that residue to finite differential trace,
a horizontal Laurent expansion, and explicit chart regularity hypotheses.

The resulting map descends to the existing coherent Čech cohomology for every
finite affine cover. Local differential and pullback identities pass to this map.
For a parameter field whose differential module has rank at most `k`, its output
in degree `k` is closed.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

lemma opensInter_mono {X : Scheme.{u}} {m : ℕ} {V V' : Fin m → X.Opens}
    (h : ∀ i, V i ≤ V' i) {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ opensInter V' α :=
  iInf_mono fun k ↦ h (α k)

/-- Componentwise restriction of Čech cochains along `V i ≤ V' i`. -/
def cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) :
    cechObj sX V' p q →ₗ[K] cechObj sX V p q where
  toFun c α := deRhamSecRes sX (opensInter_mono h α) p (c α)
  map_add' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamSecRes sX _ p).map_smul _ _

lemma cechRes_comp_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V₁ V₂ V₃ : Fin m → X.Opens} (h₁₂ : ∀ i, V₁ i ≤ V₂ i) (h₂₃ : ∀ i, V₂ i ≤ V₃ i)
    (p q : ℕ) (c : cechObj sX V₃ p q) :
    cechRes sX h₁₂ p q (cechRes sX h₂₃ p q c) =
      cechRes sX (fun i ↦ (h₁₂ i).trans (h₂₃ i)) p q c := by
  funext α
  exact deRhamSecRes_comp_apply sX _ _ p (c α)

lemma cechDiff_cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} (h : ∀ i, V i ≤ V' i) (p q : ℕ) (c : cechObj sX V' p q) :
    cechDiff sX V p q (cechRes sX h p q c) =
      cechRes sX h p (q + 1) (cechDiff sX V' p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX (opensInter_le_face V α k) p
        (deRhamSecRes sX (opensInter_mono h (α ∘ k.succAbove)) p (c (α ∘ k.succAbove))) =
    deRhamMap (secRes sX (opensInter_mono h α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face V' α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

lemma cechRes_cechAug {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {V V' : Fin m → X.Opens} {U U' : X.Opens}
    (hV : ∀ i, V i ≤ V' i) (hU : U ≤ U') (hVU : ∀ i, V i ≤ U) (hV'U' : ∀ i, V' i ≤ U')
    (p : ℕ) (ω : deRhamSec sX U' p) :
    cechRes sX hV p 0 (cechAug sX V' U' hV'U' p ω) =
      cechAug sX V U hVU p (deRhamSecRes sX hU p ω) := by
  funext α
  exact (deRhamSecRes_comp_apply sX _ _ p ω).trans (deRhamSecRes_comp_apply sX _ _ p ω).symm

lemma secRes_comp_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    (secRes sX' hV).comp (secPullback hf h₂) = (secPullback hf h₁).comp (secRes sX hU) := by
  ext x
  change (f.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
    (X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V₁ h₁).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

lemma deRhamSecRes_secPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₁ U₂ : X.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (p : ℕ) (ω : deRhamSec sX U₂ p) :
    deRhamSecRes sX' hV p (deRhamMap (secPullback hf h₂) p ω) =
      deRhamMap (secPullback hf h₁) p (deRhamSecRes sX hU p ω) := by
  rw [deRhamSecRes, deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp, secRes_comp_secPullback hf hU hV h₁ h₂]

lemma opensInter_preimage_le {X' X : Scheme.{u}} (f : X' ⟶ X)
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter V α ≤ f ⁻¹ᵁ opensInter W α := by
  intro x hx
  have h1 : ∀ k, f.base x ∈ W (α k) := fun k ↦ hVW (α k) ((opensInter_le V α k) hx)
  exact (mem_opensInter W α (f.base x)).mpr h1

/-- Pullback of Čech cochains along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`) and any
componentwise inclusion `V i ≤ f ⁻¹ᵁ W i`. -/
def cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) :
    cechObj sX W p q →ₗ[K] cechObj sX' V p q where
  toFun c α := deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p (c α)
  map_add' _ _ := by funext α; exact (deRhamMap _ p).map_add _ _
  map_smul' _ _ := by funext α; exact (deRhamMap _ p).map_smul _ _

lemma cechDiff_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    (p q : ℕ) (c : cechObj sX W p q) :
    cechDiff sX' V p q (cechPullback hf hVW p q c) =
      cechPullback hf hVW p (q + 1) (cechDiff sX W p q c) := by
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX' (opensInter_le_face V α k) p
        (deRhamMap (secPullback hf (opensInter_preimage_le f hVW (α ∘ k.succAbove))) p
          (c (α ∘ k.succAbove))) =
    deRhamMap (secPullback hf (opensInter_preimage_le f hVW α)) p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face W α k) p (c (α ∘ k.succAbove)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, deRhamSecRes_secPullback hf]

lemma cechRes_cechPullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V₁ V₂ : Fin m → X'.Opens} {W₁ W₂ : Fin m → X.Opens}
    (hV : ∀ i, V₁ i ≤ V₂ i) (hW : ∀ i, W₁ i ≤ W₂ i)
    (h₁ : ∀ i, V₁ i ≤ f ⁻¹ᵁ W₁ i) (h₂ : ∀ i, V₂ i ≤ f ⁻¹ᵁ W₂ i)
    (p q : ℕ) (c : cechObj sX W₂ p q) :
    cechRes sX' hV p q (cechPullback hf h₂ p q c) =
      cechPullback hf h₁ p q (cechRes sX hW p q c) := by
  funext α
  exact deRhamSecRes_secPullback hf _ _ _ _ p (c α)

lemma cechPullback_cechAug {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {m : ℕ} {V : Fin m → X'.Opens} {W : Fin m → X.Opens} (hVW : ∀ i, V i ≤ f ⁻¹ᵁ W i)
    {U' : X'.Opens} {U : X.Opens} (hVU' : ∀ i, V i ≤ U') (hWU : ∀ i, W i ≤ U)
    (hUU : U' ≤ f ⁻¹ᵁ U) (p : ℕ) (ω : deRhamSec sX U p) :
    cechPullback hf hVW p 0 (cechAug sX W U hWU p ω) =
      cechAug sX' V U' hVU' p (deRhamMap (secPullback hf hUU) p ω) := by
  funext α
  exact (deRhamSecRes_secPullback hf _ _ _ _ p ω).symm

/-- Pull back a finite affine cover when the inverse-image opens are affine. -/
def FinAffineCover.pullbackOfAffine {X Y : Scheme.{u}} (V : FinAffineCover X)
    (f : Y ⟶ X) (h : ∀ i, IsAffineOpen (f ⁻¹ᵁ V.open_ i)) : FinAffineCover Y where
  m := V.m
  open_ i := f ⁻¹ᵁ V.open_ i
  isAffine := h
  covers := by
    apply le_antisymm le_top
    intro y _
    have hy : f.base y ∈ ⨆ i, V.open_ i := by rw [V.covers]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i, hi⟩

/-- A 2-open affine trivialization of a Čech 1-cocycle `c ∈ Z¹(W, Ω^p)` across affine opens
`U₀, Uinf`, producing a regular `p`-form `θ₀inf ∈ Ω^p(U₀ ⊓ Uinf)` whose Čech augmentation equals
`b₀|_{0∞} - binf|_{0∞}`. -/
structure TwoOpenLift {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) {m : ℕ} (W : Fin m → X.Opens) (p : ℕ)
    (c : cechObj sX W p 1) where
  b₀ : cechObj sX (fun i ↦ W i ⊓ U₀) p 0
  binf : cechObj sX (fun i ↦ W i ⊓ Uinf) p 0
  θ₀inf : deRhamSec sX (U₀ ⊓ Uinf) p
  hb₀ : cechDiff sX (fun i ↦ W i ⊓ U₀) p 0 b₀ = cechRes sX (fun _ ↦ inf_le_left) p 1 c
  hbinf : cechDiff sX (fun i ↦ W i ⊓ Uinf) p 0 binf = cechRes sX (fun _ ↦ inf_le_left) p 1 c
  hθ : cechAug sX (fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) (U₀ ⊓ Uinf) (fun _ ↦ inf_le_right) p θ₀inf =
    cechRes sX (fun _ ↦ inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ ↦ inf_le_inf_left _ inf_le_right) p 0 binf

lemma iSup_inf_eq_of_iSup_eq_top {X : Scheme.{u}} {m : ℕ} (W : Fin m → X.Opens) (U : X.Opens)
    (hWcov : ⨆ i : Fin m, W i = ⊤) :
    ⨆ i : Fin m, W i ⊓ U = U := by
  apply Opens.ext; ext x
  change x ∈ (⨆ i : Fin m, W i ⊓ U) ↔ x ∈ U
  simp only [Opens.mem_iSup, Opens.mem_inf]
  constructor
  · rintro ⟨_, _, hxU⟩; exact hxU
  · intro hxU
    have hxTop : x ∈ (⨆ i : Fin m, W i) := by rw [hWcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
    exact ⟨i, hxi, hxU⟩

/-- **Existence of 2-Open Overlap Form:** On a separated `K`-scheme `X`, any Čech 1-cocycle
`c ∈ Z¹(W, Ω^p)` on any finite affine open cover `W` of `X` admits a 2-open trivialization
`(b₀, binf, θ₀inf)` across any two affine opens `U₀, Uinf`. -/
theorem exists_twoOpen_overlap_form {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    (c : cechObj sX W p 1) (hc : cechDiff sX W p 1 c = 0) :
    Nonempty (TwoOpenLift sX U₀ Uinf W p c) := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i ↦ W i ⊓ U₀)
    (fun i ↦ IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq_of_iSup_eq_top W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i ↦ W i ⊓ Uinf)
    (fun i ↦ IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq_of_iSup_eq_top W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) (fun i ↦ IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq_of_iSup_eq_top W (U₀ ⊓ Uinf) hWcov) p
  have hc₀ : cechDiff sX (fun i ↦ W i ⊓ U₀) p 1 (cechRes sX (fun _ ↦ inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  have hcInf : cechDiff sX (fun i ↦ W i ⊓ Uinf) p 1 (cechRes sX (fun _ ↦ inf_le_left) p 1 c) = 0 := by
    rw [cechDiff_cechRes, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := hEx₀.exactSucc 0 _ hc₀
  obtain ⟨binf, hbinf⟩ := hExInf.exactSucc 0 _ hcInf
  let d : cechObj sX (fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) p 0 :=
    cechRes sX (fun _ ↦ inf_le_inf_left _ inf_le_left) p 0 b₀ -
    cechRes sX (fun _ ↦ inf_le_inf_left _ inf_le_right) p 0 binf
  have hd : cechDiff sX (fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) p 0 d = 0 := by
    dsimp only [d]
    rw [map_sub, cechDiff_cechRes, cechDiff_cechRes, hb₀, hbinf,
      cechRes_comp_apply, cechRes_comp_apply, sub_self]
  obtain ⟨θ₀inf, hθ⟩ := hEx0Inf.exact0 d hd
  exact ⟨⟨b₀, binf, θ₀inf, hb₀, hbinf, hθ⟩⟩

/-- **Uniqueness Modulo `Ω^p(U₀) + Ω^p(Uinf)` & Coboundary Invariance:** If `c₂ - c₁ = δ e` is a
Čech 1-coboundary on `W`, then ANY two 2-open lifts `L₁` of `c₁` and `L₂` of `c₂` satisfy
`L₂.θ₀inf - L₁.θ₀inf = η₀|_{U₀ ⊓ Uinf} - ηinf|_{U₀ ⊓ Uinf}` for some `η₀ ∈ Ω^p(U₀)` and
`ηinf ∈ Ω^p(Uinf)`. -/
theorem twoOpen_overlap_form_unique_mod {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤) (p : ℕ)
    {c₁ c₂ : cechObj sX W p 1} (e : cechObj sX W p 0)
    (hdiff : c₂ - c₁ = cechDiff sX W p 0 e)
    (L₁ : TwoOpenLift sX U₀ Uinf W p c₁) (L₂ : TwoOpenLift sX U₀ Uinf W p c₂) :
    ∃ (η₀ : deRhamSec sX U₀ p) (ηinf : deRhamSec sX Uinf p),
      L₂.θ₀inf - L₁.θ₀inf =
        deRhamSecRes sX inf_le_left p η₀ - deRhamSecRes sX inf_le_right p ηinf := by
  have hEx₀ := cechAugExact_of_affine sX hU₀ (fun i ↦ W i ⊓ U₀)
    (fun i ↦ IsAffineOpen.inf (hWaff i) hU₀) (iSup_inf_eq_of_iSup_eq_top W U₀ hWcov) p
  have hExInf := cechAugExact_of_affine sX hUinf (fun i ↦ W i ⊓ Uinf)
    (fun i ↦ IsAffineOpen.inf (hWaff i) hUinf) (iSup_inf_eq_of_iSup_eq_top W Uinf hWcov) p
  have hEx0Inf := cechAugExact_of_affine sX (IsAffineOpen.inf hU₀ hUinf)
    (fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) (fun i ↦ IsAffineOpen.inf (hWaff i) (IsAffineOpen.inf hU₀ hUinf))
    (iSup_inf_eq_of_iSup_eq_top W (U₀ ⊓ Uinf) hWcov) p
  let d₀ := L₂.b₀ - L₁.b₀ - cechRes sX (fun _ ↦ inf_le_left) p 0 e
  have hd₀ : cechDiff sX (fun i ↦ W i ⊓ U₀) p 0 d₀ = 0 := by
    dsimp only [d₀]
    rw [map_sub, map_sub, L₂.hb₀, L₁.hb₀, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨η₀, hη₀⟩ := hEx₀.exact0 d₀ hd₀
  let dInf := L₂.binf - L₁.binf - cechRes sX (fun _ ↦ inf_le_left) p 0 e
  have hdInf : cechDiff sX (fun i ↦ W i ⊓ Uinf) p 0 dInf = 0 := by
    dsimp only [dInf]
    rw [map_sub, map_sub, L₂.hbinf, L₁.hbinf, cechDiff_cechRes, ← map_sub, hdiff, sub_self]
  obtain ⟨ηinf, hηinf⟩ := hExInf.exact0 dInf hdInf
  refine ⟨η₀, ηinf, ?_⟩
  apply hEx0Inf.inj
  rw [map_sub, map_sub, L₂.hθ, L₁.hθ]
  rw [← cechRes_cechAug sX (fun _ ↦ inf_le_inf_left _ inf_le_left) inf_le_left
      (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right) p η₀]
  rw [← cechRes_cechAug sX (fun _ ↦ inf_le_inf_left _ inf_le_right) inf_le_right
      (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right) p ηinf]
  rw [hη₀, hηinf]
  dsimp only [d₀, dInf]
  rw [map_sub, map_sub, map_sub, map_sub, cechRes_comp_apply, cechRes_comp_apply]
  abel

/-- Functorial pullback of a `TwoOpenLift` along a `K`-morphism `f : X' ⟶ X` (`f ≫ sX = sX'`). -/
def TwoOpenLift.pullback {X' X : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    {U₀ Uinf : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {p : ℕ} {c : cechObj sX W p 1}
    (L : TwoOpenLift sX U₀ Uinf W p c) :
    TwoOpenLift sX' (f ⁻¹ᵁ U₀) (f ⁻¹ᵁ Uinf) (fun i ↦ f ⁻¹ᵁ W i) p
      (cechPullback hf (fun i ↦ le_refl (f ⁻¹ᵁ W i)) p 1 c) where
  b₀ := cechPullback hf (V := fun i ↦ f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀) (W := fun i ↦ W i ⊓ U₀)
    (fun _ _ hx ↦ hx) p 0 L.b₀
  binf := cechPullback hf (V := fun i ↦ f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf) (W := fun i ↦ W i ⊓ Uinf)
    (fun _ _ hx ↦ hx) p 0 L.binf
  θ₀inf := deRhamMap (secPullback hf (fun _ hx ↦ hx : f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf ≤ f ⁻¹ᵁ (U₀ ⊓ Uinf))) p L.θ₀inf
  hb₀ := by
    have h1 := cechDiff_cechPullback hf (V := fun i ↦ f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ U₀)
      (W := fun i ↦ W i ⊓ U₀) (fun _ _ hx ↦ hx) p 0 L.b₀
    rw [L.hb₀, ← cechRes_cechPullback hf (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
      (fun _ _ hx ↦ hx) (fun _ ↦ le_refl _) p 1 c] at h1
    exact h1
  hbinf := by
    have h1 := cechDiff_cechPullback hf (V := fun i ↦ f ⁻¹ᵁ W i ⊓ f ⁻¹ᵁ Uinf)
      (W := fun i ↦ W i ⊓ Uinf) (fun _ _ hx ↦ hx) p 0 L.binf
    rw [L.hbinf, ← cechRes_cechPullback hf (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_left)
      (fun _ _ hx ↦ hx) (fun _ ↦ le_refl _) p 1 c] at h1
    exact h1
  hθ := by
    have h1 := cechPullback_cechAug hf (V := fun i ↦ f ⁻¹ᵁ W i ⊓ (f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf))
      (W := fun i ↦ W i ⊓ (U₀ ⊓ Uinf)) (fun _ _ hx ↦ hx)
      (fun _ ↦ inf_le_right) (fun _ ↦ inf_le_right) (fun _ hx ↦ hx) p L.θ₀inf
    rw [L.hθ, map_sub,
      ← cechRes_cechPullback hf (fun _ ↦ inf_le_inf_left _ inf_le_left)
        (fun _ ↦ inf_le_inf_left _ inf_le_left) (fun _ _ hx ↦ hx) (fun _ _ hx ↦ hx) p 0 L.b₀,
      ← cechRes_cechPullback hf (fun _ ↦ inf_le_inf_left _ inf_le_right)
        (fun _ ↦ inf_le_inf_left _ inf_le_right) (fun _ _ hx ↦ hx) (fun _ _ hx ↦ hx) p 0 L.binf] at h1
    exact h1.symm

/-- Exterior differentiation on the coefficient forms of a Čech cochain. -/
def cechFormDiff {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (W : Fin m → X.Opens) (p q : ℕ) :
    cechObj sX W p q →ₗ[K] cechObj sX W (p + 1) q where
  toFun c α := deRhamDiff K (Sec sX (opensInter W α)) p (c α)
  map_add' c d := by funext α; exact map_add _ _ _
  map_smul' k c := by
    funext α
    exact (deRhamDiff K (Sec sX (opensInter W α)) p).map_smul k (c α)

lemma cechFormDiff_cechDiff {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (W : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX W p q) :
    cechFormDiff sX W p (q + 1) (cechDiff sX W p q c) =
      cechDiff sX W (p + 1) q (cechFormDiff sX W p q c) := by
  funext α
  change deRhamDiff K _ p (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamSecRes sX _ p (c _)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  exact congrArg (fun x ↦ (-1 : ℤ) ^ k.1 • x)
    (deRhamMap_diff (secRes sX _) p (c _)).symm

lemma cechFormDiff_cechRes {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} {W W' : Fin m → X.Opens} (h : ∀ i, W i ≤ W' i)
    (p q : ℕ) (c : cechObj sX W' p q) :
    cechFormDiff sX W p q (cechRes sX h p q c) =
      cechRes sX h (p + 1) q (cechFormDiff sX W' p q c) := by
  funext α
  exact (deRhamMap_diff (secRes sX _) p (c α)).symm

lemma cechFormDiff_cechAug {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m : ℕ} (W : Fin m → X.Opens) (U : X.Opens) (h : ∀ i, W i ≤ U)
    (p : ℕ) (θ : deRhamSec sX U p) :
    cechFormDiff sX W p 0 (cechAug sX W U h p θ) =
      cechAug sX W U h (p + 1) (deRhamDiff K (Sec sX U) p θ) := by
  funext α
  exact (deRhamMap_diff (secRes sX _) p θ).symm

namespace TwoOpenLift

variable {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
variable {U₀ Uinf : X.Opens} {m : ℕ} {W : Fin m → X.Opens} {p : ℕ}

/-- The zero overlap lift. -/
def zero : TwoOpenLift sX U₀ Uinf W p 0 where
  b₀ := 0
  binf := 0
  θ₀inf := 0
  hb₀ := by simp
  hbinf := by simp
  hθ := by simp

/-- Addition of overlap lifts. -/
def add {c d : cechObj sX W p 1}
    (a : TwoOpenLift sX U₀ Uinf W p c) (b : TwoOpenLift sX U₀ Uinf W p d) :
    TwoOpenLift sX U₀ Uinf W p (c + d) where
  b₀ := a.b₀ + b.b₀
  binf := a.binf + b.binf
  θ₀inf := a.θ₀inf + b.θ₀inf
  hb₀ := by rw [map_add, a.hb₀, b.hb₀, map_add]
  hbinf := by rw [map_add, a.hbinf, b.hbinf, map_add]
  hθ := by rw [map_add, a.hθ, b.hθ, map_add, map_add]; abel

/-- Scalar multiplication of overlap lifts. -/
def smul (k : K) {c : cechObj sX W p 1} (a : TwoOpenLift sX U₀ Uinf W p c) :
    TwoOpenLift sX U₀ Uinf W p (k • c) where
  b₀ := k • a.b₀
  binf := k • a.binf
  θ₀inf := k • a.θ₀inf
  hb₀ := by rw [map_smul, a.hb₀, map_smul]
  hbinf := by rw [map_smul, a.hbinf, map_smul]
  hθ := by rw [map_smul, a.hθ, map_smul, map_smul, smul_sub]

/-- Differentiate every component of an affine overlap lift. -/
def diff {c : cechObj sX W p 1} (a : TwoOpenLift sX U₀ Uinf W p c) :
    TwoOpenLift sX U₀ Uinf W (p + 1) (cechFormDiff sX W p 1 c) where
  b₀ := cechFormDiff sX _ p 0 a.b₀
  binf := cechFormDiff sX _ p 0 a.binf
  θ₀inf := deRhamDiff K (Sec sX (U₀ ⊓ Uinf)) p a.θ₀inf
  hb₀ := by rw [← cechFormDiff_cechDiff, a.hb₀, cechFormDiff_cechRes]
  hbinf := by rw [← cechFormDiff_cechDiff, a.hbinf, cechFormDiff_cechRes]
  hθ := by
    rw [← cechFormDiff_cechAug, a.hθ, map_sub,
      cechFormDiff_cechRes, cechFormDiff_cechRes]

end TwoOpenLift

/-- An overlap residue together with its two regular-chart vanishing statements.
This is the exact input needed for descent; its geometric construction is separate
from the affine Čech splitting argument. -/
structure TwoOpenResidue {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : X.Opens) (p : ℕ) (T : Type u) [AddCommGroup T] [Module K T] where
  residue : deRhamSec sX (U₀ ⊓ Uinf) p →ₗ[K] T
  regular₀ : ∀ θ, residue (deRhamSecRes sX inf_le_left p θ) = 0
  regularInf : ∀ θ, residue (deRhamSecRes sX inf_le_right p θ) = 0

/-- Build an overlap residue by applying the actual finite differential trace and
then extracting the Laurent coefficient of a horizontal-form expansion.

The hypotheses express regularity at the two charts: nonnegative exponents on
the zero chart and exponents at most `-2` on the infinity chart. Establishing
these hypotheses for a geometric finite morphism is a separate obligation. -/
def TwoOpenResidue.ofFiniteDiffTrace
    {L F E : Type u} [Field L] [Field F] [Field E]
    [Algebra K L] [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {C : Scheme.{u}} (sC : C ⟶ Spec (CommRingCat.of K))
    (U₀ Uinf : C.Opens) (k : ℕ)
    (generic : Sec sC (U₀ ⊓ Uinf) →ₐ[K] E)
    (expand : deRhamModule K F (k + 1) →ₗ[K] LaurentSeries (deRhamModule K L k))
    (h₀ : ∀ (θ : deRhamSec sC U₀ (k + 1)) (n : ℤ), n < 0 →
      (expand (finiteDiffTrace K F E (k + 1)
        (deRhamMap generic (k + 1) (deRhamSecRes sC inf_le_left (k + 1) θ)))).coeff n = 0)
    (hinf : ∀ (θ : deRhamSec sC Uinf (k + 1)) (n : ℤ), -2 < n →
      (expand (finiteDiffTrace K F E (k + 1)
        (deRhamMap generic (k + 1) (deRhamSecRes sC inf_le_right (k + 1) θ)))).coeff n = 0) :
    TwoOpenResidue sC U₀ Uinf (k + 1) (deRhamModule K L k) where
  residue := (laurentResModule K (deRhamModule K L k)).comp
    (expand.comp ((finiteDiffTraceK K F E (k + 1)).comp (deRhamMap generic (k + 1))))
  regular₀ θ := h₀ θ (-1) (by decide)
  regularInf θ := hinf θ (-1) (by decide)

namespace TwoOpenResidue

variable {X : Scheme.{u}} [X.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {U₀ Uinf : X.Opens} {p : ℕ}
variable {T : Type u} [AddCommGroup T] [Module K T]
variable (R : TwoOpenResidue sX U₀ Uinf p T)
variable (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover X)

include hU₀ hUinf in
/-- Residues of overlap lifts depend only on the Čech cohomology class. -/
lemma eq_of_coboundary {c d : cechObj sX V.open_ p 1}
    (a : TwoOpenLift sX U₀ Uinf V.open_ p c)
    (b : TwoOpenLift sX U₀ Uinf V.open_ p d)
    (e : cechObj sX V.open_ p 0) (he : d - c = cechDiff sX V.open_ p 0 e) :
    R.residue b.θ₀inf = R.residue a.θ₀inf := by
  obtain ⟨η₀, ηinf, hη⟩ := twoOpen_overlap_form_unique_mod sX hU₀ hUinf
    V.open_ V.isAffine V.covers p e he a b
  apply sub_eq_zero.mp
  rw [← map_sub, hη, map_sub, R.regular₀, R.regularInf, sub_self]

/-- Apply the residue to any affine overlap lift of a cocycle. -/
def onCycles : (cechFormComplex sX V p).cycles 1 →ₗ[K] T where
  toFun c := R.residue (Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
    V.open_ V.isAffine V.covers p c.1 c.2)).θ₀inf
  map_add' c d := by
    let a := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
      V.open_ V.isAffine V.covers p c.1 c.2)
    let b := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
      V.open_ V.isAffine V.covers p d.1 d.2)
    let z := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
      V.open_ V.isAffine V.covers p (c + d).1 (c + d).2)
    change R.residue z.θ₀inf = R.residue a.θ₀inf + R.residue b.θ₀inf
    rw [R.eq_of_coboundary hU₀ hUinf V (a.add b) z 0 (by rw [map_zero]; exact sub_self _)]
    exact map_add _ _ _
  map_smul' k c := by
    let a := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
      V.open_ V.isAffine V.covers p c.1 c.2)
    let z := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
      V.open_ V.isAffine V.covers p (k • c).1 (k • c).2)
    change R.residue z.θ₀inf = k • R.residue a.θ₀inf
    rw [R.eq_of_coboundary hU₀ hUinf V (a.smul k) z 0 (by rw [map_zero]; exact sub_self _)]
    exact map_smul _ _ _

/-- The cycle trace can be evaluated with any chosen affine splitting. -/
lemma onCycles_eq (c : (cechFormComplex sX V p).cycles 1)
    (a : TwoOpenLift sX U₀ Uinf V.open_ p c.1) :
    R.onCycles hU₀ hUinf V c = R.residue a.θ₀inf :=
  R.eq_of_coboundary hU₀ hUinf V a _ 0 (by rw [map_zero]; exact sub_self _)

/-- The trace annihilates actual Čech boundaries. -/
lemma onCycles_boundary (e : cechObj sX V.open_ p 0) :
    R.onCycles hU₀ hUinf V
      ⟨cechDiff sX V.open_ p 0 e, (cechFormComplex sX V p).d_d 0 e⟩ = 0 := by
  let z := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
    V.open_ V.isAffine V.covers p (cechDiff sX V.open_ p 0 e)
    ((cechFormComplex sX V p).d_d 0 e))
  change R.residue z.θ₀inf = 0
  rw [R.eq_of_coboundary hU₀ hUinf V TwoOpenLift.zero z e (by simp)]
  exact map_zero _

/-- The residue descends to coherent Čech cohomology on any finite affine cover. -/
def mapH : H_cech sX V p 1 →ₗ[K] T :=
  (cechFormComplex sX V p).boundariesInCycles 1 |>.liftQ (R.onCycles hU₀ hUinf V)
    (by
      intro c hc
      obtain ⟨e, he⟩ := (cechFormComplex sX V p).mem_boundaries_succ_iff 0 c.1 |>.mp hc
      have hce : c = ⟨cechDiff sX V.open_ p 0 e,
          (cechFormComplex sX V p).d_d 0 e⟩ := Subtype.ext he.symm
      rw [hce]
      exact R.onCycles_boundary hU₀ hUinf V e)

/-- Evaluation of the descended trace on a representative. -/
lemma mapH_mkH (c : cechObj sX V.open_ p 1) (hc : cechDiff sX V.open_ p 1 c = 0)
    (a : TwoOpenLift sX U₀ Uinf V.open_ p c) :
    R.mapH hU₀ hUinf V ((cechFormComplex sX V p).mkH 1 c hc) = R.residue a.θ₀inf :=
  R.onCycles_eq hU₀ hUinf V ⟨c, hc⟩ a

/-- Local compatibility with differentiation passes to the descended trace. -/
lemma mapH_diff {T' : Type u} [AddCommGroup T'] [Module K T']
    (R' : TwoOpenResidue sX U₀ Uinf (p + 1) T') (d : T →ₗ[K] T')
    (h : ∀ θ, d (R.residue θ) =
      R'.residue (deRhamDiff K (Sec sX (U₀ ⊓ Uinf)) p θ))
    (c : cechObj sX V.open_ p 1) (hc : cechDiff sX V.open_ p 1 c = 0) :
    d (R.mapH hU₀ hUinf V ((cechFormComplex sX V p).mkH 1 c hc)) =
      R'.mapH hU₀ hUinf V ((cechFormComplex sX V (p + 1)).mkH 1
        (cechFormDiff sX V.open_ p 1 c)
        (by
          change cechDiff sX V.open_ (p + 1) 1 (cechFormDiff sX V.open_ p 1 c) = 0
          rw [← cechFormDiff_cechDiff, hc, map_zero])) := by
  let a := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
    V.open_ V.isAffine V.covers p c hc)
  calc
    _ = d (R.residue a.θ₀inf) := congrArg d (R.mapH_mkH hU₀ hUinf V c hc a)
    _ = R'.residue a.diff.θ₀inf := h a.θ₀inf
    _ = _ := (R'.mapH_mkH hU₀ hUinf V _ _ a.diff).symm

/-- Local residue naturality passes to the affine-cover trace under pullback.
In particular this applies to a parameter-field extension once the local finite
trace/residue square has been identified. -/
lemma mapH_pullback {Y : Scheme.{u}} [Y.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X} (hf : f ≫ sX = sY)
    (h₀ : IsAffineOpen (f ⁻¹ᵁ U₀)) (hinf : IsAffineOpen (f ⁻¹ᵁ Uinf))
    (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ V.open_ i))
    {T' : Type u} [AddCommGroup T'] [Module K T']
    (R' : TwoOpenResidue sY (f ⁻¹ᵁ U₀) (f ⁻¹ᵁ Uinf) p T') (j : T →ₗ[K] T')
    (hj : ∀ θ, R'.residue (deRhamMap (secPullback hf
      (U := U₀ ⊓ Uinf) (V := f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf) (fun _ hx ↦ hx)) p θ) =
        j (R.residue θ))
    (c : cechObj sX V.open_ p 1) (hc : cechDiff sX V.open_ p 1 c = 0) :
    let W := V.pullbackOfAffine f hV
    let c' := cechPullback hf (V := W.open_) (W := V.open_) (fun _ ↦ le_rfl) p 1 c
    ∃ hc' : cechDiff sY W.open_ p 1 c' = 0,
      R'.mapH h₀ hinf W ((cechFormComplex sY W p).mkH 1 c' hc') =
        j (R.mapH hU₀ hUinf V ((cechFormComplex sX V p).mkH 1 c hc)) := by
  let W := V.pullbackOfAffine f hV
  let c' := cechPullback hf (V := W.open_) (W := V.open_) (fun _ ↦ le_rfl) p 1 c
  have hc' : cechDiff sY W.open_ p 1 c' = 0 :=
    (cechDiff_cechPullback hf (V := fun i ↦ f ⁻¹ᵁ V.open_ i)
      (W := V.open_) (fun _ ↦ le_rfl) p 1 c).trans (by rw [hc, map_zero]; rfl)
  refine ⟨hc', ?_⟩
  let a := Classical.choice (exists_twoOpen_overlap_form sX hU₀ hUinf
    V.open_ V.isAffine V.covers p c hc)
  calc
    _ = R'.residue (a.pullback hf).θ₀inf := R'.mapH_mkH h₀ hinf W c' hc' _
    _ = j (R.residue a.θ₀inf) := hj a.θ₀inf
    _ = _ := congrArg j (R.mapH_mkH hU₀ hUinf V c hc a).symm

end TwoOpenResidue

/-- The Čech trace obtained from a two-chart overlap residue, on any finite affine cover.
The residue argument records the required geometric regularity proofs explicitly. -/
def curveTrace {L : Type u} [Field L] [Algebra K L]
    {C : Scheme.{u}} [C.IsSeparated] (sC : C ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : C.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (V : FinAffineCover C) (k : ℕ)
    (R : TwoOpenResidue sC U₀ Uinf (k + 1) (deRhamModule K L k)) :
    H_cech sC V (k + 1) 1 →ₗ[K] deRhamModule K L k := R.mapH hU₀ hUinf V

/-- A top-degree horizontal trace form is automatically closed. -/
lemma curveTrace_closed {L : Type u} [Field L] [Algebra K L]
    [Module.Finite L (KaehlerDifferential K L)]
    {C : Scheme.{u}} [C.IsSeparated] (sC : C ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : C.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (V : FinAffineCover C) (k : ℕ)
    (hk : Module.finrank L (KaehlerDifferential K L) ≤ k)
    (R : TwoOpenResidue sC U₀ Uinf (k + 1) (deRhamModule K L k))
    (η : H_cech sC V (k + 1) 1) :
    deRhamDiff K L k (curveTrace sC hU₀ hUinf V k R η) = 0 :=
  LinearMap.congr_fun (deRhamDiff_eq_zero_of_finrank K L k hk) _

end HodgeComputer.CechDeRham
