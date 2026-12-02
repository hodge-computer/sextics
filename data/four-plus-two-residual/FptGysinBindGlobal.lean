import Proposal.FptPurityThreefold
import Proposal.FptPurityGlobal
import Proposal.FptGysinBindP3
import Proposal.FptGysinBindCup

/-!
# Global Gysin Class, Bi-Eigenprojection Pairing, and Kernel Extraction

Combines the threefold purity theorem on `T_K \ U_{FG}`, the global Gysin extension
`gammaGlob ∈ H⁴_{dR}(C ×_K T_K / K)`, the local cup pairing `[M'] ⌣ π₂^*[ω_R] = [bridge6Cocycle]`
on `U₁ ×_K T_K`, and the projective fiber pushforward on `U₁ ×_K T_K` to prove:

1. Unconditional threefold purity `hTK_purity` and the global bi-eigenvector class
   `gammaGlob_biEigen ∈ H⁴_{dR}(C ×_K T_K / K)` vanishing on `C ×_K A₀`;
2. Exact restriction of the fiber pushforward `π_{1,*}(gammaGlob_biEigen ⌣ π₂^*[ω_R])` to `U₁`,
   identifying it with `-(1 / 3) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`;
3. Extraction of a nonzero bi-eigenvector `w ∈ H³_{dR}(T_K / K)[ζ₃, -1]` whose restriction to
   the off-graph open `A₀ ⊂ T_K` vanishes, from nonvanishing of that 1-form class.
-/

set_option autoImplicit false

noncomputable section

namespace FptGysinBindGlobal

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3 FptGysinBindCup
open scoped TensorProduct

/-! ## Part 1: Abstract Linear-Algebraic & Künneth Pairing Lemmas -/

section PolymorphicLemmas

/-- Degree-`(4, 3) → 7` cup product wrapper avoiding `Int.ofNat (4 + 3)` vs `7` mismatches. -/
def cup43 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (x : H_dR sX hX 4) (y : H_dR sX hX 3) : H_dR sX hX 7 :=
  H_dR_cup sX hX 4 3 x y

/-- Degree-`7 → 1` Künneth fiber pushforward wrapper over an explicit functional on `H⁶`. -/
def kunnethPushforward16 {L : Type} [Field L] {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (z : H_dR sP hP 7) : H_dR sX hX 1 :=
  kunnethPushforward D hX hY hP 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z

/-- Degree-`(1, 3)` Künneth component projection from `H⁴(P)` to `H¹(X) ⊗_L H³(Y)`. -/
def kunnethProj13 {L : Type} [Field L] {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (z : H_dR sP hP 4) : H_dR sX hX 1 ⊗[L] H_dR sY hY 3 :=
  HdRTensor.proj sX hX sY hY 1 3 rfl ((H_dR_kunnethEquiv D hX hY hP 4).symm z)

private lemma zeta_cube_of_sq_add_add_one {L : Type} [CommRing L] {ζ : L}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

private lemma biEigenProj_eigenvalues {L M : Type} [Field L] [CharZero L]
    [AddCommGroup M] [Module L M]
    (pω pω2 pσ : M →ₗ[L] M) {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hpω2 : pω2 = pω.comp pω)
    (hpω3 : pω.comp pω2 = LinearMap.id)
    (hpσ2 : pσ.comp pσ = LinearMap.id)
    (hcomm : pω.comp pσ = pσ.comp pω)
    (x y : M)
    (hy : y = (((2 : L)⁻¹ • (LinearMap.id - pσ)).comp
      ((3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2))) x) :
    pω y = ζ • y ∧ pσ y = (-1 : L) • y := by
  subst hy
  have hζ3 : ζ ^ 3 = 1 := zeta_cube_of_sq_add_add_one hζ
  have hω_apply2 : ∀ z, pω (pω z) = pω2 z := fun z =>
    (LinearMap.congr_fun hpω2 z).symm
  have hω_apply3 : ∀ z, pω (pω2 z) = z := fun z =>
    LinearMap.congr_fun hpω3 z
  have hσ_apply2 : ∀ z, pσ (pσ z) = z := fun z =>
    LinearMap.congr_fun hpσ2 z
  have hcomm_apply : ∀ z, pω (pσ z) = pσ (pω z) := fun z =>
    LinearMap.congr_fun hcomm z
  let Pω : M →ₗ[L] M := (3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2)
  let u : M := Pω x
  have huω : pω u = ζ • u := by
    dsimp only [u, Pω, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [map_smul, map_add, map_add, map_smul, map_smul, hω_apply2, hω_apply3,
      smul_comm ζ (3 : L)⁻¹]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ3, one_smul, show ζ * ζ = ζ ^ 2 by ring]
    abel
  change pω ((2 : L)⁻¹ • (u - pσ u)) = ζ • ((2 : L)⁻¹ • (u - pσ u)) ∧
    pσ ((2 : L)⁻¹ • (u - pσ u)) = (-1 : L) • ((2 : L)⁻¹ • (u - pσ u))
  constructor
  · rw [map_smul, map_sub, hcomm_apply, huω, map_smul, ← smul_sub, smul_comm]
  · rw [map_smul, map_sub, hσ_apply2, neg_one_smul, ← smul_neg, neg_sub]

private lemma H_dR_pullback_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

private lemma H_dR_pullback_congr_apply_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : H_dR sY hY n) :
    H_dR_pullback hf hX hY n x = H_dR_pullback hg hX hY n x := by
  subst hfg; rfl

private lemma applyPullbackP3_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : H_dR sY hY n) :
    applyPullbackP3 hf hX hY n x = applyPullbackP3 hg hX hY n x := by
  subst hfg; rfl

private lemma H_dR_pullback_comp_congr_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) =
      H_dR_pullback hk hX hZ n := by
  rw [← H_dR_pullback_comp hf hg hX hY hZ n]
  exact H_dR_pullback_congr_gen hfg _ hk hX hZ n

private lemma H_dR_pullback_comp_apply_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
      H_dR_pullback (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ n x := by
  have h := LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hZ n) x
  simpa only [LinearMap.comp_apply] using h.symm

private abbrev KProdHom.ofRestrictLeft {L : Type} [CommRing L] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (W : X.Opens) :
    KProdHom (D.restrictLeft W) D where
  fX := W.ι
  fY := 𝟙 Y
  fP := (D.π₁ ⁻¹ᵁ W).ι
  hX := rfl
  hY := Category.id_comp sY
  hP := rfl
  h₁ := by
    rw [KProdData.restrictLeft_π₁]
    exact (morphismRestrict_ι D.π₁ W).symm
  h₂ := (Category.comp_id _).symm

private abbrev KProdHom.ofRestrictRight {L : Type} [CommRing L] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (W : Y.Opens) :
    KProdHom (D.restrictRight W) D where
  fX := 𝟙 X
  fY := W.ι
  fP := (D.π₂ ⁻¹ᵁ W).ι
  hX := Category.id_comp sX
  hY := rfl
  hP := rfl
  h₁ := (Category.comp_id _).symm
  h₂ := by
    rw [KProdData.restrictRight_π₂]
    exact (morphismRestrict_ι D.π₂ W).symm

private lemma kunnethPushforward_pullback_cup_eq {L : Type} [Field L] [CharZero L]
    {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (F : KProdHom D D) (hFX : F.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (htr : ∀ y : H_dR sY hY 6, tr (H_dR_pullback F.hY hY hY 6 y) = tr y)
    (γ : H_dR sP hP 4) (w : H_dR sY hY 3) (c : L) (hc : c ≠ 0)
    (hw : H_dR_pullback F.hY hY hY 3 w = c • w) :
    kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ) (H_dR_pullback D.h₂ hP hY 3 w)) =
      c⁻¹ • kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) := by
  let pf := kunnethPushforward D hX hY hP 1 6 tr
  have htr_eq : tr.comp (H_dR_pullback F.hY hY hY (Int.ofNat 6)) = tr := LinearMap.ext htr
  have hpf_inv : ∀ z : H_dR sP hP 7, pf (H_dR_pullback F.hP hP hP 7 z) = pf z := fun z => by
    have hnat := kunnethPushforward_natural_right F hFX hX hY hY hP hP 1 6 tr z
    refine hnat.trans ?_
    change kunnethPushforward D hX hY hP 1 6 (tr.comp (H_dR_pullback F.hY hY hY (Int.ofNat 6))) z = pf z
    rw [htr_eq]
  have hpb_w : H_dR_pullback F.hP hP hP 3 (H_dR_pullback D.h₂ hP hY 3 w) =
      c • H_dR_pullback D.h₂ hP hY 3 w := by
    rw [H_dR_pullback_comp_apply_gen F.hP D.h₂ hP hP hY 3 w,
      H_dR_pullback_congr_gen F.h₂ _ (by rw [Category.assoc, F.hY, D.h₂]) hP hY 3,
      ← H_dR_pullback_comp_apply_gen D.h₂ F.hY hP hY hY 3 w, hw, map_smul]
  have hcup : H_dR_pullback F.hP hP hP 7
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
      c • H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ) (H_dR_pullback D.h₂ hP hY 3 w) := by
    have h1 : H_dR_pullback F.hP hP hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
        H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ)
          (H_dR_pullback F.hP hP hP 3 (H_dR_pullback D.h₂ hP hY 3 w)) :=
      H_dR_pullback_cup sP F.hP hP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)
    rw [h1, hpb_w, map_smul]
  have hpf_eq := congrArg pf hcup
  rw [hpf_inv, map_smul] at hpf_eq
  have hscaled := congrArg (c⁻¹ • ·) hpf_eq.symm
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hscaled
  exact hscaled

private lemma kunnethPushforward_biEigen_cup_eq {L : Type} [Field L] [CharZero L]
    {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP)
    (Fω Fω2 Fσ : KProdHom D D)
    (hFωX : Fω.fX = 𝟙 X) (hFω2X : Fω2.fX = 𝟙 X) (hFσX : Fσ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (htrω : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fω.hY hY hY 6 y) = tr y)
    (htrω2 : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fω2.hY hY hY 6 y) = tr y)
    (htrσ : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fσ.hY hY hY 6 y) = tr y)
    {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (γ β γ_bi : H_dR sP hP 4)
    (hβ : β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
      ζ • applyPullbackP3 Fω2.hP hP hP 4 γ))
    (hγ_bi : γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β))
    (w : H_dR sY hY 3)
    (hwω : H_dR_pullback Fω.hY hY hY 3 w = (ζ ^ 2) • w)
    (hwω2 : H_dR_pullback Fω2.hY hY hY 3 w = ζ • w)
    (hwσ : H_dR_pullback Fσ.hY hY hY 3 w = -w) :
    kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ_bi (H_dR_pullback D.h₂ hP hY 3 w)) =
      kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) := by
  subst hγ_bi
  subst hβ
  let pω : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fω.hP hP hP 4
  let pω2 : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fω2.hP hP hP 4
  let pσ : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fσ.hP hP hP 4
  have hζ3 : ζ ^ 3 = 1 := zeta_cube_of_sq_add_add_one hζ
  have hζ_ne : ζ ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hζ3; exact zero_ne_one hζ3
  have hζ2_ne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ_ne
  have hζ_inv : ζ⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hζ3])
  have hζ2_inv : (ζ ^ 2)⁻¹ = ζ := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hζ3])
  let pf := kunnethPushforward D hX hY hP 1 6 tr
  let wP := H_dR_pullback D.h₂ hP hY 3 w
  let pair : H_dR sP hP 4 →ₗ[L] H_dR sX hX 1 :=
    pf.comp ((H_dR_cup sP hP 4 3).flip wP)
  have hσ_pair : ∀ z : H_dR sP hP 4, pair (pσ z) = -pair z := fun z => by
    have h1 := kunnethPushforward_pullback_cup_eq D Fσ hFσX hX hY hP tr htrσ z w (-1 : L)
      (by norm_num) (by rw [neg_one_smul]; exact hwσ)
    change pair (pσ z) = (-1 : L)⁻¹ • pair z at h1
    rw [h1, inv_neg, inv_one, neg_one_smul]
  have hω_pair : pair (pω γ) = ζ • pair γ := by
    have h1 := kunnethPushforward_pullback_cup_eq D Fω hFωX hX hY hP tr htrω γ w (ζ ^ 2) hζ2_ne hwω
    change pair (pω γ) = (ζ ^ 2)⁻¹ • pair γ at h1
    rw [h1, hζ2_inv]
  have hω2_pair : pair (pω2 γ) = (ζ ^ 2) • pair γ := by
    have h1 := kunnethPushforward_pullback_cup_eq D Fω2 hFω2X hX hY hP tr htrω2 γ w ζ hζ_ne hwω2
    change pair (pω2 γ) = ζ⁻¹ • pair γ at h1
    rw [h1, hζ_inv]
  let β0 : H_dR sP hP 4 := (3 : L)⁻¹ • (γ + (ζ ^ 2) • pω γ + ζ • pω2 γ)
  have hβ0 : pair β0 = pair γ := by
    dsimp only [β0]
    rw [map_smul, map_add, map_add, map_smul, map_smul, hω_pair, hω2_pair,
      smul_smul, smul_smul, show ζ ^ 2 * ζ = ζ ^ 3 by ring, show ζ * ζ ^ 2 = ζ ^ 3 by ring,
      hζ3, one_smul]
    have h3 : pair γ + pair γ + pair γ = (3 : L) • pair γ := by
      rw [show (3 : L) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    rw [h3, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : L) ≠ 0), one_smul]
  change pair ((2 : L)⁻¹ • (β0 - pσ β0)) = pair γ
  rw [map_smul, map_sub, hσ_pair, sub_neg_eq_add, hβ0]
  have h2 : pair γ + pair γ = (2 : L) • pair γ := by
    rw [show (2 : L) = 1 + 1 by ring, add_smul, one_smul]
  rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : L) ≠ 0), one_smul]

private lemma restrict_left_kunnethPushforward_cup {L : Type} [Field L]
    {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFY : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (γ : H_dR sP hP 4) (w : H_dR sY hY 3) :
    H_dR_pullback F.hX hX' hX 1
        (kunnethPushforward D hX hY hP 1 6 tr (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 tr
        (H_dR_cup sP' hP' 4 3 (H_dR_pullback F.hP hP' hP 4 γ) (H_dR_pullback D'.h₂ hP' hY 3 w)) := by
  have hnat : H_dR_pullback F.hX hX' hX 1
        (kunnethPushforward D hX hY hP 1 6 tr (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 tr
        (H_dR_pullback F.hP hP' hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) :=
    kunnethPushforward_natural_left F hFY hX' hP' hX hY hP 1 6 tr _
  rw [hnat]
  congr 1
  have h1 : H_dR_pullback F.hP hP' hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
      H_dR_cup sP' hP' 4 3 (H_dR_pullback F.hP hP' hP 4 γ)
        (H_dR_pullback F.hP hP' hP 3 (H_dR_pullback D.h₂ hP hY 3 w)) :=
    H_dR_pullback_cup sP' F.hP hP' hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)
  rw [h1]
  congr 1
  rw [H_dR_pullback_comp_apply_gen F.hP D.h₂ hP' hP hY 3 w,
    H_dR_pullback_congr_gen F.h₂ _ (by rw [Category.assoc, F.hY, D'.h₂]) hP' hY 3,
    ← H_dR_pullback_comp_apply_gen D'.h₂ F.hY hP' hY hY 3 w,
    H_dR_pullback_congr_gen hFY F.hY (Category.id_comp sY) hY hY 3,
    H_dR_pullback_id, LinearMap.id_apply]

private lemma restrict_left_biEigen_cup_eq {L : Type} [Field L] [CharZero L]
    {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D' : KProdData sX' sY sP')
    (F_U : KProdHom D' D) (hFUY : F_U.fY = 𝟙 Y)
    (Fω Fω2 Fσ : KProdHom D D)
    (hFωX : Fω.fX = 𝟙 X) (hFω2X : Fω2.fX = 𝟙 X) (hFσX : Fσ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2)
    (hP : Nonempty (FinAffineCover P)) (hP' hP'2 : Nonempty (FinAffineCover P'))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (htrω : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω.hY hY hY 6 y) = trFun y)
    (htrω2 : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω2.hY hY hY 6 y) = trFun y)
    (htrσ : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fσ.hY hY hY 6 y) = trFun y)
    {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (γ β γ_bi : H_dR sP hP 4)
    (hβ : β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
      ζ • applyPullbackP3 Fω2.hP hP hP 4 γ))
    (hγ_bi : γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β))
    (w : H_dR sY hY2 3)
    (hwω : applyPullbackP3 Fω.hY hY2 hY2 3 w = (ζ ^ 2) • w)
    (hwω2 : applyPullbackP3 Fω2.hY hY2 hY2 3 w = ζ • w)
    (hwσ : applyPullbackP3 Fσ.hY hY2 hY2 3 w = -w)
    (γ' : H_dR sP' hP'2 4) (γ'2 : H_dR sP' hP' 4)
    (hγ'_cov : hP'2 = hP') (hγ'_val : hγ'_cov ▸ γ' = γ'2)
    (hγ' : applyPullbackP3 F_U.hP hP'2 hP 4 γ = γ')
    (z' z'' : H_dR sP' hP' 7)
    (hz' : cup43 hP' γ'2 (applyPullbackP3 D'.h₂ hP' hY2 3 w) = z')
    (hz'' : z'' = z') :
    applyPullbackP3 F_U.hX hX' hX 1
        (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
          (cup43 hP γ_bi (applyPullbackP3 D.h₂ hP hY2 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z'' := by
  cases hY_eq
  cases hγ'_cov
  cases hγ'_val
  let tr := mkHdRLinMap hY 6 trFun htr_add htr_smul
  have hbi := kunnethPushforward_biEigen_cup_eq D Fω Fω2 Fσ hFωX hFω2X hFσX hX hY hP
    tr htrω htrω2 htrσ hζ γ β γ_bi hβ hγ_bi w hwω hwω2 hwσ
  change H_dR_pullback F_U.hX hX' hX 1
    (kunnethPushforward D hX hY hP 1 6 tr
      (H_dR_cup sP hP 4 3 γ_bi (H_dR_pullback D.h₂ hP hY 3 w))) = _
  rw [hbi, restrict_left_kunnethPushforward_cup F_U hFUY hX' hP' hX hY hP tr γ w]
  have hγ'' : H_dR_pullback F_U.hP hP' hP 4 γ = γ' := hγ'
  have hz''' : H_dR_cup sP' hP' 4 3 γ' (H_dR_pullback D'.h₂ hP' hY 3 w) = z' := hz'
  rw [hγ'', hz''', hz'']

private lemma kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero {L : Type} [Field L]
    {X X' Y P : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2) (hP : Nonempty (FinAffineCover P))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (z : H_dR sP hP 4) (w : H_dR sY hY2 3) (c : L) (hc : c ≠ 0) (u : H_dR sX' hX' 1) (hu : u ≠ 0)
    (hres : applyPullbackP3 hf hX' hX 1
      (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
        (cup43 hP z (applyPullbackP3 D.h₂ hP hY2 3 w))) = c • u) :
    kunnethProj13 D hX hY hP z ≠ 0 := by
  cases hY_eq
  have hpf_ne : kunnethPushforward D hX hY hP 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul)
      (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (1 + 3) + 3 = 1 + 6))
        (H_dR_cup sP hP (1 + 3) 3 z (H_dR_pullback D.h₂ hP hY (Int.ofNat 3) w))) ≠ 0 := by
    intro h0
    change kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
        (cup43 hP z (applyPullbackP3 D.h₂ hP hY 3 w)) = 0 at h0
    change H_dR_pullback hf hX' hX 1 _ = c • u at hres
    rw [h0, map_zero] at hres
    exact hu ((smul_eq_zero.mp hres.symm).resolve_left hc)
  exact HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero
    D hX hY hP 1 3 3 6 rfl (mkHdRLinMap hY 6 trFun htr_add htr_smul) z w hpf_ne

private lemma tensor_map_prod_eq_zero {L V W₁ W₂ : Type} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W₁] [Module L W₁]
    [AddCommGroup W₂] [Module L W₂] {W : Type} [AddCommGroup W] [Module L W]
    (f : W →ₗ[L] W₁) (g : W →ₗ[L] W₂) (t : V ⊗[L] W)
    (hf : TensorProduct.map LinearMap.id f t = 0)
    (hg : TensorProduct.map LinearMap.id g t = 0) :
    TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) t = 0 := by
  let e : V ⊗[L] (W₁ × W₂) →ₗ[L] (V ⊗[L] W₁) × (V ⊗[L] W₂) :=
    (TensorProduct.map LinearMap.id (LinearMap.fst L W₁ W₂)).prod
      (TensorProduct.map LinearMap.id (LinearMap.snd L W₁ W₂))
  let e_inv : (V ⊗[L] W₁) × (V ⊗[L] W₂) →ₗ[L] V ⊗[L] (W₁ × W₂) :=
    (TensorProduct.map LinearMap.id (LinearMap.inl L W₁ W₂)).coprod
      (TensorProduct.map LinearMap.id (LinearMap.inr L W₁ W₂))
  have hleft : ∀ x : V ⊗[L] (W₁ × W₂), e_inv (e x) = x := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul v p =>
      change (v ⊗ₜ[L] (p.1, (0 : W₂))) + (v ⊗ₜ[L] ((0 : W₁), p.2)) = v ⊗ₜ[L] p
      rw [← TensorProduct.tmul_add]
      congr 1
      ext <;> simp
    | add x₁ x₂ h1 h2 => rw [map_add, map_add, h1, h2]
  have he_map : ∀ x : V ⊗[L] W, e (TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) x) =
      (TensorProduct.map LinearMap.id f x, TensorProduct.map LinearMap.id g x) := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul v w => rfl
    | add x₁ x₂ h1 h2 =>
      rw [map_add, map_add, map_add, map_add, h1, h2]; rfl
  rw [← hleft (TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) t), he_map t, hf, hg]
  exact map_zero e_inv

private lemma exists_nonzero_biEigen_ker_of_proj_ne_zero {L : Type} [Field L]
    {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [Y₀.IsSeparated] [P₀.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
    (hP₀ : Nonempty (FinAffineCover P₀))
    (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D)
    (hHωX : Hω.fX = 𝟙 X) (hHσX : Hσ.fX = 𝟙 X) (hFresX : F_res.fX = 𝟙 X)
    (lam mu : L) (p q : ℕ) (z : H_dR sP hP (Int.ofNat (p + q)))
    (hzω : H_dR_pullback Hω.hP hP hP (Int.ofNat (p + q)) z = lam • z)
    (hzσ : H_dR_pullback Hσ.hP hP hP (Int.ofNat (p + q)) z = mu • z)
    (hz0 : H_dR_pullback F_res.hP hP₀ hP (Int.ofNat (p + q)) z = 0)
    (hne : HdRTensor.proj sX hX sY hY p q rfl
      ((H_dR_kunnethEquiv D hX hY hP (p + q)).symm z) ≠ 0) :
    ∃ w : H_dR sY hY (Int.ofNat q),
      w ≠ 0 ∧
      H_dR_pullback Hω.hY hY hY (Int.ofNat q) w = lam • w ∧
      H_dR_pullback Hσ.hY hY hY (Int.ofNat q) w = mu • w ∧
      H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q) w = 0 := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + q)).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP (p + q) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + q)).apply_symm_apply z).symm
  have hcomp_eq : ∀ {Y' P' : Scheme.{0}} [Y'.IsSeparated] [P'.IsSeparated]
      {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
      (D' : KProdData sX sY' sP') (hY' : Nonempty (FinAffineCover Y'))
      (hP' : Nonempty (FinAffineCover P'))
      (F : KProdHom D' D) (_ : F.fX = 𝟙 X) (t' : HdRTensor sX hX sY' hY' (p + q)),
      H_dR_pullback F.hP hP' hP (Int.ofNat (p + q)) z = H_dR_kunnethMap D' hX hY' hP' (p + q) t' →
      TensorProduct.map LinearMap.id (H_dR_pullback F.hY hY' hY (Int.ofNat q)) (t p q ⟨rfl⟩) =
        t' p q ⟨rfl⟩ := by
    intro Y' P' _ _ sY' sP' D' hY' hP' F hFX' t' hEq
    have hnat := H_dR_kunnethMap_natural_apply F hX hY' hP' hX hY hP (p + q) t
    rw [← hzeq, hEq] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D' hX hY' hP' (p + q)).1 hnat
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨rfl⟩
    have hXid : H_dR_pullback F.hX hX hX (Int.ofNat p) = LinearMap.id := by
      rw [H_dR_pullback_congr_gen hFX' F.hX (Category.id_comp sX) hX hX (Int.ofNat p), H_dR_pullback_id]
    rw [hXid] at hpt
    exact hpt.symm
  have hω_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id) (t p q ⟨rfl⟩) = 0 := by
    have h1 := hcomp_eq D hY hP Hω hHωX (lam • t) (by rw [hzω, map_smul, ← hzeq])
    have hsub : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
        (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id) =
        TensorProduct.map LinearMap.id (H_dR_pullback Hω.hY hY hY (Int.ofNat q)) -
          lam • LinearMap.id :=
      TensorProduct.ext' fun v w => by
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    rw [hsub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h1]
    exact sub_self _
  have hσ_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id) (t p q ⟨rfl⟩) = 0 := by
    have h1 := hcomp_eq D hY hP Hσ hHσX (mu • t) (by rw [hzσ, map_smul, ← hzeq])
    have hsub : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
        (H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id) =
        TensorProduct.map LinearMap.id (H_dR_pullback Hσ.hY hY hY (Int.ofNat q)) -
          mu • LinearMap.id :=
      TensorProduct.ext' fun v w => by
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    rw [hsub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h1]
    exact sub_self _
  have hres_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q)) (t p q ⟨rfl⟩) = 0 :=
    hcomp_eq D₀ hY₀ hP₀ F_res hFresX 0 (by rw [hz0, map_zero])
  let r := (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id).prod
    ((H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id).prod
      (H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q)))
  have hr0 : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _) r (t p q ⟨rfl⟩) = 0 :=
    tensor_map_prod_eq_zero _ _ (t p q ⟨rfl⟩) hω_t (tensor_map_prod_eq_zero _ _ (t p q ⟨rfl⟩) hσ_t hres_t)
  obtain ⟨w, hw_ne, hw_r⟩ := exists_ker_ne_zero_of_tensor_vanish r (t p q ⟨rfl⟩) hne hr0
  have h1 : H_dR_pullback Hω.hY hY hY (Int.ofNat q) w - lam • w = 0 := congrArg Prod.fst hw_r
  have h2 : H_dR_pullback Hσ.hY hY hY (Int.ofNat q) w - mu • w = 0 := congrArg (Prod.fst ∘ Prod.snd) hw_r
  have h3 : H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q) w = 0 := congrArg (Prod.snd ∘ Prod.snd) hw_r
  exact ⟨w, hw_ne, sub_eq_zero.mp h1, sub_eq_zero.mp h2, h3⟩

private lemma exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero {L : Type} [Field L]
    {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [Y₀.IsSeparated] [P₀.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
    (hP₀ : Nonempty (FinAffineCover P₀))
    (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D)
    (hHωX : Hω.fX = 𝟙 X) (hHσX : Hσ.fX = 𝟙 X) (hFresX : F_res.fX = 𝟙 X)
    (lam : L) (z : H_dR sP hP 4)
    (hzω : applyPullbackP3 Hω.hP hP hP 4 z = lam • z)
    (hzσ : applyPullbackP3 Hσ.hP hP hP 4 z = (-1 : L) • z)
    (hz0 : applyPullbackP3 F_res.hP hP₀ hP 4 z = 0)
    (hne : kunnethProj13 D hX hY hP z ≠ 0) :
    ∃ w : H_dR sY hY 3,
      w ≠ 0 ∧
      applyPullbackP3 Hω.hY hY hY 3 w = lam • w ∧
      applyPullbackP3 Hσ.hY hY hY 3 w = -w ∧
      applyPullbackP3 F_res.hY hY₀ hY 3 w = 0 := by
  obtain ⟨w, hw_ne, hwω, hwσ, hw0⟩ := exists_nonzero_biEigen_ker_of_proj_ne_zero D D₀ hX hY hP hY₀ hP₀
    Hω Hσ F_res hHωX hHσX hFresX lam (-1 : L) 1 3 z hzω hzσ hz0 hne
  exact ⟨w, hw_ne, hwω, by rw [neg_one_smul] at hwσ; exact hwσ, hw0⟩

end PolymorphicLemmas

/-! ## Part 2: Unconditional Threefold Purity and Global Bi-Eigenvector Class -/

section GlobalClass

/-- Unconditional threefold de Rham purity on `T_K \ U_{FG}` below degree `4`. -/
theorem hTK_purity :
    ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q) := by
  have h := FptCech.H_dR_support_vanish_cyclicThreefold
    genericH_isHomogeneous FptCechOmegaLift.genericH_smooth
    F_Z_isHomogeneous G_isHomogeneous F_Z_deg_pos G_deg_pos
    isRelPrime_F_Z_G isRelPrime_genericH_G
    ⟨tkCover4⟩ hU_FG_cov
  rw [FptCech.sTH_genericH_eq_sTK] at h
  exact h

/-- Unconditional global algebraic de Rham Gysin class `γ_glob ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def gammaGlob : H_dR sCxTK hCxTK_cov 4 :=
  globalGysinClass hTK_purity

/-- Unconditional `(ζ₃, -1)` bi-eigenprojection `γ_{glob, ζ₃, -} ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def gammaGlob_biEigen : H_dR sCxTK hCxTK_cov 4 :=
  biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4 gammaGlob

/-- The bi-eigenprojected global class vanishes upon restriction to `C ×_K A₀`. -/
theorem gammaGlob_biEigen_restrict_A0 :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        gammaGlob_biEigen = 0 :=
  globalGysinClass_omegaSigma_biEigen_restrict_A0 hTK_purity

private lemma prodIdMap_congr (f g : T_K ⟶ T_K) (hfg : f = g)
    (hf : f ≫ sTK = sTK) (hg : g ≫ sTK = sTK) :
    prodIdMap f hf = prodIdMap g hg := by
  subst hfg; rfl

/-- Product endomorphism `id_C × f : prodDataCxTK → prodDataCxTK` as a `KProdHom`. -/
def prodIdKProdHom (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    KProdHom prodDataCxTK prodDataCxTK where
  fX := 𝟙 curveC
  fY := f
  fP := prodIdMap f hf
  hX := Category.id_comp sC
  hY := hf
  hP := prodIdMap_comp_sCxTK f hf
  h₁ := by
    dsimp only [prodIdMap, prodDataCxTK]
    exact pullback.lift_fst _ _ _
  h₂ := prodIdMap_comp_π₂ f hf

/-- Product morphism `id_C × ω_T` on `C ×_K T_K`. -/
def idOmegaCxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom omegaTK omegaTK_comp_sTK

/-- Product morphism `id_C × ω_T²` on `C ×_K T_K`. -/
def idOmega2CxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])

/-- Product morphism `id_C × σ_T` on `C ×_K T_K`. -/
def idSigmaCxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom sigmaTK sigmaTK_comp_sTK

/-- `gammaGlob_biEigen` is a joint `(ζ₃, -1)`-eigenvector of `(id_C × ω_T)^*` and `(id_C × σ_T)^*`. -/
theorem gammaGlob_biEigen_eigenvalues :
    H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        zeta3K • gammaGlob_biEigen ∧
      H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        (-1 : K) • gammaGlob_biEigen := by
  let pω := H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  let pω2 := H_dR_pullback idOmega2CxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  let pσ := H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4
  have hpω2 : pω2 = pω.comp pω :=
    (H_dR_pullback_comp_congr_gen
      (prodIdMap_comp omegaTK omegaTK omegaTK_comp_sTK omegaTK_comp_sTK)
      idOmegaCxTKProdHom.hP idOmegaCxTKProdHom.hP idOmega2CxTKProdHom.hP
      hCxTK_cov hCxTK_cov hCxTK_cov 4).symm
  have hpω3 : pω.comp pω2 = LinearMap.id := by
    have hcomp : idOmegaCxTKProdHom.fP ≫ idOmega2CxTKProdHom.fP = 𝟙 C_x_TK := by
      change prodIdMap omegaTK omegaTK_comp_sTK ≫
        prodIdMap (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK]) = 𝟙 C_x_TK
      rw [prodIdMap_comp]
      exact (prodIdMap_congr _ _ omegaTK_pow_three _ (Category.id_comp sTK)).trans prodIdMap_id
    rw [H_dR_pullback_comp_congr_gen hcomp idOmegaCxTKProdHom.hP idOmega2CxTKProdHom.hP
      (Category.id_comp sCxTK) hCxTK_cov hCxTK_cov hCxTK_cov 4, H_dR_pullback_id]
  have hpσ2 : pσ.comp pσ = LinearMap.id := by
    have hcomp : idSigmaCxTKProdHom.fP ≫ idSigmaCxTKProdHom.fP = 𝟙 C_x_TK := by
      change prodIdMap sigmaTK sigmaTK_comp_sTK ≫ prodIdMap sigmaTK sigmaTK_comp_sTK = 𝟙 C_x_TK
      rw [prodIdMap_comp]
      exact (prodIdMap_congr _ _ sigmaTK_sq _ (Category.id_comp sTK)).trans prodIdMap_id
    rw [H_dR_pullback_comp_congr_gen hcomp idSigmaCxTKProdHom.hP idSigmaCxTKProdHom.hP
      (Category.id_comp sCxTK) hCxTK_cov hCxTK_cov hCxTK_cov 4, H_dR_pullback_id]
  have hcomm : pω.comp pσ = pσ.comp pω := by
    have heq : idOmegaCxTKProdHom.fP ≫ idSigmaCxTKProdHom.fP =
        idSigmaCxTKProdHom.fP ≫ idOmegaCxTKProdHom.fP := by
      change prodIdMap omegaTK omegaTK_comp_sTK ≫ prodIdMap sigmaTK sigmaTK_comp_sTK =
        prodIdMap sigmaTK sigmaTK_comp_sTK ≫ prodIdMap omegaTK omegaTK_comp_sTK
      rw [prodIdMap_comp, prodIdMap_comp]
      exact prodIdMap_congr _ _ omegaTK_comm_sigmaTK _ _
    exact (H_dR_pullback_comp_congr_gen heq idOmegaCxTKProdHom.hP idSigmaCxTKProdHom.hP
      (by rw [Category.assoc, idOmegaCxTKProdHom.hP, idSigmaCxTKProdHom.hP])
      hCxTK_cov hCxTK_cov hCxTK_cov 4).trans
      (H_dR_pullback_comp idSigmaCxTKProdHom.hP idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov hCxTK_cov 4)
  exact biEigenProj_eigenvalues pω pω2 pσ zeta3K_sq_add_add_one hpω2 hpω3 hpσ2 hcomm
    gammaGlob gammaGlob_biEigen rfl

end GlobalClass

/-! ## Part 3: Global Pushforward Pairing, Nonvanishing, and Kernel Extraction -/

section GlobalBindingAndExtraction

/-- Open-immersion product morphism `U₁ ×_K T_K ↪ C ×_K T_K`. -/
def restrictU1ProdHom : KProdHom prodDataU1xTK prodDataCxTK where
  fX := curveU1.ι
  fY := 𝟙 T_K
  fP := U1_x_TK_open.ι
  hX := rfl
  hY := Category.id_comp sTK
  hP := sU1xTK_eq
  h₁ := by
    change U1_x_TK_open.ι ≫ prodDataCxTK.π₁ =
      (prodDataCxTK.restrictLeft curveU1).π₁ ≫ curveU1.ι
    rw [KProdData.restrictLeft_π₁]
    exact (morphismRestrict_ι prodDataCxTK.π₁ curveU1).symm
  h₂ := (Category.comp_id _).symm

/-- Open-immersion product morphism `C ×_K A₀ ↪ C ×_K T_K`. -/
def restrictA0ProdHom : KProdHom (prodDataCxTK.restrictRight A0_open) prodDataCxTK :=
  KProdHom.ofRestrictRight prodDataCxTK A0_open

private lemma bridge6Class_def :
    bridge6Class = H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := rfl

private lemma H_dR_support_to_H_dR_cov_eq {L : Type} [CommRing L] {X W : Scheme.{0}}
    [X.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sW : W ⟶ Spec (CommRingCat.of L)}
    {j : W ⟶ X} (hj1 hj2 : j ≫ sX = sW)
    (hX1 hX2 : Nonempty (FinAffineCover X)) (hW1 hW2 : Nonempty (FinAffineCover W))
    (n : ℤ) (g1 : H_dR_support hj1 hX1 hW1 n) (g2 : H_dR_support hj2 hX2 hW2 n)
    (hXeq : hX1 = hX2) (hWeq : hW1 = hW2) (hg : hXeq ▸ hWeq ▸ g1 = g2) :
    hXeq ▸ H_dR_support_to_H_dR hj1 hX1 hW1 n g1 =
      H_dR_support_to_H_dR hj2 hX2 hW2 n g2 := by
  cases hXeq; cases hWeq; cases hg; rfl

/-- **Global Fiber Pushforward Restriction Theorem:**
For any Artinian transformation matrix `S` for `gensArtR1` and any `(ω_T, σ_T)`-invariant trace
functional `trFun : H⁶_{dR}(T_K / K) → K` whose pullback to `ℙ³_K` sends `stdEulerClass S.hN e he`
to `δ_{e, diagExpP3 S.N}`, restricting the global fiber pushforward of
`gammaGlob_biEigen ⌣ π₂^*[ω_R]` from `C` to `U₁` yields
`-(1 / 3 : K) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`. -/
theorem restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    applyPullbackP3 (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1
        (kunnethPushforward16 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov
          trFun htr_add htr_smul
          (cup43 hCxTK_cov gammaGlob_biEigen
            (applyPullbackP3 prodDataCxTK.h₂ hCxTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK))) =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) := by
  have htrω : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idOmegaCxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
    exact htr_omega y
  have htrσ : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idSigmaCxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
    exact htr_sigma y
  have htrω2 : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (applyPullbackP3 idOmega2CxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y := fun y => by
    have hcomp : applyPullbackP3 idOmega2CxTKProdHom.hY ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y =
        H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6
          (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) := by
      rw [applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fY) (g := omegaTK ≫ omegaTK) rfl
        idOmega2CxTKProdHom.hY (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])
        ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
      exact (H_dR_pullback_comp_apply_gen omegaTK_comp_sTK omegaTK_comp_sTK
        ⟨tkCover4⟩ ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y).symm
    rw [hcomp]
    exact (htr_omega _).trans (htr_omega y)
  have hwω : applyPullbackP3 idOmegaCxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = (zeta3K ^ 2) • FptCechOmegaLift.omegaR_TK := by
    rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
    exact FptCechOmegaLift.omegaTK_pullback_omegaR_TK
  have hwσ : applyPullbackP3 idSigmaCxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = -FptCechOmegaLift.omegaR_TK := by
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
    exact FptCechOmegaLift.sigmaTK_pullback_omegaR_TK
  have hwω2 : applyPullbackP3 idOmega2CxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
      FptCechOmegaLift.omegaR_TK = zeta3K • FptCechOmegaLift.omegaR_TK := by
    have hcomp : applyPullbackP3 idOmega2CxTKProdHom.hY FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
        FptCechOmegaLift.omegaR_TK =
        H_dR_pullback omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3
          (H_dR_pullback omegaTK_comp_sTK FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK) := by
      rw [applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fY) (g := omegaTK ≫ omegaTK) rfl
        idOmega2CxTKProdHom.hY (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])
        FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK]
      exact (H_dR_pullback_comp_apply_gen omegaTK_comp_sTK omegaTK_comp_sTK
        FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK).symm
    rw [hcomp, FptCechOmegaLift.omegaTK_pullback_omegaR_TK, map_smul,
      FptCechOmegaLift.omegaTK_pullback_omegaR_TK, smul_smul,
      show zeta3K ^ 2 * zeta3K ^ 2 = zeta3K ^ 3 * zeta3K by ring,
      zeta3K_cube, one_mul]
  let β : H_dR sCxTK hCxTK_cov 4 :=
    (3 : K)⁻¹ • (gammaGlob +
      (zeta3K ^ 2) • applyPullbackP3 idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob +
      zeta3K • applyPullbackP3 idOmega2CxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob)
  have hbi_eq : gammaGlob_biEigen =
      (2 : K)⁻¹ • (β - applyPullbackP3 idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 β) := by
    have hβ_def : β = (((3 : K)⁻¹ • (LinearMap.id +
        (zeta3K ^ 2) • H_dR_pullback (prodIdMap_comp_sCxTK omegaTK omegaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 +
        zeta3K • H_dR_pullback (prodIdMap_comp_sCxTK (omegaTK ≫ omegaTK)
          (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])) hCxTK_cov hCxTK_cov 4) :
        H_dR sCxTK hCxTK_cov 4 →ₗ[K] H_dR sCxTK hCxTK_cov 4)) gammaGlob := by
      dsimp only [β]
      rw [applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fP) (g := prodIdMap omegaTK omegaTK_comp_sTK) rfl
          idOmegaCxTKProdHom.hP (prodIdMap_comp_sCxTK omegaTK omegaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 gammaGlob,
        applyPullbackP3_congr_gen (f := idOmega2CxTKProdHom.fP)
          (g := prodIdMap (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])) rfl
          idOmega2CxTKProdHom.hP (prodIdMap_comp_sCxTK _ _) hCxTK_cov hCxTK_cov 4 gammaGlob]
      rfl
    rw [applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fP) (g := prodIdMap sigmaTK sigmaTK_comp_sTK) rfl
        idSigmaCxTKProdHom.hP (prodIdMap_comp_sCxTK sigmaTK sigmaTK_comp_sTK) hCxTK_cov hCxTK_cov 4 β,
      hβ_def]
    rfl
  have hγ_res : applyPullbackP3 restrictU1ProdHom.hP hU1xTK_cov hCxTK_cov 4 gammaGlob =
      H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM' := by
    rw [applyPullbackP3_congr_gen (f := restrictU1ProdHom.fP) (g := U1_x_TK_open.ι) rfl
      restrictU1ProdHom.hP sU1xTK_eq hU1xTK_cov hCxTK_cov 4 gammaGlob]
    exact globalGysinClass_restrict_U1 hTK_purity
  have hcup_eq : cup43 ⟨cov24⟩
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (applyPullbackP3 prodDataU1xTK.h₂ ⟨cov24⟩ FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) :=
    gysinClassM'_cup_omegaR_eq_bridge6Cocycle
  have h1 := restrict_left_biEigen_cup_eq (L := K) prodDataCxTK prodDataU1xTK
    restrictU1ProdHom rfl
    idOmegaCxTKProdHom idOmega2CxTKProdHom idSigmaCxTKProdHom rfl rfl rfl
    ⟨curveCover2⟩ ⟨curveU1Cover1⟩ ⟨tkCover4⟩ FptCechOmegaLift.hTK_cov (Subsingleton.elim _ _) hCxTK_cov ⟨cov24⟩ hU1xTK_cov
    trFun htr_add htr_smul htrω htrω2 htrσ zeta3K_sq_add_add_one
    gammaGlob β gammaGlob_biEigen rfl hbi_eq
    FptCechOmegaLift.omegaR_TK hwω hwω2 hwσ
    (H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM')
    (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
    (Subsingleton.elim _ _)
    (H_dR_support_to_H_dR_cov_eq sWM'_eq (rfl : WM'_open.ι ≫ sU1xTK = sWM')
      hU1xTK_cov ⟨cov24⟩ hWM'_cov ⟨covWM'⟩ 4 gysinClassM' gysinClassM'
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl)
    hγ_res
    (H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed))
    bridge6Class hcup_eq bridge6Class_def
  rw [← applyPullbackP3_congr_gen (f := restrictU1ProdHom.fX) (g := curveU1.ι) rfl
    restrictU1ProdHom.hX rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1]
  exact h1.trans (kunnethPushforward_bridge6_eq_r1OneForm S hf hd trFun htr_add htr_smul htr_omega htr_pi)

/-- **Nonvanishing of the `(1, 3)` Künneth Component of `gammaGlob_biEigen`:**
Whenever the explicit 1-form class `r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))`
is nonzero for some Artinian transformation matrix `S` and invariant trace `trFun`, the `(1, 3)`
Künneth component `kunnethProj13` of `gammaGlob_biEigen` in `H¹_{dR}(C / K) ⊗_K H³_{dR}(T_K / K)`
is nonzero. -/
theorem kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero (L := K)
    (f := curveU1.ι) (sX := sC) rfl prodDataCxTK
    ⟨curveCover2⟩ ⟨curveU1Cover1⟩ ⟨tkCover4⟩ FptCechOmegaLift.hTK_cov (Subsingleton.elim _ _) hCxTK_cov
    trFun htr_add htr_smul gammaGlob_biEigen FptCechOmegaLift.omegaR_TK
    (-(1 / 3 : K)) (by norm_num)
    (r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))) heta
    (restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR S hf hd
      trFun htr_add htr_smul htr_omega htr_sigma htr_pi)

/-- **Kernel Extraction Theorem:**
From nonvanishing of the `(1, 3)` Künneth component of `gammaGlob_biEigen`, extracts a nonzero
de Rham cohomology class `w ∈ H³_{dR}(T_K / K)` in the joint `(ζ₃, -1)`-eigenspace of
`(ω_T^*, σ_T^*)` whose restriction to the off-graph open `A₀ = D_+(H · F_Z)` vanishes. -/
theorem exists_nonzero_biEigen_res_A0_eq_zero
    (hne : kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0) :
    ∃ w : H_dR sTK ⟨tkCover4⟩ 3,
      w ≠ 0 ∧
      H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = zeta3K • w ∧
      H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = -w ∧
      H_dR_pullback (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w = 0 := by
  have hω' : applyPullbackP3 idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
      zeta3K • gammaGlob_biEigen := gammaGlob_biEigen_eigenvalues.1
  have hσ' : applyPullbackP3 idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
      (-1 : K) • gammaGlob_biEigen := gammaGlob_biEigen_eigenvalues.2
  have hA0' : applyPullbackP3 restrictA0ProdHom.hP hCxA0_cov hCxTK_cov 4 gammaGlob_biEigen = 0 := by
    rw [applyPullbackP3_congr_gen (f := restrictA0ProdHom.fP)
      (g := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) rfl restrictA0ProdHom.hP rfl hCxA0_cov hCxTK_cov 4]
    exact gammaGlob_biEigen_restrict_A0
  obtain ⟨w, hw_ne, hwω, hwσ, hwA0⟩ := exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero (L := K)
    prodDataCxTK (prodDataCxTK.restrictRight A0_open)
    ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov hA0_cov hCxA0_cov
    idOmegaCxTKProdHom idSigmaCxTKProdHom restrictA0ProdHom rfl rfl rfl
    zeta3K gammaGlob_biEigen hω' hσ' hA0' hne
  refine ⟨w, hw_ne,
    (applyPullbackP3_congr_gen (f := idOmegaCxTKProdHom.fY) (g := omegaTK) rfl
      idOmegaCxTKProdHom.hY omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w).symm.trans hwω,
    (applyPullbackP3_congr_gen (f := idSigmaCxTKProdHom.fY) (g := sigmaTK) rfl
      idSigmaCxTKProdHom.hY sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w).symm.trans hwσ,
    (applyPullbackP3_congr_gen (f := restrictA0ProdHom.fY) (g := A0_open.ι) rfl
      restrictA0ProdHom.hY rfl hA0_cov ⟨tkCover4⟩ 3 w).symm.trans hwA0⟩

end GlobalBindingAndExtraction

end FptGysinBindGlobal
