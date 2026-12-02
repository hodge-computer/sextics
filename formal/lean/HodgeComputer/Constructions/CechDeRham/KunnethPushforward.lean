import HodgeComputer.Constructions.CechDeRham.Kunneth

/-!
# KunnethPushforward: Cup-Product Associativity, Künneth Pushforward, Projection Formula,
Eigenspace Collapse, and Dual Extraction

Over a base field `K` (with Part 1 over any `[CommRing K]`), this module establishes:
1. **Associativity of `cechCup` and `H_dR_cup`:**
   - `cechCup_assoc`: strict cochain-level associativity of the Alexander–Whitney cup product.
   - `H_dR_cast` and `H_dR_cup_assoc`: associativity of the canonical cup product `H_dR_cup`.
2. **Single-summand Künneth formula:**
   - `HdRTensor.proj`, `HdRTensor.single`, and `H_dR_kunnethMap_single_tmul`:
     `H_dR_kunnethMap D (single p q (u ⊗ₜ v)) = π₁^* u ⌣ π₂^* v`.
3. **Künneth Slant Product / Fiber Pushforward:**
   - `kunnethPushforward D hX hY hP p d tr : H^{p+d}_dR(P) →ₗ[K] H^p_dR(X)`.
   - `kunnethPushforward_natural_left`: naturality in `X` under `f × id_Y`.
   - `kunnethPushforward_cup_pullback`: projection formula
     `π_{1,*}(K(u ⊗ₜ v) ⌣ π₂^* w) = tr(v ⌣ w) • u` (and general formula for arbitrary `z`).
4. **Eigenspace Collapse & Dual Extraction (over `[Field K]`):**
   - `kunneth_eigenspace_collapse` and `kunneth_bi_eigenspace_collapse`.
   - `exists_ker_ne_zero_of_tensor_vanish`: if `t ≠ 0` in `V ⊗_K W` and `(id ⊗ r) t = 0`,
     then `∃ w ≠ 0, r w = 0`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

/-! ## Part 1: Associativity of `cechCup` and `H_dR_cup` -/

section CupAssoc

variable {K : Type u} [CommRing K]

private lemma sum_fin_extend {M : Type*} [AddCommMonoid M] {a p : ℕ} (ha : a ≤ p)
    (f : ∀ k : ℕ, k ≤ a → M) :
    (∑ i : Fin (a + 1), f i.1 (by omega)) =
      ∑ i : Fin (p + 1), if hi : i.1 ≤ a then f i.1 hi else 0 := by
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + 1) => i.1 ≤ a)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => ¬ i.1 ≤ a),
      (if hi : i.1 ≤ a then f i.1 hi else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hni : ¬ i.1 ≤ a := (Finset.mem_filter.mp hi).2
      simp only [hni, ↓reduceDIte]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi => (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (a + 1)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro j _
    exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
  · intro i hi
    have hle : i.1 ≤ a := (Finset.mem_filter.mp hi).2
    simp only [hle, ↓reduceDIte]

private lemma sum_fin_shift {M : Type*} [AddCommMonoid M] {p p₁ : ℕ} (hp₁ : p₁ ≤ p) (f : ℕ → M) :
    (∑ p₁₂ : Fin (p + 1), if p₁ ≤ p₁₂.1 then f (p₁₂.1 - p₁) else 0) =
      ∑ p₂ : Fin (p + 1), if p₁ + p₂.1 ≤ p then f p₂.1 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p₁₂ h => (⟨p₁₂.1 - p₁, by omega⟩ : Fin (p + 1))) ?_ ?_ ?_ ?_
  · intro p₁₂ h
    have hle : p₁ ≤ p₁₂.1 := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro a ha b hb h
    have ha' : p₁ ≤ a.1 := (Finset.mem_filter.mp ha).2
    have hb' : p₁ ≤ b.1 := (Finset.mem_filter.mp hb).2
    have hv : a.1 - p₁ = b.1 - p₁ := by simpa [Fin.ext_iff] using h
    exact Fin.ext (by omega)
  · intro p₂ hp₂
    have hle : p₁ + p₂.1 ≤ p := (Finset.mem_filter.mp hp₂).2
    refine ⟨⟨p₁ + p₂.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)
  · intro _ _; rfl

private lemma opensInter_finCongr_assoc {X : Scheme.{u}} {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

private def castForm_assoc {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

private lemma castForm_assoc_coe {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ}
    (h : p₁ = p₂) (ω : deRhamModule K A p₁) : (castForm_assoc (K := K) h ω).1 = ω.1 := by
  subst h; rfl

private def cupPiece_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm_assoc (K := K) hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCup_apply_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sX U m n x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cupPiece_assoc sX U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1)
            (q₂ := q - (m - p₁.1)) (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma deRhamAlgMap_secRes_comp_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V W : X.Opens} (h1 : U ≤ V) (h2 : V ≤ W) (x : DeRhamAlg K (Sec sX W)) :
    deRhamAlgMap (secRes sX h1) (deRhamAlgMap (secRes sX h2) x) =
      deRhamAlgMap (secRes sX (h1.trans h2)) x := by
  have := congrArg (fun φ => deRhamAlgMap φ x) (secRes_comp sX h1 h2)
  simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
  exact this

private lemma deRhamAlgMap_secRes_cech_congr {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {m p q : ℕ} (V : Fin m → X.Opens) (c : cechObj sX V p q)
    {O : X.Opens} {α₁ α₂ : Fin (q + 1) → Fin m} (hα : α₁ = α₂)
    (h₁ : O ≤ opensInter V α₁) (h₂ : O ≤ opensInter V α₂) :
    deRhamAlgMap (secRes sX h₁) (c α₁).1 = deRhamAlgMap (secRes sX h₂) (c α₂).1 := by
  subst hα; rfl

private lemma cupPiece_assoc_coe {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) {p₁ q₁ p₂ q₂ p q : ℕ}
    (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sX U.open_ p₁ q₁) (y : cechObj sX U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    (cupPiece_assoc sX U hp hq x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        (deRhamAlgMap (secRes sX
            ((le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))).trans
              (opensInter_le_awFront U.open_ (α ∘ finCongr (by omega)))))
            (x ((α ∘ finCongr (by omega)) ∘ awFront q₁ q₂)).1 *
          deRhamAlgMap (secRes sX
            ((le_of_eq (opensInter_finCongr_assoc U.open_ α (by omega))).trans
              (opensInter_le_awBack U.open_ (α ∘ finCongr (by omega)))))
            (y ((α ∘ finCongr (by omega)) ∘ awBack q₁ q₂)).1) := by
  change (⋀[Sec sX (U.inter α)]^p (KaehlerDifferential K (Sec sX (U.inter α)))).subtype
    ((-1 : ℤ) ^ (q₁ * p₂) • castForm_assoc (K := K) hp _) = _
  rw [map_zsmul]
  change (-1 : ℤ) ^ (q₁ * p₂) • (castForm_assoc (K := K) hp _).1 = _
  rw [castForm_assoc_coe, deRhamMap_coe, deRhamWedge_coe, map_mul,
    deRhamMap_coe, deRhamMap_coe, deRhamAlgMap_secRes_comp_assoc, deRhamAlgMap_secRes_comp_assoc]

private lemma coe_sum_deRham {A : Type u} [CommRing A] [Algebra K A] {ι : Type*}
    (s : Finset ι) {p : ℕ} (f : ι → deRhamModule K A p) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (⋀[A]^p (KaehlerDifferential K A)).subtype f s

private lemma deRhamAlgMap_secRes_totObj_congr {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) {m : ℕ}
    (w : (cechDeRhamBicomplex sX U).totObj m)
    {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h1 : PLift (p₁ + q₁ = m)) (h2 : PLift (p₂ + q₂ = m))
    {V : X.Opens} {g₁ : Fin (q₁ + 1) → Fin U.m} {g₂ : Fin (q₂ + 1) → Fin U.m}
    (hg : ∀ (k₁ : Fin (q₁ + 1)) (k₂ : Fin (q₂ + 1)), k₁.1 = k₂.1 → g₁ k₁ = g₂ k₂)
    (hle₁ : V ≤ U.inter g₁) (hle₂ : V ≤ U.inter g₂) :
    deRhamAlgMap (secRes sX hle₁) (w p₁ q₁ h1 g₁).1 =
      deRhamAlgMap (secRes sX hle₂) (w p₂ q₂ h2 g₂).1 := by
  subst hp hq
  cases h1; cases h2
  exact deRhamAlgMap_secRes_cech_congr sX U.open_ _
    (funext fun k => hg k k rfl) hle₁ hle₂

/-- Common triple summand in `DeRhamAlg K (Sec sX (U.inter α))` for associativity of `cechCup`. -/
private def cechCupTriple {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m) (p₁ p₂ : ℕ) :
    DeRhamAlg K (Sec sX (U.inter α)) :=
  if hc : p₁ + p₂ ≤ p ∧ p₁ ≤ l ∧ p₂ ≤ m ∧ (l - p₁) + (m - p₂) ≤ q then
    let q₁ := l - p₁
    let q₂ := m - p₂
    let p₃ := p - (p₁ + p₂)
    let q₃ := q - (q₁ + q₂)
    let f₁ : Fin (q₁ + 1) → Fin U.m := fun k => α ⟨k.1, by omega⟩
    let f₂ : Fin (q₂ + 1) → Fin U.m := fun k => α ⟨q₁ + k.1, by omega⟩
    let f₃ : Fin (q₃ + 1) → Fin U.m := fun k => α ⟨q₁ + q₂ + k.1, by omega⟩
    have hf₁ : U.inter α ≤ U.inter f₁ := le_iInf fun k => opensInter_le U.open_ α ⟨k.1, by omega⟩
    have hf₂ : U.inter α ≤ U.inter f₂ :=
      le_iInf fun k => opensInter_le U.open_ α ⟨q₁ + k.1, by omega⟩
    have hf₃ : U.inter α ≤ U.inter f₃ :=
      le_iInf fun k => opensInter_le U.open_ α ⟨q₁ + q₂ + k.1, by omega⟩
    (-1 : ℤ) ^ (q₁ * p₂ + (q₁ + q₂) * p₃) •
      (deRhamAlgMap (secRes sX hf₁) (x p₁ q₁ ⟨by omega⟩ f₁).1 *
        deRhamAlgMap (secRes sX hf₂) (y p₂ q₂ ⟨by omega⟩ f₂).1 *
        deRhamAlgMap (secRes sX hf₃) (z p₃ q₃ ⟨by omega⟩ f₃).1)
  else 0

private lemma cechCup_assoc_lhs_inner {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁₂ p₁ : Fin (p + 1)) (hq₁₂ : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q)
    (hle : p₁.1 ≤ p₁₂.1) (hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ l + m - p₁₂.1)
    {hle1 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
        awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))}
    {hle2 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
        awBack (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))} :
    let γ := (α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
      awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1))
    (-1 : ℤ) ^ ((l + m - p₁₂.1) * (p - p₁₂.1)) •
      (deRhamAlgMap (secRes sX hle1)
          (cupPiece_assoc sX U (p₁ := p₁.1) (q₁ := l - p₁.1) (p₂ := p₁₂.1 - p₁.1)
            (q₂ := (l + m - p₁₂.1) - (l - p₁.1)) (p := p₁₂.1) (q := l + m - p₁₂.1)
            (by omega) (by omega)
            (x p₁.1 (l - p₁.1) ⟨by omega⟩)
            (y (p₁₂.1 - p₁.1) ((l + m - p₁₂.1) - (l - p₁.1)) ⟨by omega⟩) γ).1 *
        deRhamAlgMap (secRes sX hle2)
          (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩
            ((α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
              awBack (l + m - p₁₂.1) (q - (l + m - p₁₂.1)))).1) =
      cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) := by
  intro γ
  unfold cechCupTriple
  have hc : p₁.1 + (p₁₂.1 - p₁.1) ≤ p ∧ p₁.1 ≤ l ∧ p₁₂.1 - p₁.1 ≤ m ∧
      (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) ≤ q := by omega
  simp only [hc]
  have hpiece := cupPiece_assoc_coe sX U
    (p₁ := p₁.1) (q₁ := l - p₁.1) (p₂ := p₁₂.1 - p₁.1)
    (q₂ := (l + m - p₁₂.1) - (l - p₁.1)) (p := p₁₂.1) (q := l + m - p₁₂.1)
    (by omega) (by omega)
    (x p₁.1 (l - p₁.1) ⟨by omega⟩)
    (y (p₁₂.1 - p₁.1) ((l + m - p₁₂.1) - (l - p₁.1)) ⟨by omega⟩) γ
  refine (congrArg ((-1 : ℤ) ^ ((l + m - p₁₂.1) * (p - p₁₂.1)) • ·)
    (congrArg (· * _) (congrArg (deRhamAlgMap (secRes sX hle1)) hpiece))).trans ?_
  rw [map_zsmul, map_mul, deRhamAlgMap_secRes_comp_assoc,
    deRhamAlgMap_secRes_comp_assoc, smul_mul_assoc, ← mul_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  · rw [← pow_add]
    congr 1
    have h1 : l + m - p₁₂.1 = (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) := by omega
    have h2 : p - p₁₂.1 = p - (p₁.1 + (p₁₂.1 - p₁.1)) := by omega
    rw [h1, h2]; ring
  · refine deRhamAlgMap_secRes_totObj_congr sX U x rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change k₁.1 = k₂.1; exact hk))
  · refine deRhamAlgMap_secRes_totObj_congr sX U y rfl (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change (l - p₁.1) + k₁.1 = (l - p₁.1) + k₂.1; omega))
  · refine deRhamAlgMap_secRes_totObj_congr sX U z (by omega) (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by
      change (l + m - p₁₂.1) + k₁.1 = (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) + k₂.1
      omega))

private lemma cechCup_assoc_lhs {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = l + (m + n))) (α : Fin (q + 1) → Fin U.m) :
    (cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) p q h α).1 =
      ∑ p₁ : Fin (p + 1), ∑ p₂ : Fin (p + 1), cechCupTriple sX U l m n x y z p q h.down α p₁.1 p₂.1 := by
  have hd : p + q = l + (m + n) := h.down
  change (cechCup sX U (l + m) n (cechCup sX U l m x y) z p q ⟨by omega⟩ α).1 = _
  rw [cechCup_apply_assoc, coe_sum_deRham]
  have hstep1 : (∑ p₁₂ : Fin (p + 1),
      (if hq₁₂ : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q then
          cupPiece_assoc sX U (p₁ := p₁₂.1) (q₁ := l + m - p₁₂.1) (p₂ := p - p₁₂.1)
            (q₂ := q - (l + m - p₁₂.1)) (p := p) (q := q) (by omega) (by omega)
            (cechCup sX U l m x y p₁₂.1 (l + m - p₁₂.1) ⟨by omega⟩)
            (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩) α
        else 0).1) =
      ∑ p₁₂ : Fin (p + 1), ∑ p₁ : Fin (p + 1),
        if p₁.1 ≤ p₁₂.1 then cechCupTriple sX U l m n x y z p q hd α p₁.1 (p₁₂.1 - p₁.1) else 0 := by
    refine Finset.sum_congr rfl fun p₁₂ _ => ?_
    split_ifs with hq₁₂
    · refine (cupPiece_assoc_coe sX U _ _ _ _ α).trans ?_
      let γ := (α ∘ finCongr (by omega : (l + m - p₁₂.1) + (q - (l + m - p₁₂.1)) + 1 = q + 1)) ∘
        awFront (l + m - p₁₂.1) (q - (l + m - p₁₂.1))
      rw [cechCup_apply_assoc sX U l m x y p₁₂.1 (l + m - p₁₂.1) ⟨by omega⟩ γ,
        coe_sum_deRham, map_sum, Finset.sum_mul, Finset.smul_sum]
      rw [sum_fin_extend (show p₁₂.1 ≤ p by omega) (fun k hk =>
        (-1 : ℤ) ^ ((l + m - p₁₂.1) * (p - p₁₂.1)) •
          (deRhamAlgMap (secRes sX _)
            (if hq₁ : k ≤ l ∧ l - k ≤ l + m - p₁₂.1 then
              cupPiece_assoc sX U (p₁ := k) (q₁ := l - k) (p₂ := p₁₂.1 - k)
                (q₂ := (l + m - p₁₂.1) - (l - k)) (p := p₁₂.1) (q := l + m - p₁₂.1)
                (by omega) (by omega)
                (x k (l - k) ⟨by omega⟩) (y (p₁₂.1 - k) ((l + m - p₁₂.1) - (l - k)) ⟨by omega⟩) γ
            else 0).1 *
          deRhamAlgMap (secRes sX _)
            (z (p - p₁₂.1) (q - (l + m - p₁₂.1)) ⟨by omega⟩ _).1))]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases hle : p₁.1 ≤ p₁₂.1
      · simp only [hle, ↓reduceDIte, ↓reduceIte]
        by_cases hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ l + m - p₁₂.1
        · simp only [hq₁]
          exact cechCup_assoc_lhs_inner sX U l m n x y z p q hd α p₁₂ p₁ hq₁₂ hle hq₁
        · have hnc : ¬ (p₁.1 + (p₁₂.1 - p₁.1) ≤ p ∧ p₁.1 ≤ l ∧ p₁₂.1 - p₁.1 ≤ m ∧
              (l - p₁.1) + (m - (p₁₂.1 - p₁.1)) ≤ q) := by omega
          unfold cechCupTriple
          rw [dite_eq_right_iff.mpr fun h => absurd h hq₁,
            dite_eq_right_iff.mpr fun h => absurd h hnc,
            ZeroMemClass.coe_zero, map_zero, zero_mul, smul_zero]
      · simp only [hle, ↓reduceDIte, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun p₁ _ => ?_
      split_ifs with hle
      · unfold cechCupTriple
        exact dite_eq_right_iff.mpr fun hc => absurd (by omega : p₁₂.1 ≤ l + m ∧ l + m - p₁₂.1 ≤ q) hq₁₂
      · rfl
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [sum_fin_shift (show p₁.1 ≤ p by omega) (fun p₂ => cechCupTriple sX U l m n x y z p q hd α p₁.1 p₂)]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs with hle
  · rfl
  · unfold cechCupTriple
    exact (dite_eq_right_iff.mpr fun hc => absurd hc.1 hle).symm

private lemma cechCup_assoc_rhs_inner {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (hd : p + q = l + (m + n)) (α : Fin (q + 1) → Fin U.m)
    (p₁ p₂ : Fin (p + 1)) (hq₁ : p₁.1 ≤ l ∧ l - p₁.1 ≤ q)
    (hle : p₂.1 ≤ p - p₁.1) (hq₂ : p₂.1 ≤ m ∧ m - p₂.1 ≤ q - (l - p₁.1))
    {hle1 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
        awFront (l - p₁.1) (q - (l - p₁.1)))}
    {hle2 : U.inter α ≤ U.inter
      ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
        awBack (l - p₁.1) (q - (l - p₁.1)))} :
    let γ := (α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
      awBack (l - p₁.1) (q - (l - p₁.1))
    (-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) •
      (deRhamAlgMap (secRes sX hle1)
          (x p₁.1 (l - p₁.1) ⟨by omega⟩
            ((α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
              awFront (l - p₁.1) (q - (l - p₁.1)))).1 *
        deRhamAlgMap (secRes sX hle2)
          (cupPiece_assoc sX U (p₁ := p₂.1) (q₁ := m - p₂.1) (p₂ := (p - p₁.1) - p₂.1)
            (q₂ := (q - (l - p₁.1)) - (m - p₂.1)) (p := p - p₁.1) (q := q - (l - p₁.1))
            (by omega) (by omega)
            (y p₂.1 (m - p₂.1) ⟨by omega⟩)
            (z ((p - p₁.1) - p₂.1) ((q - (l - p₁.1)) - (m - p₂.1)) ⟨by omega⟩) γ).1) =
      cechCupTriple sX U l m n x y z p q hd α p₁.1 p₂.1 := by
  intro γ
  unfold cechCupTriple
  have hc : p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q := by omega
  simp only [hc]
  have hpiece := cupPiece_assoc_coe sX U
    (p₁ := p₂.1) (q₁ := m - p₂.1) (p₂ := (p - p₁.1) - p₂.1)
    (q₂ := (q - (l - p₁.1)) - (m - p₂.1)) (p := p - p₁.1) (q := q - (l - p₁.1))
    (by omega) (by omega)
    (y p₂.1 (m - p₂.1) ⟨by omega⟩)
    (z ((p - p₁.1) - p₂.1) ((q - (l - p₁.1)) - (m - p₂.1)) ⟨by omega⟩) γ
  refine (congrArg ((-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) • ·)
    (congrArg (_ * ·) (congrArg (deRhamAlgMap (secRes sX hle2)) hpiece))).trans ?_
  rw [map_zsmul, map_mul, deRhamAlgMap_secRes_comp_assoc,
    deRhamAlgMap_secRes_comp_assoc, mul_smul_comm, ← mul_smul, ← mul_assoc]
  refine congrArg₂ (· • ·) ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
  · rw [← pow_add]
    congr 1
    have hsub : p - p₁.1 = p₂.1 + (p - (p₁.1 + p₂.1)) := by omega
    have hsub2 : p - p₁.1 - p₂.1 = p - (p₁.1 + p₂.1) := by omega
    rw [hsub2, hsub]; ring
  · refine deRhamAlgMap_secRes_totObj_congr sX U x rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change k₁.1 = k₂.1; exact hk))
  · refine deRhamAlgMap_secRes_totObj_congr sX U y rfl rfl _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by change (l - p₁.1) + k₁.1 = (l - p₁.1) + k₂.1; omega))
  · refine deRhamAlgMap_secRes_totObj_congr sX U z (by omega) (by omega) _ _ ?_ _ _
    intro k₁ k₂ hk
    exact congrArg α (Fin.ext (by
      change (l - p₁.1) + ((m - p₂.1) + k₁.1) = (l - p₁.1) + (m - p₂.1) + k₂.1
      omega))

private lemma cechCup_assoc_rhs {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n)
    (p q : ℕ) (h : PLift (p + q = l + (m + n))) (α : Fin (q + 1) → Fin U.m) :
    (cechCup sX U l (m + n) x (cechCup sX U m n y z) p q h α).1 =
      ∑ p₁ : Fin (p + 1), ∑ p₂ : Fin (p + 1), cechCupTriple sX U l m n x y z p q h.down α p₁.1 p₂.1 := by
  have hd : p + q = l + (m + n) := h.down
  rw [cechCup_apply_assoc, coe_sum_deRham]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  split_ifs with hq₁
  · refine (cupPiece_assoc_coe sX U _ _ _ _ α).trans ?_
    let γ := (α ∘ finCongr (by omega : (l - p₁.1) + (q - (l - p₁.1)) + 1 = q + 1)) ∘
      awBack (l - p₁.1) (q - (l - p₁.1))
    rw [cechCup_apply_assoc sX U m n y z (p - p₁.1) (q - (l - p₁.1)) ⟨by omega⟩ γ,
      coe_sum_deRham, map_sum, Finset.mul_sum, Finset.smul_sum]
    rw [sum_fin_extend (Nat.sub_le p p₁.1) (fun k hk =>
      (-1 : ℤ) ^ ((l - p₁.1) * (p - p₁.1)) •
        (deRhamAlgMap (secRes sX _) (x p₁.1 (l - p₁.1) ⟨by omega⟩ _).1 *
          deRhamAlgMap (secRes sX _)
            (if hq₂ : k ≤ m ∧ m - k ≤ q - (l - p₁.1) then
              cupPiece_assoc sX U (p₁ := k) (q₁ := m - k) (p₂ := (p - p₁.1) - k)
                (q₂ := (q - (l - p₁.1)) - (m - k)) (p := p - p₁.1) (q := q - (l - p₁.1))
                (by omega) (by omega)
                (y k (m - k) ⟨by omega⟩)
                (z ((p - p₁.1) - k) ((q - (l - p₁.1)) - (m - k)) ⟨by omega⟩) γ
            else 0).1))]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    by_cases hle : p₂.1 ≤ p - p₁.1
    · simp only [hle, ↓reduceDIte]
      by_cases hq₂ : p₂.1 ≤ m ∧ m - p₂.1 ≤ q - (l - p₁.1)
      · simp only [hq₂]
        exact cechCup_assoc_rhs_inner sX U l m n x y z p q hd α p₁ p₂ hq₁ hle hq₂
      · have hnc : ¬ (p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q) := by
          omega
        unfold cechCupTriple
        rw [dite_eq_right_iff.mpr fun h => absurd h hq₂,
          dite_eq_right_iff.mpr fun h => absurd h hnc,
          ZeroMemClass.coe_zero, map_zero, mul_zero, smul_zero]
    · have hnc : ¬ (p₁.1 + p₂.1 ≤ p ∧ p₁.1 ≤ l ∧ p₂.1 ≤ m ∧ (l - p₁.1) + (m - p₂.1) ≤ q) := by
        omega
      unfold cechCupTriple
      rw [dite_eq_right_iff.mpr fun h => absurd h hle,
        dite_eq_right_iff.mpr fun h => absurd h hnc]
  · symm
    refine Finset.sum_eq_zero fun p₂ _ => ?_
    unfold cechCupTriple
    exact dite_eq_right_iff.mpr fun hc => absurd (by omega : p₁.1 ≤ l ∧ l - p₁.1 ≤ q) hq₁

/-- **Strict Cochain-Level Associativity of `cechCup`:**
`(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)` on total Čech–de Rham cochains (up to `Nat.add_assoc`). -/
theorem cechCup_assoc {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n) :
    cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) =
      cechCup sX U l (m + n) x (cechCup sX U m n y z) := by
  funext p q h α
  apply Subtype.ext
  exact (cechCup_assoc_lhs sX U l m n x y z p q h α).trans
    (cechCup_assoc_rhs sX U l m n x y z p q h α).symm

/-- Degree cast on canonical de Rham cohomology `H_dR sX hX m ≃ₗ[K] H_dR sX hX n`. -/
def H_dR_cast {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {m n : ℤ} (h : m = n) :
    H_dR sX hX m ≃ₗ[K] H_dR sX hX n :=
  KComplex.H_equiv (cechDeRhamComplex sX (Classical.choice hX)) h

lemma H_dR_cast_refl {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (m : ℤ) :
    H_dR_cast sX hX (rfl : m = m) = LinearEquiv.refl K (H_dR sX hX m) :=
  rfl

lemma H_dR_cast_trans {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {l m n : ℤ} (h1 : l = m) (h2 : m = n) (x : H_dR sX hX l) :
    H_dR_cast sX hX h2 (H_dR_cast sX hX h1 x) = H_dR_cast sX hX (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma H_dR_cast_symm {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) {m n : ℤ} (h : m = n) :
    (H_dR_cast sX hX h).symm = H_dR_cast sX hX h.symm := by
  subst h; rfl

lemma H_dR_cast_pullback {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    {m n : ℤ} (h : m = n) (x : H_dR sY hY m) :
    H_dR_pullback hf hX hY n (H_dR_cast sY hY h x) =
      H_dR_cast sX hX h (H_dR_pullback hf hX hY m x) := by
  subst h; rfl

/-- **Associativity of the Canonical Cup Product `H_dR_cup`:**
`(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)` in `H_dR sX hX`. -/
theorem H_dR_cup_assoc {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (l m n : ℕ)
    (a : H_dR sX hX (Int.ofNat l)) (b : H_dR sX hX (Int.ofNat m)) (c : H_dR sX hX (Int.ofNat n)) :
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_assoc l m n))
        (H_dR_cup sX hX (l + m) n (H_dR_cup sX hX l m a b) c) =
      H_dR_cup sX hX l (m + n) a (H_dR_cup sX hX m n b c) := by
  let U := Classical.choice hX
  induction a using Submodule.Quotient.induction_on with | H a =>
  induction b using Submodule.Quotient.induction_on with | H b =>
  induction c using Submodule.Quotient.induction_on with | H c =>
  have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (x : (cechDeRhamBicomplex sX U).totObj d₁)
      (hx : (cechDeRhamComplex sX U).d (Int.ofNat d₁) x = 0),
      KComplex.H_equiv (cechDeRhamComplex sX U) (congrArg Int.ofNat hd)
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat d₁) x hx) =
        KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat d₂)
          (cechTotCast (cechDeRhamBicomplex sX U) hd x)
          (by
            change (cechDeRhamBicomplex sX U).totD d₂ _ = 0
            rw [totD_cechTotCast]
            have hx' : (cechDeRhamBicomplex sX U).totD d₁ x = 0 := hx
            rw [hx', map_zero]) := by
    intro d₁ d₂ hd x hx; subst hd; rfl
  refine (hcast ((l + m) + n) (l + (m + n)) (Nat.add_assoc l m n) _ _).trans ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCup_assoc sX U l m n a.1 b.1 c.1

end CupAssoc

/-! ## Part 2: `HdRTensor.proj`, `HdRTensor.single`, and Single-Summand Künneth Formula -/

section SingleSummand

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Projection of `HdRTensor sX hX sY hY n` onto its `(p, q)` bidegree summand (`p + q = n`). -/
def HdRTensor.proj (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    {n : ℕ} (p q : ℕ) (h : p + q = n) :
    HdRTensor sX hX sY hY n →ₗ[K] H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q) where
  toFun z := z p q ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of a single `(p, q)` bidegree summand into `HdRTensor sX hX sY hY (p + q)`. -/
def HdRTensor.single (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    (p q : ℕ) :
    H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q) →ₗ[K]
      HdRTensor sX hX sY hY (p + q) where
  toFun v p' q' _ :=
    if hp : p' = p then
      if hq : q' = q then hp ▸ hq ▸ v else 0
    else 0
  map_add' v₁ v₂ := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp; by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]
  map_smul' r v := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp; by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]

@[simp]
lemma HdRTensor.proj_single_self (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) (p q : ℕ)
    (v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q)) :
    HdRTensor.proj sX hX sY hY p q rfl (HdRTensor.single sX hX sY hY p q v) = v := by
  simp [HdRTensor.proj, HdRTensor.single]

lemma HdRTensor.proj_single_ne (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) {p q p' q' : ℕ} (h : p' + q' = p + q) (hne : p' ≠ p)
    (v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q)) :
    HdRTensor.proj sX hX sY hY p' q' h (HdRTensor.single sX hX sY hY p q v) = 0 := by
  simp [HdRTensor.proj, HdRTensor.single, hne]

/-- Cast `HdRTensor sX hX sY hY m` to `HdRTensor sX hX sY hY n` along `m = n`. -/
def HdRTensor.cast (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y))
    {m n : ℕ} (h : m = n) :
    HdRTensor sX hX sY hY m ≃ₗ[K] HdRTensor sX hX sY hY n where
  toFun z p q hpq := z p q ⟨hpq.down.trans h.symm⟩
  invFun z p q hpq := z p q ⟨hpq.down.trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma HdRTensor.eq_sum_single (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (hY : Nonempty (FinAffineCover Y)) (n : ℕ) (z : HdRTensor sX hX sY hY n) :
    z = ∑ a : Fin (n + 1),
      HdRTensor.cast sX hX sY hY (show a.1 + (n - a.1) = n by omega)
        (HdRTensor.single sX hX sY hY a.1 (n - a.1) (z a.1 (n - a.1) ⟨by omega⟩)) := by
  funext p q h
  have hp : p ≤ n := by have := h.down; omega
  have hq : q = n - p := by have := h.down; omega
  subst hq
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (n + 1)) (Finset.mem_univ _)]
  · change z p (n - p) h =
      HdRTensor.single sX hX sY hY p (n - p) (z p (n - p) ⟨by omega⟩) p (n - p) ⟨rfl⟩
    simp [HdRTensor.single]
  · intro a _ hne
    have hne' : p ≠ a.1 := fun he => hne (Fin.ext he.symm)
    change HdRTensor.single sX hX sY hY a.1 (n - a.1) (z a.1 (n - a.1) ⟨by omega⟩) p (n - p)
        ⟨by omega⟩ = 0
    simp [HdRTensor.single, hne']

private lemma kunnethAlgMap_single {A B : KComplex.{u, u} K}
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (p q : ℕ)
    (v : A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q)) :
    kunnethAlgMap A B hA hB (p + q)
        (fun p' q' _ => if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ v else 0 else 0) =
      tensorCohomPair A B hA hB p q v := by
  change ∑ a : Fin (p + q + 1), _ = _
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : r = q) (hsum : Int.ofNat (p + r) = Int.ofNat (p + q)),
        (tensorComplex A B).H_equiv hsum
          (tensorCohomPair A B hA hB p r
            (if hp : p = p then if hq : r = q then hp ▸ hq ▸ v else 0 else 0)) =
          tensorCohomPair A B hA hB p q v := by
      intro r hr hsum; subst hr
      simp only [↓reduceDIte]
      rfl
    exact haux (p + q - p) (Nat.add_sub_cancel_left p q) _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    simp only [hne', ↓reduceDIte, map_zero]

private lemma tensorChainMap_mapH_tensorCohomPair_tmul
    {A₁ B₁ A₂ B₂ : KComplex.{u, u} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂)
    (p q : ℕ) (u : A₁.H (Int.ofNat p)) (v : B₁.H (Int.ofNat q)) :
    (tensorChainMap φ ψ).mapH (Int.ofNat (p + q))
        (tensorCohomPair A₁ B₁ hA₁ hB₁ p q (u ⊗ₜ[K] v)) =
      tensorCohomPair A₂ B₂ hA₂ hB₂ p q
        (φ.mapH (Int.ofNat p) u ⊗ₜ[K] ψ.mapH (Int.ofNat q) v) := by
  induction u using Submodule.Quotient.induction_on with | H a =>
  induction v using Submodule.Quotient.induction_on with | H b =>
  have ha : A₁.d (Int.ofNat p) a.1 = 0 := a.2
  have hb : B₁.d (Int.ofNat q) b.1 = 0 := b.2
  have hu : Submodule.Quotient.mk a = A₁.mkH (Int.ofNat p) a.1 ha := rfl
  have hv : Submodule.Quotient.mk b = B₁.mkH (Int.ofNat q) b.1 hb := rfl
  rw [hu, hv, tensorCohomPair_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH, tensorCohomPair_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  funext p' q' h
  change TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q'))
      (tensorSingle p q (a.1 ⊗ₜ[K] b.1) p' q' h) =
    tensorSingle p q (φ.f (Int.ofNat p) a.1 ⊗ₜ[K] ψ.f (Int.ofNat q) b.1) p' q' h
  dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hp hq
  · subst hp; subst hq; simp
  · simp
  · simp

private lemma cechCupChainMapFun_tensorSingle
    {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)
    (p q : ℕ)
    (x : (cechDeRhamBicomplex sZ W).totObj p)
    (y : (cechDeRhamBicomplex sZ W).totObj q) :
    cechCupChainMapFun sZ W (p + q)
        (tensorSingle (A := cechDeRhamComplex sZ W) (B := cechDeRhamComplex sZ W)
          p q (x ⊗ₜ[K] y)) =
      cechCup sZ W p q x y := by
  change ∑ a : Fin (p + q + 1), _ = _
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : r = q) (hsum : p + r = p + q),
        cechTotCast (cechDeRhamBicomplex sZ W) hsum
          (cechCupPair sZ W p r
            (if hp : p = p then if hq : r = q then hp ▸ hq ▸ (x ⊗ₜ[K] y) else 0 else 0)) =
          cechCup sZ W p q x y := by
      intro r hr hsum; subst hr
      simp only [↓reduceDIte]
      rfl
    exact haux (p + q - p) (Nat.add_sub_cancel_left p q) _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    change cechTotCast (cechDeRhamBicomplex sZ W) _
      (cechCupPair sZ W a.1 (p + q - a.1) (if hp : a.1 = p then _ else 0)) = 0
    simp only [hne', ↓reduceDIte, map_zero]

private lemma cechCupChainMap_mapH_tensorCohomPair_tmul
    {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)
    (p q : ℕ)
    (u : (cechDeRhamComplex sZ W).H (Int.ofNat p))
    (v : (cechDeRhamComplex sZ W).H (Int.ofNat q)) :
    (cechCupChainMap sZ W).mapH (Int.ofNat (p + q))
        (tensorCohomPair (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)
          (cechDeRhamComplex_isNatSupported sZ W) (cechDeRhamComplex_isNatSupported sZ W)
          p q (u ⊗ₜ[K] v)) =
      cechCupH sZ W p q u v := by
  induction u using Submodule.Quotient.induction_on with | H a =>
  induction v using Submodule.Quotient.induction_on with | H b =>
  have ha : (cechDeRhamComplex sZ W).d (Int.ofNat p) a.1 = 0 := a.2
  have hb : (cechDeRhamComplex sZ W).d (Int.ofNat q) b.1 = 0 := b.2
  have hu : Submodule.Quotient.mk a =
      (cechDeRhamComplex sZ W).mkH (Int.ofNat p) a.1 ha := rfl
  have hv : Submodule.Quotient.mk b =
      (cechDeRhamComplex sZ W).mkH (Int.ofNat q) b.1 hb := rfl
  rw [hu, hv, tensorCohomPair_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCupChainMapFun_tensorSingle sZ W p q a.1 b.1

private lemma kunnethCoverMap_single_tmul [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (U : FinAffineCover X) (V : FinAffineCover Y) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)) :
    kunnethCoverMap D hX hY hP U V (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) := by
  let W := D.cover U V
  let u' : (cechDeRhamComplex sX U).H (Int.ofNat p) := (H_dR_equiv sX hX U (Int.ofNat p)).symm u
  let v' : (cechDeRhamComplex sY V).H (Int.ofNat q) := (H_dR_equiv sY hY V (Int.ofNat q)).symm v
  have htot :
      totTensorMap (fun p' => (H_dR_equiv sX hX U (Int.ofNat p')).symm.toLinearMap)
        (fun q' => (H_dR_equiv sY hY V (Int.ofNat q')).symm.toLinearMap) (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      fun p' q' _ =>
        if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ (u' ⊗ₜ[K] v') else 0 else 0 := by
    funext p' q' h
    change TensorProduct.map (H_dR_equiv sX hX U (Int.ofNat p')).symm.toLinearMap
      (H_dR_equiv sY hY V (Int.ofNat q')).symm.toLinearMap
      (if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ (u ⊗ₜ[K] v) else 0 else 0) = _
    split_ifs with hp hq
    · subst hp; subst hq
      exact TensorProduct.map_tmul _ _ u v
    · exact map_zero _
    · exact map_zero _
  have hpr1 : (H_dR_equiv sP hP W (Int.ofNat p)).symm
      (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u) = (D.pr₁ U V).mapH (Int.ofNat p) u' := by
    rw [H_dR_pullback_eq_pullbackChainMap D.h₁ hP hX W U KProdData.coverFst (D.cover_le_fst U V)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  have hpr2 : (H_dR_equiv sP hP W (Int.ofNat q)).symm
      (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) = (D.pr₂ U V).mapH (Int.ofNat q) v' := by
    rw [H_dR_pullback_eq_pullbackChainMap D.h₂ hP hY W V KProdData.coverSnd (D.cover_le_snd U V)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  unfold kunnethCoverMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [htot, kunnethAlgMap_single, H_dR_cup_eq_cechCupH sP hP W p q, hpr1, hpr2]
  congr 1
  have hk : kunnethChainMap D U V =
      (cechCupChainMap sP W).comp (tensorChainMap (D.pr₁ U V) (D.pr₂ U V)) := rfl
  rw [hk, KChainMap.mapH_comp, LinearMap.comp_apply,
    tensorChainMap_mapH_tensorCohomPair_tmul _ _
      (cechDeRhamComplex_isNatSupported sP W) (cechDeRhamComplex_isNatSupported sP W),
    cechCupChainMap_mapH_tensorCohomPair_tmul]

/-- **Single-summand Künneth formula:**
`H_dR_kunnethMap D (single p q (u ⊗ₜ v)) = π₁^* u ⌣ π₂^* v`! -/
theorem H_dR_kunnethMap_single_tmul [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)) :
    H_dR_kunnethMap D hX hY hP (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) := by
  rw [H_dR_kunnethMap_eq_choice]
  exact kunnethCoverMap_single_tmul D hX hY hP (Classical.choice hX) (Classical.choice hY) p q u v

lemma H_dR_kunnethMap_cast [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) {m n : ℕ} (h : m = n)
    (z : HdRTensor sX hX sY hY m) :
    H_dR_kunnethMap D hX hY hP n (HdRTensor.cast sX hX sY hY h z) =
      H_dR_cast sP hP (congrArg Int.ofNat h) (H_dR_kunnethMap D hX hY hP m z) := by
  subst h; rfl

end SingleSummand

/-! ## Part 3: Künneth Slant Product / Fiber Pushforward & Projection Formula -/

section Pushforward

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

/-- **Künneth Slant Product / Fiber Pushforward:**
given a trace functional `tr : H^d_dR(Y) →ₗ[K] K`, projects `H^{p+d}_dR(P)` via Künneth onto
`H^p_dR(X) ⊗_K H^d_dR(Y)` and evaluates `id ⊗ tr` to land in `H^p_dR(X)`. -/
def kunnethPushforward (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K) :
    H_dR sP hP (Int.ofNat (p + d)) →ₗ[K] H_dR sX hX (Int.ofNat p) :=
  (TensorProduct.rid K (H_dR sX hX (Int.ofNat p))).toLinearMap ∘ₗ
    tr.lTensor (H_dR sX hX (Int.ofNat p)) ∘ₗ
    HdRTensor.proj sX hX sY hY p d rfl ∘ₗ
    (H_dR_kunnethEquiv D hX hY hP (p + d)).symm.toLinearMap

lemma kunnethPushforward_kunnethMap (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K) (t : HdRTensor sX hX sY hY (p + d)) :
    kunnethPushforward D hX hY hP p d tr (H_dR_kunnethMap D hX hY hP (p + d) t) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        (tr.lTensor (H_dR sX hX (Int.ofNat p)) (t p d ⟨rfl⟩)) := by
  unfold kunnethPushforward
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hinv : (H_dR_kunnethEquiv D hX hY hP (p + d)).symm
      (H_dR_kunnethMap D hX hY hP (p + d) t) = t :=
    (H_dR_kunnethEquiv D hX hY hP (p + d)).symm_apply_apply t
  rw [hinv]
  rfl

lemma kunnethPushforward_single_tmul (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat d)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_kunnethMap D hX hY hP (p + d) (HdRTensor.single sX hX sY hY p d (u ⊗ₜ[K] v))) =
      tr v • u := by
  rw [kunnethPushforward_kunnethMap]
  change (TensorProduct.rid K _) (tr.lTensor _ (HdRTensor.proj sX hX sY hY p d rfl
    (HdRTensor.single sX hX sY hY p d (u ⊗ₜ[K] v)))) = _
  rw [HdRTensor.proj_single_self, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

private lemma H_dR_pullback_eq_id_of_eq_id {Z : Scheme.{u}} [Z.IsSeparated]
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : Z ⟶ Z} (hf : f = 𝟙 Z) (hfs : f ≫ sZ = sZ)
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback hfs hZ hZ n = LinearMap.id := by
  subst hf
  exact H_dR_pullback_id sZ hZ n

/-- **Naturality of `kunnethPushforward` in `X`:**
for `F : KProdHom D' D` with `F.fY = 𝟙 Y` (a base change `f × id_Y`), `kunnethPushforward`
commutes with `H_dR_pullback`! -/
theorem kunnethPushforward_natural_left {X' P' : Scheme.{u}}
    [X'.IsSeparated] [P'.IsSeparated]
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFY : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    H_dR_pullback F.hX hX' hX (Int.ofNat p) (kunnethPushforward D hX hY hP p d tr z) =
      kunnethPushforward D' hX' hY hP' p d tr
        (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + d)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + d) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + d)).apply_symm_apply z).symm
  rw [hz, H_dR_kunnethMap_natural_apply F hX' hY hP' hX hY hP (p + d) t,
    kunnethPushforward_kunnethMap, kunnethPushforward_kunnethMap]
  have hYid : H_dR_pullback F.hY hY hY (Int.ofNat d) = LinearMap.id :=
    H_dR_pullback_eq_id_of_eq_id hFY F.hY hY (Int.ofNat d)
  rw [hYid]
  obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat d),
      v = t p d ⟨rfl⟩ := ⟨_, rfl⟩
  rw [← hv]; clear hv
  induction v using TensorProduct.inductionOn with
  | tmul u y =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_smul]
  | add v₁ v₂ h1 h2 =>
    simp only [map_add, h1, h2]

/-- Cup of a single Künneth summand `K(single p' q' t)` with `π₂^* w` stays in a single
summand `K(single p' (q' + q₂) ((id ⊗ (· ⌣ w)) t))`. -/
lemma H_dR_cup_kunneth_single_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p' q' q₂ : ℕ)
    (t : H_dR sX hX (Int.ofNat p') ⊗[K] H_dR sY hY (Int.ofNat q'))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p' q' q₂))
        (H_dR_cup sP hP (p' + q') q₂
          (H_dR_kunnethMap D hX hY hP (p' + q') (HdRTensor.single sX hX sY hY p' q' t))
          (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
      H_dR_kunnethMap D hX hY hP (p' + (q' + q₂))
        (HdRTensor.single sX hX sY hY p' (q' + q₂)
          (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY q' q₂) w) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
      H_dR_kunnethMap_single_tmul, H_dR_kunnethMap_single_tmul, H_dR_cup_assoc,
      H_dR_pullback_cup sP D.h₂ hP hY q' q₂ v w]
  | add t₁ t₂ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, h1, h2]

/-- **Projection Formula for `kunnethPushforward` (single summand):**
`π_{1,*}(K(u ⊗ₜ v) ⌣ π₂^* w) = tr(v ⌣ w) • u`! -/
theorem kunnethPushforward_cup_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q₁))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (u ⊗ₜ[K] v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      tr (H_dR_cast sY hY (congrArg Int.ofNat hq)
        (H_dR_cup sY hY q₁ q₂ v w)) • u := by
  subst hq
  rw [H_dR_cup_kunneth_single_pullback, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.flip_apply, kunnethPushforward_single_tmul, H_dR_cast_refl, LinearEquiv.refl_apply]

/-- General formula for `kunnethPushforward` of `z ⌣ π₂^* w`: depends ONLY on the `(p, q₁)`
Künneth summand of `z`! -/
theorem kunnethPushforward_cup_pullback_eq (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        ((tr ∘ₗ (H_dR_cast sY hY (congrArg Int.ofNat hq)).toLinearMap ∘ₗ
            LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
          (HdRTensor.proj sX hX sY hY p q₁ rfl
            ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z))) := by
  subst hq
  let t := (H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + q₁) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).apply_symm_apply z).symm
  conv_lhs => rw [hz, HdRTensor.eq_sum_single sX hX sY hY (p + q₁) t]
  rw [map_sum, map_sum, LinearMap.sum_apply, map_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q₁ + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : q₁ = r) (hsum : p + r = p + q₁),
        kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
            (H_dR_cup sP hP (p + q₁) q₂
              (H_dR_kunnethMap D hX hY hP (p + q₁)
                (HdRTensor.cast sX hX sY hY hsum
                  (HdRTensor.single sX hX sY hY p r (t p r ⟨hsum⟩))))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
        (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
          ((tr ∘ₗ (H_dR_cast sY hY rfl).toLinearMap ∘ₗ
              LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
            (t p q₁ ⟨rfl⟩)) := by
      intro r hr hsum; rcases hr with rfl
      change kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP _ (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (t p q₁ ⟨rfl⟩)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) = _
      rw [H_dR_cup_kunneth_single_pullback, kunnethPushforward_kunnethMap]
      change (TensorProduct.rid K _) (tr.lTensor _
        (HdRTensor.proj sX hX sY hY p (q₁ + q₂) rfl
          (HdRTensor.single sX hX sY hY p (q₁ + q₂) _))) = _
      rw [HdRTensor.proj_single_self]
      congr 1
      obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q₁),
          v = t p q₁ ⟨rfl⟩ := ⟨_, rfl⟩
      rw [← hv]; clear hv
      induction v using TensorProduct.inductionOn with
      | tmul u y =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, H_dR_cast_refl, LinearEquiv.refl_apply]
      | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
    exact haux (p + q₁ - p) (Nat.add_sub_cancel_left p q₁).symm _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    have hzero : ∀ (r : ℕ) (hsum : a.1 + r = p + q₁)
        (v : H_dR sX hX (Int.ofNat a.1) ⊗[K] H_dR sY hY (Int.ofNat r)),
        kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
            (H_dR_cup sP hP (p + q₁) q₂
              (H_dR_kunnethMap D hX hY hP (p + q₁)
                (HdRTensor.cast sX hX sY hY hsum (HdRTensor.single sX hX sY hY a.1 r v)))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) = 0 := by
      intro r hsum v
      have hcup_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (c₁ : H_dR sP hP (Int.ofNat m₁)) (c₂ : H_dR sP hP (Int.ofNat q₂)),
          H_dR_cast sP hP (congrArg Int.ofNat (by omega : m₂ + q₂ = m₁ + q₂))
              (H_dR_cup sP hP m₂ q₂ (H_dR_cast sP hP (congrArg Int.ofNat hm) c₁) c₂) =
            H_dR_cup sP hP m₁ q₂ c₁ c₂ := by
        intro m₁ m₂ hm c₁ c₂; subst hm; rfl
      rw [H_dR_kunnethMap_cast]
      have h1 : H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_cast sP hP (congrArg Int.ofNat hsum)
              (H_dR_kunnethMap D hX hY hP (a.1 + r) (HdRTensor.single sX hX sY hY a.1 r v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
        H_dR_cast sP hP (congrArg Int.ofNat (by omega : a.1 + (r + q₂) = p + (q₁ + q₂)))
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc a.1 r q₂))
            (H_dR_cup sP hP (a.1 + r) q₂
              (H_dR_kunnethMap D hX hY hP (a.1 + r) (HdRTensor.single sX hX sY hY a.1 r v))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) := by
        rw [H_dR_cast_trans, ← hcup_cast (a.1 + r) (p + q₁) hsum, H_dR_cast_trans]
      rw [h1, H_dR_cup_kunneth_single_pullback,
        ← H_dR_kunnethMap_cast D hX hY hP (show a.1 + (r + q₂) = p + (q₁ + q₂) by omega),
        kunnethPushforward_kunnethMap]
      have hproj0 : HdRTensor.cast sX hX sY hY (show a.1 + (r + q₂) = p + (q₁ + q₂) by omega)
          (HdRTensor.single sX hX sY hY a.1 (r + q₂)
            (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY r q₂) w) v))
          p (q₁ + q₂) ⟨rfl⟩ = 0 :=
        HdRTensor.proj_single_ne sX hX sY hY (show p + (q₁ + q₂) = a.1 + (r + q₂) by omega)
          hne'.symm _
      rw [hproj0, map_zero, map_zero]
    exact hzero (p + q₁ - a.1) (by omega) _

/-- Nonvanishing of `kunnethPushforward (z ⌣ π₂^* w)` implies nonvanishing of the `(p, q₁)`
Künneth component of `z` (and hence `z ≠ 0`)! -/
lemma HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂))
    (hne : kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) ≠ 0) :
    HdRTensor.proj sX hX sY hY p q₁ rfl ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z) ≠ 0 := by
  intro h0
  apply hne
  rw [kunnethPushforward_cup_pullback_eq D hX hY hP p q₁ q₂ d hq tr z w, h0, map_zero, map_zero]

end Pushforward

/-! ## Part 4: Eigenspace Collapse & Dual Extraction over a Field `K` -/

section EigenspaceAndDual

variable {K : Type u} [Field K]

/-- Basis coordinate extraction on `V ⊗_K W` over a field `K`: every tensor decomposes as a
finite sum `∑ i ∈ S, b i ⊗ₜ proj_i t` with `proj_i t = 0` outside `S`. -/
private lemma exists_finset_tensor_basis_repr {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (t : V ⊗[K] W) :
    let b := Module.Basis.ofVectorSpace K V
    let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
      fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex K V),
      (∀ i ∉ S, proj i t = 0) ∧ t = ∑ i ∈ S, b i ⊗ₜ[K] proj i t := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    refine ⟨(b.repr v).support, fun i hi => ?_, ?_⟩
    · simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    · have hv_eq : ∑ i ∈ (b.repr v).support, b.repr v i • b i = v := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
      calc v ⊗ₜ[K] w
          = (∑ i ∈ (b.repr v).support, b.repr v i • b i) ⊗ₜ[K] w := by rw [hv_eq]
        _ = ∑ i ∈ (b.repr v).support, (b.repr v i • b i) ⊗ₜ[K] w := TensorProduct.sum_tmul _ _ _
        _ = ∑ i ∈ (b.repr v).support, b i ⊗ₜ[K] proj i (v ⊗ₜ[K] w) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [proj, LinearMap.comp_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
            LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, TensorProduct.smul_tmul]
  | add t₁ t₂ h1 h2 =>
    obtain ⟨S₁, hS₁_out, hS₁_eq⟩ := h1
    obtain ⟨S₂, hS₂_out, hS₂_eq⟩ := h2
    refine ⟨S₁ ∪ S₂, fun i hi => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hi
      rw [map_add, hS₁_out i hi.1, hS₂_out i hi.2, add_zero]
    · have e1 : ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₁ = ∑ i ∈ S₁, b i ⊗ₜ[K] proj i t₁ :=
        (Finset.sum_subset Finset.subset_union_left fun i _ hi => by
          rw [hS₁_out i hi, TensorProduct.tmul_zero]).symm
      have e2 : ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₂ = ∑ i ∈ S₂, b i ⊗ₜ[K] proj i t₂ :=
        (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
          rw [hS₂_out i hi, TensorProduct.tmul_zero]).symm
      calc t₁ + t₂
          = (∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₁) + (∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i t₂) := by
            rw [e1, e2, ← hS₁_eq, ← hS₂_eq]
        _ = ∑ i ∈ S₁ ∪ S₂, (b i ⊗ₜ[K] proj i t₁ + b i ⊗ₜ[K] proj i t₂) :=
            Finset.sum_add_distrib.symm
        _ = ∑ i ∈ S₁ ∪ S₂, b i ⊗ₜ[K] proj i (t₁ + t₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, TensorProduct.tmul_add]

private lemma map_id_comp_coord_proj {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (ℓ : V →ₗ[K] K) (r : W →ₗ[K] W') (t : V ⊗[K] W) :
    r ((TensorProduct.lid K W) (ℓ.rTensor W t)) =
      (TensorProduct.lid K W') (ℓ.rTensor W' (TensorProduct.map LinearMap.id r t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_smul]
  | add t₁ t₂ h1 h2 => simp only [map_add, h1, h2]

/-- **Dual Extraction over a Field `K`:**
If `t : V ⊗_K W` is nonzero and `(id ⊗ r) t = 0`, then `r` has a nonzero kernel element! -/
theorem exists_ker_ne_zero_of_tensor_vanish {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (r : W →ₗ[K] W') (t : V ⊗[K] W) (ht : t ≠ 0)
    (h0 : TensorProduct.map LinearMap.id r t = 0) :
    ∃ w : W, w ≠ 0 ∧ r w = 0 := by
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) t
  have hex : ∃ i ∈ S, proj i t ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht
    rw [hS_eq]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, TensorProduct.tmul_zero]
  obtain ⟨i, _, hi_ne⟩ := hex
  refine ⟨proj i t, hi_ne, ?_⟩
  change r ((TensorProduct.lid K W) ((b.coord i).rTensor W t)) = 0
  rw [map_id_comp_coord_proj, h0, map_zero, map_zero]

/-- If every coordinate projection of `t : V ⊗_K W` lies in a submodule `M ≤ W`, then `t` lies in
`range (TensorProduct.map id M.subtype)`. -/
private lemma tensor_mem_range_subtype_of_proj {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (M : Submodule K W) (t : V ⊗[K] W)
    (hmem : ∀ ℓ : V →ₗ[K] K, (TensorProduct.lid K W) (ℓ.rTensor W t) ∈ M) :
    t ∈ LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[K] V) M.subtype) := by
  let b := Module.Basis.ofVectorSpace K V
  let proj : Module.Basis.ofVectorSpaceIndex K V → (V ⊗[K] W →ₗ[K] W) :=
    fun i => (TensorProduct.lid K W).toLinearMap ∘ₗ (b.coord i).rTensor W
  obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) t
  refine ⟨∑ i ∈ S, b i ⊗ₜ[K] (⟨proj i t, hmem (b.coord i)⟩ : M), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hS_eq.symm
  rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]

/-- Pure linear-algebraic eigenspace lemma: if `(id ⊗ T) t = lam • t` and `ker(T - lam • id)` is
`Subsingleton`, then `t = 0`. -/
private lemma tensor_eq_zero_of_eigenvalue {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : W →ₗ[K] W) (lam : K)
    (hsub : Subsingleton (LinearMap.ker (T - lam • LinearMap.id)))
    (t : V ⊗[K] W) (ht : TensorProduct.map LinearMap.id T t = lam • t) :
    t = 0 := by
  by_contra hne
  have hmap : TensorProduct.map (LinearMap.id : V →ₗ[K] V) (T - lam • LinearMap.id) =
      TensorProduct.map LinearMap.id T - lam • LinearMap.id :=
    TensorProduct.ext' fun v w => by
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  have h0 : TensorProduct.map LinearMap.id (T - lam • LinearMap.id) t = 0 := by
    rw [hmap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ht, sub_self]
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_ker_ne_zero_of_tensor_vanish (T - lam • LinearMap.id) t hne h0
  have h0' : (⟨w, hw_ker⟩ : LinearMap.ker (T - lam • LinearMap.id)) = 0 :=
    @Subsingleton.elim _ hsub _ _
  exact hw_ne (congrArg Subtype.val h0')

/-- **Künneth Eigenspace Collapse (Single Endomorphism):**
Given `ω : Y ⟶ Y` lifted to `Hω : KProdHom D D` with `Hω.fX = 𝟙 X`, `Hω.fY = ω`, if the
`lam`-eigenspace of `ω^*` on `H^q_dR(Y)` vanishes for all `q ≠ q₀` (`q₀ ≤ n`), then for any
`lam`-eigenvector `z ∈ H^n_dR(P)` of `Hω.fP^*`:
(a) every `(p, q)` Künneth component of `z` with `q ≠ q₀` is `0`, and
(b) the `(n - q₀, q₀)` component lies in `range (id ⊗ ker(ω^* - lam • id).subtype)`. -/
theorem kunneth_eigenspace_collapse {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω : Y ⟶ Y} (hω : ω ≫ sY = sY) (Hω : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (lam : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hz : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)).subtype) := by
  let t := (H_dR_kunnethEquiv D hX hY hP n).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP n t :=
    ((H_dR_kunnethEquiv D hX hY hP n).apply_symm_apply z).symm
  have hXid : ∀ p : ℕ, H_dR_pullback Hω.hX hX hX (Int.ofNat p) = LinearMap.id :=
    fun p => H_dR_pullback_eq_id_of_eq_id hHωX Hω.hX hX (Int.ofNat p)
  have hYeq : ∀ q : ℕ, H_dR_pullback Hω.hY hY hY (Int.ofNat q) =
      H_dR_pullback hω hY hY (Int.ofNat q) := fun q => by
    have haux : ∀ (g : Y ⟶ Y) (hg : g = ω) (hgs : g ≫ sY = sY),
        H_dR_pullback hgs hY hY (Int.ofNat q) = H_dR_pullback hω hY hY (Int.ofNat q) := by
      intro g hg hgs; subst hg; rfl
    exact haux Hω.fY hHωY Hω.hY
  have heigen_all : ∀ (p q : ℕ) (h : p + q = n),
      TensorProduct.map LinearMap.id (H_dR_pullback hω hY hY (Int.ofNat q)) (t p q ⟨h⟩) =
        lam • t p q ⟨h⟩ := by
    have hnat := H_dR_kunnethMap_natural_apply Hω hX hY hP hX hY hP n t
    rw [← hzeq, hz, hzeq, ← map_smul] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D hX hY hP n).1 hnat
    intro p q h
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨h⟩
    rw [hXid p, hYeq q] at hpt
    exact hpt.symm
  refine ⟨fun p q h hne => tensor_eq_zero_of_eigenvalue _ lam (hvan q hne) _ (heigen_all p q h), ?_⟩
  refine tensor_mem_range_subtype_of_proj _ _ fun ℓ => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  change (H_dR_pullback hω hY hY (Int.ofNat q₀))
      ((TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩))) =
    lam • (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩))
  rw [map_id_comp_coord_proj, heigen_all (n - q₀) q₀ (by omega), map_smul, map_smul]

/-- **Künneth Eigenspace Collapse (Two Commuting Endomorphisms):**
Given `ω, σ : Y ⟶ Y` lifted to `Hω, Hσ : KProdHom D D` acting as `𝟙 X` on `X`, if the joint
`(lam, mu)`-eigenspace `ker(ω^* - lam) ⊓ ker(σ^* - mu)` on `H^q_dR(Y)` vanishes for all `q ≠ q₀`
(`q₀ ≤ n`), then for any joint `(lam, mu)`-eigenvector `z ∈ H^n_dR(P)`:
(a) every `(p, q)` Künneth component of `z` with `q ≠ q₀` is `0`, and
(b) the `(n - q₀, q₀)` component lies in
    `range (id ⊗ (ker(ω^* - lam) ⊓ ker(σ^* - mu)).subtype)`. -/
theorem kunneth_bi_eigenspace_collapse {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω σ : Y ⟶ Y} (hω : ω ≫ sY = sY) (hσ : σ ≫ sY = sY)
    (Hω Hσ : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (hHσX : Hσ.fX = 𝟙 X) (hHσY : Hσ.fY = σ)
    (lam mu : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton
        ↥(LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hzω : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z)
    (hzσ : H_dR_pullback Hσ.hP hP hP (Int.ofNat n) z = mu • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)).subtype) := by
  let t := (H_dR_kunnethEquiv D hX hY hP n).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP n t :=
    ((H_dR_kunnethEquiv D hX hY hP n).apply_symm_apply z).symm
  have heigen_of : ∀ {τ : Y ⟶ Y} (hτ : τ ≫ sY = sY) (Hτ : KProdHom D D)
      (_ : Hτ.fX = 𝟙 X) (_ : Hτ.fY = τ) (c : K)
      (_ : H_dR_pullback Hτ.hP hP hP (Int.ofNat n) z = c • z)
      (p q : ℕ) (h : p + q = n),
      TensorProduct.map LinearMap.id (H_dR_pullback hτ hY hY (Int.ofNat q)) (t p q ⟨h⟩) =
        c • t p q ⟨h⟩ := by
    intro τ hτ Hτ hX' hY' c hz' p q h
    have hXid : H_dR_pullback Hτ.hX hX hX (Int.ofNat p) = LinearMap.id :=
      H_dR_pullback_eq_id_of_eq_id hX' Hτ.hX hX (Int.ofNat p)
    have hYeq : H_dR_pullback Hτ.hY hY hY (Int.ofNat q) =
        H_dR_pullback hτ hY hY (Int.ofNat q) := by
      have haux : ∀ (g : Y ⟶ Y) (hg : g = τ) (hgs : g ≫ sY = sY),
          H_dR_pullback hgs hY hY (Int.ofNat q) = H_dR_pullback hτ hY hY (Int.ofNat q) := by
        intro g hg hgs; subst hg; rfl
      exact haux Hτ.fY hY' Hτ.hY
    have hnat := H_dR_kunnethMap_natural_apply Hτ hX hY hP hX hY hP n t
    rw [← hzeq, hz', hzeq, ← map_smul] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D hX hY hP n).1 hnat
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨h⟩
    rw [hXid, hYeq] at hpt
    exact hpt.symm
  have hω_all := heigen_of hω Hω hHωX hHωY lam hzω
  have hσ_all := heigen_of hσ Hσ hHσX hHσY mu hzσ
  constructor
  · intro p q h hne
    obtain ⟨S, _, hS_eq⟩ := exists_finset_tensor_basis_repr (K := K) (t p q ⟨h⟩)
    change t p q ⟨h⟩ = 0
    rw [hS_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    let b := Module.Basis.ofVectorSpace K (H_dR sX hX (Int.ofNat p))
    let w := (TensorProduct.lid K _) ((b.coord i).rTensor _ (t p q ⟨h⟩))
    have hwω : w ∈ LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hω_all p q h, map_smul, map_smul]
    have hwσ : w ∈ LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hσ_all p q h, map_smul, map_smul]
    have hw0 : w = 0 := congrArg Subtype.val
      (@Subsingleton.elim _ (hvan q hne) ⟨w, ⟨hwω, hwσ⟩⟩ 0)
    change b i ⊗ₜ[K] w = 0
    rw [hw0, TensorProduct.tmul_zero]
  · refine tensor_mem_range_subtype_of_proj _ _ fun ℓ => ⟨?_, ?_⟩
    · change (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩)) ∈
        LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hω_all (n - q₀) q₀ (by omega), map_smul, map_smul]
    · change (TensorProduct.lid K _) (ℓ.rTensor _ (t (n - q₀) q₀ ⟨by omega⟩)) ∈
        LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, map_id_comp_coord_proj, hσ_all (n - q₀) q₀ (by omega), map_smul, map_smul]

end EigenspaceAndDual

end HodgeComputer.CechDeRham
