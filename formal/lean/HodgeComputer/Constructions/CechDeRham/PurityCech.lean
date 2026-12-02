import HodgeComputer.Constructions.CechDeRham.PermRegular

/-!
# PurityCech: Augmented Alternating Čech Acyclicity & Algebraic Local de Rham Bicomplex Purity

Commutative and homological algebra module bridging
`HodgeComputer.Constructions.CechDeRham.PermRegular` to `PurityLocal`:

1. **Augmented alternating Čech complex `algAugCech A t`:**
   - Indexed by strictly increasing maps `Fin q ↪o Fin c` (`q = 0` gives `LocSub ∅ ≃ A`,
     `q = c` gives `LocFull A t`, `q > c` is empty).
   - Top cohomology `H^c(algAugCech A t) ≃ₗ[A] localCohomMod A t`, with base-change injectivity
     `localCohomModMap_injective` along `A → Localization.Away (t (Fin.last c))`.
   - Exactness in all degrees `q < c` (`algAugCech_exact_zero`, `algAugCech_exact_succ`,
     `algAugCech_H_subsingleton`) by elementary induction on `c`.
2. **de Rham-valued augmented Čech complex `algAugCechDeRham K A t p`:**
   - Exactness in all degrees `q < c` (`algAugCechDeRham_exact_zero`, `algAugCechDeRham_exact_succ`)
     via coordinatewise splitting `locDeRhamBasis`.
   - Exactness at top row `q = c`: `Im(dV_{c-1}) = localDeRhamSub K A t p`.
3. **Algebraic Čech–de Rham bicomplex `algCechDeRhamBicomplex K A t`:**
   - Downward-`q` staircase combining vertical exactness (`q < c`) and `localDeRhamComplex_H_subsingleton`
     (`p < c`) to prove **`algCechDeRhamBicomplex_tot_H_subsingleton`**:
     `∀ n < 2 * c, Subsingleton ((algCechDeRhamBicomplex K A t).tot.H (Int.ofNat n))`!
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u v

/-! ## Part 1: Strictly Increasing Tuples & Simplicial Faces -/

section OrdTuples

private lemma zsmul_sum {G : Type*} [AddCommGroup G] {ι : Type*} (S : Finset ι) (z : ℤ) (f : ι → G) :
    z • ∑ i ∈ S, f i = ∑ i ∈ S, z • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, ih]

private lemma finsupp_finset_sum_apply {α : Type*} {β : Type*} [AddCommMonoid β]
    {ι : Type*} (S : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ S, f i) a = ∑ i ∈ S, f i a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- Identity `OrderEmbedding` `Fin c ↪o Fin c`. -/
def ordRefl (c : ℕ) : Fin c ↪o Fin c :=
  OrderEmbedding.ofStrictMono id strictMono_id

@[simp]
lemma ordRefl_apply (c : ℕ) (i : Fin c) : ordRefl c i = i := rfl

/-- Finset image of a strictly increasing `q`-tuple `α : Fin q ↪o Fin c`. -/
def ordFinset {c q : ℕ} (α : Fin q ↪o Fin c) : Finset (Fin c) :=
  Finset.univ.image α

/-- Strictly increasing embedding `Fin q ↪o Fin (q + 1)` omitting `k`. -/
def finSuccAboveEmb {q : ℕ} (k : Fin (q + 1)) : Fin q ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono k.succAbove (Fin.strictMono_succAbove k)

@[simp]
lemma finSuccAboveEmb_apply {q : ℕ} (k : Fin (q + 1)) (j : Fin q) :
    finSuccAboveEmb k j = k.succAbove j := rfl

/-- Strictly increasing embedding `Fin c ↪o Fin (c + 1)` via `Fin.castSucc`. -/
def finCastSuccEmb (c : ℕ) : Fin c ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono Fin.castSucc Fin.strictMono_castSucc

@[simp]
lemma finCastSuccEmb_apply (c : ℕ) (i : Fin c) :
    finCastSuccEmb c i = i.castSucc := rfl

/-- `k`-th face of `α : Fin (q + 1) ↪o Fin c`: omit index `k`. -/
def ordFace {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) : Fin q ↪o Fin c :=
  (finSuccAboveEmb k).trans α

@[simp]
lemma ordFace_apply {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) (j : Fin q) :
    ordFace k α j = α (k.succAbove j) := rfl

lemma ordFinset_ordFace_subset {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) :
    ordFinset (ordFace k α) ⊆ ordFinset α := by
  intro i hi
  rw [ordFinset, Finset.mem_image] at hi ⊢
  obtain ⟨j, _, rfl⟩ := hi
  exact ⟨k.succAbove j, Finset.mem_univ _, rfl⟩

/-- Unique `0`-tuple `Fin 0 ↪o Fin c`. -/
def ordEmpty (c : ℕ) : Fin 0 ↪o Fin c :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun a => a.elim0)

lemma ordEmpty_unique {c : ℕ} (α : Fin 0 ↪o Fin c) : α = ordEmpty c := by
  ext j; exact j.elim0

lemma ordFinset_ordEmpty (c : ℕ) : ordFinset (ordEmpty c) = ∅ := by
  ext i; simp [ordFinset]

/-- Any strictly increasing `α : Fin c ↪o Fin c` equals `ordRefl c`. -/
lemma ordEmb_fin_self_eq_refl {c : ℕ} (α : Fin c ↪o Fin c) :
    α = ordRefl c := by
  have hge : ∀ i : Fin c, i.1 ≤ (α i).1 := by
    intro i
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : α ⟨m, by omega⟩ < α ⟨m + 1, hn⟩ := α.strictMono (by show m < m + 1; omega)
      have h1 : m ≤ (α ⟨m, by omega⟩).1 := ih (by omega)
      have h2 : (α ⟨m, by omega⟩).1 < (α ⟨m + 1, hn⟩).1 := hlt
      change m + 1 ≤ (α ⟨m + 1, hn⟩).1
      omega
  have hle : ∀ d : ℕ, ∀ i : Fin c, c - 1 - i.1 = d → (α i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h1 := i.2
      have h2 := (α i).2
      omega
    | succ d' ih =>
      intro i hi
      have hi1 : i.1 + 1 < c := by have := i.2; omega
      let i' : Fin c := ⟨i.1 + 1, hi1⟩
      have hlt : α i < α i' := α.strictMono (by show i.1 < i.1 + 1; omega)
      have h1 : (α i').1 ≤ i.1 + 1 := ih i' (by dsimp only [i']; omega)
      have h2 : (α i).1 < (α i').1 := hlt
      omega
  ext i
  exact le_antisymm (hle (c - 1 - i.1) i rfl) (hge i)

lemma ordFinset_refl (c : ℕ) : ordFinset (ordRefl c) = Finset.univ := by
  ext i; simp [ordFinset]

lemma ordFinset_finSuccAboveEmb {c : ℕ} (k : Fin (c + 1)) :
    ordFinset (finSuccAboveEmb k) = Finset.univ.erase k := by
  ext i
  simp only [ordFinset, Finset.mem_image, Finset.mem_univ, true_and, finSuccAboveEmb_apply,
    Finset.mem_erase, and_true]
  constructor
  · rintro ⟨j, rfl⟩; exact Fin.succAbove_ne k j
  · intro hi; exact Fin.exists_succAbove_eq hi

/-- Any `OrderEmbedding` `Fin q ↪o Fin c` is uniquely determined by its finset image. -/
lemma ordEmb_eq_of_ordFinset_eq {c q : ℕ} {α β : Fin q ↪o Fin c}
    (h : ordFinset α = ordFinset β) : α = β := by
  have hmem : ∀ j : Fin q, ∃ k : Fin q, β k = α j := fun j => by
    have hj : α j ∈ ordFinset β := h ▸ Finset.mem_image_of_mem α (Finset.mem_univ j)
    simpa [ordFinset] using hj
  have hmem' : ∀ j : Fin q, ∃ k : Fin q, α k = β j := fun j => by
    have hj : β j ∈ ordFinset α := h.symm ▸ Finset.mem_image_of_mem β (Finset.mem_univ j)
    simpa [ordFinset] using hj
  have hle_both : ∀ n : ℕ, ∀ (hn : n < q), α ⟨n, hn⟩ = β ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have h1 : α ⟨n, hn⟩ ≤ β ⟨n, hn⟩ := by
        obtain ⟨k, hk⟩ := hmem' ⟨n, hn⟩
        by_contra hgt
        push Not at hgt
        have hlt : k < ⟨n, hn⟩ := by
          by_contra hge
          push Not at hge
          have : α ⟨n, hn⟩ ≤ α k := α.monotone hge
          rw [hk] at this
          exact not_le_of_gt hgt this
        have hkeq : α k = β k := ih k.1 hlt k.2
        rw [hk] at hkeq
        have := β.injective hkeq
        exact ne_of_lt hlt this.symm
      have h2 : β ⟨n, hn⟩ ≤ α ⟨n, hn⟩ := by
        obtain ⟨k, hk⟩ := hmem ⟨n, hn⟩
        by_contra hgt
        push Not at hgt
        have hlt : k < ⟨n, hn⟩ := by
          by_contra hge
          push Not at hge
          have : β ⟨n, hn⟩ ≤ β k := β.monotone hge
          rw [hk] at this
          exact not_le_of_gt hgt this
        have hkeq : α k = β k := ih k.1 hlt k.2
        rw [hk] at hkeq
        have := α.injective hkeq
        exact ne_of_lt hlt this
      exact le_antisymm h1 h2
  ext ⟨n, hn⟩
  exact congrArg Fin.val (hle_both n hn)

/-- Every `α : Fin c ↪o Fin (c + 1)` is `finSuccAboveEmb k` for a unique `k : Fin (c + 1)`. -/
lemma exists_finSuccAboveEmb_eq {c : ℕ} (α : Fin c ↪o Fin (c + 1)) :
    ∃ k : Fin (c + 1), α = finSuccAboveEmb k := by
  have hcard : (Finset.univ \ ordFinset α).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        ordFinset, Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  refine ⟨k, ordEmb_eq_of_ordFinset_eq ?_⟩
  rw [ordFinset_finSuccAboveEmb]
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hi hEq
    rw [hEq] at hi
    have hkmem : k ∈ Finset.univ \ ordFinset α := by rw [hk]; exact Finset.mem_singleton_self k
    exact (Finset.mem_sdiff.mp hkmem).2 hi
  · intro hne
    by_contra hnot
    have himem : i ∈ Finset.univ \ ordFinset α := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
    rw [hk, Finset.mem_singleton] at himem
    exact hne himem

/-- There is no `OrderEmbedding` `Fin q ↪o Fin c` when `c < q`. -/
lemma isEmpty_ordEmb_of_lt {c q : ℕ} (h : c < q) : IsEmpty (Fin q ↪o Fin c) := by
  refine ⟨fun α => ?_⟩
  have hle : q ≤ c := by
    have hc := Finset.card_le_card (Finset.subset_univ (ordFinset α))
    rw [ordFinset, Finset.card_image_of_injective _ α.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc
  omega

/-- Simplicial identity for `ordFace`: if `j.castSucc < k`, then
`ordFace j (ordFace k α) = ordFace (k.pred ...) (ordFace j.castSucc α)`. -/
lemma ordFace_ordFace_of_lt {c q : ℕ} (α : Fin (q + 2) ↪o Fin c)
    (k : Fin (q + 2)) (j : Fin (q + 1)) (h : j.castSucc < k) :
    ordFace j (ordFace k α) =
      ordFace (k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h))) (ordFace j.castSucc α) := by
  ext r
  simp only [ordFace_apply]
  congr 1
  apply Fin.ext
  have hlt : j.1 < k.1 := h
  by_cases h1 : r.1 < j.1
  · have hrj : r.castSucc < j := h1
    have hrk : r.castSucc.castSucc < k := by change r.1 < k.1; omega
    have hrkp : r.castSucc < k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) := by
      change r.1 < k.1 - 1; omega
    rw [Fin.succAbove_of_castSucc_lt j r hrj, Fin.succAbove_of_castSucc_lt k r.castSucc hrk,
        Fin.succAbove_of_castSucc_lt _ r hrkp, Fin.succAbove_of_castSucc_lt j.castSucc r.castSucc hrj]
  · have hjr : j ≤ r.castSucc := by change j.1 ≤ r.1; omega
    rw [Fin.succAbove_of_le_castSucc j r hjr]
    by_cases h2 : r.1 + 1 < k.1
    · have hrk : r.succ.castSucc < k := h2
      have hrkp : r.castSucc < k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) := by
        change r.1 < k.1 - 1; omega
      have hjr' : j.castSucc ≤ r.castSucc.castSucc := hjr
      rw [Fin.succAbove_of_castSucc_lt k r.succ hrk,
          Fin.succAbove_of_castSucc_lt _ r hrkp,
          Fin.succAbove_of_le_castSucc j.castSucc r.castSucc hjr']
      rfl
    · have hkr : k ≤ r.succ.castSucc := by change k.1 ≤ r.1 + 1; omega
      have hkpr : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) ≤ r.castSucc := by
        change k.1 - 1 ≤ r.1; omega
      have hjr' : j.castSucc ≤ r.succ.castSucc := by change j.1 ≤ r.1 + 1; omega
      rw [Fin.succAbove_of_le_castSucc k r.succ hkr,
          Fin.succAbove_of_le_castSucc _ r hkpr,
          Fin.succAbove_of_le_castSucc j.castSucc r.succ hjr']

/-- Embed `β : Fin q ↪o Fin c` into `Fin (c + 1)` omitting `Fin.last c`. -/
def embDrop {c q : ℕ} (β : Fin q ↪o Fin c) : Fin q ↪o Fin (c + 1) :=
  β.trans (finCastSuccEmb c)

@[simp]
lemma embDrop_apply {c q : ℕ} (β : Fin q ↪o Fin c) (j : Fin q) :
    embDrop β j = (β j).castSucc := rfl

lemma embDrop_injective {c q : ℕ} : Function.Injective (@embDrop c q) := fun β₁ β₂ h => by
  ext j
  have hj := congrArg (fun f : Fin q ↪o Fin (c + 1) => (f j).1) h
  exact hj

/-- Append `Fin.last c` to `γ : Fin r ↪o Fin c` to obtain `Fin (r + 1) ↪o Fin (c + 1)`. -/
def embSnoc {c r : ℕ} (γ : Fin r ↪o Fin c) : Fin (r + 1) ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono
    (Fin.snoc (fun j : Fin r => (γ j).castSucc) (Fin.last c))
    (by
      intro a b hab
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Fin.castSucc_lt_last (γ i)
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact Fin.castSucc_lt_castSucc_iff.mpr (γ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)))

@[simp]
lemma embSnoc_castSucc {c r : ℕ} (γ : Fin r ↪o Fin c) (j : Fin r) :
    embSnoc γ j.castSucc = (γ j).castSucc :=
  Fin.snoc_castSucc (α := fun _ => Fin (c + 1)) (p := fun i => (γ i).castSucc) (x := Fin.last c) (i := j)

@[simp]
lemma embSnoc_last {c r : ℕ} (γ : Fin r ↪o Fin c) :
    embSnoc γ (Fin.last r) = Fin.last c :=
  Fin.snoc_last (α := fun _ => Fin (c + 1)) (p := fun i => (γ i).castSucc) (x := Fin.last c)

lemma embSnoc_injective {c r : ℕ} : Function.Injective (@embSnoc c r) := fun γ₁ γ₂ h => by
  ext j
  have hj := congrArg (fun f : Fin (r + 1) ↪o Fin (c + 1) => (f j.castSucc).1) h
  simpa using hj

/-- Every `α : Fin (r + 1) ↪o Fin (c + 1)` either omits `Fin.last c` (is `embDrop β`) or hits it
at `Fin.last r` (is `embSnoc γ`). -/
lemma embDrop_or_embSnoc {c r : ℕ} (α : Fin (r + 1) ↪o Fin (c + 1)) :
    (∃ β : Fin (r + 1) ↪o Fin c, α = embDrop β) ∨ (∃ γ : Fin r ↪o Fin c, α = embSnoc γ) := by
  by_cases hlast : α (Fin.last r) = Fin.last c
  · right
    have hlt : ∀ j : Fin r, (α j.castSucc).1 < c := fun j => by
      have h1 : α j.castSucc < α (Fin.last r) := α.strictMono (Fin.castSucc_lt_last j)
      rw [hlast] at h1
      exact h1
    let γ : Fin r ↪o Fin c :=
      OrderEmbedding.ofStrictMono (fun j => ⟨(α j.castSucc).1, hlt j⟩) (fun a b hab => by
        show (α a.castSucc).1 < (α b.castSucc).1
        exact α.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab))
    refine ⟨γ, ?_⟩
    ext k
    cases k using Fin.lastCases with
    | last => simp [hlast]
    | cast j => simp only [embSnoc_castSucc]; rfl
  · left
    have hlt : ∀ k : Fin (r + 1), (α k).1 < c := fun k => by
      have hle : α k ≤ α (Fin.last r) := α.monotone (Fin.le_last k)
      have hne : (α (Fin.last r)).1 ≠ c := fun h => hlast (Fin.ext h)
      have hbd := (α (Fin.last r)).2
      have hle' : (α k).1 ≤ (α (Fin.last r)).1 := hle
      omega
    let β : Fin (r + 1) ↪o Fin c :=
      OrderEmbedding.ofStrictMono (fun k => ⟨(α k).1, hlt k⟩) (fun a b hab => by
        show (α a).1 < (α b).1
        exact α.strictMono hab)
    refine ⟨β, ?_⟩
    ext k; rfl

lemma embDrop_ne_embSnoc {c r : ℕ} (β : Fin (r + 1) ↪o Fin c) (γ : Fin r ↪o Fin c) :
    embDrop β ≠ embSnoc γ := fun h => by
  have h1 := congrArg (fun f : Fin (r + 1) ↪o Fin (c + 1) => f (Fin.last r)) h
  simp only [embDrop_apply, embSnoc_last] at h1
  exact Fin.castSucc_ne_last _ h1

lemma ordFace_embDrop {c q : ℕ} (k : Fin (q + 1)) (β : Fin (q + 1) ↪o Fin c) :
    ordFace k (embDrop β) = embDrop (ordFace k β) := by
  ext j; rfl

lemma ordFace_embSnoc_last {c r : ℕ} (γ : Fin r ↪o Fin c) :
    ordFace (Fin.last r) (embSnoc γ) = embDrop γ := by
  ext j
  simp [Fin.succAbove_last]

lemma ordFace_embSnoc_castSucc {c r : ℕ} (j : Fin (r + 1)) (γ : Fin (r + 1) ↪o Fin c) :
    ordFace j.castSucc (embSnoc γ) = embSnoc (ordFace j γ) := by
  ext k
  cases k using Fin.lastCases with
  | last =>
    simp only [ordFace_apply, embSnoc_last]
    have hlt : j.castSucc ≤ (Fin.last r).castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
    rw [Fin.succAbove_of_le_castSucc _ _ hlt]
    change (embSnoc γ (Fin.last (r + 1))).1 = c
    rw [embSnoc_last]; rfl
  | cast m =>
    simp only [ordFace_apply, embSnoc_castSucc]
    rw [Fin.castSucc_succAbove_castSucc]
    simp

end OrdTuples

/-! ## Part 2: Augmented Alternating Čech Complex `algAugCech A t` & Acyclicity -/

section AlgAugCech

variable {A : Type u} [CommRing A]

/-- Degree-`q` object of the augmented alternating Čech complex `algAugCech A t`. -/
abbrev algAugCechObj {c : ℕ} (t : Fin c → A) (q : ℕ) : Type u :=
  (α : Fin q ↪o Fin c) → LocSub A t (ordFinset α)

private lemma locSubMap_ordFace_congr {c q : ℕ} (t : Fin c → A) (f : algAugCechObj t q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    locSubMap t h1 (f α) = locSubMap t h2 (f β) := by
  subst h; rfl

/-- Augmented alternating Čech differential `d_q : algAugCechObj t q →ₗ[A] algAugCechObj t (q + 1)`. -/
def algAugCechD {c : ℕ} (t : Fin c → A) (q : ℕ) :
    algAugCechObj t q →ₗ[A] algAugCechObj t (q + 1) where
  toFun f α :=
    ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α) (f (ordFace k α))
  map_add' f g := by
    funext α; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, locSubMap_algebraMap, ← Algebra.smul_def, smul_comm]

lemma algAugCechD_comp {c : ℕ} (t : Fin c → A) (q : ℕ) :
    (algAugCechD t (q + 1)).comp (algAugCechD t q) = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α)
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          locSubMap t (ordFinset_ordFace_subset j (ordFace k α)) (f (ordFace j (ordFace k α)))) = 0
  let T : Fin (q + 2) × Fin (q + 1) → LocSub A t (ordFinset α) := fun p =>
    (-1 : ℤ) ^ (p.1.1 + p.2.1) •
      locSubMap t ((ordFinset_ordFace_subset p.2 (ordFace p.1 α)).trans (ordFinset_ordFace_subset p.1 α))
        (f (ordFace p.2 (ordFace p.1 α)))
  have hrew : (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α)
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          locSubMap t (ordFinset_ordFace_subset j (ordFace k α)) (f (ordFace j (ordFace k α))))) =
      ∑ p : Fin (q + 2) × Fin (q + 1), T p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, zsmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T]
    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← AlgHom.comp_apply, locSubMap_comp]
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (q + 2) × Fin (q + 1) => p.2.castSucc < p.1)]
  have hneg : ∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) => p.2.castSucc < p.1), T p =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) => ¬ p.2.castSucc < p.1), T p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hp).2))))
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun p' hp' => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      change p.2.1 ≤ p.1.1 - 1; omega
    · have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have h2' : p₁.1 = p₂.1 := by
        apply Fin.ext
        have := congrArg Fin.val h2
        have hlt1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
        simp only [Fin.val_pred] at this; omega
      exact Prod.ext h2' (Fin.castSucc_injective _ h1)
    · have hle : p'.1.1 ≤ p'.2.1 := not_lt.mp (Finset.mem_filter.mp hp').2
      have hne : p'.1 ≠ Fin.last (q + 1) := fun h => by
        have := congrArg Fin.val h; rw [Fin.val_last] at this; have := p'.2.2; omega
      refine ⟨(p'.2.succ, p'.1.castPred hne), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change p'.1.1 < p'.2.1 + 1; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      dsimp only [T]
      have hface := ordFace_ordFace_of_lt α p.1 p.2 hlt
      have hmap := locSubMap_ordFace_congr t f hface
        ((ordFinset_ordFace_subset p.2 (ordFace p.1 α)).trans (ordFinset_ordFace_subset p.1 α))
        ((ordFinset_ordFace_subset _ (ordFace p.2.castSucc α)).trans (ordFinset_ordFace_subset p.2.castSucc α))
      rw [hmap, ← neg_smul]
      congr 1
      have hlt' : p.2.1 < p.1.1 := hlt
      have hp1_ne : p.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hlt'; omega
      let m := p.2.1 + (p.1.1 - 1)
      have hm1 : p.1.1 + p.2.1 = m + 1 := by omega
      have hm2 : p.2.1 + (p.1.pred hp1_ne).1 = m := by simp [m]
      rw [hm1, Fin.val_castSucc, hm2, pow_succ, mul_neg_one]
  rw [hneg, neg_add_cancel]

/-- The augmented alternating Čech complex `algAugCech A t` as a `KComplex A`. -/
def algAugCech (A : Type u) [CommRing A] {c : ℕ} (t : Fin c → A) : KComplex.{u, u} A :=
  KComplex.ofNat (fun q => algAugCechObj t q) (fun q => algAugCechD t q) (fun q => algAugCechD_comp t q)

/-- Canonical `A`-algebra isomorphism `A ≃ₐ[A] LocSub A t ∅`. -/
def locEmptyEquiv {c : ℕ} (t : Fin c → A) : A ≃ₐ[A] LocSub A t ∅ := by
  refine AlgEquiv.ofBijective (Algebra.ofId A (LocSub A t ∅)) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (prodSub t ∅) hab
    have h1 : prodSub t ∅ = 1 := by rw [prodSub_eq, Finset.prod_empty]
    simpa [h1] using hm
  · intro z
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (prodSub t ∅) z
    have h1 : prodSub t ∅ = 1 := by rw [prodSub_eq, Finset.prod_empty]
    have h2 : algebraMap A (LocSub A t ∅) (prodSub t ∅) = 1 :=
      (congrArg (algebraMap A (LocSub A t ∅)) h1).trans (map_one _)
    rw [h2, one_pow, mul_one] at ha
    exact ⟨a, ha.symm⟩

/-- For `S ⊆ T`, `LocSub A t S` maps into `LocSub B (algebraMap A B ∘ t) S` along any `Algebra A B`. -/
def locSubBaseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (S : Finset (Fin c)) : LocSub A t S →ₐ[A] LocSub B (algebraMap A B ∘ t) S := by
  have hprod : prodSub (algebraMap A B ∘ t) S = algebraMap A B (prodSub t S) := by
    rw [prodSub_eq, prodSub_eq, map_prod]; rfl
  have hunit : IsUnit ((Algebra.ofId A (LocSub B (algebraMap A B ∘ t) S)) (prodSub t S)) := by
    change IsUnit (algebraMap A (LocSub B (algebraMap A B ∘ t) S) (prodSub t S))
    rw [IsScalarTower.algebraMap_apply A B, ← hprod]
    exact IsLocalization.Away.algebraMap_isUnit (prodSub (algebraMap A B ∘ t) S)
  exact IsLocalization.Away.liftAlgHom (prodSub t S) (f := Algebra.ofId A (LocSub B (algebraMap A B ∘ t) S)) hunit

@[simp]
lemma locSubBaseChange_algebraMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (S : Finset (Fin c)) (a : A) :
    locSubBaseChange t B S (algebraMap A (LocSub A t S) a) =
      algebraMap B (LocSub B (algebraMap A B ∘ t) S) (algebraMap A B a) := by
  dsimp only [locSubBaseChange]
  rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact IsScalarTower.algebraMap_apply A B _ a

lemma locSubBaseChange_comp_locSubMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    {S T : Finset (Fin c)} (hST : S ⊆ T) (x : LocSub A t S) :
    locSubBaseChange t B T (locSubMap t hST x) =
      locSubMap (algebraMap A B ∘ t) hST (locSubBaseChange t B S x) := by
  have hhom : ((locSubBaseChange t B T).toRingHom.comp (locSubMap t hST).toRingHom) =
      ((locSubMap (algebraMap A B ∘ t) hST).toRingHom.comp (locSubBaseChange t B S).toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t S))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      locSubMap_algebraMap, locSubBaseChange_algebraMap]
  exact congrArg (fun f : LocSub A t S →+* _ => f x) hhom

lemma locSubBaseChange_invT {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (i : Fin c) :
    locSubBaseChange t B Finset.univ (invT t i) = invT (algebraMap A B ∘ t) i := by
  have hu : IsUnit (algebraMap B (LocFull B (algebraMap A B ∘ t)) (algebraMap A B (t i))) :=
    IsLocalization.Away.isUnit_of_dvd (prodT (algebraMap A B ∘ t))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  apply hu.mul_left_cancel
  conv_lhs => rw [← locSubBaseChange_algebraMap t B Finset.univ (t i)]
  rw [← map_mul, algebraMap_mul_invT, map_one]
  exact (algebraMap_mul_invT (algebraMap A B ∘ t) i).symm

lemma locSubBaseChange_mkFrac {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (a : A) (α : Fin c → ℕ) :
    locSubBaseChange t B Finset.univ (mkFrac t a α) =
      mkFrac (algebraMap A B ∘ t) (algebraMap A B a) α := by
  unfold mkFrac
  rw [map_mul, locSubBaseChange_algebraMap, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, locSubBaseChange_invT]

/-- Induced `A`-linear map `localCohomMod A t →ₗ[A] localCohomMod B (algebraMap A B ∘ t)`. -/
def localCohomModMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B] :
    localCohomMod A t →ₗ[A] localCohomMod B (algebraMap A B ∘ t) :=
  Submodule.mapQ (localCohomSub A t) ((localCohomSub B (algebraMap A B ∘ t)).restrictScalars A)
    (locSubBaseChange t B Finset.univ).toLinearMap (by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      change locSubBaseChange t B Finset.univ
          (locSubMap t (Finset.subset_univ (Finset.univ.erase i)) y) ∈
        localCohomSub B (algebraMap A B ∘ t)
      rw [locSubBaseChange_comp_locSubMap]
      exact le_iSup
        (fun j : Fin c =>
          LinearMap.range (locSubMap (algebraMap A B ∘ t) (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
        i ⟨locSubBaseChange t B (Finset.univ.erase i) y, rfl⟩)

lemma localCohomModMap_mkMod {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (a : A) (α : Fin c → ℕ) :
    localCohomModMap t B (mkMod t a α) = mkMod (algebraMap A B ∘ t) (algebraMap A B a) α := by
  change Submodule.Quotient.mk (locSubBaseChange t B Finset.univ (mkFrac t a α)) = _
  rw [locSubBaseChange_mkFrac]; rfl

/-- Pullback of membership in `powIdeal` along `A → Localization.Away x`. -/
private lemma exists_pow_mul_mem_powIdeal_of_away {c : ℕ} (t : Fin c → A)
    (x : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away x B]
    (S : Finset (Fin c)) (n : Fin c → ℕ) (a : A)
    (ha : algebraMap A B a ∈ powIdeal (algebraMap A B ∘ t) S n) :
    ∃ k : ℕ, x ^ k * a ∈ powIdeal t S n := by
  classical
  have hmem : algebraMap A B a ∈
      Ideal.span (Finset.image (fun j => algebraMap A B (t j ^ n j)) S : Set B) := by
    have hset : ((fun j => (algebraMap A B ∘ t) j ^ n j) '' (S : Set (Fin c))) =
        (Finset.image (fun j => algebraMap A B (t j ^ n j)) S : Set B) := by
      ext y; simp [map_pow]
    rwa [powIdeal, hset] at ha
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨coeff, _, hsum⟩ := hmem
  have hclear : ∀ b : B, ∃ (k : ℕ) (r : A), coeff b * algebraMap A B x ^ k = algebraMap A B r :=
    fun b => IsLocalization.Away.surj x (coeff b)
  choose kfun rfun hkfun using hclear
  let M : ℕ := (Finset.image (fun j => algebraMap A B (t j ^ n j)) S).sup kfun
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.image_empty, Finset.sum_empty] at hsum
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (hsum.symm.trans (map_zero _).symm)
    rw [mul_zero] at hk
    exact ⟨k, by rw [hk]; exact Ideal.zero_mem _⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let pre' : B → Fin c := fun b =>
      if h : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b then h.choose else hSne.choose
    let s_el : A := ∑ b ∈ Finset.image (fun j => algebraMap A B (t j ^ n j)) S,
      (rfun b * x ^ (M - kfun b)) * t (pre' b) ^ n (pre' b)
    have hs_mem : s_el ∈ powIdeal t S n := by
      refine Ideal.sum_mem _ fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b := by simpa [Finset.mem_image] using hb
      have hpre_mem : pre' b ∈ S := by
        dsimp only [pre']; rw [dite_eq_left hex]; exact hex.choose_spec.1
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨pre' b, hpre_mem, rfl⟩)
    have heqB : algebraMap A B (x ^ M * a) = algebraMap A B s_el := by
      rw [map_mul, map_pow, ← hsum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b := by simpa [Finset.mem_image] using hb
      have hpre_eq : algebraMap A B (t (pre' b) ^ n (pre' b)) = b := by
        dsimp only [pre']; rw [dite_eq_left hex]; exact hex.choose_spec.2
      have hkle : kfun b ≤ M := Finset.le_sup hb
      have hpow : algebraMap A B x ^ M =
          algebraMap A B x ^ kfun b * algebraMap A B x ^ (M - kfun b) := by
        rw [← pow_add, Nat.add_sub_cancel' hkle]
      rw [smul_eq_mul, map_mul, map_mul, map_pow, hpre_eq]
      calc algebraMap A B x ^ M * (coeff b * b)
          = (coeff b * algebraMap A B x ^ kfun b) * algebraMap A B x ^ (M - kfun b) * b := by
              rw [hpow]; ring
        _ = algebraMap A B (rfun b) * algebraMap A B x ^ (M - kfun b) * b := by rw [hkfun b]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq x heqB
    refine ⟨m + M, ?_⟩
    rw [pow_add, mul_assoc, hm]
    exact Ideal.mul_mem_left _ (x ^ m) hs_mem

/-- **5-Line Local Cohomology Injectivity:** If `t : Fin (c + 1) → A` is permutably regular,
then `localCohomMod A (t ∘ castSucc) →ₗ[A] localCohomMod (Localization.Away (t (Fin.last c))) _`
is INJECTIVE! -/
theorem localCohomModMap_injective {c : ℕ} {t : Fin (c + 1) → A} (hreg : IsPermRegular A t) :
    Function.Injective
      (localCohomModMap (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c)))) := by
  let t' : Fin c → A := t ∘ Fin.castSucc
  let x : A := t (Fin.last c)
  let B := Localization.Away x
  have hreg' : IsPermRegular A t' := hreg.comp_emb Fin.castSuccEmb
  have hregB : IsPermRegular B (algebraMap A B ∘ t') := hreg'.localization_away x B
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  induction z using Submodule.Quotient.induction_on with | H r =>
  obtain ⟨m, a, rfl⟩ := exists_mkFrac_eq t' r
  change localCohomModMap t' B (mkMod t' a (fun _ => m)) = 0 at hz
  rw [localCohomModMap_mkMod, mkMod_eq_zero_iff hregB] at hz
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_powIdeal_of_away t' x B Finset.univ (fun _ => m + 1) a hz
  -- Rewrite `powIdeal t' univ (const (m + 1))` as `powIdeal t (univ.erase (Fin.last c)) (const (m + 1))`:
  have hideal : powIdeal t' Finset.univ (fun _ => m + 1) =
      powIdeal t (Finset.univ.erase (Fin.last c)) (fun _ => m + 1) := by
    unfold powIdeal
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_ne_last i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast i => exact ⟨i, rfl⟩
  rw [hideal] at hk
  have ha_mem : a ∈ powIdeal t (Finset.univ.erase (Fin.last c)) (fun _ => m + 1) :=
    hreg.pow_mul_mem_powIdeal (Finset.univ.erase (Fin.last c)) (Fin.last c)
      (Finset.notMem_erase _ _) (fun _ => m + 1) k a hk
  rw [← hideal] at ha_mem
  exact (mkMod_eq_zero_iff hreg' a (fun _ => m)).mpr ha_mem

private lemma locSubMap_id_apply {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) (x : LocSub A t S) :
    locSubMap t (Finset.Subset.refl S) x = x :=
  AlgHom.congr_fun (locSubMap_id t S) x

/-- Base-change chain map `algAugCech A t → algAugCech B (algebraMap A B ∘ t)` in degree `q`. -/
def algAugCechBaseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B] (q : ℕ) :
    algAugCechObj t q →ₗ[A] algAugCechObj (algebraMap A B ∘ t) q where
  toFun f α := locSubBaseChange t B (ordFinset α) (f α)
  map_add' f g := by funext α; exact map_add _ _ _
  map_smul' a f := by
    funext α
    exact map_smul (locSubBaseChange t B (ordFinset α)) a (f α)

lemma algAugCechBaseChange_comm_d {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (q : ℕ) (f : algAugCechObj t q) :
    algAugCechBaseChange t B (q + 1) (algAugCechD t q f) =
      algAugCechD (algebraMap A B ∘ t) q (algAugCechBaseChange t B q f) := by
  funext α
  change locSubBaseChange t B (ordFinset α) (∑ k : Fin (q + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, locSubBaseChange_comp_locSubMap]
  rfl

/-- Helper: top evaluation `algAugCechObj t c →ₗ[A] LocFull A t` at `ordRefl c`. -/
def algAugCechTopEval {c : ℕ} (t : Fin c → A) : algAugCechObj t c →ₗ[A] LocFull A t :=
  (locSubMap t (Finset.subset_univ (ordFinset (ordRefl c)))).toLinearMap.comp
    (LinearMap.proj (ordRefl c))

/-- Helper: `algAugCechTopEval` sends `Im(d_{c-1})` onto `localCohomSub A t`! -/
lemma algAugCechTopEval_mem_localCohomSub_iff {c : ℕ} (t : Fin (c + 1) → A)
    (f : algAugCechObj t (c + 1)) :
    algAugCechTopEval t f ∈ localCohomSub A t ↔
      ∃ g : algAugCechObj t c, algAugCechD t c g = f := by
  constructor
  · intro hmem
    have hsup : localCohomSub A t =
        (Finset.univ : Finset (Fin (c + 1))).sup (fun i =>
          LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) := by
      simp [localCohomSub, Finset.sup_eq_iSup]
    rw [hsup] at hmem
    have hgen : ∀ (F : Finset (Fin (c + 1))) (z : LocFull A t),
        z ∈ F.sup (fun i =>
          LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) →
        ∃ y : (i : Fin (c + 1)) → LocSub A t (Finset.univ.erase i),
          z = ∑ i ∈ F, locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro z hz; simp only [Finset.sup_empty, Submodule.mem_bot] at hz
        exact ⟨fun _ => 0, by simp [hz]⟩
      | insert i₀ F' hi₀ ih =>
        intro z hz
        rw [Finset.sup_insert, Submodule.mem_sup] at hz
        obtain ⟨u, ⟨y₀, hy₀⟩, v, hv, rfl⟩ := hz
        obtain ⟨y', hy'⟩ := ih v hv
        classical
        refine ⟨fun i => if h : i = i₀ then h ▸ y₀ else y' i, ?_⟩
        rw [Finset.sum_insert hi₀]
        dsimp only
        change locSubMap t (Finset.subset_univ (Finset.univ.erase i₀)) y₀ = u at hy₀
        rw [dite_eq_left rfl, hy', hy₀]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
        rw [dite_eq_right hne]
    obtain ⟨y, hy⟩ := hgen Finset.univ _ hmem
    let g : algAugCechObj t c := fun α =>
      let hk := exists_finSuccAboveEmb_eq α
      let k := hk.choose
      have hsub : Finset.univ.erase k ⊆ ordFinset α := by
        rw [hk.choose_spec, ordFinset_finSuccAboveEmb]
      locSubMap t hsub ((-1 : ℤ) ^ k.1 • y k)
    refine ⟨g, ?_⟩
    funext α
    have hα := ordEmb_fin_self_eq_refl α
    subst hα
    have htop : algAugCechTopEval t (algAugCechD t c g) = algAugCechTopEval t f := by
      rw [hy]
      change locSubMap t (Finset.subset_univ _) (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
          locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      rw [map_zsmul]
      have hrew_k : locSubMap t (Finset.subset_univ _)
            (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) =
          locSubMap t (Finset.subset_univ (ordFinset (finSuccAboveEmb k))) (g (finSuccAboveEmb k)) := by
        rw [← AlgHom.comp_apply, locSubMap_comp]
        exact locSubMap_ordFace_congr t g hface_k _ _
      rw [hrew_k]
      dsimp only [g]
      have hk_eq : (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose = k := by
        have hspec := (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec
        have hfin := congrArg ordFinset hspec
        rw [ordFinset_finSuccAboveEmb, ordFinset_finSuccAboveEmb] at hfin
        by_contra hne
        have hmem_l : k ∈ Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k⟩
        rw [← hfin] at hmem_l
        exact (Finset.mem_erase.mp hmem_l).1 rfl
      have hmap_k :
          locSubMap t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))
            (locSubMap t (show Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose ⊆
                ordFinset (finSuccAboveEmb k) by
                  intro x hx
                  rw [(exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec, ordFinset_finSuccAboveEmb]
                  exact Finset.mem_erase.mpr (Finset.mem_erase.mp hx))
              ((-1 : ℤ) ^ (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose.1 •
                y (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose)) =
          locSubMap t (Finset.subset_univ (Finset.univ.erase k)) ((-1 : ℤ) ^ k.1 • y k) := by
        rw [← AlgHom.comp_apply, locSubMap_comp]
        have haux : ∀ (k' : Fin (c + 1)) (hk' : k' = k) (hsub : Finset.univ.erase k' ⊆ Finset.univ),
            locSubMap t hsub ((-1 : ℤ) ^ k'.1 • y k') =
            locSubMap t (Finset.subset_univ (Finset.univ.erase k)) ((-1 : ℤ) ^ k.1 • y k) := by
          intro k' hk' hsub; subst hk'; rfl
        exact haux _ hk_eq _
      rw [hmap_k, map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
    have hinv := congrArg (locSubMap t (ordFinset_refl (c + 1)).ge) htop
    change locSubMap t (ordFinset_refl (c + 1)).ge (locSubMap t (Finset.subset_univ _) (algAugCechD t c g (ordRefl (c + 1)))) =
      locSubMap t (ordFinset_refl (c + 1)).ge (locSubMap t (Finset.subset_univ _) (f (ordRefl (c + 1)))) at hinv
    rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id_apply,
        ← AlgHom.comp_apply, locSubMap_comp, locSubMap_id_apply] at hinv
    exact hinv
  · rintro ⟨g, rfl⟩
    change locSubMap t (Finset.subset_univ _) (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) ∈
      localCohomSub A t
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_zsmul]
    have hmem_term : locSubMap t (Finset.subset_univ _)
          (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) ∈
        localCohomSub A t := by
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      have hfac : locSubMap t (Finset.subset_univ _)
            (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) =
          locSubMap t (Finset.subset_univ (Finset.univ.erase k))
            (locSubMap t (ordFinset_finSuccAboveEmb k).le (g (finSuccAboveEmb k))) := by
        rw [← AlgHom.comp_apply, locSubMap_comp, ← AlgHom.comp_apply, locSubMap_comp]
        exact locSubMap_ordFace_congr t g hface_k _ _
      rw [hfac]
      exact le_iSup
        (fun j : Fin (c + 1) => LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
        k ⟨locSubMap t (ordFinset_finSuccAboveEmb k).le (g (finSuccAboveEmb k)), rfl⟩
    rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
    · rw [h1, one_zsmul]; exact hmem_term
    · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hmem_term

/-- Naturality of `algAugCechTopEval` under base change `A → B`. -/
lemma algAugCechTopEval_baseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (f : algAugCechObj t c) :
    locSubBaseChange t B Finset.univ (algAugCechTopEval t f) =
      algAugCechTopEval (algebraMap A B ∘ t) (algAugCechBaseChange t B c f) :=
  locSubBaseChange_comp_locSubMap t B (Finset.subset_univ (ordFinset (ordRefl c))) (f (ordRefl c))

/-- Equivalence `LocSub A t (ordFinset (embDrop β)) ≃ₐ[A] LocSub A (t ∘ Fin.castSucc) (ordFinset β)`. -/
def locDropEquiv {c q : ℕ} (t : Fin (c + 1) → A) (β : Fin q ↪o Fin c) :
    LocSub A t (ordFinset (embDrop β)) ≃ₐ[A] LocSub A (t ∘ Fin.castSucc) (ordFinset β) := by
  have hprod : prodSub t (ordFinset (embDrop β)) = prodSub (t ∘ Fin.castSucc) (ordFinset β) := by
    rw [prodSub_eq, prodSub_eq, ordFinset, ordFinset,
        Finset.prod_image (fun _ _ _ _ h => (embDrop β).injective h),
        Finset.prod_image (fun _ _ _ _ h => β.injective h)]
    rfl
  haveI : IsLocalization.Away (prodSub t (ordFinset (embDrop β))) (LocSub A (t ∘ Fin.castSucc) (ordFinset β)) := by
    rw [hprod]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers (prodSub t (ordFinset (embDrop β))))
    (LocSub A t (ordFinset (embDrop β))) (LocSub A (t ∘ Fin.castSucc) (ordFinset β))

/-- Equivalence `LocSub A t (ordFinset (embSnoc γ)) ≃ₐ[A] LocSub (Localization.Away (t (Fin.last c))) (algebraMap ∘ t ∘ castSucc) (ordFinset γ)`. -/
def locSnocEquiv {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c) :
    LocSub A t (ordFinset (embSnoc γ)) ≃ₐ[A]
      LocSub (Localization.Away (t (Fin.last c)))
        (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) (ordFinset γ) := by
  let x : A := t (Fin.last c)
  let B := Localization.Away x
  let t' : Fin c → A := t ∘ Fin.castSucc
  have hprod : prodSub t (ordFinset (embSnoc γ)) = x * prodSub t' (ordFinset γ) := by
    rw [prodSub_eq, prodSub_eq, ordFinset, ordFinset,
        Finset.prod_image (fun _ _ _ _ h => (embSnoc γ).injective h),
        Finset.prod_image (fun _ _ _ _ h => γ.injective h),
        Fin.prod_univ_castSucc, mul_comm]
    simp [x, t']
  have hprodB : prodSub (algebraMap A B ∘ t') (ordFinset γ) =
      algebraMap A B (prodSub t' (ordFinset γ)) := by
    rw [prodSub_eq, prodSub_eq, map_prod]; rfl
  haveI : IsLocalization.Away (algebraMap A B (prodSub t' (ordFinset γ)))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) := by
    rw [← hprodB]; infer_instance
  haveI : IsLocalization.Away (x * prodSub t' (ordFinset γ))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) :=
    IsLocalization.Away.mul' B (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) x (prodSub t' (ordFinset γ))
  haveI : IsLocalization.Away (prodSub t (ordFinset (embSnoc γ)))
      (LocSub B (algebraMap A B ∘ t') (ordFinset γ)) := by
    rw [hprod]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers (prodSub t (ordFinset (embSnoc γ))))
    (LocSub A t (ordFinset (embSnoc γ))) (LocSub B (algebraMap A B ∘ t') (ordFinset γ))

lemma locDropEquiv_algebraMap {c q : ℕ} (t : Fin (c + 1) → A) (β : Fin q ↪o Fin c) (a : A) :
    locDropEquiv t β (algebraMap A _ a) = algebraMap A _ a :=
  AlgEquiv.commutes (locDropEquiv t β) a

lemma locSnocEquiv_algebraMap {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c) (a : A) :
    locSnocEquiv t γ (algebraMap A _ a) =
      algebraMap (Localization.Away (t (Fin.last c))) _ (algebraMap A _ a) := by
  rw [AlgEquiv.commutes (locSnocEquiv t γ) a]
  exact IsScalarTower.algebraMap_apply A (Localization.Away (t (Fin.last c))) _ a

/-- Naturality of `locDropEquiv` with `locSubMap`. -/
lemma locDropEquiv_locSubMap {c q : ℕ} (t : Fin (c + 1) → A) (k : Fin (q + 1)) (β : Fin (q + 1) ↪o Fin c)
    (u : LocSub A t (ordFinset (embDrop (ordFace k β)))) :
    locDropEquiv t β (locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β)) u) =
      locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β) (locDropEquiv t (ordFace k β) u) := by
  have hhom :
      ((locDropEquiv t β).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β))).toRingHom) =
      ((locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β)).toRingHom.comp
        (locDropEquiv t (ordFace k β)).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embDrop (ordFace k β)))))
    ext a
    change locDropEquiv t β (locSubMap t _ (algebraMap A _ a)) =
      locSubMap (t ∘ Fin.castSucc) (ordFinset_ordFace_subset k β) (locDropEquiv t (ordFace k β) (algebraMap A _ a))
    rw [locSubMap_algebraMap, locDropEquiv_algebraMap, locDropEquiv_algebraMap, locSubMap_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Naturality of `locSnocEquiv` with `locSubMap` on `castSucc` faces. -/
lemma locSnocEquiv_locSubMap_castSucc {c r : ℕ} (t : Fin (c + 1) → A) (j : Fin (r + 1))
    (γ : Fin (r + 1) ↪o Fin c) (u : LocSub A t (ordFinset (embSnoc (ordFace j γ)))) :
    locSnocEquiv t γ (locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ)) u) =
      locSubMap (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc))
        (ordFinset_ordFace_subset j γ) (locSnocEquiv t (ordFace j γ) u) := by
  have hhom :
      ((locSnocEquiv t γ).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ))).toRingHom) =
      ((locSubMap (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc))
          (ordFinset_ordFace_subset j γ)).toRingHom.comp
        (locSnocEquiv t (ordFace j γ)).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embSnoc (ordFace j γ)))))
    ext a
    change locSnocEquiv t γ (locSubMap t _ (algebraMap A _ a)) =
      locSubMap _ (ordFinset_ordFace_subset j γ) (locSnocEquiv t (ordFace j γ) (algebraMap A _ a))
    rw [locSubMap_algebraMap, locSnocEquiv_algebraMap, locSnocEquiv_algebraMap, locSubMap_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Naturality of `locSnocEquiv` with `locSubMap` on the `last` face (yields `locSubBaseChange`!). -/
lemma locSnocEquiv_locSubMap_last {c r : ℕ} (t : Fin (c + 1) → A) (γ : Fin r ↪o Fin c)
    (u : LocSub A t (ordFinset (embDrop γ))) :
    locSnocEquiv t γ (locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last r) (embSnoc γ)) u) =
      locSubBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (ordFinset γ)
        (locDropEquiv t γ u) := by
  have hhom :
      ((locSnocEquiv t γ).toAlgHom.toRingHom.comp
        (locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last r) (embSnoc γ))).toRingHom) =
      ((locSubBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (ordFinset γ)).toRingHom.comp
        (locDropEquiv t γ).toAlgHom.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (embDrop γ))))
    ext a
    change locSnocEquiv t γ (locSubMap t _ (algebraMap A _ a)) =
      locSubBaseChange _ _ _ (locDropEquiv t γ (algebraMap A _ a))
    rw [locSubMap_algebraMap, locSnocEquiv_algebraMap, locDropEquiv_algebraMap, locSubBaseChange_algebraMap]
  exact congrArg (fun f : _ →+* _ => f u) hhom

/-- Split `f : algAugCechObj t q` into its `drop` component (`algAugCechObj (t ∘ castSucc) q`). -/
def splitDrop {c q : ℕ} (t : Fin (c + 1) → A) :
    algAugCechObj t q →ₗ[A] algAugCechObj (t ∘ Fin.castSucc) q where
  toFun f β := locDropEquiv t β (f (embDrop β))
  map_add' f g := by funext β; exact map_add _ _ _
  map_smul' a f := by
    funext β
    exact map_smul (locDropEquiv t β) a (f (embDrop β))

/-- Split `f : algAugCechObj t (r + 1)` into its `snoc` component (`algAugCechObj (algebraMap ∘ t ∘ castSucc) r`). -/
def splitSnoc {c r : ℕ} (t : Fin (c + 1) → A) :
    algAugCechObj t (r + 1) →ₗ[A]
      algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r where
  toFun f γ := locSnocEquiv t γ (f (embSnoc γ))
  map_add' f g := by funext γ; exact map_add _ _ _
  map_smul' a f := by
    funext γ
    exact map_smul (locSnocEquiv t γ) a (f (embSnoc γ))

/-- Assemble `(f₀, f₁)` back into `algAugCechObj t (r + 1)`! -/
def mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    algAugCechObj t (r + 1) := fun α => by
  classical
  exact
    if h : ∃ β : Fin (r + 1) ↪o Fin c, α = embDrop β then
      h.choose_spec.symm ▸ (locDropEquiv t h.choose).symm (f₀ h.choose)
    else
      have h' : ∃ γ : Fin r ↪o Fin c, α = embSnoc γ := (embDrop_or_embSnoc α).resolve_left h
      h'.choose_spec.symm ▸ (locSnocEquiv t h'.choose).symm (f₁ h'.choose)

lemma splitDrop_mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    splitDrop t (mergeSplit t f₀ f₁) = f₀ := by
  classical
  funext β
  change locDropEquiv t β (mergeSplit t f₀ f₁ (embDrop β)) = f₀ β
  dsimp only [mergeSplit]
  have hex : ∃ β' : Fin (r + 1) ↪o Fin c, embDrop β = embDrop β' := ⟨β, rfl⟩
  rw [dite_eq_left hex]
  have hβ : hex.choose = β := embDrop_injective hex.choose_spec.symm
  generalize_proofs hp
  revert hp
  rw [hβ]
  intro hp
  simp

lemma splitSnoc_mergeSplit {c r : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) (r + 1))
    (f₁ : algAugCechObj (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r) :
    splitSnoc t (mergeSplit t f₀ f₁) = f₁ := by
  classical
  funext γ
  change locSnocEquiv t γ (mergeSplit t f₀ f₁ (embSnoc γ)) = f₁ γ
  dsimp only [mergeSplit]
  have hnot : ¬ ∃ β : Fin (r + 1) ↪o Fin c, embSnoc γ = embDrop β := by
    rintro ⟨β, h⟩; exact embDrop_ne_embSnoc β γ h.symm
  rw [dite_eq_right hnot]
  have haux : ∀ (γ' : Fin r ↪o Fin c) (heq : embSnoc γ = embSnoc γ'),
      locSnocEquiv t γ (heq.symm ▸ (locSnocEquiv t γ').symm (f₁ γ')) = f₁ γ := by
    intro γ' heq
    cases embSnoc_injective heq
    exact (locSnocEquiv t γ).apply_symm_apply _
  exact haux _ ((embDrop_or_embSnoc (embSnoc γ)).resolve_left hnot).choose_spec

/-- Assemble `f₀` in degree `0` into `algAugCechObj t 0`. -/
def mergeSplitZero {c : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) 0) : algAugCechObj t 0 := fun α =>
  (ordEmpty_unique α).symm ▸ (locDropEquiv t (ordEmpty c)).symm (f₀ (ordEmpty c))

lemma splitDrop_mergeSplitZero {c : ℕ} (t : Fin (c + 1) → A)
    (f₀ : algAugCechObj (t ∘ Fin.castSucc) 0) :
    splitDrop t (mergeSplitZero t f₀) = f₀ := by
  funext β
  have hβ := ordEmpty_unique β
  subst hβ
  change locDropEquiv t (ordEmpty c) (mergeSplitZero t f₀ (embDrop (ordEmpty c))) = f₀ (ordEmpty c)
  have heq : embDrop (ordEmpty c) = ordEmpty (c + 1) := ordEmpty_unique _
  dsimp only [mergeSplitZero]
  generalize_proofs hp
  revert hp
  rw [heq]
  intro hp
  exact (locDropEquiv t (ordEmpty c)).apply_symm_apply _

lemma algAugCechObj_ext_split {c r : ℕ} (t : Fin (c + 1) → A)
    {f g : algAugCechObj t (r + 1)}
    (hd : splitDrop t f = splitDrop t g) (hs : splitSnoc t f = splitSnoc t g) :
    f = g := by
  funext α
  rcases embDrop_or_embSnoc α with ⟨β, rfl⟩ | ⟨γ, rfl⟩
  · exact (locDropEquiv t β).injective (congrFun hd β)
  · exact (locSnocEquiv t γ).injective (congrFun hs γ)

lemma splitDrop_d {c q : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t q) :
    splitDrop t (algAugCechD t q f) = algAugCechD (t ∘ Fin.castSucc) q (splitDrop t f) := by
  funext β
  change locDropEquiv t β (∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k (embDrop β)) (f (ordFace k (embDrop β)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  have hrew : locSubMap t (ordFinset_ordFace_subset k (embDrop β)) (f (ordFace k (embDrop β))) =
      locSubMap t (ordFace_embDrop k β ▸ ordFinset_ordFace_subset k (embDrop β)) (f (embDrop (ordFace k β))) := by
    generalize_proofs h1 h2
    revert h1 h2
    rw [ordFace_embDrop k β]
    intro h1 h2; rfl
  rw [hrew, locDropEquiv_locSubMap]
  rfl

lemma splitSnoc_d_zero {c : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t 0) :
    splitSnoc t (algAugCechD t 0 f) =
      algAugCechBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) 0 (splitDrop t f) := by
  funext γ
  change locSnocEquiv t γ (∑ k : Fin 1, _) = _
  simp only [Fin.sum_univ_one, pow_zero, one_zsmul]
  have hrew : locSubMap t (ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ)) (f (ordFace (Fin.last 0) (embSnoc γ))) =
      locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ)) (f (embDrop γ)) :=
    locSubMap_ordFace_congr t f (ordFace_embSnoc_last γ) _ _
  change locSnocEquiv t γ (locSubMap t (ordFinset_ordFace_subset (Fin.last 0) (embSnoc γ))
      (f (ordFace (Fin.last 0) (embSnoc γ)))) = _
  rw [hrew, locSnocEquiv_locSubMap_last]
  rfl

lemma splitSnoc_d_succ {c r : ℕ} (t : Fin (c + 1) → A) (f : algAugCechObj t (r + 1)) :
    splitSnoc t (algAugCechD t (r + 1) f) =
      algAugCechD (algebraMap A (Localization.Away (t (Fin.last c))) ∘ (t ∘ Fin.castSucc)) r (splitSnoc t f) +
      (-1 : ℤ) ^ (r + 1) •
        algAugCechBaseChange (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c))) (r + 1) (splitDrop t f) := by
  funext γ
  change locSnocEquiv t γ (∑ k : Fin (r + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k (embSnoc γ)) (f (ordFace k (embSnoc γ)))) = _
  rw [Fin.sum_univ_castSucc, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    congr 1
    have hrew : locSubMap t (ordFinset_ordFace_subset j.castSucc (embSnoc γ)) (f (ordFace j.castSucc (embSnoc γ))) =
        locSubMap t (ordFace_embSnoc_castSucc j γ ▸ ordFinset_ordFace_subset j.castSucc (embSnoc γ))
          (f (embSnoc (ordFace j γ))) := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [ordFace_embSnoc_castSucc j γ]
      intro h1 h2; rfl
    rw [hrew, locSnocEquiv_locSubMap_castSucc]
    rfl
  · rw [map_zsmul, Fin.val_last]
    congr 1
    have hrew : locSubMap t (ordFinset_ordFace_subset (Fin.last (r + 1)) (embSnoc γ))
          (f (ordFace (Fin.last (r + 1)) (embSnoc γ))) =
        locSubMap t (ordFace_embSnoc_last γ ▸ ordFinset_ordFace_subset (Fin.last (r + 1)) (embSnoc γ))
          (f (embDrop γ)) := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [ordFace_embSnoc_last γ]
      intro h1 h2; rfl
    rw [hrew, locSnocEquiv_locSubMap_last]
    rfl

/-- **Main Algebraic Čech Acyclicity Theorem:**
For any permutably regular sequence `t : Fin c → A`, `algAugCech A t` is exact in all degrees `< c`! -/
theorem algAugCech_exact :
    ∀ (c : ℕ) {A : Type u} [CommRing A] {t : Fin c → A}, IsPermRegular A t →
      (0 < c → ∀ f : algAugCechObj t 0, algAugCechD t 0 f = 0 → f = 0) ∧
      (∀ (q : ℕ), q + 1 < c → ∀ f : algAugCechObj t (q + 1),
        algAugCechD t (q + 1) f = 0 → ∃ g : algAugCechObj t q, algAugCechD t q g = f) := by
  intro c
  induction c with
  | zero =>
    intro A _ t _
    exact ⟨fun h0 => absurd h0 (by omega), fun _ hq => absurd hq (by omega)⟩
  | succ c ih =>
    intro A _ t hreg
    let t' : Fin c → A := t ∘ Fin.castSucc
    let x : A := t (Fin.last c)
    let B := Localization.Away x
    let t'B : Fin c → B := algebraMap A B ∘ t'
    have hreg' : IsPermRegular A t' := hreg.comp_emb Fin.castSuccEmb
    have hregB : IsPermRegular B t'B := hreg'.localization_away x B
    obtain ⟨ihA0, ihAs⟩ := ih hreg'
    obtain ⟨ihB0, ihBs⟩ := ih hregB
    constructor
    · -- Degree `0` injectivity:
      intro _ f hf
      have hdrop : algAugCechD t' 0 (splitDrop t f) = 0 := by
        rw [← splitDrop_d, hf, map_zero]
      have hsnoc : algAugCechBaseChange t' B 0 (splitDrop t f) = 0 := by
        rw [← splitSnoc_d_zero, hf, map_zero]
      have h0 : splitDrop t f = 0 := by
        cases c with
        | zero =>
          funext α
          have hα := ordEmpty_unique α
          subst hα
          have hpt := congrFun hsnoc (ordEmpty 0)
          change locSubBaseChange t' B (ordFinset (ordEmpty 0)) (splitDrop t f (ordEmpty 0)) = 0 at hpt
          -- Pull `splitDrop t f (ordEmpty 0)` back to `A` via `locEmptyEquiv`:
          let u : LocSub A t' ∅ := ordFinset_ordEmpty 0 ▸ splitDrop t f (ordEmpty 0)
          obtain ⟨a, ha⟩ := (locEmptyEquiv t').surjective u
          have haB : algebraMap A B a = 0 := by
            have h1 : locSubBaseChange t' B ∅ u = 0 := by
              dsimp only [u]; generalize ordFinset_ordEmpty 0 = h at *; cases h; exact hpt
            rw [← ha] at h1
            change locSubBaseChange t' B ∅ (algebraMap A (LocSub A t' ∅) a) = 0 at h1
            rw [locSubBaseChange_algebraMap] at h1
            exact (locEmptyEquiv t'B).injective (by
              change algebraMap B (LocSub B t'B ∅) (algebraMap A B a) = algebraMap B (LocSub B t'B ∅) 0
              rw [h1, map_zero])
          obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (haB.trans (map_zero _).symm)
          rw [mul_zero] at hk
          have ha0 : a = 0 := by
            have hmem : x ^ k * a ∈ powIdeal t ∅ (fun _ => 1) := by
              rw [hk]; exact Ideal.zero_mem _
            have hmem' := hreg.pow_mul_mem_powIdeal ∅ (Fin.last 0) (Finset.notMem_empty _) (fun _ => 1) k a hmem
            simpa [powIdeal] using hmem'
          have hu0 : u = 0 := by rw [← ha, ha0, map_zero]
          dsimp only [u] at hu0
          generalize ordFinset_ordEmpty 0 = h at hu0
          cases h; exact hu0
        | succ c' => exact ihA0 (Nat.succ_pos c') _ hdrop
      funext α
      have hα := ordEmpty_unique α
      subst hα
      have heq : ordEmpty (c + 1) = embDrop (ordEmpty c) := (ordEmpty_unique (embDrop (ordEmpty c))).symm
      rw [heq]
      exact (locDropEquiv t (ordEmpty c)).injective (by
        rw [Pi.zero_apply, map_zero]; exact congrFun h0 (ordEmpty c))
    · -- Degree `q + 1 < c + 1` (i.e. `q < c`) exactness:
      intro q hq f hf
      have hdrop_d : algAugCechD t' (q + 1) (splitDrop t f) = 0 := by
        rw [← splitDrop_d, hf, map_zero]
      have hsnoc_d : algAugCechD t'B q (splitSnoc t f) +
          (-1 : ℤ) ^ (q + 1) • algAugCechBaseChange t' B (q + 1) (splitDrop t f) = 0 := by
        rw [← splitSnoc_d_succ, hf, map_zero]
      have hex_g0 : ∃ g₀ : algAugCechObj t' q, algAugCechD t' q g₀ = splitDrop t f := by
        by_cases hlt : q + 1 < c
        · exact ihAs q hlt (splitDrop t f) hdrop_d
        · have hqc : q + 1 = c := by omega
          subst hqc
          have hB_im : algAugCechD t'B q ((-1 : ℤ) ^ q • splitSnoc t f) =
              algAugCechBaseChange t' B (q + 1) (splitDrop t f) := by
            funext γ
            have hpt := congrFun hsnoc_d γ
            change algAugCechD t'B q (splitSnoc t f) γ +
              (-1 : ℤ) ^ (q + 1) • algAugCechBaseChange t' B (q + 1) (splitDrop t f) γ = 0 at hpt
            have hstep : ∀ (G : Type u) [AddCommGroup G] (u v : G),
                u + (-1 : ℤ) ^ (q + 1) • v = 0 → (-1 : ℤ) ^ q • u = v := by
              intro G _ u v huv
              have h1 := eq_neg_of_add_eq_zero_left huv
              have h2 := congrArg (((-1 : ℤ) ^ q) • ·) h1
              rw [smul_neg, ← mul_zsmul, ← pow_add, show q + (q + 1) = 2 * q + 1 by omega,
                  pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_smul, one_smul, neg_neg] at h2
              exact h2
            rw [map_zsmul]
            exact hstep _ _ _ hpt
          have hB_mem : algAugCechTopEval t'B (algAugCechBaseChange t' B (q + 1) (splitDrop t f)) ∈
              localCohomSub B t'B :=
            (algAugCechTopEval_mem_localCohomSub_iff t'B _).mpr ⟨(-1 : ℤ) ^ q • splitSnoc t f, hB_im⟩
          have hmap0 : localCohomModMap t' B (Submodule.Quotient.mk (algAugCechTopEval t' (splitDrop t f))) = 0 := by
            change Submodule.Quotient.mk (locSubBaseChange t' B Finset.univ (algAugCechTopEval t' (splitDrop t f))) = 0
            rw [algAugCechTopEval_baseChange, Submodule.Quotient.mk_eq_zero]
            exact hB_mem
          have hA0 : (Submodule.Quotient.mk (algAugCechTopEval t' (splitDrop t f)) : localCohomMod A t') = 0 :=
            localCohomModMap_injective hreg (hmap0.trans (map_zero _).symm)
          rw [Submodule.Quotient.mk_eq_zero] at hA0
          exact (algAugCechTopEval_mem_localCohomSub_iff t' (splitDrop t f)).mp hA0
      obtain ⟨g₀, hg₀⟩ := hex_g0
      cases q with
      | zero =>
        refine ⟨mergeSplitZero t g₀, algAugCechObj_ext_split t ?_ ?_⟩
        · rw [splitDrop_d, splitDrop_mergeSplitZero, hg₀]
        · rw [splitSnoc_d_zero, splitDrop_mergeSplitZero]
          have hdiff0 : algAugCechD t'B 0 (splitSnoc t f - algAugCechBaseChange t' B 0 g₀) = 0 := by
            rw [map_sub, ← algAugCechBaseChange_comm_d, hg₀]
            simpa only [zero_add, pow_one, neg_smul, one_smul, ← sub_eq_add_neg] using hsnoc_d
          have hdiff : splitSnoc t f - algAugCechBaseChange t' B 0 g₀ = 0 :=
            ihB0 (by omega) _ hdiff0
          exact (sub_eq_zero.mp hdiff).symm
      | succ r =>
        let f₁' : algAugCechObj t'B (r + 1) :=
          splitSnoc t f - (-1 : ℤ) ^ (r + 1) • algAugCechBaseChange t' B (r + 1) g₀
        have hf₁' : algAugCechD t'B (r + 1) f₁' = 0 := by
          dsimp only [f₁']
          rw [map_sub, map_zsmul, ← algAugCechBaseChange_comm_d, hg₀]
          have hsign : (-1 : ℤ) ^ (r + 2) = - (-1 : ℤ) ^ (r + 1) := by rw [pow_succ, mul_neg_one]
          rw [hsign, neg_smul, ← sub_eq_add_neg] at hsnoc_d
          exact hsnoc_d
        obtain ⟨g₁, hg₁⟩ := ihBs r (by omega) f₁' hf₁'
        refine ⟨mergeSplit t g₀ g₁, algAugCechObj_ext_split t ?_ ?_⟩
        · rw [splitDrop_d, splitDrop_mergeSplit, hg₀]
        · rw [splitSnoc_d_succ, splitDrop_mergeSplit, splitSnoc_mergeSplit, hg₁]
          dsimp only [f₁']; abel

theorem algAugCech_H_subsingleton {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (q : ℕ) (hq : q < c) :
    Subsingleton ((algAugCech A t).H (Int.ofNat q)) := by
  rw [KComplex.H_subsingleton_iff]
  intro f hf
  change algAugCechD t q f = 0 at hf
  cases q with
  | zero =>
    rw [(algAugCech_exact c hreg).1 hq f hf]
    exact Submodule.zero_mem _
  | succ r =>
    obtain ⟨g, hg⟩ := (algAugCech_exact c hreg).2 r hq f hf
    exact (KComplex.mem_boundaries_succ_iff (algAugCech A t) (Int.ofNat r) f).mpr ⟨g, hg⟩

end AlgAugCech

/-! ## Part 3: de Rham-Valued Augmented Čech Complex & Algebraic Purity Bicomplex -/

section AlgPurityBicomplex

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

/-- Degree-`(p, q)` object of the algebraic Čech–de Rham bicomplex:
`(α : Fin q ↪o Fin c) → deRhamModule K (LocSub A t (ordFinset α)) p`. -/
abbrev algCechDeRhamObj (K : Type u) [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) (p q : ℕ) : Type u :=
  (α : Fin q ↪o Fin c) → deRhamModule K (LocSub A t (ordFinset α)) p

private lemma deRhamMap_ordFace_congr {c p q : ℕ} (t : Fin c → A) (f : algCechDeRhamObj K t p q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    deRhamMap (locSubMapK (K := K) t h1) p (f α) = deRhamMap (locSubMapK (K := K) t h2) p (f β) := by
  subst h; rfl

/-- Horizontal differential (exterior derivative `deRhamDiff`). -/
def algCechDeRhamDH {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    algCechDeRhamObj K t p q →ₗ[K] algCechDeRhamObj K t (p + 1) q where
  toFun f α := deRhamDiff K (LocSub A t (ordFinset α)) p (f α)
  map_add' f g := by funext α; exact map_add (deRhamDiff K _ p) (f α) (g α)
  map_smul' k f := by funext α; exact map_smul (deRhamDiff K _ p) k (f α)

/-- Vertical differential (alternating Čech differential on `Ω^p`). -/
def algCechDeRhamDV {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    algCechDeRhamObj K t p q →ₗ[K] algCechDeRhamObj K t p (q + 1) where
  toFun f α :=
    ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (f (ordFace k α))
  map_add' f g := by
    funext α; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' k f := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_comm]

lemma algCechDeRhamDH_comp {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDH (K := K) t (p + 1) q).comp (algCechDeRhamDH (K := K) t p q) = 0 := by
  refine LinearMap.ext fun f => ?_
  funext α
  exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (LocSub A t (ordFinset α)) p) (f α)

lemma algCechDeRhamDV_comp {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDV (K := K) t p (q + 1)).comp (algCechDeRhamDV (K := K) t p q) = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) p
            (f (ordFace j (ordFace k α)))) = 0
  let T : Fin (q + 2) × Fin (q + 1) → deRhamModule K (LocSub A t (ordFinset α)) p := fun pair =>
    (-1 : ℤ) ^ (pair.1.1 + pair.2.1) •
      deRhamMap (locSubMapK (K := K) t
        ((ordFinset_ordFace_subset pair.2 (ordFace pair.1 α)).trans (ordFinset_ordFace_subset pair.1 α))) p
        (f (ordFace pair.2 (ordFace pair.1 α)))
  have hrew : (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) p
            (f (ordFace j (ordFace k α))))) =
      ∑ pair : Fin (q + 2) × Fin (q + 1), T pair := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, zsmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T]
    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← LinearMap.comp_apply, ← deRhamMap_comp]
    have hcomp :
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).comp
          (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) =
        locSubMapK (K := K) t ((ordFinset_ordFace_subset j (ordFace k α)).trans (ordFinset_ordFace_subset k α)) :=
      AlgHom.ext fun u => AlgHom.congr_fun
        (locSubMap_comp t (ordFinset_ordFace_subset j (ordFace k α)) (ordFinset_ordFace_subset k α)) u
    rw [hcomp]
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun pair : Fin (q + 2) × Fin (q + 1) => pair.2.castSucc < pair.1)]
  have hneg : ∑ pair ∈ Finset.univ.filter (fun pair : Fin (q + 2) × Fin (q + 1) => pair.2.castSucc < pair.1), T pair =
      - ∑ pair ∈ Finset.univ.filter (fun pair : Fin (q + 2) × Fin (q + 1) => ¬ pair.2.castSucc < pair.1), T pair := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun pair hp => (pair.2.castSucc, pair.1.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hp).2))))
      (fun pair hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun p' hp' => ?_) (fun pair hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hlt : pair.2.1 < pair.1.1 := (Finset.mem_filter.mp hp).2
      change pair.2.1 ≤ pair.1.1 - 1; omega
    · have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have h2' : p₁.1 = p₂.1 := by
        apply Fin.ext
        have := congrArg Fin.val h2
        have hlt1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
        simp only [Fin.val_pred] at this; omega
      exact Prod.ext h2' (Fin.castSucc_injective _ h1)
    · have hle : p'.1.1 ≤ p'.2.1 := not_lt.mp (Finset.mem_filter.mp hp').2
      have hne : p'.1 ≠ Fin.last (q + 1) := fun h => by
        have := congrArg Fin.val h; rw [Fin.val_last] at this; have := p'.2.2; omega
      refine ⟨(p'.2.succ, p'.1.castPred hne), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change p'.1.1 < p'.2.1 + 1; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · have hlt : pair.2.castSucc < pair.1 := (Finset.mem_filter.mp hp).2
      dsimp only [T]
      have hface := ordFace_ordFace_of_lt α pair.1 pair.2 hlt
      have hmap := deRhamMap_ordFace_congr (K := K) t f hface
        ((ordFinset_ordFace_subset pair.2 (ordFace pair.1 α)).trans (ordFinset_ordFace_subset pair.1 α))
        ((ordFinset_ordFace_subset _ (ordFace pair.2.castSucc α)).trans (ordFinset_ordFace_subset pair.2.castSucc α))
      rw [hmap, ← neg_smul]
      congr 1
      have hlt' : pair.2.1 < pair.1.1 := hlt
      have hp1_ne : pair.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hlt'; omega
      let m := pair.2.1 + (pair.1.1 - 1)
      have hm1 : pair.1.1 + pair.2.1 = m + 1 := by omega
      have hm2 : pair.2.1 + (pair.1.pred hp1_ne).1 = m := by simp [m]
      rw [hm1, Fin.val_castSucc, hm2, pow_succ, mul_neg_one]
  rw [hneg, neg_add_cancel]

lemma algCechDeRham_comm {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDV (K := K) t (p + 1) q).comp (algCechDeRhamDH (K := K) t p q) =
      (algCechDeRhamDH (K := K) t p (q + 1)).comp (algCechDeRhamDV (K := K) t p q) := by
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) (p + 1)
        (deRhamDiff K _ p (f (ordFace k α))) =
    deRhamDiff K _ p (∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (f (ordFace k α)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamMap_diff]

/-- The algebraic Čech–de Rham bicomplex `algCechDeRhamBicomplex K A t : KBicomplex K`. -/
def algCechDeRhamBicomplex (K : Type u) [Field K] (A : Type u) [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) : KBicomplex.{u, u} K where
  obj p q := algCechDeRhamObj K t p q
  dH p q := algCechDeRhamDH (K := K) t p q
  dV p q := algCechDeRhamDV (K := K) t p q
  dH_dH p q := algCechDeRhamDH_comp (K := K) t p q
  dV_dV p q := algCechDeRhamDV_comp (K := K) t p q
  comm p q := algCechDeRham_comm (K := K) t p q

private lemma finsupp_zsmul_apply {α M : Type*} [AddCommGroup M] (n : ℤ) (f : α →₀ M) (a : α) :
    (n • f) a = n • f a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, Finsupp.add_apply, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_zsmul, neg_one_zsmul,
        Finsupp.add_apply, Finsupp.neg_apply, ih]

/-- Coordinatewise vertical exactness of `algCechDeRhamDV` in degree `0` (`0 < c`). -/
lemma algCechDeRhamDV_exact_zero {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {I : Type*} [LinearOrder I] (b : Module.Basis I A (KaehlerDifferential K A))
    (hc : 0 < c) (p : ℕ) (f : algCechDeRhamObj K t p 0)
    (hf : algCechDeRhamDV (K := K) t p 0 f = 0) : f = 0 := by
  funext α
  apply (locDeRhamBasis t b (ordFinset α) p).repr.injective
  rw [Pi.zero_apply, map_zero]
  ext s
  let coord : algAugCechObj t 0 := fun β => (locDeRhamBasis t b (ordFinset β) p).repr (f β) s
  have hcoord0 : algAugCechD t 0 coord = 0 := by
    funext γ
    have hpt := congrArg (fun ω => (locDeRhamBasis t b (ordFinset γ) p).repr ω s) (congrFun hf γ)
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply] at hpt
    rw [Pi.zero_apply, ← hpt]
    change ∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k γ) ((locDeRhamBasis t b (ordFinset (ordFace k γ)) p).repr (f (ordFace k γ)) s) =
      (locDeRhamBasis t b (ordFinset γ) p).repr
        (∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k γ)) p (f (ordFace k γ))) s
    rw [map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
  exact congrFun ((algAugCech_exact c hreg).1 hc coord hcoord0) α

/-- Coordinatewise vertical exactness of `algCechDeRhamDV` in degrees `q + 1 < c`. -/
lemma algCechDeRhamDV_exact_succ {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {I : Type*} [LinearOrder I] (b : Module.Basis I A (KaehlerDifferential K A))
    (p q : ℕ) (hq : q + 1 < c) (f : algCechDeRhamObj K t p (q + 1))
    (hf : algCechDeRhamDV (K := K) t p (q + 1) f = 0) :
    ∃ g : algCechDeRhamObj K t p q, algCechDeRhamDV (K := K) t p q g = f := by
  classical
  let _ : Fintype (Fin (q + 1) ↪o Fin c) := Fintype.ofFinite _
  let S : Finset (Set.powersetCard I p) :=
    Finset.univ.biUnion fun α : Fin (q + 1) ↪o Fin c => ((locDeRhamBasis t b (ordFinset α) p).repr (f α)).support
  have hlift : ∀ s : Set.powersetCard I p,
      ∃ g_s : algAugCechObj t q,
        algAugCechD t q g_s = fun α => (locDeRhamBasis t b (ordFinset α) p).repr (f α) s := by
    intro s
    refine (algAugCech_exact c hreg).2 q hq (fun α => (locDeRhamBasis t b (ordFinset α) p).repr (f α) s) ?_
    funext γ
    have hpt := congrArg (fun ω => (locDeRhamBasis t b (ordFinset γ) p).repr ω s) (congrFun hf γ)
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply] at hpt
    rw [Pi.zero_apply, ← hpt]
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k γ) ((locDeRhamBasis t b (ordFinset (ordFace k γ)) p).repr (f (ordFace k γ)) s) =
      (locDeRhamBasis t b (ordFinset γ) p).repr
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k γ)) p (f (ordFace k γ))) s
    rw [map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
  choose gfun hgfun using hlift
  let g : algCechDeRhamObj K t p q := fun β =>
    ∑ s ∈ S, gfun s β • locDeRhamBasis t b (ordFinset β) p s
  refine ⟨g, ?_⟩
  funext α
  apply (locDeRhamBasis t b (ordFinset α) p).repr.injective
  ext s
  change (locDeRhamBasis t b (ordFinset α) p).repr (∑ k : Fin (q + 1), _) s = _
  rw [map_sum, finsupp_finset_sum_apply]
  have hterm : ∀ k : Fin (q + 1),
      (locDeRhamBasis t b (ordFinset α) p).repr
          ((-1 : ℤ) ^ k.1 • deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (g (ordFace k α))) s =
        if s ∈ S then (-1 : ℤ) ^ k.1 • locSubMap t (ordFinset_ordFace_subset k α) (gfun s (ordFace k α)) else 0 := by
    intro k
    rw [map_zsmul, finsupp_zsmul_apply, locDeRhamBasis_repr_deRhamMap]
    dsimp only [g]
    rw [map_sum, finsupp_finset_sum_apply]
    by_cases hs : s ∈ S
    · rw [ite_eq_left hs, Finset.sum_eq_single s]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
      · intro s' _ hne
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h; exact absurd hs h
    · rw [ite_eq_right hs]
      have h0 : ∑ x ∈ S, ((locDeRhamBasis t b (ordFinset (ordFace k α)) p).repr
          (gfun x (ordFace k α) • locDeRhamBasis t b (ordFinset (ordFace k α)) p x)) s = 0 := by
        refine Finset.sum_eq_zero fun s' hs' => ?_
        have hne : s' ≠ s := fun h => hs (h ▸ hs')
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      rw [h0, map_zero, zsmul_zero]
  simp_rw [hterm]
  by_cases hs : s ∈ S
  · simp_rw [ite_eq_left hs]
    exact congrFun (hgfun s) α
  · simp_rw [ite_eq_right hs, Finset.sum_const_zero]
    symm
    by_contra hne
    exact hs (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, Finsupp.mem_support_iff.mpr hne⟩)

private lemma locSubMapK_comp {c : ℕ} (t : Fin c → A) {S T U : Finset (Fin c)}
    (hST : S ⊆ T) (hTU : T ⊆ U) :
    (locSubMapK (K := K) t hTU).comp (locSubMapK (K := K) t hST) =
      locSubMapK (K := K) t (hST.trans hTU) :=
  AlgHom.ext fun x => AlgHom.congr_fun (locSubMap_comp t hST hTU) x

private lemma deRhamMap_locSubMapK_comp {c : ℕ} (t : Fin c → A) {S T U : Finset (Fin c)}
    (hST : S ⊆ T) (hTU : T ⊆ U) (p : ℕ) (ω : deRhamModule K (LocSub A t S) p) :
    deRhamMap (locSubMapK (K := K) t hTU) p (deRhamMap (locSubMapK (K := K) t hST) p ω) =
      deRhamMap (locSubMapK (K := K) t (hST.trans hTU)) p ω := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, locSubMapK_comp]

private lemma locSubMapK_id {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) :
    locSubMapK (K := K) t (Finset.Subset.refl S) = AlgHom.id K (LocSub A t S) :=
  AlgHom.ext fun x => locSubMap_id_apply t S x

/-- Top-row evaluation `algCechDeRhamObj K t p c →ₗ[K] deRhamModule K (LocFull A t) p`. -/
def algCechDeRhamTopEval {c : ℕ} (t : Fin c → A) (p : ℕ) :
    algCechDeRhamObj K t p c →ₗ[K] deRhamModule K (LocFull A t) p :=
  (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl c)))) p).comp
    (LinearMap.proj (ordRefl c))

lemma algCechDeRhamTopEval_dH {c : ℕ} (t : Fin c → A) (p : ℕ) (f : algCechDeRhamObj K t p c) :
    algCechDeRhamTopEval (K := K) t (p + 1) (algCechDeRhamDH (K := K) t p c f) =
      deRhamDiff K (LocFull A t) p (algCechDeRhamTopEval (K := K) t p f) :=
  deRhamMap_diff (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (ordRefl c)))) p (f (ordRefl c))

/-- Exact identification of `Im(algCechDeRhamDV p c)` with `localDeRhamSub K A t p`! -/
lemma algCechDeRhamTopEval_mem_localDeRhamSub_iff {c : ℕ} (t : Fin (c + 1) → A) (p : ℕ)
    (f : algCechDeRhamObj K t p (c + 1)) :
    algCechDeRhamTopEval (K := K) t p f ∈ localDeRhamSub K A t p ↔
      ∃ g : algCechDeRhamObj K t p c, algCechDeRhamDV (K := K) t p c g = f := by
  constructor
  · intro hmem
    have hsup : localDeRhamSub K A t p =
        (Finset.univ : Finset (Fin (c + 1))).sup (fun i =>
          LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p)) := by
      simp [localDeRhamSub, Finset.sup_eq_iSup]
    rw [hsup] at hmem
    have hgen : ∀ (F : Finset (Fin (c + 1))) (z : deRhamModule K (LocFull A t) p),
        z ∈ F.sup (fun i =>
          LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p)) →
        ∃ y : (i : Fin (c + 1)) → deRhamModule K (LocSub A t (Finset.univ.erase i)) p,
          z = ∑ i ∈ F, deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p (y i) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro z hz; simp only [Finset.sup_empty, Submodule.mem_bot] at hz
        exact ⟨fun _ => 0, by simp [hz]⟩
      | insert i₀ F' hi₀ ih =>
        intro z hz
        rw [Finset.sup_insert, Submodule.mem_sup] at hz
        obtain ⟨u, ⟨y₀, hy₀⟩, v, hv, rfl⟩ := hz
        obtain ⟨y', hy'⟩ := ih v hv
        classical
        refine ⟨fun i => if h : i = i₀ then h ▸ y₀ else y' i, ?_⟩
        rw [Finset.sum_insert hi₀]
        dsimp only
        rw [dite_eq_left rfl, hy', hy₀]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
        rw [dite_eq_right hne]
    obtain ⟨y, hy⟩ := hgen Finset.univ _ hmem
    let g : algCechDeRhamObj K t p c := fun α =>
      let hk := exists_finSuccAboveEmb_eq α
      let k := hk.choose
      have hsub : Finset.univ.erase k ⊆ ordFinset α := by
        rw [hk.choose_spec, ordFinset_finSuccAboveEmb]
      deRhamMap (locSubMapK (K := K) t hsub) p ((-1 : ℤ) ^ k.1 • y k)
    refine ⟨g, ?_⟩
    funext α
    have hα := ordEmb_fin_self_eq_refl α
    subst hα
    have htop : algCechDeRhamTopEval (K := K) t p (algCechDeRhamDV (K := K) t p c g) =
        algCechDeRhamTopEval (K := K) t p f := by
      rw [hy]
      change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
          (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
            deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
              (g (ordFace k (ordRefl (c + 1))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      rw [map_zsmul]
      have hrew_k : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
            (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
              (g (ordFace k (ordRefl (c + 1))))) =
          deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))) p
            (g (finSuccAboveEmb k)) := by
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, locSubMapK_comp]
        exact deRhamMap_ordFace_congr (K := K) t g hface_k _ _
      rw [hrew_k]
      dsimp only [g]
      have hk_eq : (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose = k := by
        have hspec := (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec
        have hfin := congrArg ordFinset hspec
        rw [ordFinset_finSuccAboveEmb, ordFinset_finSuccAboveEmb] at hfin
        by_contra hne
        have hmem_l : k ∈ Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k⟩
        rw [← hfin] at hmem_l
        exact (Finset.mem_erase.mp hmem_l).1 rfl
      have hmap_k :
          deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))) p
            (deRhamMap (locSubMapK (K := K) t
                (show Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose ⊆
                    ordFinset (finSuccAboveEmb k) by
                      intro x hx
                      rw [(exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec, ordFinset_finSuccAboveEmb]
                      exact Finset.mem_erase.mpr (Finset.mem_erase.mp hx))) p
              ((-1 : ℤ) ^ (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose.1 •
                y (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose)) =
          deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
            ((-1 : ℤ) ^ k.1 • y k) := by
        rw [deRhamMap_locSubMapK_comp]
        have haux : ∀ (k' : Fin (c + 1)) (hk' : k' = k) (hsub : Finset.univ.erase k' ⊆ Finset.univ),
            deRhamMap (locSubMapK (K := K) t hsub) p ((-1 : ℤ) ^ k'.1 • y k') =
            deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
              ((-1 : ℤ) ^ k.1 • y k) := by
          intro k' hk' hsub; subst hk'; rfl
        exact haux _ hk_eq _
      rw [hmap_k, map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
    have hinv := congrArg (deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p) htop
    change deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p
        (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p (algCechDeRhamDV (K := K) t p c g (ordRefl (c + 1)))) =
      deRhamMap (locSubMapK (K := K) t (ordFinset_refl (c + 1)).ge) p
        (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p (f (ordRefl (c + 1)))) at hinv
    rw [deRhamMap_locSubMapK_comp, locSubMapK_id, deRhamMap_id, LinearMap.id_apply,
        deRhamMap_locSubMapK_comp, locSubMapK_id, deRhamMap_id, LinearMap.id_apply] at hinv
    exact hinv
  · rintro ⟨g, rfl⟩
    change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
        (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
            (g (ordFace k (ordRefl (c + 1))))) ∈ localDeRhamSub K A t p
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_zsmul]
    have hmem_term : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
          (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
            (g (ordFace k (ordRefl (c + 1))))) ∈ localDeRhamSub K A t p := by
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      have hfac : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p
            (deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k (ordRefl (c + 1)))) p
              (g (ordFace k (ordRefl (c + 1))))) =
          deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase k))) p
            (deRhamMap (locSubMapK (K := K) t (ordFinset_finSuccAboveEmb k).le) p (g (finSuccAboveEmb k))) := by
        rw [deRhamMap_locSubMapK_comp, deRhamMap_locSubMapK_comp]
        exact deRhamMap_ordFace_congr (K := K) t g hface_k _ _
      rw [hfac]
      exact le_iSup
        (fun j : Fin (c + 1) =>
          LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase j))) p))
        k ⟨deRhamMap (locSubMapK (K := K) t (ordFinset_finSuccAboveEmb k).le) p (g (finSuccAboveEmb k)), rfl⟩
    rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
    · rw [h1, one_zsmul]; exact hmem_term
    · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hmem_term

/-- Construct a `totObj n` element supported at a single bidegree `(p₀, q₀)`. -/
private def singleTot {B : KBicomplex.{u, u} K} {n p₀ q₀ : ℕ} (_hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) : B.totObj n := fun p q _ =>
  if h1 : p = p₀ then
    if h2 : q = q₀ then h1 ▸ h2 ▸ u else 0
  else 0

private lemma singleTot_self {B : KBicomplex.{u, u} K} {n p₀ q₀ : ℕ} (hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) (h : PLift (p₀ + q₀ = n)) :
    singleTot hpq u p₀ q₀ h = u := by
  simp [singleTot]

private lemma singleTot_ne {B : KBicomplex.{u, u} K} {n p₀ q₀ p q : ℕ} (hpq : p₀ + q₀ = n)
    (u : B.obj p₀ q₀) (h : PLift (p + q = n)) (hne : p ≠ p₀ ∨ q ≠ q₀) :
    singleTot hpq u p q h = 0 := by
  dsimp only [singleTot]
  by_cases h1 : p = p₀
  · rw [dite_eq_left h1]
    have h2 : q ≠ q₀ := hne.resolve_left (not_not.mpr h1)
    rw [dite_eq_right h2]
  · rw [dite_eq_right h1]

/-- **Pure Algebraic Local de Rham Purity Theorem (`H^n(Tot(algCechDeRhamBicomplex K A t)) = 0` for `n < 2c`):**
Over a char-0 field `K`, if `t : Fin c → A` is permutably regular and `Ω¹_{A/K}` has an `A`-basis
extending `dt₀, …, dt_{c-1}`, then the total complex of `algCechDeRhamBicomplex K A t` is acyclic
in all degrees `n < 2 * c`! -/
theorem algCechDeRhamBicomplex_tot_H_subsingleton [CharZero K] {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (n : ℕ) (hn : n < 2 * c) :
    Subsingleton ((algCechDeRhamBicomplex K A t).tot.H (Int.ofNat n)) := by
  let B := algCechDeRhamBicomplex K A t
  rw [KComplex.H_subsingleton_iff]
  intro x hx
  let x0 : B.totObj n := x
  have hx0_d : B.totD n x0 = 0 := hx
  cases c with
  | zero => omega
  | succ c' =>
    cases n with
    | zero =>
      have hx_zero : x0 = 0 := by
        funext p q h
        have hp : p = 0 := by have := h.down; omega
        have hq : q = 0 := by have := h.down; omega
        subst hp; subst hq
        have hd0 : B.dV 0 0 (x0 0 0 ⟨rfl⟩) = 0 := by
          have h1 : B.totD 0 x0 0 1 ⟨rfl⟩ = 0 := congrFun (congrFun (congrFun hx0_d 0) 1) ⟨rfl⟩
          rw [KBicomplex.totD_zero_succ B 0 0] at h1
          exact h1
        exact algCechDeRhamDV_exact_zero (K := K) hreg b (Nat.succ_pos c') 0 (x0 0 0 ⟨rfl⟩) hd0
      change x0 ∈ _
      rw [hx_zero]
      exact Submodule.zero_mem _
    | succ n' =>
      have hstair : ∀ (m : ℕ), m < c' + 1 →
          ∀ (z : B.totObj (n' + 1)), B.totD (n' + 1) z = 0 →
            (∀ p q (h : PLift (p + q = n' + 1)), m < q → z p q h = 0) →
            ∃ y : B.totObj n', B.totD n' y = z := by
        intro m
        induction m with
        | zero =>
          intro hm z hz hsupp
          refine ⟨0, ?_⟩
          rw [map_zero]
          symm
          funext p q h
          by_cases hq : q = 0
          · subst hq
            have hp : p = n' + 1 := by have := h.down; omega
            subst hp
            have htot : B.totD (n' + 1) z (n' + 1) 1 ⟨by omega⟩ = 0 :=
              congrFun (congrFun (congrFun hz (n' + 1)) 1) ⟨by omega⟩
            rw [KBicomplex.totD_succ_succ B (n' + 1) n' 0] at htot
            have hhigh : z n' 1 ⟨by omega⟩ = 0 := hsupp n' 1 ⟨by omega⟩ (by omega)
            rw [hhigh, map_zero, zero_add] at htot
            have hdv0 : B.dV (n' + 1) 0 (z (n' + 1) 0 ⟨by omega⟩) = 0 := by
              have h2 := congrArg (((-1 : ℤ) ^ (n' + 1)) • ·) htot
              rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                  one_zsmul] at h2
              exact h2
            exact algCechDeRhamDV_exact_zero (K := K) hreg b (Nat.succ_pos c') (n' + 1) _ hdv0
          · exact hsupp p q h (by omega)
        | succ m' ih =>
          intro hm z hz hsupp
          by_cases hle : m' + 1 ≤ n' + 1
          · obtain ⟨p₀, hpq⟩ : ∃ p₀ : ℕ, p₀ + (m' + 1) = n' + 1 := ⟨(n' + 1) - (m' + 1), by omega⟩
            have hpq' : p₀ + m' = n' := by omega
            have hdv0 : B.dV p₀ (m' + 1) (z p₀ (m' + 1) ⟨hpq⟩) = 0 := by
              cases p₀ with
              | zero =>
                have htot : B.totD (n' + 1) z 0 (m' + 2) ⟨by omega⟩ = 0 :=
                  congrFun (congrFun (congrFun hz 0) (m' + 2)) ⟨by omega⟩
                rw [KBicomplex.totD_zero_succ B (n' + 1) (m' + 1)] at htot
                exact htot
              | succ p' =>
                have htot : B.totD (n' + 1) z (p' + 1) (m' + 2) ⟨by omega⟩ = 0 :=
                  congrFun (congrFun (congrFun hz (p' + 1)) (m' + 2)) ⟨by omega⟩
                rw [KBicomplex.totD_succ_succ B (n' + 1) p' (m' + 1)] at htot
                have hhigh : z p' (m' + 2) ⟨by omega⟩ = 0 := hsupp p' (m' + 2) ⟨by omega⟩ (by omega)
                rw [hhigh, map_zero, zero_add] at htot
                have h2 := congrArg (((-1 : ℤ) ^ (p' + 1)) • ·) htot
                rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                    one_zsmul] at h2
                exact h2
            obtain ⟨u, hu⟩ := algCechDeRhamDV_exact_succ (K := K) hreg b p₀ m' hm
              (z p₀ (m' + 1) ⟨hpq⟩) hdv0
            let uB : B.obj p₀ m' := (-1 : ℤ) ^ p₀ • u
            let y₁ : B.totObj n' := singleTot hpq' uB
            let z' : B.totObj (n' + 1) := z - B.totD n' y₁
            have hz' : B.totD (n' + 1) z' = 0 := by
              dsimp only [z']; rw [map_sub, hz, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), m' < q → z' p q h = 0 := by
              intro p q h hq
              have hdown := h.down
              dsimp only [z']
              change z p q h - B.totD n' y₁ p q h = 0
              by_cases hqeq : q = m' + 1
              · subst hqeq
                have hpeq : p = p₀ := by omega
                subst hpeq
                cases p with
                | zero =>
                  dsimp only [y₁]
                  rw [KBicomplex.totD_zero_succ B n' m', singleTot_self]
                  have huB : B.dV 0 m' uB = z 0 (m' + 1) h := by
                    change algCechDeRhamDV (K := K) t 0 m' ((-1 : ℤ) ^ 0 • u) = z 0 (m' + 1) ⟨hpq⟩
                    rw [pow_zero, one_zsmul, hu]
                  rw [huB, sub_self]
                | succ p' =>
                  dsimp only [y₁]
                  rw [KBicomplex.totD_succ_succ B n' p' m',
                      singleTot_ne hpq' uB ⟨by omega⟩ (Or.inl (by omega)),
                      singleTot_self, map_zero, zero_add]
                  have huB : (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) m' uB = z (p' + 1) (m' + 1) h := by
                    change (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) m' ((-1 : ℤ) ^ (p' + 1) • u) =
                      z (p' + 1) (m' + 1) ⟨hpq⟩
                    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                        one_zsmul, hu]
                  rw [huB, sub_self]
              · have hqgt : m' + 1 < q := by omega
                rw [hsupp p q h hqgt, zero_sub, neg_eq_zero]
                cases q with
                | zero => omega
                | succ q' =>
                  cases p with
                  | zero =>
                    dsimp only [y₁]
                    rw [KBicomplex.totD_zero_succ B n' q',
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)), map_zero]
                  | succ p' =>
                    dsimp only [y₁]
                    rw [KBicomplex.totD_succ_succ B n' p' q',
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)),
                        singleTot_ne hpq' uB ⟨by omega⟩ (Or.inr (by omega)),
                        map_zero, map_zero, smul_zero, add_zero]
            obtain ⟨y₂, hy₂⟩ := ih (by omega) z' hz' hsupp'
            exact ⟨y₁ + y₂, by rw [map_add, hy₂]; dsimp only [z']; abel⟩
          · refine ih (by omega) z hz (fun p q h hq => ?_)
            have : q ≤ n' + 1 := by have := h.down; omega
            omega
      have hex : ∃ y : B.totObj n', B.totD n' y = x0 := by
        by_cases hlt : n' + 1 < c' + 1
        · refine hstair c' (by omega) x0 hx0_d (fun p q h hq => ?_)
          have : q ≤ n' + 1 := by have := h.down; omega
          omega
        · obtain ⟨p₀, hpq⟩ : ∃ p₀ : ℕ, p₀ + (c' + 1) = n' + 1 := ⟨(n' + 1) - (c' + 1), by omega⟩
          have hp₀_lt : p₀ < c' + 1 := by omega
          let topX : algCechDeRhamObj K t p₀ (c' + 1) := x0 p₀ (c' + 1) ⟨hpq⟩
          have htop_closed : localDeRhamD (K := K) t p₀
              (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t p₀ topX)) = 0 := by
            change Submodule.Quotient.mk (deRhamDiff K (LocFull A t) p₀
                (algCechDeRhamTopEval (K := K) t p₀ topX)) = 0
            rw [← algCechDeRhamTopEval_dH, Submodule.Quotient.mk_eq_zero,
                algCechDeRhamTopEval_mem_localDeRhamSub_iff]
            have htot : B.totD (n' + 1) x0 (p₀ + 1) (c' + 1) ⟨by omega⟩ = 0 :=
              congrFun (congrFun (congrFun hx0_d (p₀ + 1)) (c' + 1)) ⟨by omega⟩
            rw [KBicomplex.totD_succ_succ B (n' + 1) p₀ c'] at htot
            refine ⟨(-1 : ℤ) ^ p₀ • (x0 (p₀ + 1) c' ⟨by omega⟩ : algCechDeRhamObj K t (p₀ + 1) c'), ?_⟩
            change B.dV (p₀ + 1) c' ((-1 : ℤ) ^ p₀ • x0 (p₀ + 1) c' ⟨by omega⟩) =
              B.dH p₀ (c' + 1) (x0 p₀ (c' + 1) ⟨hpq⟩)
            rw [map_zsmul]
            have h1 := eq_neg_of_add_eq_zero_right htot
            rw [pow_succ, mul_neg_one, neg_smul] at h1
            exact neg_inj.mp h1
          have hsub := localDeRhamComplex_H_subsingleton (K := K) hreg b hb p₀ hp₀_lt
          rw [KComplex.H_subsingleton_iff] at hsub
          have hbd := hsub htop_closed
          cases p₀ with
          | zero =>
            obtain ⟨u0, hu0⟩ := hbd
            have hq0 : (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t 0 topX) :
                localDeRhamObj K A t 0) = 0 := by
              have hd0 : (localDeRhamComplex K A t).dEq (sub_add_cancel (0 : ℤ) 1) u0 = 0 := rfl
              exact hu0.symm.trans hd0
            rw [Submodule.Quotient.mk_eq_zero, algCechDeRhamTopEval_mem_localDeRhamSub_iff] at hq0
            obtain ⟨u, hu⟩ := hq0
            let uB : B.obj 0 c' := u
            let y₀ : B.totObj n' := singleTot (by omega : 0 + c' = n') uB
            let x' : B.totObj (n' + 1) := x0 - B.totD n' y₀
            have hx' : B.totD (n' + 1) x' = 0 := by
              dsimp only [x']; rw [map_sub, hx0_d, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), c' < q → x' p q h = 0 := by
              intro p q h hq
              by_cases hgt : c' + 1 < q
              · funext α; exact (isEmpty_ordEmb_of_lt hgt).elim α
              · have hqeq : q = c' + 1 := by omega
                subst hqeq
                have hpeq : p = 0 := by have := h.down; omega
                subst hpeq
                dsimp only [x', y₀]
                change x0 0 (c' + 1) h - B.totD n' (singleTot (by omega : 0 + c' = n') uB) 0 (c' + 1) h = 0
                rw [KBicomplex.totD_zero_succ B n' c', singleTot_self]
                have huB : B.dV 0 c' uB = x0 0 (c' + 1) h := hu
                rw [huB, sub_self]
            obtain ⟨y₁, hy₁⟩ := hstair c' (by omega) x' hx' hsupp'
            exact ⟨y₀ + y₁, by rw [map_add, hy₁]; dsimp only [x']; abel⟩
          | succ p' =>
            have hbd' :=
              (KComplex.mem_boundaries_succ_iff (localDeRhamComplex K A t) (Int.ofNat p')
                (Submodule.Quotient.mk (algCechDeRhamTopEval (K := K) t (p' + 1) topX))).mp hbd
            obtain ⟨zbar, hzbar⟩ := hbd'
            induction zbar using Submodule.Quotient.induction_on with | H ω =>
            let z : algCechDeRhamObj K t p' (c' + 1) := fun α =>
              deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
                rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p' ω
            have hz_eval : algCechDeRhamTopEval (K := K) t p' z = ω := by
              change deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p'
                  (deRhamMap (locSubMapK (K := K) t _) p' ω) = ω
              rw [deRhamMap_locSubMapK_comp, locSubMapK_id, deRhamMap_id, LinearMap.id_apply]
            have hrem_mem : algCechDeRhamTopEval (K := K) t (p' + 1)
                (topX - algCechDeRhamDH (K := K) t p' (c' + 1) z) ∈ localDeRhamSub K A t (p' + 1) := by
              rw [← Submodule.Quotient.mk_eq_zero, map_sub, algCechDeRhamTopEval_dH, hz_eval,
                  Submodule.Quotient.mk_sub]
              exact sub_eq_zero.mpr hzbar.symm
            obtain ⟨u, hu⟩ := (algCechDeRhamTopEval_mem_localDeRhamSub_iff t (p' + 1) _).mp hrem_mem
            let zB : B.obj p' (c' + 1) := z
            let uB : B.obj (p' + 1) c' := (-1 : ℤ) ^ (p' + 1) • u
            let y₀ : B.totObj n' :=
              singleTot (by omega : p' + (c' + 1) = n') zB +
              singleTot (by omega : (p' + 1) + c' = n') uB
            let x' : B.totObj (n' + 1) := x0 - B.totD n' y₀
            have hx' : B.totD (n' + 1) x' = 0 := by
              dsimp only [x']; rw [map_sub, hx0_d, ← LinearMap.comp_apply, B.totD_comp_totD,
                LinearMap.zero_apply, sub_zero]
            have hsupp' : ∀ p q (h : PLift (p + q = n' + 1)), c' < q → x' p q h = 0 := by
              intro p q h hq
              by_cases hgt : c' + 1 < q
              · funext α; exact (isEmpty_ordEmb_of_lt hgt).elim α
              · have hqeq : q = c' + 1 := by omega
                subst hqeq
                have hpeq : p = p' + 1 := by have := h.down; omega
                subst hpeq
                dsimp only [x', y₀]
                change x0 (p' + 1) (c' + 1) h - B.totD n' _ (p' + 1) (c' + 1) h = 0
                rw [KBicomplex.totD_succ_succ B n' p' c']
                change x0 (p' + 1) (c' + 1) h -
                  (B.dH p' (c' + 1) (singleTot _ zB p' (c' + 1) _ + singleTot _ uB p' (c' + 1) _) +
                   (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) c' (singleTot _ zB (p' + 1) c' _ + singleTot _ uB (p' + 1) c' _)) = 0
                rw [singleTot_self, singleTot_ne _ uB _ (Or.inl (by omega)), add_zero,
                    singleTot_ne _ zB _ (Or.inr (by omega)), singleTot_self, zero_add]
                have huB : (-1 : ℤ) ^ (p' + 1) • B.dV (p' + 1) c' uB =
                    x0 (p' + 1) (c' + 1) h - B.dH p' (c' + 1) zB := by
                  change (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) c' ((-1 : ℤ) ^ (p' + 1) • u) =
                    topX - algCechDeRhamDH (K := K) t p' (c' + 1) z
                  rw [map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                      one_zsmul, hu]
                rw [huB]
                abel
            obtain ⟨y₁, hy₁⟩ := hstair c' (by omega) x' hx' hsupp'
            exact ⟨y₀ + y₁, by rw [map_add, hy₁]; dsimp only [x']; abel⟩
      obtain ⟨y, hy⟩ := hex
      exact (KComplex.mem_boundaries_succ_iff B.tot (Int.ofNat n') x0).mpr ⟨y, hy⟩

end AlgPurityBicomplex

end HodgeComputer.CechDeRham
