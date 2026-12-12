import HodgeComputer.Constructions.CechDeRham.Local
import Proposal.GeometricCechRowComparison
import HodgeComputer.Constructions.CechDeRham.Complex
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Topology.Sheaves.Abelian

/-!
# Čech complexes of sections

Restriction and affine quasi-isomorphisms of complexes of sections induce maps on the same ordered finite covers.

Prepared for fqlx with OpenAI ChatGPT assistance.
-/

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K] {X : Scheme.{v}}

structure SectionData (K : Type u) [CommRing K] (X : Scheme.{v}) where
  obj : X.Opens → ℕ → Type v
  [group : ∀ U p, AddCommGroup (obj U p)]
  [module : ∀ U p, Module K (obj U p)]
  d : ∀ U p, obj U p →ₗ[K] obj U (p+1)
  dd : ∀ U p, (d U (p+1)).comp (d U p) = 0
  res : ∀ {U V : X.Opens}, U ≤ V → ∀ p, obj V p →ₗ[K] obj U p
  identity : ∀ (U : X.Opens) (p : ℕ) (x : obj U p), res le_rfl p x = x
  comp : ∀ {U V W : X.Opens} (h : U ≤ V) (g : V ≤ W) (p : ℕ) (x : obj W p),
    res h p (res g p x) = res (h.trans g) p x
  natural : ∀ {U V : X.Opens} (h : U ≤ V) (p : ℕ) (x : obj V p),
    d U p (res h p x) = res h (p+1) (d V p x)

attribute [instance] SectionData.group SectionData.module
namespace SectionData
variable (F : SectionData K X)

def complex (U : X.Opens) : KComplex K := KComplex.ofNat (F.obj U) (F.d U) (F.dd U)

/-- Degree-`q` Čech cochains for `p`-forms with respect to a finite open family `V`. -/
def cochains {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) : Type v :=
  (α : Fin (q + 1) → Fin m) → F.obj (opensInter V α) p

lemma res_congr {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ}
    (c : cochains F V p q) {U : X.Opens} {α₁ α₂ : Fin (q + 1) → Fin m}
    (hα : α₁ = α₂) (h₁ : U ≤ opensInter V α₁) (h₂ : U ≤ opensInter V α₂) :
    F.res h₁ p (c α₁) = F.res h₂ p (c α₂) := by
  subst hα; rfl

instance cochains.addCommGroup {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    AddCommGroup (cochains F V p q) :=
  Pi.addCommGroup

instance cochains.module {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    Module K (cochains F V p q) :=
  Pi.module _ _ K

/-- Čech coboundary `δ^q : C^q(V, Ω^p) →ₗ[K] C^{q+1}(V, Ω^p)`. -/
def faceDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cochains F V p q →ₗ[K] cochains F V p (q + 1) where
  toFun c α :=
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      F.res (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
  map_add' c₁ c₂ := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        F.res (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove) + c₂ (α ∘ k.succAbove)) =
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        F.res (opensInter_le_face V α k) p (c₁ (α ∘ k.succAbove))) +
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        F.res (opensInter_le_face V α k) p (c₂ (α ∘ k.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        F.res (opensInter_le_face V α k) p (r • c (α ∘ k.succAbove)) =
      r • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        F.res (opensInter_le_face V α k) p (c (α ∘ k.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm]

/-- Helper: `predAbove (j.succAbove i)` recovers `i`. -/
private lemma predAbove_succAbove_swap {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (i.predAbove j).predAbove (j.succAbove i) = i := by
  ext
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> omega

private lemma parity_swap_succAbove_predAbove {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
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

/-- `δ^{q+1} ∘ δ^q = 0` for the Čech coboundary (characteristic-free via involution pairing). -/
lemma faceDiff_comp_faceDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (faceDiff F V p (q + 1)).comp (faceDiff F V p q) = 0 := by
  refine LinearMap.ext fun c => ?_
  funext α
  change ∑ j : Fin (q + 3), (-1 : ℤ) ^ j.1 •
      F.res (opensInter_le_face V α j) p
        (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
          F.res (opensInter_le_face V (α ∘ j.succAbove) i) p
            (c ((α ∘ j.succAbove) ∘ i.succAbove))) = 0
  have hterm : ∀ (j : Fin (q + 3)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ j.1 • F.res (opensInter_le_face V α j) p
        ((-1 : ℤ) ^ i.1 • F.res (opensInter_le_face V (α ∘ j.succAbove) i) p
          (c ((α ∘ j.succAbove) ∘ i.succAbove))) =
      (-1 : ℤ) ^ (j.1 + i.1) •
        F.res
          ((opensInter_le_face V α j).trans (opensInter_le_face V (α ∘ j.succAbove) i)) p
          (c (α ∘ j.succAbove ∘ i.succAbove)) := by
    intro j i
    rw [map_zsmul, smul_smul, ← pow_add, SectionData.comp]
    rfl
  simp_rw [map_sum, Finset.smul_sum, hterm]
  rw [← Fintype.sum_prod_type']
  let f : Fin (q + 3) × Fin (q + 2) → F.obj (opensInter V α) p := fun ji =>
    (-1 : ℤ) ^ (ji.1.1 + ji.2.1) •
      F.res
        ((opensInter_le_face V α ji.1).trans (opensInter_le_face V (α ∘ ji.1.succAbove) ji.2)) p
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
        simpa [predAbove_succAbove_swap] using congrArg Fin.val this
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
      · exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (predAbove_succAbove_swap _ _)
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ji _ => ?_
  dsimp only [f]
  have hcomp : α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove =
      α ∘ ji.1.succAbove ∘ ji.2.succAbove := by
    funext k
    exact congrArg α (Fin.succAbove_succAbove_succAbove_predAbove ji.1 ji.2 k)
  have hres :
      F.res
          ((opensInter_le_face V α (ji.1.succAbove ji.2)).trans
            (opensInter_le_face V (α ∘ (ji.1.succAbove ji.2).succAbove) (ji.2.predAbove ji.1))) p
          (c (α ∘ (ji.1.succAbove ji.2).succAbove ∘ (ji.2.predAbove ji.1).succAbove)) =
      F.res
          ((opensInter_le_face V α ji.1).trans (opensInter_le_face V (α ∘ ji.1.succAbove) ji.2)) p
          (c (α ∘ ji.1.succAbove ∘ ji.2.succAbove)) :=
    res_congr F V c hcomp _ _
  rw [hres, parity_swap_succAbove_predAbove, neg_smul, add_neg_cancel]

variable {m : ℕ} (U : Fin m → X.Opens)

def bicomplex : KBicomplex K where
  obj := cochains F U
  dH p q := LinearMap.pi fun α => (F.d (opensInter U α) p).comp (LinearMap.proj α)
  dV := faceDiff F U
  dH_dH p q := by
    apply LinearMap.ext
    intro x
    funext α
    exact LinearMap.congr_fun (F.dd _ _) (x α)
  dV_dV := faceDiff_comp_faceDiff F U
  comm p q := by
    apply LinearMap.ext
    intro x; funext α
    change ∑ k : Fin (q+2), (-1 : ℤ)^k.val • F.res (opensInter_le_face U α k) (p+1)
      (F.d _ p (x (α ∘ k.succAbove))) =
      F.d _ p (∑ k : Fin (q+2), (-1 : ℤ)^k.val • F.res (opensInter_le_face U α k) p (x (α ∘ k.succAbove)))
    simp only [map_sum, map_zsmul, F.natural]

structure Morphism (F G : SectionData K X) where
  app : ∀ W, KChainMap (F.complex W) (G.complex W)
  natural : ∀ {V W : X.Opens} (h : V ≤ W) (p : ℕ) (x : F.obj W p),
    G.res h p ((app W).f (.ofNat p) x) = (app V).f (.ofNat p) (F.res h p x)

variable {F} {G : SectionData K X}

/-- A natural transformation of complexes on opens from its nonnegative components. -/
def mkMorphism (a : ∀ W p, F.obj W p →ₗ[K] G.obj W p)
    (hd : ∀ W p x, G.d W p (a W p x) = a W (p+1) (F.d W p x))
    (hr : ∀ {V W : X.Opens} (h : V ≤ W) p x, G.res h p (a W p x) = a V p (F.res h p x)) :
    Morphism F G where
  app W :=
    { f n := match n with
        | .ofNat p => a W p
        | .negSucc _ => 0
      comm n := match n with
        | .ofNat p => LinearMap.ext (hd W p)
        | .negSucc 0 => LinearMap.ext (fun _ => (a W 0).map_zero.symm)
        | .negSucc (_+1) => LinearMap.ext (fun _ => rfl) }
  natural := hr

theorem mkMorphism_qis (a : ∀ W p, F.obj W p →ₗ[K] G.obj W p) (hd hr)
    (W : X.Opens) (h : ∀ p, Function.Bijective (a W p)) :
    ((mkMorphism a hd hr).app W).IsQuasiIso := by
  apply kChainMap_isQuasiIso_of_bijective
  intro n; cases n with
  | ofNat p => exact h p
  | negSucc p => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit,rfl⟩⟩

def bicomplexMap (φ : Morphism F G) : KBicomplexMap (F.bicomplex U) (G.bicomplex U) where
  f p q := LinearMap.pi fun α => ((φ.app (opensInter U α)).f (.ofNat p)).comp (LinearMap.proj α)
  commH p q := LinearMap.ext fun x => funext fun α => (φ.app _).comm_apply (.ofNat p) (x α)
  commV p q := by
    apply LinearMap.ext
    intro x; funext α
    change ∑ k : Fin (q+2), (-1 : ℤ)^k.val • G.res (opensInter_le_face U α k) p
      ((φ.app _).f (.ofNat p) (x (α ∘ k.succAbove))) =
      (φ.app _).f (.ofNat p) (∑ k : Fin (q+2), (-1 : ℤ)^k.val • F.res (opensInter_le_face U α k) p (x (α ∘ k.succAbove)))
    simp only [φ.natural]
    symm
    exact map_sum ((φ.app (opensInter U α)).f (.ofNat p)) _ _ |>.trans
      (Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _)

private def productRows (F : SectionData K X) (q : ℕ) :
    KChainMap (KBicomplexMap.rowComplex (F.bicomplex U) q)
      (piKComplex fun α : Fin (q+1) → Fin m => F.complex (opensInter U α)) where
  f n := match n with
    | .ofNat _ => LinearMap.id
    | .negSucc _ => 0
  comm n := by cases n with
    | ofNat p => exact LinearMap.ext fun _ => rfl
    | negSucc p => cases p <;> exact LinearMap.ext fun _ => rfl

private theorem productRows_qis (F : SectionData K X) (q : ℕ) :
    (productRows U F q).IsQuasiIso := by
  apply kChainMap_isQuasiIso_of_bijective
  intro n; cases n with
  | ofNat p => exact Function.bijective_id
  | negSucc p =>
    exact ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
      fun z => ⟨PUnit.unit, funext fun α => Subsingleton.elim (α := PUnit) _ _⟩⟩

theorem total_isQuasiIso (φ : Morphism F G)
    (hφ : ∀ (q : ℕ) (α : Fin (q+1) → Fin m), (φ.app (opensInter U α)).IsQuasiIso) :
    (bicomplexMap U φ).totMap.IsQuasiIso := by
  apply KBicomplexMap.totMap_isQuasiIso_of_row_isQuasiIso
  intro q
  let pφ := piKChainMap (fun α : Fin (q+1) → Fin m => φ.app (opensInter U α))
  have eq : (productRows U G q).comp ((bicomplexMap U φ).rowMap q) =
      pφ.comp (productRows U F q) := by
    apply KChainMap.ext
    intro n; cases n <;> exact LinearMap.ext fun _ => rfl
  have hprod := piKChainMap_isQuasiIso _ (hφ q)
  intro n
  apply (Function.Bijective.of_comp_iff' (productRows_qis U G q n) _).mp
  rw [← LinearMap.coe_comp, ← KChainMap.mapH_comp, eq, KChainMap.mapH_comp]
  exact (hprod n).comp (productRows_qis U F q n)

end SectionData
end HodgeComputer.CechDeRham
end
end

section
noncomputable section
open AlgebraicGeometry
namespace HodgeComputer.CechDeRham.SectionData
universe u v
variable {K : Type u} [CommRing K] {X : Scheme.{v}}
variable (F : SectionData K X) {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens)
    (h : ∀ i, U i ≤ W)

def augmentAt (p : ℕ) : F.obj W p →ₗ[K] cochains F U p 0 :=
  LinearMap.pi (fun α => F.res (opensInter_le_of_le h α) p)

private theorem d_augmentAt (p : ℕ) :
    ((F.bicomplex U).dH p 0).comp (augmentAt F U W h p) =
      (augmentAt F U W h (p+1)).comp (F.d W p) :=
  LinearMap.ext fun _ => funext fun _ => F.natural _ _ _

private theorem face_augmentAt (p : ℕ) :
    (F.faceDiff U p 0).comp (augmentAt F U W h p) = 0 := by
  apply LinearMap.ext
  intro x
  funext α
  change (∑ j : Fin 2, (-1 : ℤ)^j.val • F.res (opensInter_le_face U α j) p
    (F.res (opensInter_le_of_le h (α ∘ j.succAbove)) p x)) = 0
  simp [Fin.sum_univ_two,F.comp]

def augment : KChainMap (F.complex W) (F.bicomplex U).tot :=
  (F.bicomplex U).augToTot (F.obj W) (F.d W) (F.dd W) (augmentAt F U W h)
    (d_augmentAt F U W h) (face_augmentAt F U W h)

/-- Exactness of the augmented Čech rows computes cohomology by global sections. -/
theorem augment_isQuasiIso
    (hinj : ∀ p, Function.Injective (augmentAt F U W h p))
    (hzero : ∀ p (x : F.cochains U p 0), F.faceDiff U p 0 x = 0 →
      ∃ w, augmentAt F U W h p w = x)
    (hpos : ∀ p q (x : F.cochains U p (q+1)), F.faceDiff U p (q+1) x = 0 →
      ∃ w, F.faceDiff U p q w = x) : (augment F U W h).IsQuasiIso :=
  (F.bicomplex U).augToTot_isQuasiIso (F.obj W) (F.d W) (F.dd W) (augmentAt F U W h)
    (d_augmentAt F U W h) (face_augmentAt F U W h) hinj hzero hpos

variable {W} {n : ℕ} (V : Fin n → X.Opens) (ρ : Fin n → Fin m) (hρ : ∀ i, V i ≤ U (ρ i))

private theorem smaller (hρ : ∀ i, V i ≤ U (ρ i)) {q : ℕ} (α : Fin (q+1) → Fin n) :
    opensInter V α ≤ opensInter U (ρ ∘ α) :=
  le_iInf fun k => (opensInter_le V α k).trans (hρ _)

def refinement : KBicomplexMap (F.bicomplex U) (F.bicomplex V) where
  f p q := LinearMap.pi fun α => (F.res (smaller U V ρ hρ α) p).comp (LinearMap.proj (ρ ∘ α))
  commH p q := LinearMap.ext fun c => funext fun α => F.natural _ p (c (ρ ∘ α))
  commV p q := by
    apply LinearMap.ext
    intro c; funext α
    change ∑ i : Fin (q+2), (-1 : ℤ)^i.val • F.res _ p (F.res _ p (c (ρ ∘ (α ∘ i.succAbove)))) =
      F.res _ p (∑ i : Fin (q+2), (-1 : ℤ)^i.val • F.res _ p (c ((ρ ∘ α) ∘ i.succAbove)))
    simp only [map_sum, map_zsmul, F.comp]
    rfl

def restrictSections {W' W : X.Opens} (g : W' ≤ W) : KChainMap (F.complex W) (F.complex W') where
  f
    | .ofNat p => F.res g p
    | .negSucc _ => 0
  comm
    | .ofNat p => LinearMap.ext (F.natural g p)
    | .negSucc 0 => LinearMap.ext (fun _ => (F.res g 0).map_zero.symm)
    | .negSucc (_+1) => LinearMap.ext (fun _ => rfl)

/-- Restricting an augmented global section agrees with augmenting its restriction. -/
theorem restrict_augment {W' : X.Opens} (g : W' ≤ W) (k : ∀ i, V i ≤ W') :
    (refinement F U V ρ hρ).totMap.comp (augment F U W h) =
      (augment F V W' k).comp (restrictSections F g) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat z =>
    apply LinearMap.ext
    intro x; funext p q hz
    cases q with
    | zero =>
      have hp : p = z := by have := hz.down; omega
      subst p
      funext α
      change F.res _ z (F.res _ z x) = F.res _ z (F.res _ z x)
      change F.obj W z at x
      exact (F.comp _ _ z x).trans (F.comp _ _ z x).symm
    | succ q =>
      change ((refinement F U V ρ hρ).f p (q+1)) 0 = 0
      exact map_zero _

variable {F} {G : SectionData K X}
theorem restrict_natural (φ : Morphism F G) :
    (bicomplexMap V φ).totMap.comp (refinement F U V ρ hρ).totMap =
      (refinement G U V ρ hρ).totMap.comp (bicomplexMap U φ).totMap := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat z =>
    apply LinearMap.ext
    intro x; funext p q h α
    exact (φ.natural (smaller U V ρ hρ α) p (x p q h (ρ ∘ α))).symm

theorem augment_natural (φ : Morphism F G) :
    (bicomplexMap U φ).totMap.comp (augment F U W h) =
      (augment G U W h).comp (φ.app W) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat z =>
    apply LinearMap.ext
    intro x; funext p q hz
    cases q with
    | zero =>
      have hp : p = z := by have := hz.down; omega
      subst p
      funext α
      exact (φ.natural (opensInter_le_of_le h α) z x).symm
    | succ q => exact map_zero ((bicomplexMap U φ).f p (q+1))

/-- Kill an ambient restriction using the same resolution on the smaller cover.
Only the comparison on the smaller intersections must be a quasi-isomorphism. -/
theorem restriction_zero_of_resolution (φ : Morphism F G)
    (hφ : ∀ (q : ℕ) (α : Fin (q+1) → Fin n), (φ.app (opensInter V α)).IsQuasiIso)
    {W' : X.Opens} (g : W' ≤ W) (k : ∀ i, V i ≤ W') (d : ℤ)
    (x : (F.bicomplex U).tot.H d) (y : (G.complex W).H d)
    (hxy : (bicomplexMap U φ).totMap.mapH d x = (augment G U W h).mapH d y)
    (hy : (restrictSections G g).mapH d y = 0) :
    (refinement F U V ρ hρ).totMap.mapH d x = 0 := by
  apply (total_isQuasiIso V φ hφ d).injective
  rw [map_zero]
  have hnat := congrArg (fun w => (KChainMap.mapH w d) x) (restrict_natural U V ρ hρ φ)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at hnat
  rw [hnat, hxy]
  have haug := congrArg (fun w => (KChainMap.mapH w d) y) (restrict_augment G U h V ρ hρ g k)
  simp only [KChainMap.mapH_comp, LinearMap.comp_apply] at haug
  rw [haug, hy, map_zero]

end HodgeComputer.CechDeRham.SectionData
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeComputer.CechDeRham.SectionData
universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}

/-- The presheaf whose Čech model is the shared finite-cover de Rham complex. -/
def differentialForms (s : X ⟶ Spec (CommRingCat.of K)) : SectionData K X where
  obj := deRhamSec s
  d U := deRhamDiff K (Sec s U)
  dd U := deRhamDiff_comp_eq_zero K (Sec s U)
  res h := deRhamSecRes s h
  identity U p x := LinearMap.congr_fun (deRhamSecRes_id s U p) x
  comp h g p := deRhamSecRes_comp_apply s h g p
  natural h p x := (deRhamMap_diff (secRes s h) p x).symm

/-- On the actual cover, both the face restrictions and the exterior derivative agree. -/
theorem differentialForms_bicomplex (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) :
    (differentialForms s).bicomplex U.open_ = cechDeRhamBicomplex s U := rfl

/-- Forgetting coefficient scalars keeps the same section groups and restrictions. -/
def integerCoefficients (F : SectionData K X) : SectionData ℤ X where
  obj := F.obj
  d W p := (F.d W p).restrictScalars ℤ
  dd W p := LinearMap.ext fun x => LinearMap.congr_fun (F.dd W p) x
  res h p := (F.res h p).restrictScalars ℤ
  identity := F.identity
  comp := F.comp
  natural := F.natural

abbrev differentialFormsInt (s : X ⟶ Spec (CommRingCat.of K)) : SectionData ℤ X :=
  (differentialForms s).integerCoefficients

/-- Restricting scalars to the integers preserves the additive cohomology on every open family. -/
def integerEquiv (F : SectionData K X) {m : ℕ} (U : Fin m → X.Opens) (n : ℤ) :
    ((F.integerCoefficients.bicomplex U).tot.H n) ≃+ ((F.bicomplex U).tot.H n) := by
  let B := (F.bicomplex U).tot
  let I := (F.integerCoefficients.bicomplex U).tot
  have dEq {i j : ℤ} (h : i+1=j) (x : B.obj i) : I.dEq h x = B.dEq h x := by
    subst j
    cases i with
    | ofNat p => rfl
    | negSucc p => cases p <;> rfl
  have dn (x : B.obj n) : I.d n x = B.d n x := dEq rfl x
  let cycles : I.cycles n ≃+ B.cycles n := {
    toFun := fun x => ⟨x.val, (dn x.val).symm.trans x.property⟩
    invFun := fun x => ⟨x.val, (dn x.val).trans x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  apply QuotientAddGroup.congr (I.boundariesInCycles n).toAddSubgroup
    (B.boundariesInCycles n).toAddSubgroup cycles
  ext x
  constructor
  · rintro ⟨z, ⟨y,hy⟩, rfl⟩
    exact ⟨y,(dEq _ y).symm.trans hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨cycles.symm x, ⟨y, (dEq _ y).trans hy⟩, cycles.apply_symm_apply x⟩

/-- The underlying cohomology groups have the same quotient presentations. -/
def differentialFormsIntEquiv (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (n : ℤ) :
    (((differentialFormsInt s).bicomplex U.open_).tot.H n) ≃+ (cechDeRhamComplex s U).H n :=
  integerEquiv _ U.open_ n

end HodgeComputer.CechDeRham.SectionData
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace HodgeComputer.CechDeRham.SectionData

variable {X : Scheme.{0}}
variable (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ)

/-- The sections on every open of the nonnegative degrees of an integer-indexed sheaf complex. -/
def ofSheafComplex : SectionData ℤ X where
  obj U p := (J.X (Int.ofNat p)).obj.obj (op U)
  d U p := ((J.d (Int.ofNat p) (Int.ofNat (p+1))).hom.app (op U)).hom.toIntLinearMap
  dd U p := by
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => k.hom.app (op U)) (J.d_comp_d (Int.ofNat p) (Int.ofNat (p+1)) (Int.ofNat (p+2)))) x
  res h p := ((J.X (Int.ofNat p)).obj.map (homOfLE h).op).hom.toIntLinearMap
  identity U p x := ConcreteCategory.congr_hom ((J.X (Int.ofNat p)).obj.map_id (op U)) x
  comp {U V W} h g p x :=
    ConcreteCategory.congr_hom ((J.X (Int.ofNat p)).obj.map_comp (homOfLE g).op (homOfLE h).op).symm x
  natural h p x := (J.d (Int.ofNat p) (Int.ofNat (p+1))).hom.naturality_apply (homOfLE h).op x

end HodgeComputer.CechDeRham.SectionData
end
end

section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeComputer.CechDeRham.SectionData
universe u
variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
    {j : Y ⟶ X} (hj : j ≫ s = t)
    (V : FinAffineCover Y) (A : Fin V.m → X.Opens) (hA : ∀ a, V.open_ a ≤ j ⁻¹ᵁ A a)

include hA in
private theorem preimage_inter {q : ℕ} (β : Fin (q+1) → Fin V.m) :
    V.inter β ≤ j ⁻¹ᵁ opensInter A β := by
  intro y hy
  apply (mem_opensInter A β (j y)).2
  exact fun k => hA _ (opensInter_le V.open_ β k hy)

private theorem tuple_square {q : ℕ} (β : Fin (q+2) → Fin V.m) (i : Fin (q+2)) :
    (secRes t (opensInter_le_face V.open_ β i)).comp
      (secPullback hj (preimage_inter V A hA (β ∘ i.succAbove))) =
    (secPullback hj (preimage_inter V A hA β)).comp (secRes s (opensInter_le_face A β i)) := by
  ext x
  change (j.appLE _ _ _ ≫ Y.presheaf.map _).hom x = (X.presheaf.map _ ≫ j.appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Pull the ambient sections over A back to the new source cover V. -/
def coverPullback : KBicomplexMap ((differentialForms s).bicomplex A) (cechDeRhamBicomplex t V) where
  f p q := LinearMap.pi fun β =>
    (deRhamMap (secPullback hj (preimage_inter V A hA β)) p).comp (LinearMap.proj β)
  commH p q := LinearMap.ext fun x => funext fun β =>
    (deRhamMap_diff (secPullback hj (preimage_inter V A hA β)) p (x β)).symm
  commV p q := by
    apply LinearMap.ext
    intro x; funext β
    change ∑ i : Fin (q+2), (-1 : ℤ)^i.val • deRhamSecRes t (opensInter_le_face V.open_ β i) p
      (deRhamMap (secPullback hj (preimage_inter V A hA (β ∘ i.succAbove))) p (x (β ∘ i.succAbove))) =
      deRhamMap (secPullback hj (preimage_inter V A hA β)) p
        (∑ i : Fin (q+2), (-1 : ℤ)^i.val • deRhamSecRes s (opensInter_le_face A β i) p (x (β ∘ i.succAbove)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    change ((deRhamMap _ p).comp (deRhamMap _ p)) _ = ((deRhamMap _ p).comp (deRhamMap _ p)) _
    rw [← deRhamMap_comp, ← deRhamMap_comp, tuple_square hj V A hA β i]

variable (U : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, A i ≤ U.open_ (ρ i))

/-- Factor the genuine merged pullback through the ambient sections on the image cover. -/
theorem pullback_factors :
    (coverPullback hj V A hA).totMap.comp
      (refinement (differentialForms s) U.open_ A ρ hρ).totMap =
    pullbackChainMap hj V U ρ (fun i => (hA i).trans (j.preimage_mono (hρ i))) := by
  apply KChainMap.ext
  intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat z =>
    apply LinearMap.ext
    intro x; funext p q h α
    have hres : opensInter A α ≤ U.inter (ρ ∘ α) :=
      le_iInf fun i => (opensInter_le A α i).trans (hρ _)
    have htarget : V.inter α ≤ j ⁻¹ᵁ U.inter (ρ ∘ α) :=
      (preimage_inter V A hA α).trans (j.preimage_mono hres)
    change deRhamMap (secPullback hj (preimage_inter V A hA α)) p
      (deRhamMap (secRes s hres) p (x p q h (ρ ∘ α))) =
      deRhamMap (secPullback hj htarget) p (x p q h (ρ ∘ α))
    have halg : (secPullback hj (preimage_inter V A hA α)).comp (secRes s hres) =
        secPullback hj htarget := by
      ext a
      change (X.presheaf.map (homOfLE hres).op ≫ j.appLE _ _ _).hom a = (j.appLE _ _ _).hom a
      rw [Scheme.Hom.map_appLE]
    exact LinearMap.congr_fun
      ((deRhamMap_comp (secPullback hj (preimage_inter V A hA α)) (secRes s hres) p).symm.trans
        (congrArg (fun f => deRhamMap f p) halg)) _

include hA in
theorem pullback_zero_of_ambient_restriction [X.IsSeparated] [Y.IsSeparated]
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : (cechDeRhamComplex s U).H n)
    (hx : (refinement (differentialForms s) U.open_ A ρ hρ).totMap.mapH n x = 0) :
    H_dR_pullback hj hY hX n (H_dR_equiv s hX U n x) = 0 := by
  rw [H_dR_pullback_eq_pullbackChainMap hj hY hX V U ρ
    (fun i => (hA i).trans (j.preimage_mono (hρ i))) n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← pullback_factors hj V A hA U ρ hρ]
  let a := (coverPullback hj V A hA).totMap
  let b := (refinement (differentialForms s) U.open_ A ρ hρ).totMap
  have h := LinearMap.congr_fun (KChainMap.mapH_comp a b n) x
  change (a.comp b).mapH n x = a.mapH n (b.mapH n x) at h
  have hz := h.trans ((congrArg (a.mapH n) hx).trans (map_zero _))
  exact (congrArg (H_dR_equiv t hY V n) hz).trans (map_zero _)

theorem image_family_covers [IsOpenImmersion j] :
    (⨆ i, (j ''ᵁ V.open_ i)) = j.opensRange := by
  rw [← j.image_iSup, V.covers, j.image_top_eq_opensRange]

theorem image_le_of_preimage [IsOpenImmersion j] {B : Y.Opens} {A : X.Opens} (h : B ≤ j ⁻¹ᵁ A) :
    j ''ᵁ B ≤ A := by
  rintro _ ⟨y, hy, rfl⟩
  exact h hy

theorem open_pullback_zero [X.IsSeparated] [Y.IsSeparated] [IsOpenImmersion j]
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (h : ∀ i, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i)) (n : ℤ) (x : (cechDeRhamComplex s U).H n)
    (hx : (refinement (differentialForms s) U.open_ (fun i => j ''ᵁ V.open_ i) ρ
      (fun i => image_le_of_preimage (h i))).totMap.mapH n x = 0) :
    H_dR_pullback hj hY hX n (H_dR_equiv s hX U n x) = 0 :=
  pullback_zero_of_ambient_restriction hj V _ (fun i => (j.preimage_image_eq (V.open_ i)).ge) U ρ
    (fun i => image_le_of_preimage (h i)) hX hY n x hx

theorem restrict_integerEquiv (F : SectionData k X) {m n : ℕ} (U : Fin m → X.Opens)
    (A : Fin n → X.Opens) (ρ : Fin n → Fin m) (h : ∀ i, A i ≤ U (ρ i)) (d : ℤ)
    (x : (F.integerCoefficients.bicomplex U).tot.H d) :
    integerEquiv F A d ((refinement F.integerCoefficients U A ρ h).totMap.mapH d x) =
      (refinement F U A ρ h).totMap.mapH d (integerEquiv F U d x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => cases d with
    | ofNat p => rfl
    | negSucc p => rfl

end HodgeComputer.CechDeRham.SectionData
end
end
